/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Forces.FirstCut
import SkewExistenceAyb.Forces.Nesting
import SkewExistenceAyb.Forces.StepDown

/-!
# The successive endings on both headings

`U, U'` are the initial masks of the two facing boards, `u, u'` their inputs.  At level `i` the
initial ending is `P_i = U[0, R_i]`, the terminal one `Z_i = (P'_i)^*`, and the step
`s_i = R_{i+1} - R_i`.  From the ending `E_{i+1}` of level `i + 1` the endings are
`B_i = U[s_i, R_{i+1}]`, `C_i = E_{i+1}[s_i, R_{i+1}]` and `E_i = B_i ∪ C_i`.

`endings` runs the induction of `subsec:force-lines` on the two headings together: from the top
level it gives at every level an input on its line, homogeneous on a mask of excess one which
contains `Z_i`, and `P_i` of excess one.

* `window_window`, `card_window`: windows of windows and their counts.
* `first_difference`: the cut before `s_i`, the agreement below it, and the balance of `B_i`,
  `C_i`.
* `endings`: the induction.
-/

namespace SkewExistenceAyb.Forces

open Finset Matrix SkewGluing SkewExistenceAyb.LastColumn
open PowerSeries (coeff)

variable {n N : ℕ}

theorem window_window (T : Finset (Fin (N + 1))) {n1 a m : ℕ} (h2 : a + m ≤ n1) :
    window (window T 0 n1) a m = window T a m := by
  ext k
  have := k.isLt
  rw [mem_window, mem_window]
  constructor
  · rintro ⟨x, hx, e⟩
    obtain ⟨y, hy, e'⟩ := mem_window.1 hx
    exact ⟨y, hy, by omega⟩
  · rintro ⟨y, hy, e⟩
    refine ⟨⟨a + k.val, by omega⟩, mem_window.2 ⟨y, hy, ?_⟩, rfl⟩
    change y.val = 0 + (a + k.val)
    omega

theorem card_window (T : Finset (Fin (n + 1))) {a m : ℕ} (fit : a + m ≤ n) :
    (window T a m).card = (T.filter fun x => a ≤ x.val ∧ x.val ≤ a + m).card := by
  refine card_bij (fun k _ => ⟨a + k.val, by have := k.isLt; omega⟩) (fun k hk => ?_)
    (fun x _ y _ e => Fin.ext (by
      have := congrArg Fin.val e
      change a + x.val = a + y.val at this
      omega)) fun y hy => ?_
  · have := k.isLt
    obtain ⟨x, hx, e⟩ := mem_window.1 hk
    have : (⟨a + k.val, by omega⟩ : Fin (n + 1)) = x := Fin.ext e.symm
    refine mem_filter.2 ⟨this ▸ hx, ?_, ?_⟩
    · exact Nat.le_add_right _ _
    · change a + k.val ≤ a + m
      omega
  · obtain ⟨yT, ay, ym⟩ := mem_filter.1 hy
    have q : y.val - a < m + 1 := by omega
    refine ⟨⟨y.val - a, q⟩, mem_window.2 ⟨y, yT, ?_⟩, Fin.ext ?_⟩
    · change y.val = a + (y.val - a)
      omega
    · change a + (y.val - a) = y.val
      omega

/-- A head-one series homogeneous on a window is homogeneous on its initial windows. -/
private theorem prefix_homog {S P : Finset (Fin (n + 1))} {m : ℕ} (hm : m ≤ n)
    (D : PowerSeries HField) (h : vec n D ∈ homog S P) :
    vec m D ∈ homog (window S 0 m) (window P 0 m) := by
  obtain ⟨supp, test⟩ := (vec_mem_homog_iff S P D).1 h
  refine (vec_mem_homog_iff _ _ _).2 ⟨fun x hx => ?_, fun p hp => ?_⟩
  · have := x.isLt
    refine supp ⟨x.val, by omega⟩ fun c => hx (mem_window.2 ⟨_, c, ?_⟩)
    change x.val = 0 + x.val
    omega
  · obtain ⟨q, qP, qv⟩ := mem_window.1 hp
    have := test q qP
    rwa [qv, zero_add] at this

/-- **The first difference.**  `v` and `u` are head-one homogeneous on `E` and `X`, of excess
one, and `v - u = κ z^s W` with `W(0) = 1`, `0 < s ≤ n`, `s + m = n`.  Then the masks agree
below `s`, both have excess one before `s`, and their windows from `s` are balanced. -/
theorem first_difference {SE PE SX PX : Finset (Fin (n + 1))} (tE : SE.card = PE.card + 1)
    (tX : SX.card = PX.card + 1) {s m : ℕ} (s0 : 0 < s) (fit : s + m = n)
    (V u W : PowerSeries HField) (V0 : coeff 0 V = 1) (u0 : coeff 0 u = 1)
    (W0 : coeff 0 W = 1) {κ : HField} (κ0 : κ ≠ 0)
    (diff : V - u = PowerSeries.C κ * PowerSeries.X ^ s * W) (hE : vec n V ∈ homog SE PE)
    (hX : vec n u ∈ homog SX PX) :
    (∀ x : Fin (n + 1), x.val < s → (x ∈ SE ↔ x ∈ SX) ∧ (x ∈ PE ↔ x ∈ PX)) ∧
      (SE.filter fun x => x.val < s).card = (PE.filter fun x => x.val < s).card + 1 ∧
      (SX.filter fun x => x.val < s).card = (PX.filter fun x => x.val < s).card + 1 ∧
      (window SE s m).card = (window PE s m).card ∧
      (window SX s m).card = (window PX s m).card := by
  have sn : s < n + 1 := by omega
  have coeffs : ∀ t, coeff t V - coeff t u = κ * if s ≤ t then coeff (t - s) W else 0 := by
    intro t
    have := congrArg (coeff t) diff
    rwa [map_sub, mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul'] at this
  have agree : ∀ x : Fin (n + 1), x.val < s → vec n V x = vec n u x := by
    intro x hx
    have := coeffs x.val
    rw [ite_eq_right (by omega), mul_zero, sub_eq_zero] at this
    exact this
  have differ : vec n V ⟨s, sn⟩ ≠ vec n u ⟨s, sn⟩ := by
    intro c
    have := coeffs s
    rw [ite_eq_left le_rfl, Nat.sub_self, W0, mul_one] at this
    exact κ0 (this.symm.trans (sub_eq_zero.2 c))
  have h1 : vec n V 0 = 1 := by
    change coeff (0 : Fin (n + 1)).val V = 1
    rwa [Fin.val_zero]
  have h2 : vec n u 0 = 1 := by
    change coeff (0 : Fin (n + 1)).val u = 1
    rwa [Fin.val_zero]
  obtain ⟨t, ts, cutE, cutX⟩ := cut_before_first_difference tE tX hE hX h1 h2 ⟨s, sn⟩ s0 agree
    differ
  change t.val + 1 = s at ts
  have below : ∀ T : Finset (Fin (n + 1)),
      (T.filter fun x => x.val < s) = T.filter (· ≤ t) := by
    intro T
    refine filter_congr fun x _ => ?_
    rw [Fin.le_def]
    omega
  have bal : ∀ S P : Finset (Fin (n + 1)), S.card = P.card + 1 →
      (S.filter (· ≤ t)).card = (P.filter (· ≤ t)).card + 1 →
      (window S s m).card = (window P s m).card := by
    intro S P total cut
    have tq : (⟨s - 1, by omega⟩ : Fin (n + 1)) = t := Fin.ext (by
      change s - 1 = t.val
      omega)
    have a := card_window_split S s m s0 fit (Fin.last m)
    have b := card_window_split P s m s0 fit (Fin.last m)
    simp only [tq] at a b
    have all : ∀ T : Finset (Fin (n + 1)),
        T.filter (· ≤ ⟨s + (Fin.last m).val, by simp only [Fin.val_last]; omega⟩) = T :=
      fun T => filter_true_of_mem fun x _ => by
        rw [Fin.le_def]
        simp only [Fin.val_last]
        have := x.isLt
        omega
    rw [all, filter_true_of_mem (s := window S s m) fun x _ => Fin.le_last x] at a
    rw [all, filter_true_of_mem (s := window P s m) fun x _ => Fin.le_last x] at b
    omega
  refine ⟨fun x hx => masks_agree_below tE tX hE hX h1 h2 s agree x hx, ?_, ?_,
    bal SE PE tE cutE, bal SX PX tX cutX⟩
  · rw [below, below]
    exact cutE
  · rw [below, below]
    exact cutX

/-- The data of one heading at a level: an input with head one on its line, homogeneous on a mask
of excess one. -/
structure Ending (u : PowerSeries HField) (c : ℕ → HField) (R : ℕ → ℕ) (j i : ℕ) where
  /-- The input of the level. -/
  V : PowerSeries HField
  /-- The inputs of `E_i`. -/
  S : Finset (Fin (R i + 1))
  /-- The tests of `E_i`. -/
  P : Finset (Fin (R i + 1))
  head : coeff 0 V = 1
  mem : vec (R i) V ∈ homog S P
  excess : S.card = P.card + 1
  line : PowerSeries.X ^ (R i + 1) ∣ V - u * ∑ h ∈ Icc j i,
    PowerSeries.C (c h / c i) * PowerSeries.X ^ (R i - R h)

/-- `E_i` contains `Z_i = (P'_i)^*`, and `P_i` has excess one. -/
structure Heading {u : PowerSeries HField} {c : ℕ → HField} {R : ℕ → ℕ} {j i : ℕ}
    (E : Ending u c R j i) (US UP US' UP' : Finset (Fin (N + 1))) : Prop where
  sub : Contains (turnSet (window UP' 0 (R i))) (turnSet (window US' 0 (R i))) E.S E.P
  initial : (window US 0 (R i)).card = (window UP 0 (R i)).card + 1

/-- **The induction on the successive endings.**  Levels `j ≤ i ≤ k`, remainders `R` with
`R_i < R_{i+1} - R_i`.  If both headings have their endings at the top level, containing `Z_k`,
they have them at every level. -/
theorem endings {j k : ℕ} (R : ℕ → ℕ) (bound : R k ≤ N) (c c' : ℕ → HField)
    (c0 : ∀ h, j ≤ h → h ≤ k → c h ≠ 0) (c0' : ∀ h, j ≤ h → h ≤ k → c' h ≠ 0)
    (gaps : ∀ i, j ≤ i → i < k → R i < R (i + 1) - R i)
    (US UP US' UP' : Finset (Fin (N + 1))) (u u' : PowerSeries HField) (u0 : coeff 0 u = 1)
    (u0' : coeff 0 u' = 1) (hu : vec N u ∈ homog US UP) (hu' : vec N u' ∈ homog US' UP')
    (top : Ending u c R j k) (top' : Ending u' c' R j k) (H : Heading top US UP US' UP')
    (H' : Heading top' US' UP' US UP) (i : ℕ) (ji : j ≤ i) (ik : i ≤ k) :
    ∃ (E : Ending u c R j i) (E' : Ending u' c' R j i),
      Heading E US UP US' UP' ∧ Heading E' US' UP' US UP := by
  induction ik using Nat.decreasingInduction with
  | self => exact ⟨top, top', H, H'⟩
  | of_succ i ik ih =>
    obtain ⟨E, E', HE, HE'⟩ := ih (by omega)
    have mono : ∀ a b, j ≤ a → a ≤ b → b ≤ k → R a ≤ R b := by
      intro a b ja ab
      induction b, ab using Nat.le_induction with
      | base => exact fun _ => le_rfl
      | succ b ab ih =>
        intro bk
        refine le_trans (ih (by omega)) ?_
        have := gaps b (le_trans ja ab) (by omega)
        omega
    have gap := gaps i ji ik
    have RN : R (i + 1) ≤ N := le_trans (mono _ _ (by omega) (by omega) le_rfl) bound
    set s := R (i + 1) - R i with hs
    have s0 : 0 < s := by omega
    have fit : s + R i = R (i + 1) := by omega
    have strict : ∀ h ∈ Icc j i, h < i → R h < R i := by
      intro h hh hlt
      rw [mem_Icc] at hh
      have g := gaps (i - 1) (by omega) (by omega)
      have e : i - 1 + 1 = i := by omega
      rw [e] at g
      have := mono h (i - 1) hh.1 (by omega) (by omega)
      omega
    -- the step down on one heading
    have step : ∀ (u : PowerSeries HField) (c : ℕ → HField), coeff 0 u = 1 →
        (∀ h, j ≤ h → h ≤ k → c h ≠ 0) → ∀ (E : Ending u c R j (i + 1)),
        ∀ SX PX : Finset (Fin (R (i + 1) + 1)), vec (R (i + 1)) u ∈ homog SX PX →
        ∀ {m : ℕ}, m = R i → ∀ (S' P' : Finset (Fin (R i + 1))),
          (∀ x : Fin (R i + 1), ∀ y ∈ E.S ∪ SX, y.val = s + x.val → x ∈ S') →
          (∀ p ∈ P', ∃ q ∈ E.P ∩ PX, q.val = s + p.val) →
          ∃ W : PowerSeries HField, coeff 0 W = 1 ∧ vec (R i) W ∈ homog S' P' ∧
            PowerSeries.X ^ (R i + 1) ∣ W - u * ∑ h ∈ Icc j i,
              PowerSeries.C (c h / c i) * PowerSeries.X ^ (R i - R h) := by
      intro u c u0 c0 E SX PX hX m _ S' P' inputs tests
      have e : ∀ a b : ℕ, a + 1 - (b + 1) = a - b := fun a b => by omega
      have line : PowerSeries.X ^ (R (i + 1) + 1) ∣ E.V - u * ∑ h ∈ Icc j (i + 1),
          PowerSeries.C (c h / c (i + 1))
            * PowerSeries.X ^ ((R (i + 1) + 1) - (R h + 1)) := by
        simpa only [e] using E.line
      have difference : vec (R (i + 1)) (E.V - u) ∈ homog (E.S ∪ SX) (E.P ∩ PX) := by
        have d := sub_mem_homog_union E.mem hX
        have q : vec (R (i + 1)) (E.V - u)
            = vec (R (i + 1)) E.V - vec (R (i + 1)) u := by
          funext x
          simp only [vec, map_sub, Pi.sub_apply]
        rwa [q]
      have shift : R (i + 1) + 1 - (R i + 1) = s := e _ _
      obtain ⟨W, W0, Wm, Wl⟩ := step_down (j := j) (i := i) (n := R (i + 1)) (m := R i) ji c
        (c0 i ji (by omega)) (c0 (i + 1) (by omega) (by omega)) (fun h => R h + 1)
        (Nat.succ_pos _)
        (fun h hh => ⟨Nat.succ_pos _, by
          rw [mem_Icc] at hh
          exact Nat.succ_le_succ (mono h i hh.1 hh.2 (by omega))⟩)
        (fun h hh hlt => Nat.succ_lt_succ (strict h hh hlt)) (by omega) u E.V u0 line
          (by rw [shift]; omega) difference
        (by rw [shift]; exact inputs) (by rw [shift]; exact tests)
      refine ⟨W, W0, Wm, ?_⟩
      simpa only [e] using Wl
    -- the initial windows of level `i + 1`
    have initialE : (window US 0 (R (i + 1))).card = (window UP 0 (R (i + 1))).card + 1 :=
      HE.initial
    have initialE' : (window US' 0 (R (i + 1))).card
        = (window UP' 0 (R (i + 1))).card + 1 := HE'.initial
    -- the first difference on both headings
    have diff : ∀ (u : PowerSeries HField) (c : ℕ → HField), coeff 0 u = 1 →
        (∀ h, j ≤ h → h ≤ k → c h ≠ 0) → ∀ (E : Ending u c R j (i + 1)),
        ∃ (W : PowerSeries HField) (κ : HField), κ ≠ 0 ∧ coeff 0 W = 1 ∧
          E.V - u = PowerSeries.C κ * PowerSeries.X ^ s * W := by
      intro u c u0 c0 E
      have ci := c0 i ji (by omega)
      have ci1 := c0 (i + 1) (by omega) (by omega)
      obtain ⟨W, hD, hW⟩ := ending_line_descend u E.V c R j i ji ci ci1
        (fun h hh => by
          rw [mem_Icc] at hh
          exact mono h i hh.1 hh.2 (by omega)) (by omega) E.line
      refine ⟨W, _, div_ne_zero ci ci1, ?_, hD⟩
      have z := (PowerSeries.X_pow_dvd_iff.1 hW) 0 (Nat.succ_pos _)
      rw [map_sub, sub_eq_zero] at z
      have s1 : coeff 0 (∑ h ∈ Icc j i,
          PowerSeries.C (c h / c i) * PowerSeries.X ^ (R i - R h)) = 1 := by
        rw [map_sum, sum_eq_single i]
        · rw [PowerSeries.coeff_C_mul_X_pow, ite_eq_left (Nat.sub_self _).symm, div_self ci]
        · intro h hh ne
          rw [PowerSeries.coeff_C_mul_X_pow, ite_eq_right]
          have := strict h hh (lt_of_le_of_ne (mem_Icc.1 hh).2 ne)
          omega
        · exact fun q => absurd (mem_Icc.2 ⟨ji, le_rfl⟩) q
      rw [z, PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul,
        ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
        ← PowerSeries.coeff_zero_eq_constantCoeff_apply, u0, s1, one_mul]
    obtain ⟨W, κ, κ0, W0, hD⟩ := diff u c u0 c0 E
    obtain ⟨W', κ', κ0', W0', hD'⟩ := diff u' c' u0' c0' E'
    have hX := prefix_homog RN u hu
    have hX' := prefix_homog RN u' hu'
    obtain ⟨agree, cutE, _, balC, balB⟩ := first_difference E.excess initialE s0 fit E.V u W
      E.head u0 W0 κ0 hD E.mem hX
    obtain ⟨agree', cutE', _, balC', balB'⟩ := first_difference E'.excess initialE' s0 fit E'.V
      u' W' E'.head u0' W0' κ0' hD' E'.mem hX'
    -- the windows
    set n1 := R (i + 1) with hn1
    have ww : ∀ (T : Finset (Fin (N + 1))) (a : ℕ), a + R i ≤ n1 →
        window (window T 0 n1) a (R i) = window T a (R i) := fun T a q =>
      window_window T q
    have Zsuf : ∀ T : Finset (Fin (N + 1)),
        window (turnSet (window T 0 n1)) s (R i) = turnSet (window T 0 (R i)) := by
      intro T
      rw [window_turn _ s (by omega), show n1 - s - R i = 0 by omega, ww T 0 (by omega)]
    have Zpre : ∀ T : Finset (Fin (N + 1)),
        window (turnSet (window T 0 n1)) 0 (R i) = turnSet (window T s (R i)) := by
      intro T
      rw [window_turn _ 0 (by omega), show n1 - 0 - R i = s by omega, ww T s (by omega)]
    -- the initial parts of the two endings of level `i + 1`
    have low : ∀ (E S : Finset (Fin (n1 + 1))),
        (∀ x : Fin (n1 + 1), x.val < s → (x ∈ E ↔ x ∈ S)) →
          window E 0 (R i) = window S 0 (R i) := by
      intro E S h
      ext x
      have := x.isLt
      rw [mem_window, mem_window]
      constructor
      all_goals
        rintro ⟨y, hy, q⟩
        refine ⟨y, ?_, q⟩
      · exact (h y (by omega)).1 hy
      · exact (h y (by omega)).2 hy
    -- counts on the initial and final segments
    have pre : ∀ (T : Finset (Fin (n1 + 1))),
        (T.filter fun x => x.val ≤ R i).card = (window T 0 (R i)).card := by
      intro T
      rw [card_window T (by omega)]
      exact congrArg card (filter_congr fun x _ => by omega)
    have suf : ∀ (T : Finset (Fin (n1 + 1))),
        (T.filter fun x => s ≤ x.val).card = (window T s (R i)).card := by
      intro T
      rw [card_window T (by omega)]
      refine congrArg card (filter_congr fun x _ => ?_)
      have := x.isLt
      omega
    -- `E_{i+1}` and `P_i` are positive
    have posE : ∀ (u : PowerSeries HField) (c : ℕ → HField) (E : Ending u c R j (i + 1)),
        (E.P.filter fun x => x.val ≤ R i).card < (E.S.filter fun x => x.val ≤ R i).card := by
      intro u c E
      have ne : vec n1 E.V 0 ≠ 0 := by
        change coeff (0 : Fin (n1 + 1)).val E.V ≠ 0
        rw [Fin.val_zero, E.head]
        exact one_ne_zero
      exact head_forces_excess E.mem ne ⟨R i, by omega⟩
    have RiN : R i ≤ N := by omega
    have posP : ∀ (u : PowerSeries HField) (SX PX : Finset (Fin (N + 1))), coeff 0 u = 1 →
        vec N u ∈ homog SX PX → (window PX 0 (R i)).card + 1 ≤ (window SX 0 (R i)).card := by
      intro u SX PX u0 hu
      have ne : vec (R i) u 0 ≠ 0 := by
        change coeff (0 : Fin (R i + 1)).val u ≠ 0
        rw [Fin.val_zero, u0]
        exact one_ne_zero
      have p := head_forces_excess (prefix_homog RiN u hu) ne (Fin.last _)
      rw [filter_true_of_mem (s := window PX 0 (R i)) fun x _ => Fin.le_last x,
        filter_true_of_mem (s := window SX 0 (R i)) fun x _ => Fin.le_last x] at p
      exact p
    -- the cut after `R_i`
    have cutInitial : ∀ (u : PowerSeries HField) (c : ℕ → HField)
        (E : Ending u c R j (i + 1)) (US UP US' UP' : Finset (Fin (N + 1))),
        Contains (turnSet (window UP' 0 n1)) (turnSet (window US' 0 n1)) E.S E.P →
        (window US' 0 n1).card = (window UP' 0 n1).card + 1 →
        (window US' s (R i)).card = (window UP' s (R i)).card →
        (∀ x : Fin (n1 + 1), x.val < s → (x ∈ E.S ↔ x ∈ window US 0 n1) ∧
          (x ∈ E.P ↔ x ∈ window UP 0 n1)) →
        (E.S.filter fun x => x.val < s).card = (E.P.filter fun x => x.val < s).card + 1 →
        (window UP' 0 (R i)).card + 1 ≤ (window US' 0 (R i)).card →
        (window US 0 (R i)).card = (window UP 0 (R i)).card + 1 := by
      intro u c E US UP US' UP' sub total bal agr cut deficient
      have balZ : ((turnSet (window UP' 0 n1)).filter fun x => x.val ≤ R i).card
          = ((turnSet (window US' 0 n1)).filter fun x => x.val ≤ R i).card := by
        rw [pre, pre, Zpre, Zpre, card_turnSet, card_turnSet, bal]
      have sufZ : ((turnSet (window UP' 0 n1)).filter fun x => s ≤ x.val).card + 1
          ≤ ((turnSet (window US' 0 n1)).filter fun x => s ≤ x.val).card := by
        rw [suf, suf, Zsuf, Zsuf, card_turnSet, card_turnSet]
        exact deficient
      obtain ⟨one, _⟩ := cut_after sub (turn_excess (S := window US' 0 n1)
        (P := window UP' 0 n1) total) (R i) s gap balZ sufZ (posE u c E) cut
      rw [pre, pre, low _ _ fun x hx => (agr x hx).1, low _ _ fun x hx => (agr x hx).2,
        ww US 0 (by omega), ww UP 0 (by omega)] at one
      exact one
    have balB0 : (window US s (R i)).card = (window UP s (R i)).card := by
      rw [← ww US s (by omega), ← ww UP s (by omega)]
      exact balB
    have balB0' : (window US' s (R i)).card = (window UP' s (R i)).card := by
      rw [← ww US' s (by omega), ← ww UP' s (by omega)]
      exact balB'
    have init := cutInitial u c E US UP US' UP' HE.sub initialE' balB0' agree cutE
      (posP u' US' UP' u0' hu')
    have init' := cutInitial u' c' E' US' UP' US UP HE'.sub initialE balB0 agree' cutE'
      (posP u US UP u0 hu)
    -- the new endings
    have wunion : ∀ (T T' : Finset (Fin (n1 + 1))),
        window (T ∪ T') s (R i) = window T s (R i) ∪ window T' s (R i) := by
      intro T T'
      ext x
      simp only [mem_union, mem_window]
      constructor
      · rintro ⟨y, hy | hy, q⟩
        exacts [Or.inl ⟨y, hy, q⟩, Or.inr ⟨y, hy, q⟩]
      · rintro (⟨y, hy, q⟩ | ⟨y, hy, q⟩)
        exacts [⟨y, Or.inl hy, q⟩, ⟨y, Or.inr hy, q⟩]
    have winter : ∀ (T T' : Finset (Fin (n1 + 1))),
        window (T ∩ T') s (R i) = window T s (R i) ∩ window T' s (R i) := by
      intro T T'
      ext x
      simp only [mem_inter, mem_window]
      constructor
      · rintro ⟨y, ⟨h1, h2⟩, q⟩
        exact ⟨⟨y, h1, q⟩, y, h2, q⟩
      · rintro ⟨⟨y, h1, q⟩, y', h2, q'⟩
        have : y' = y := Fin.ext (by omega)
        exact ⟨y, ⟨h1, this ▸ h2⟩, q⟩
    have new : ∀ (u : PowerSeries HField) (c : ℕ → HField), coeff 0 u = 1 →
        (∀ h, j ≤ h → h ≤ k → c h ≠ 0) → ∀ (E : Ending u c R j (i + 1))
        (US UP US' UP' : Finset (Fin (N + 1))),
        vec N u ∈ homog US UP →
        Contains (turnSet (window UP' 0 n1)) (turnSet (window US' 0 n1)) E.S E.P →
        Contains (turnSet (window UP s (R i))) (turnSet (window US s (R i)))
          (window US' 0 (R i)) (window UP' 0 (R i)) →
        (window US' 0 (R i)).card = (window UP' 0 (R i)).card + 1 →
        (window E.S s (R i)).card = (window E.P s (R i)).card →
        (window US s (R i)).card = (window UP s (R i)).card →
        ∃ F : Ending u c R j i,
          Contains (turnSet (window UP' 0 (R i))) (turnSet (window US' 0 (R i))) F.S F.P := by
      intro u c u0 c0 E US UP US' UP' hu sub facing deficient balC balB
      have hX := prefix_homog RN u hu
      set SC := window E.S s (R i) with hSC
      set PC := window E.P s (R i) with hPC
      set SB := window US s (R i) with hSB
      set PB := window UP s (R i) with hPB
      have zc : Contains (turnSet (window UP' 0 (R i))) (turnSet (window US' 0 (R i))) SC PC :=
        z_le_c sub s (R i) (Zsuf UP').symm (Zsuf US').symm
      have zb : Contains (turnSet (window UP' 0 (R i))) (turnSet (window US' 0 (R i))) SB PB :=
        z_le_b facing rfl rfl
      have Zdef : (turnSet (window US' 0 (R i))).card
          = (turnSet (window UP' 0 (R i))).card + 1 := turn_excess deficient
      have le := union_excess_le Zdef balB balC zb.1 zb.2 zc.1 zc.2
      have eS : window (E.S ∪ window US 0 n1) s (R i) = SB ∪ SC := by
        rw [wunion, ww US s (by omega), union_comm]
      have eP : window (E.P ∩ window UP 0 n1) s (R i) = PB ∩ PC := by
        rw [winter, ww UP s (by omega), inter_comm]
      obtain ⟨W, W0, Wm, Wl⟩ := step u c u0 c0 E _ _ hX rfl
        (window (E.S ∪ window US 0 n1) s (R i)) (window (E.P ∩ window UP 0 n1) s (R i))
        (fun x y hy q => mem_window.2 ⟨y, hy, q⟩) (fun q hq => mem_window.1 hq)
      rw [eS, eP] at Wm
      have ne : vec (R i) W 0 ≠ 0 := by
        change coeff (0 : Fin (R i + 1)).val W ≠ 0
        rw [Fin.val_zero, W0]
        exact one_ne_zero
      exact ⟨⟨W, SB ∪ SC, PB ∩ PC, W0, Wm, excess_one_of_le Wm ne le, Wl⟩,
        zc.1.trans subset_union_right, inter_subset_right.trans zc.2⟩
    -- the facing containments
    have facing : ∀ (E : Finset (Fin (n1 + 1)) × Finset (Fin (n1 + 1)))
        (US UP US' UP' : Finset (Fin (N + 1))),
        Contains (turnSet (window UP 0 n1)) (turnSet (window US 0 n1)) E.1 E.2 →
        (∀ x : Fin (n1 + 1), x.val < s → (x ∈ E.1 ↔ x ∈ window US' 0 n1) ∧
          (x ∈ E.2 ↔ x ∈ window UP' 0 n1)) →
        Contains (turnSet (window UP s (R i))) (turnSet (window US s (R i)))
          (window US' 0 (R i)) (window UP' 0 (R i)) := by
      intro E US UP US' UP' sub agr
      have w := sub.window 0 (R i)
      rwa [Zpre, Zpre, low _ _ fun x hx => (agr x hx).1, low _ _ fun x hx => (agr x hx).2,
        ww US' 0 (by omega), ww UP' 0 (by omega)] at w
    obtain ⟨F, hF⟩ := new u c u0 c0 E US UP US' UP' hu HE.sub
      (facing (E'.S, E'.P) US UP US' UP' HE'.sub agree') init' balC balB0
    obtain ⟨F', hF'⟩ := new u' c' u0' c0' E' US' UP' US UP hu' HE'.sub
      (facing (E.S, E.P) US' UP' US UP HE.sub agree) init balC' balB0'
    exact ⟨F, F', ⟨hF, init⟩, ⟨hF', init'⟩⟩

/-- The hypotheses of `endings` hold with a step below the top: `R = (0, 1)`, `u = u' = 1`,
`c_0 = -h_1`, `c_1 = 1`. -/
example : ∃ (R : ℕ → ℕ) (c : ℕ → HField) (US UP : Finset (Fin 2)) (u : PowerSeries HField)
    (top : Ending u c R 0 1), R 0 < R 1 - R 0 ∧ (∀ h ≤ 1, c h ≠ 0) ∧ coeff 0 u = 1 ∧
      vec 1 u ∈ homog US UP ∧ Heading top US UP US UP := by
  have h1 : hK 1 ≠ 0 := by
    intro h
    have := dh_hK 1 1
    rw [h, dh_zero, ite_eq_left (by rfl)] at this
    exact zero_ne_one this
  have h0 : coeff 0 (hS : PowerSeries HField) = 1 := by
    rw [hS, PowerSeries.coeff_mk, hK, hPos_zero, map_one]
  set c : ℕ → HField := fun h => if h = 0 then -hK 1 else 1 with hc
  set R : ℕ → ℕ := fun i => i with hR
  set V : PowerSeries HField := 1 - PowerSeries.C (hK 1) * PowerSeries.X with hV
  have V0 : coeff 0 V = 1 := by
    rw [hV, map_sub, PowerSeries.coeff_one, PowerSeries.coeff_C_mul, PowerSeries.coeff_zero_X]
    simp
  have mem : vec 1 V ∈ homog ({0, 1} : Finset (Fin 2)) {1} := by
    refine (vec_mem_homog_iff _ _ _).2 ⟨fun x hx => absurd hx (not_not.2 (by revert x; decide)),
      fun p hp => ?_⟩
    obtain rfl := mem_singleton.1 hp
    change coeff 1 (hS * V) = 0
    rw [hV, mul_sub, mul_one, map_sub, mul_left_comm, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_succ_mul_X, h0, mul_one, hS, PowerSeries.coeff_mk, sub_self]
  have line : PowerSeries.X ^ (R 1 + 1) ∣ V - 1 * ∑ h ∈ Icc 0 1,
      PowerSeries.C (c h / c 1) * PowerSeries.X ^ (R 1 - R h) := by
    have e : V - 1 * ∑ h ∈ Icc 0 1, PowerSeries.C (c h / c 1) * PowerSeries.X ^ (R 1 - R h)
        = 0 := by
      rw [show Icc 0 1 = {0, 1} by decide, sum_insert (by decide), sum_singleton, hV, hc, hR]
      simp only [ite_eq_left, one_ne_zero, ite_false, div_one, map_neg, map_one, Nat.sub_self,
        pow_zero, mul_one, one_mul, Nat.sub_zero, pow_one]
      ring
    rw [e]
    exact dvd_zero _
  have mem1 : vec 1 (1 : PowerSeries HField) ∈ homog ({0} : Finset (Fin 2)) ∅ := by
    refine (vec_mem_homog_iff _ _ _).2 ⟨fun x hx => ?_, fun p hp => absurd hp (notMem_empty p)⟩
    rw [PowerSeries.coeff_one, ite_eq_right]
    intro e
    exact hx (mem_singleton.2 (Fin.ext e))
  refine ⟨R, c, {0}, ∅, 1, ⟨V, {0, 1}, {1}, V0, mem, by decide, line⟩, by decide, fun h _ => ?_,
    by simp, mem1, ?_, ?_⟩
  · rw [hc]
    dsimp only
    split_ifs
    exacts [neg_ne_zero.2 h1, one_ne_zero]
  · change Contains (turnSet (window (∅ : Finset (Fin 2)) 0 1))
      (turnSet (window ({0} : Finset (Fin 2)) 0 1)) ({0, 1} : Finset (Fin 2)) {1}
    constructor <;> decide
  · change (window ({0} : Finset (Fin 2)) 0 1).card = (window (∅ : Finset (Fin 2)) 0 1).card + 1
    decide

end SkewExistenceAyb.Forces
