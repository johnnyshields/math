/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Forces.Endings
import SkewExistenceAyb.Forces.Gap
import SkewExistenceAyb.ForceInputs.Translate

/-!
# The cuts and the turned gaps from the successive endings

From the endings of `subsec:force-lines` at levels `i` and `i + 1`: both initial masks are cut
after `R_i` and before `s_i = R_{i+1} - R_i`, and the gap `T_i = U[R_i + 1, s_i - 1]` is the turn of
`T'_i`.  On the initial masks of two diagrams these are cuts of the diagrams and equalities of
their boundary sets.
-/

namespace SkewExistenceAyb.ForceInputs

open Finset Matrix SkewGluing SkewRestorationClock.Words SkewExistenceAyb
  SkewExistenceAyb.LastColumn SkewExistenceAyb.Forces
open PowerSeries (coeff)

variable {N : ℕ}

/-- **The cuts and the middle turn.**  Under the hypotheses of `Forces.endings`, at every level
`j ≤ i < k` both initial masks have excess one through `R_i` and through `s_i - 1`, and
`T_i = (T'_i)^*`. -/
theorem gap_facts {j k : ℕ} (R : ℕ → ℕ) (bound : R k ≤ N) (c c' : ℕ → HField)
    (c0 : ∀ h, j ≤ h → h ≤ k → c h ≠ 0) (c0' : ∀ h, j ≤ h → h ≤ k → c' h ≠ 0)
    (gaps : ∀ i, j ≤ i → i < k → R i < R (i + 1) - R i)
    (US UP US' UP' : Finset (Fin (N + 1))) (u u' : PowerSeries HField) (u0 : coeff 0 u = 1)
    (u0' : coeff 0 u' = 1) (hu : vec N u ∈ homog US UP) (hu' : vec N u' ∈ homog US' UP')
    (top : Ending u c R j k) (top' : Ending u' c' R j k) (H : Heading top US UP US' UP')
    (H' : Heading top' US' UP' US UP) (i : ℕ) (ji : j ≤ i) (ik : i < k) :
    ((window US 0 (R i)).card = (window UP 0 (R i)).card + 1 ∧
      (window US' 0 (R i)).card = (window UP' 0 (R i)).card + 1) ∧
    ((window US 0 (R (i + 1) - R i - 1)).card = (window UP 0 (R (i + 1) - R i - 1)).card + 1 ∧
      (window US' 0 (R (i + 1) - R i - 1)).card
        = (window UP' 0 (R (i + 1) - R i - 1)).card + 1) ∧
    ∀ x y : Fin (N + 1), R i < x.val → x.val < R (i + 1) - R i → x.val + y.val = R (i + 1) →
      (x ∈ US ↔ y ∈ UP') ∧ (x ∈ UP ↔ y ∈ US') := by
  obtain ⟨_, _, lvl, lvl'⟩ := endings R bound c c' c0 c0' gaps US UP US' UP' u u' u0 u0' hu hu'
    top top' H H' i ji ik.le
  obtain ⟨E, E', HE, HE'⟩ := endings R bound c c' c0 c0' gaps US UP US' UP' u u' u0 u0' hu hu'
    top top' H H' (i + 1) (by omega) ik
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
  set n1 := R (i + 1) with hn1
  set s := n1 - R i with hs
  have s0 : 0 < s := by omega
  have fit : s + R i = n1 := by omega
  have strict : ∀ h ∈ Icc j i, h < i → R h < R i := by
    intro h hh hlt
    rw [mem_Icc] at hh
    have g := gaps (i - 1) (by omega) (by omega)
    have e : i - 1 + 1 = i := by omega
    rw [e] at g
    have := mono h (i - 1) hh.1 (by omega) (by omega)
    omega
  have prefix_homog : ∀ (S P : Finset (Fin (N + 1))) (D : PowerSeries HField),
      vec N D ∈ homog S P → vec n1 D ∈ homog (window S 0 n1) (window P 0 n1) := by
    intro S P D h
    obtain ⟨supp, test⟩ := (vec_mem_homog_iff S P D).1 h
    refine (vec_mem_homog_iff _ _ _).2 ⟨fun x hx => ?_, fun p hp => ?_⟩
    · have := x.isLt
      refine supp ⟨x.val, by omega⟩ fun c => hx (mem_window.2 ⟨_, c, ?_⟩)
      change x.val = 0 + x.val
      omega
    · obtain ⟨q, qP, qv⟩ := mem_window.1 hp
      have := test q qP
      rwa [qv, zero_add] at this
  -- the first difference of level `i + 1`
  have first : ∀ (u : PowerSeries HField) (c : ℕ → HField), coeff 0 u = 1 →
      (∀ h, j ≤ h → h ≤ k → c h ≠ 0) → ∀ (E : Ending u c R j (i + 1))
      (SX PX : Finset (Fin (N + 1))), vec N u ∈ homog SX PX →
      (window SX 0 n1).card = (window PX 0 n1).card + 1 →
      (∀ x : Fin (n1 + 1), x.val < s → (x ∈ E.S ↔ x ∈ window SX 0 n1) ∧
          (x ∈ E.P ↔ x ∈ window PX 0 n1)) ∧
        ((window SX 0 n1).filter fun x => x.val < s).card
          = ((window PX 0 n1).filter fun x => x.val < s).card + 1 := by
    intro u c u0 c0 E SX PX hu initial
    have ci := c0 i ji (by omega)
    have ci1 := c0 (i + 1) (by omega) (by omega)
    obtain ⟨W, hD, hW⟩ := ending_line_descend u E.V c R j i ji ci ci1
      (fun h hh => by
        rw [mem_Icc] at hh
        exact mono h i hh.1 hh.2 (by omega)) (by omega) E.line
    have W0 : coeff 0 W = 1 := by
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
    obtain ⟨agree, _, cutX, _, _⟩ := Forces.first_difference E.excess initial s0 fit E.V u W
      E.head u0 W0
      (div_ne_zero ci ci1) hD E.mem (prefix_homog SX PX u hu)
    exact ⟨agree, cutX⟩
  obtain ⟨agree, cut⟩ := first u c u0 c0 E US UP hu HE.initial
  obtain ⟨_, cut'⟩ := first u' c' u0' c0' E' US' UP' hu' HE'.initial
  -- windows of level `i + 1`
  have pre : ∀ (T : Finset (Fin (N + 1))),
      ((window T 0 n1).filter fun x => x.val ≤ R i).card = (window T 0 (R i)).card := by
    intro T
    rw [← window_window T (n1 := n1) (a := 0) (m := R i) (by omega),
      card_window _ (show 0 + R i ≤ n1 by omega)]
    exact congrArg card (filter_congr fun x _ => by omega)
  have below : ∀ (T : Finset (Fin (N + 1))),
      ((window T 0 n1).filter fun x => x.val < s).card = (window T 0 (s - 1)).card := by
    intro T
    rw [← window_window T (n1 := n1) (a := 0) (m := s - 1) (by omega),
      card_window _ (show 0 + (s - 1) ≤ n1 by omega)]
    exact congrArg card (filter_congr fun x _ => by omega)
  refine ⟨⟨lvl.initial, lvl'.initial⟩, ⟨by rw [← below, ← below]; exact cut,
    by rw [← below, ← below]; exact cut'⟩, ?_⟩
  -- the middle
  set M : Fin (n1 + 1) → Prop := fun x => R i < x.val ∧ x.val < s with hM
  have split : ∀ T : Finset (Fin (n1 + 1)), (T.filter fun x => x.val < s).card
      = (T.filter fun x => x.val ≤ R i).card + (T.filter M).card := by
    intro T
    rw [← card_union_of_disjoint]
    · congr 1
      ext x
      simp only [mem_union, mem_filter, hM]
      constructor
      · rintro ⟨h, lt⟩
        by_cases le : x.val ≤ R i
        · exact Or.inl ⟨h, le⟩
        · exact Or.inr ⟨h, by omega, lt⟩
      · rintro (⟨h, le⟩ | ⟨h, _, lt⟩)
        · exact ⟨h, by omega⟩
        · exact ⟨h, lt⟩
    · refine disjoint_left.2 fun x h1 h2 => ?_
      have := (mem_filter.1 h1).2
      have := (mem_filter.1 h2).2.1
      omega
  have middle : ∀ SX PX : Finset (Fin (N + 1)),
      (window SX 0 (R i)).card = (window PX 0 (R i)).card + 1 →
      ((window SX 0 n1).filter fun x => x.val < s).card
        = ((window PX 0 n1).filter fun x => x.val < s).card + 1 →
      ((window SX 0 n1).filter M).card = ((window PX 0 n1).filter M).card := by
    intro SX PX a b
    rw [split, split, pre, pre, a] at b
    omega
  have m := middle US UP lvl.initial cut
  have m' := middle US' UP' lvl'.initial cut'
  have flip : ∀ x : Fin (n1 + 1), M x.rev ↔ M x := by
    intro x
    have := x.isLt
    simp only [hM, Fin.val_rev]
    omega
  have turn : ∀ T : Finset (Fin (n1 + 1)), ((turnSet T).filter M).card = (T.filter M).card := by
    intro T
    refine card_bij (fun x _ => x.rev) (fun x hx => ?_) (fun a _ b _ h => Fin.rev_injective h)
      (fun y hy => ?_)
    · rw [mem_filter] at hx ⊢
      exact ⟨mem_turnSet.1 hx.1, (flip x).2 hx.2⟩
    · rw [mem_filter] at hy
      refine ⟨y.rev, mem_filter.2 ⟨mem_turnSet.2 (by rw [Fin.rev_rev]; exact hy.1), (flip y).2
        hy.2⟩,
        Fin.rev_rev y⟩
  have restrict : ∀ S T : Finset (Fin (n1 + 1)), (∀ x : Fin (n1 + 1), x.val < s → (x ∈ S ↔ x ∈ T)) →
      S.filter M = T.filter M := by
    intro S T h
    ext x
    rw [mem_filter, mem_filter]
    exact and_congr_left fun q => h x q.2
  have sub1 : (turnSet (window UP' 0 n1)).filter M ⊆ (window US 0 n1).filter M := by
    rw [← restrict E.S _ fun x hx => (agree x hx).1]
    exact filter_subset_filter _ HE.sub.1
  have sub2 : (window UP 0 n1).filter M ⊆ (turnSet (window US' 0 n1)).filter M := by
    rw [← restrict E.P _ fun x hx => (agree x hx).2]
    exact filter_subset_filter _ HE.sub.2
  have c1 := card_le_card sub1
  have c2 := card_le_card sub2
  rw [turn] at c1 c2
  have eq1 := eq_of_subset_of_card_le sub1 (by rw [turn]; omega)
  have eq2 := eq_of_subset_of_card_le sub2 (by rw [turn]; omega)
  intro x y lo hi xy
  have xn : x.val < n1 + 1 := by omega
  set x1 : Fin (n1 + 1) := ⟨x.val, xn⟩ with hx1
  have Mx : M x1 := ⟨lo, hi⟩
  have win : ∀ (T : Finset (Fin (N + 1))) (z : Fin (N + 1)) (w : Fin (n1 + 1)), w.val = z.val →
      (w ∈ window T 0 n1 ↔ z ∈ T) := by
    intro T z w h
    rw [mem_window]
    constructor
    · rintro ⟨t, ht, e⟩
      rwa [show z = t from Fin.ext (by omega)]
    · exact fun h' => ⟨z, h', by omega⟩
  have rv : (x1.rev).val = y.val := by
    rw [Fin.val_rev]
    simp only [hx1]
    omega
  constructor
  · have := congrArg (x1 ∈ ·) eq1
    simp only [mem_filter, Mx, and_true, mem_turnSet, eq_iff_iff] at this
    rw [← win US x x1 rfl, ← win UP' y x1.rev rv]
    exact this.symm
  · have := congrArg (x1 ∈ ·) eq2
    simp only [mem_filter, Mx, and_true, mem_turnSet, eq_iff_iff] at this
    rw [← win UP x x1 rfl, ← win US' y x1.rev rv]
    exact this

/-- **A cut of a diagram, read on its initial mask.** -/
theorem isCut_iff_window {A : Diagram} (hA : IsConnectedSkew A) {M c : ℕ} (cM : c ≤ M)
    (cA : c < span A) :
    IsCut A c ↔ (window (gapS A 0 M) 0 c).card = (window (gapP A 0 M) 0 c).card + 1 := by
  have count : ∀ B : Finset ℕ,
      (window (univ.filter fun k : Fin (M + 1) => 0 + k.val ∈ B) 0 c).card
        = (B.filter (· ≤ c)).card := by
    intro B
    have e : window (univ.filter fun k : Fin (M + 1) => 0 + k.val ∈ B) 0 c
        = univ.filter fun k : Fin (c + 1) => k.val ∈ B := by
      ext k
      have := k.isLt
      rw [mem_window, mem_filter]
      constructor
      · rintro ⟨x, hx, e⟩
        have := (mem_filter.1 hx).2
        exact ⟨mem_univ _, by rwa [show k.val = 0 + x.val by omega]⟩
      · rintro ⟨_, h⟩
        exact ⟨⟨k.val, by omega⟩, mem_filter.2 ⟨mem_univ _, by simpa using h⟩, by simp⟩
    rw [e]
    refine card_bij (fun k _ => k.val) (fun k hk => ?_) (fun a _ b _ h => Fin.ext h)
      (fun y hy => ?_)
    · exact mem_filter.2 ⟨(mem_filter.1 hk).2, Nat.lt_succ_iff.1 k.isLt⟩
    · rw [mem_filter] at hy
      exact ⟨⟨y, by omega⟩, mem_filter.2 ⟨mem_univ _, hy.1⟩, rfl⟩
  have h := heightB_eq_card hA cA.le
  unfold IsCut gapS gapP
  rw [count, count, h]
  omega

/-- **The cuts and the turned gaps of two heads.**  With the initial masks of the diagrams `A`,
`A'`: both are cut after `R_i` and before `s_i`, and on `R_i < x < s_i` the boundary sets of `A`
are those of `A'` exchanged and reflected through `R_{i+1}`. -/
theorem gap_cuts {A A' : Diagram} (hA : IsConnectedSkew A) (hA' : IsConnectedSkew A')
    {j k : ℕ} (R : ℕ → ℕ) (bound : R k ≤ N) (NA : N < span A) (NA' : N < span A')
    (c c' : ℕ → HField) (c0 : ∀ h, j ≤ h → h ≤ k → c h ≠ 0)
    (c0' : ∀ h, j ≤ h → h ≤ k → c' h ≠ 0)
    (gaps : ∀ i, j ≤ i → i < k → R i < R (i + 1) - R i)
    (top : Ending (uS hA) c R j k) (top' : Ending (uS hA') c' R j k)
    (H : Heading top (gapS A 0 N) (gapP A 0 N) (gapS A' 0 N) (gapP A' 0 N))
    (H' : Heading top' (gapS A' 0 N) (gapP A' 0 N) (gapS A 0 N) (gapP A 0 N))
    (i : ℕ) (ji : j ≤ i) (ik : i < k) :
    (IsCut A (R i) ∧ IsCut A (R (i + 1) - R i - 1)) ∧
    (IsCut A' (R i) ∧ IsCut A' (R (i + 1) - R i - 1)) ∧
    ∀ x, R i < x → x < R (i + 1) - R i →
      (x ∈ boundaryY A ↔ R (i + 1) - x ∈ boundaryX A') ∧
      (x ∈ boundaryX A ↔ R (i + 1) - x ∈ boundaryY A') := by
  have unit : ∀ (B : Diagram) (hB : IsConnectedSkew B), N < span B →
      vec N (uS hB) ∈ homog (gapS B 0 N) (gapP B 0 N) := fun B hB h =>
    initial_mem_homog hB h rfl rfl
  have u0 : ∀ (B : Diagram) (hB : IsConnectedSkew B), coeff 0 (uS hB) = 1 := fun B hB => by
    rw [uS, PowerSeries.coeff_mk, uA_zero]
  obtain ⟨⟨a, a'⟩, ⟨b, b'⟩, turn⟩ := gap_facts R bound c c' c0 c0' gaps _ _ _ _ _ _ (u0 A hA)
    (u0 A' hA') (unit A hA NA) (unit A' hA' NA') top top' H H' i ji ik
  have mono : ∀ a b, j ≤ a → a ≤ b → b ≤ k → R a ≤ R b := by
    intro a b ja ab
    induction b, ab using Nat.le_induction with
    | base => exact fun _ => le_rfl
    | succ b ab ih =>
      intro bk
      refine le_trans (ih (by omega)) ?_
      have := gaps b (le_trans ja ab) (by omega)
      omega
  have RN : R (i + 1) ≤ N := le_trans (mono _ _ (by omega) (by omega) le_rfl) bound
  have gap := gaps i ji ik
  refine ⟨⟨(isCut_iff_window hA (by omega) (by omega)).2 a,
      (isCut_iff_window hA (by omega) (by omega)).2 b⟩,
    ⟨(isCut_iff_window hA' (by omega) (by omega)).2 a',
      (isCut_iff_window hA' (by omega) (by omega)).2 b'⟩, fun x lo hi => ?_⟩
  have t := turn ⟨x, by omega⟩ ⟨R (i + 1) - x, by omega⟩ lo hi
    (show x + (R (i + 1) - x) = R (i + 1) by omega)
  simpa only [gapS, gapP, mem_filter, mem_univ, true_and, zero_add] using t

end SkewExistenceAyb.ForceInputs
