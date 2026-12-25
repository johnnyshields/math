/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Forces.Endings
import SkewExistenceAyb.Forces.Column
import SkewExistenceAyb.Forces.Short
import SkewExistenceAyb.Forces.HeadSolves

/-!
# The ending induction inside `ForceSetting`

The top ending is read off `eq:column-unit`: `u C = -d` with `d` homogeneous on the union of the
two windows, `C` the column differences, so `u Θ` shifted to the last row is homogeneous on the
union there.  The induction of `Forces.Endings` then supplies an input at every level, and with it
the line ratios of `LineFacts`.

* `top_ending`: the ending of the top level.
* `top_ending_of_word`: the top ending of a free head of a word.
* `lineFacts_of_endings`: `LineFacts` with `m = D` from the top endings.
* `forceSetting_of_endings`: `ForceSetting` from the top endings and the window facts.
-/

namespace SkewExistenceAyb.Forces

open Finset Matrix SkewGluing SkewExistenceAyb.LastColumn SkewExistenceAyb.LastColumn.WeakMask
open PowerSeries (coeff)

/-- **The top ending.**  `col` is the column of the free head and `c_y` its differences, with
`u C = -d`, `d` homogeneous on `(S, P)`.  The level `h` sits at the row `col - R_h`, the top level
`k` at the least one; `eq:force-chain` says no other difference occurs there.  If the union
windowed at the top row has excess at most one, it carries the ending of the top level. -/
theorem top_ending {n' col j k : ℕ} (R : ℕ → ℕ) (c : ℕ → HField)
    (mono : ∀ h, j ≤ h → h ≤ k → R h ≤ R k)
    (inj : ∀ h i, j ≤ h → h ≤ k → j ≤ i → i ≤ k → R h = R i → h = i)
    (bound : R k ≤ col) (colle : col ≤ n') (ck : c (col - R k) ≠ 0)
    (chain : ∀ y, col - R k ≤ y → y ≤ col → (∀ h, j ≤ h → h ≤ k → col - R h ≠ y) → c y = 0)
    (least : ∀ y < col - R k, c y = 0) (u C : PowerSeries HField) (u0 : coeff 0 u = 1)
    (hC : ∀ y ≤ col, coeff y C = c y) {S P : Finset (Fin (n' + 1))}
    {d : Fin (n' + 1) → HField} (hd : d ∈ homog S P) (huC : vec n' (u * C) = -d)
    (excess : (window S (col - R k) (R k)).card ≤ (window P (col - R k) (R k)).card + 1) :
    ∃ E : Ending u (fun h => c (col - R h)) R j k,
      E.S = window S (col - R k) (R k) ∧ E.P = window P (col - R k) (R k) := by
  set A := col - R k with hA
  set Θ : PowerSeries HField := PowerSeries.mk fun t => c (A + t) / c A with hΘ
  -- below the column, `C` is its value at the top row times `z^A Θ`
  set C' : PowerSeries HField := PowerSeries.C (c A) * PowerSeries.X ^ A * Θ with hC'
  have agree : ∀ y ≤ col, coeff y C = coeff y C' := by
    intro y hy
    rw [hC y hy, hC', mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul']
    split_ifs with h
    · rw [hΘ, PowerSeries.coeff_mk, Nat.add_sub_cancel' h, mul_div_cancel₀ _ ck]
    · rw [least y (by omega), mul_zero]
  have prod : ∀ y ≤ col, coeff y (u * C) = coeff y (u * C') := by
    intro y hy
    rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
    refine sum_congr rfl fun p hp => ?_
    rw [HasAntidiagonal.mem_antidiagonal] at hp
    rw [agree p.2 (by omega)]
  have fit : A + R k = col := by omega
  -- the shifted input
  have mem : vec (R k) (u * Θ) ∈ homog (window S A (R k)) (window P A (R k)) := by
    obtain ⟨supp, test⟩ := mem_homog.1 hd
    have value : ∀ t ≤ R k, ∀ q : Fin (n' + 1), q.val = A + t →
        d q = -(c A * coeff t (u * Θ)) := by
      intro t ht q qv
      have v := congrFun huC q
      rw [Pi.neg_apply] at v
      change coeff q.val (u * C) = -d q at v
      rw [prod q.val (by omega), hC', qv,
        show u * (PowerSeries.C (c A) * PowerSeries.X ^ A * Θ)
          = PowerSeries.C (c A) * (PowerSeries.X ^ A * (u * Θ)) by ring,
        PowerSeries.coeff_C_mul, add_comm, PowerSeries.coeff_X_pow_mul] at v
      linear_combination v
    refine (vec_mem_homog_iff _ _ _).2 ⟨fun x hx => ?_, fun p hp => ?_⟩
    · have xl := x.isLt
      set q : Fin (n' + 1) := ⟨A + x.val, by omega⟩ with hq
      have dq : d q = 0 := supp q fun h => hx (mem_window.2 ⟨q, h, rfl⟩)
      rw [value x.val (by omega) q rfl, neg_eq_zero] at dq
      exact (mul_eq_zero.1 dq).resolve_left ck
    · have pl := p.isLt
      obtain ⟨q, qP, qv⟩ := mem_window.1 hp
      have t := test q qP
      -- the heat at `A + p` sees `d` only from `A` on
      have v : heatSquare n' *ᵥ d = -vec n' (hS * (u * C)) := by
        rw [show d = -vec n' (u * C) by rw [huC, neg_neg], mulVec_neg, heatSquare_eq_toep,
          toep_mulVec_vec]
      rw [v, Pi.neg_apply, neg_eq_zero] at t
      change coeff q.val (hS * (u * C)) = 0 at t
      have prod' : coeff q.val (hS * (u * C)) = coeff q.val (hS * (u * C')) := by
        rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
        refine sum_congr rfl fun z hz => ?_
        rw [HasAntidiagonal.mem_antidiagonal] at hz
        rw [prod z.2 (by omega)]
      rw [prod', hC', qv,
        show hS * (u * (PowerSeries.C (c A) * PowerSeries.X ^ A * Θ))
          = PowerSeries.C (c A) * (PowerSeries.X ^ A * (hS * (u * Θ))) by ring,
        PowerSeries.coeff_C_mul, add_comm, PowerSeries.coeff_X_pow_mul] at t
      exact (mul_eq_zero.1 t).resolve_left ck
  have head : coeff 0 (u * Θ) = 1 := by
    have Θ0 : coeff 0 Θ = 1 := by
      rw [hΘ, PowerSeries.coeff_mk, add_zero, div_self ck]
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul,
      ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
      ← PowerSeries.coeff_zero_eq_constantCoeff_apply, u0, Θ0, one_mul]
  -- the line: `Θ` and the sum over the levels agree through `R_k`
  have line : PowerSeries.X ^ (R k + 1) ∣ u * Θ - u * ∑ h ∈ Icc j k,
      PowerSeries.C (c (col - R h) / c A) * PowerSeries.X ^ (R k - R h) := by
    rw [← mul_sub]
    refine Dvd.dvd.mul_left (PowerSeries.X_pow_dvd_iff.2 fun t ht => ?_) _
    have e : ∀ h ∈ Icc j k, R k - R h = col - R h - A := fun h hh => by
      rw [mem_Icc] at hh
      have := mono h hh.1 hh.2
      omega
    rw [map_sub, map_sum, hΘ, PowerSeries.coeff_mk, sub_eq_zero]
    by_cases hit : ∃ h ∈ Icc j k, col - R h = A + t
    · obtain ⟨h, hh, eh⟩ := hit
      rw [sum_eq_single h]
      · rw [PowerSeries.coeff_C_mul_X_pow, ite_eq_left (by rw [e h hh]; omega), eh]
      · intro i hi ne
        rw [PowerSeries.coeff_C_mul_X_pow, ite_eq_right]
        intro c'
        rw [e i hi] at c'
        rw [mem_Icc] at hi hh
        have := mono i hi.1 hi.2
        have := mono h hh.1 hh.2
        exact ne (inj i h hi.1 hi.2 hh.1 hh.2 (by omega))
      · exact fun c' => absurd hh c'
    · rw [chain (A + t) (Nat.le_add_right _ _) (by omega) fun h h1 h2 c' =>
        hit ⟨h, mem_Icc.2 ⟨h1, h2⟩, c'⟩, zero_div, sum_eq_zero]
      intro h hh
      rw [PowerSeries.coeff_C_mul_X_pow, ite_eq_right]
      intro c'
      rw [e h hh] at c'
      have hh' := mem_Icc.1 hh
      have := mono h hh'.1 hh'.2
      exact hit ⟨h, hh, by omega⟩
  have ne : vec (R k) (u * Θ) 0 ≠ 0 := by
    change coeff (0 : Fin (R k + 1)).val (u * Θ) ≠ 0
    rw [Fin.val_zero, head]
    exact one_ne_zero
  exact ⟨⟨u * Θ, _, _, head, mem, excess_one_of_le mem ne excess, line⟩, rfl, rfl⟩

/-- **The top ending of a free head of a word**: the head window `[G, G + n]` against the
initial window, at the column `col`.  `c_y` are the column differences of the word. -/
theorem top_ending_of_word {A : Diagram} {N G n j k : ℕ} (hA : IsConnectedSkew A)
    (hN : span A = N) (G0 : 0 < G)
    (cut₀ : IsCut A (G - 1)) (cut₁ : IsCut A (G + n)) (h : G + n < N) (cut : IsCut A n)
    (col : Fin (n + 1)) (R : ℕ → ℕ) (c : ℕ → HField)
    (diff : ∀ y ≤ n, c y = kernelEntry hA hN (G + y) (G + col.val)
      - kernelEntry hA hN y col.val)
    (mono : ∀ h, j ≤ h → h ≤ k → R h ≤ R k)
    (inj : ∀ h i, j ≤ h → h ≤ k → j ≤ i → i ≤ k → R h = R i → h = i)
    (bound : R k ≤ col.val) (ck : c (col.val - R k) ≠ 0)
    (chain : ∀ y, col.val - R k ≤ y → y ≤ col.val →
      (∀ h, j ≤ h → h ≤ k → col.val - R h ≠ y) → c y = 0)
    (least : ∀ y < col.val - R k, c y = 0)
    (excess : (window (gapS A G n ∪ initialS A n) (col.val - R k) (R k)).card
      ≤ (window (gapP A G n ∩ gapP A 0 n) (col.val - R k) (R k)).card + 1) :
    ∃ E : Ending (uS hA) (fun h => c (col.val - R h)) R j k,
      E.S = window (gapS A G n ∪ initialS A n) (col.val - R k) (R k) ∧
        E.P = window (gapP A G n ∩ gapP A 0 n) (col.val - R k) (R k) := by
  set C : PowerSeries HField := PowerSeries.mk c with hC
  obtain ⟨d, hd, huC⟩ := column_differences hA hN G0 cut₀ cut₁ h cut col C fun y => by
    rw [hC, PowerSeries.coeff_mk, diff y.val (Nat.lt_succ_iff.1 y.isLt)]
  have u0 : coeff 0 (uS hA) = 1 := by
    rw [uS, PowerSeries.coeff_mk, uA_zero]
  exact top_ending R c mono inj bound (Nat.lt_succ_iff.1 col.isLt) ck chain least (uS hA) C u0
    (fun y _ => by rw [hC, PowerSeries.coeff_mk]) hd huC excess

variable {M : ℕ} (F : ForceData M)

/-- **`LineFacts` from the top endings.**  The remainders are those of the column data; the line
ratios of every level are low because its ending has excess one and so does `P_i`. -/
theorem lineFacts_of_endings {N : ℕ} (c c' : ℕ → HField) (DM : F.D ≤ M + 1)
    (bound : F.data.rem (F.data.t F.data.k) ≤ N)
    (c0 : ∀ h, F.level ≤ h → h ≤ F.data.k → c h ≠ 0)
    (c0' : ∀ h, F.level ≤ h → h ≤ F.data.k → c' h ≠ 0)
    (gaps : ∀ i, F.level ≤ i → i < F.data.k → F.data.rem (F.data.t i)
      < F.data.rem (F.data.t (i + 1)) - F.data.rem (F.data.t i))
    (US UP US' UP' : Finset (Fin (N + 1))) (u' : PowerSeries HField)
    (u0' : coeff 0 u' = 1) (hu : vec N F.unit ∈ homog US UP) (hu' : vec N u' ∈ homog US' UP')
    (top : Ending F.unit c (fun i => F.data.rem (F.data.t i)) F.level F.data.k)
    (top' : Ending u' c' (fun i => F.data.rem (F.data.t i)) F.level F.data.k)
    (H : Heading top US UP US' UP') (H' : Heading top' US' UP' US UP)
    (unit : ∀ h, F.level ≤ h → h ≤ F.data.k → ∀ t < F.date h,
      coeff t F.unit ∈ lettersBefore (F.date h)) : LineFacts F c F.D := by
  let R : ℕ → ℕ := fun i => F.data.rem (F.data.t i)
  have chain : ∀ h i, F.level ≤ h → h < i → i ≤ F.data.k → R h < R i := by
    intro h i lh hi ik
    induction i, hi using Nat.le_induction with
    | base =>
      have := gaps h lh (by omega)
      change R h < R (h + 1) - R h at this
      change R h < R (h + 1)
      omega
    | succ i hi ih =>
      have := gaps i (by omega) (by omega)
      change R i < R (i + 1) - R i at this
      have := ih (by omega)
      omega
  refine
    { le_size := DM
      two_z := two_z_le_D F
      ne_zero := c0
      ratio_low := fun h i li ik lh hi => ?_
      dates := dates_apart F chain
      unit_low := unit }
  obtain ⟨E, _, HE, _⟩ := endings R bound c c' c0 c0' gaps US UP US' UP' F.unit u' F.unit_head
    u0' hu hu' top top' H H' i li.le ik
  have RN : R i ≤ N := by
    refine le_trans ?_ bound
    rcases eq_or_lt_of_le ik with e | e
    · rw [e]
    · exact (chain i F.data.k li.le e le_rfl).le
  -- the unit is low below `R_i + 1` through `P_i`
  have low : ∀ t < R i + 1, coeff t F.unit ∈ lettersBefore (R i + 1) := by
    intro t ht
    have mem : vec (R i) F.unit ∈ homog (window US 0 (R i)) (window UP 0 (R i)) := by
      obtain ⟨supp, test⟩ := (vec_mem_homog_iff US UP F.unit).1 hu
      refine (vec_mem_homog_iff _ _ _).2 ⟨fun x hx => ?_, fun p hp => ?_⟩
      · have := x.isLt
        refine supp ⟨x.val, by omega⟩ fun c'' => hx (mem_window.2 ⟨_, c'', ?_⟩)
        change x.val = 0 + x.val
        omega
      · obtain ⟨q, qP, qv⟩ := mem_window.1 hp
        have := test q qP
        rwa [qv, zero_add] at this
    have head : vec (R i) F.unit 0 = 1 := by
      change coeff (0 : Fin (R i + 1)).val F.unit = 1
      rw [Fin.val_zero, F.unit_head]
    exact homog_low HE.initial mem head ⟨t, ht⟩
  have pos : 0 < F.date i := by
    have := F.dist_pos
    unfold ForceData.date
    omega
  have le : R i + 1 ≤ F.date i := by
    have := F.dist_pos
    unfold ForceData.date
    change F.data.rem (F.data.t i) + 1 ≤ _
    omega
  -- the ratio, read off the line of level `i`
  have m1 : ∀ x ∈ Icc F.level i, R x + 1 ≤ R i + 1 := by
    intro x hx
    rw [mem_Icc] at hx
    rcases eq_or_lt_of_le hx.2 with e | e
    · rw [e]
    · have := chain x i hx.1 e ik
      omega
  have line : PowerSeries.X ^ (R i + 1) ∣ E.V - F.unit * ∑ x ∈ Icc F.level i,
      PowerSeries.C (c x / c i) * PowerSeries.X ^ ((R i + 1) - (R x + 1)) := by
    simpa only [Nat.add_sub_add_right] using E.line
  have lowV : ∀ t < R i + 1, coeff t E.V ∈ lettersBefore (R i + 1) := by
    intro t ht
    have head : vec (R i) E.V 0 = 1 := by
      change coeff (0 : Fin (R i + 1)).val E.V = 1
      rw [Fin.val_zero, E.head]
    exact homog_low E.excess E.mem head ⟨t, ht⟩
  refine lettersBefore_mono le (ratio_low_of_line (Icc F.level i) (fun x => c x / c i)
    (fun x => R x + 1) (R i + 1) m1 (fun _ _ => Nat.succ_pos _) (fun x hx y hy e => ?_) F.unit
    E.V F.unit_head low lowV line h (mem_Icc.2 ⟨lh, hi⟩))
  have hx' := mem_Icc.1 (mem_coe.1 hx)
  have hy' := mem_Icc.1 (mem_coe.1 hy)
  have e' : R x = R y := Nat.succ_injective e
  rcases lt_trichotomy x y with q | q | q
  · exact absurd e' (chain x y hx'.1 q (le_trans hy'.2 ik)).ne
  · exact q
  · exact absurd e'.symm (chain y x hy'.1 q (le_trans hx'.2 ik)).ne

/-- **`ForceSetting` from the endings**: what remains are the window facts at the admissible
offsets. -/
theorem forceSetting_of_endings {c : ℕ → HField} {m : ℕ} (L : LineFacts F c m)
    (window : ∀ (δ : ℕ) (w : Fin (M + 1)), 0 < δ → δ ≤ w.val → w.val < F.z →
      (∀ i, 0 < i → i < δ → F.α i = 0) →
      (∀ y : ℕ+, F.z + δ ≤ (y : ℕ) → dh y (F.α w.val) = 0) →
      (w.val = δ ∨ ∃ p, F.data.IsLastSource δ p ∧ p < F.z ∧ w.val < δ + p) →
      WindowFacts F c m w δ) : ForceSetting F :=
  ⟨c, m, L.le_size, L.two_z, L.ne_zero, L.ratio_low, L.dates, L.unit_low, window⟩

end SkewExistenceAyb.Forces
