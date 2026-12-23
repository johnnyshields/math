/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Compensation/TwoMarkEnterNonpivot.lean (full module, restored from the slim version for the cell admission closure)
import SkewRestorationClock.Compensation.Comp2Direction
import SkewRestorationClock.Strip.Bounds
import SkewRestorationClock.Grid.PrivateBands
import SkewRestorationClock.Operators.Motion
import SkewRestorationClock.Strip.WordsStripBelow

/-!
# Nonpivot columns on the reference strip

The reflected row bound fixes the nonpivot columns of the exterior kernel across internal
bands. A quotient gridded below `M p` cannot feed an earlier band from a displaced nonpivot
column (`sec:compensation`, entering edge).
-/

namespace SkewRestorationClock.Compensation

open SkewGluing PowerSeries Matrix SkewRestorationClock.Operators SkewRestorationClock.Ribbon
  SkewRestorationClock.Windows SkewRestorationClock.Words SkewRestorationClock.Strip
  SkewRestorationClock.Grid SkewRestorationClock.Probes SkewRestorationClock.Domino
  SkewRestorationClock.Cell

section NonpivotHead

/-- **Nonpivot columns of `𝒦^+` are band-invariant across `1 ≤ j < M`** by `StripRows` and
`StripPeriodicFrom` of the turned projection `P^-`. -/
theorem kOp_nonpivot_head_invariant {m w M p : ℕ} (hm : m = M * p + w) (hp : 0 < p) (hwp : w < p)
    {L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField} {C I : Finset (Fin (m + 1))}
    (hL : IsPaddedInverse (mulMat m jtSeries) L C I) (h0 : (0 : Fin (m + 1)) ∉ C)
    (hlast : Fin.last m ∉ I)
    (hS : StripRows (projOp m (antiT L) jtSeries) p M)
    (hPer : StripPeriodicFrom (projOp m (antiT L) jtSeries) p M p)
    {j i q c : ℕ} (hj1 : 1 ≤ j) (hjM : j < M) (hi1 : 1 ≤ i) (hiM : i < M)
    (hq : q ≤ w) (hc : c < w) :
    let Kmat := kOp L (unitU m L jtSeries) (unitU m (antiT L) jtSeries)
    Operators.ext Kmat (j * p + q) (j * p + c) =
      Operators.ext Kmat (i * p + q) (i * p + c) := by
  intro Kmat
  obtain ⟨hL', h0', -⟩ := board_antiT hL h0 hlast
  have hH0 : constantCoeff (jtSeries : LambdaField⟦X⟧) ≠ 0 := by
    rw [constantCoeff_jtSeries]; exact one_ne_zero
  have hU : constantCoeff (unitU m L jtSeries) ≠ 0 := by
    rw [constantCoeff_unitU _ _ (hL.row_eq_zero 0 h0)]; exact one_ne_zero
  have hU' : constantCoeff (unitU m (antiT L) jtSeries) ≠ 0 := by
    rw [constantCoeff_unitU _ _ (hL'.row_eq_zero 0 h0')]; exact one_ne_zero
  set W : LambdaField⟦X⟧ := jtSeries * unitU m (antiT L) jtSeries * unitU m L jtSeries
  have hKm : kOp (antiT L) (unitU m (antiT L) jtSeries) (unitU m L jtSeries) =
      projOp m (antiT L) jtSeries * mulMat m W⁻¹ := by
    have := projOpOf_mul_inv_wOf (antiT L) hH0 hU' hU
    rw [wOf, ← mul_assoc] at this
    exact this.symm
  have eval_at : ∀ k : ℕ, 1 ≤ k → k < M →
      Operators.ext Kmat (k * p + q) (k * p + c) =
        ∑ u ∈ Finset.Ico (w - q) p,
          Operators.ext (projOp m (antiT L) jtSeries) (p + (w - c)) (p + u) *
            coeff (u - (w - q)) W⁻¹ := by
    intro k hk1 hkM
    have hle1 : k * p + q ≤ m := by
      have : (k + 1) * p ≤ M * p := Nat.mul_le_mul_right p hkM
      rw [Nat.add_mul, one_mul] at this; omega
    have hle2 : k * p + c ≤ m := by
      have : (k + 1) * p ≤ M * p := Nat.mul_le_mul_right p hkM
      rw [Nat.add_mul, one_mul] at this; omega
    have e1 := ext_antiT Kmat (a := m - (k * p + c)) (b := m - (k * p + q)) (by omega) (by omega)
    rw [show m - (m - (k * p + q)) = k * p + q by omega,
      show m - (m - (k * p + c)) = k * p + c by omega] at e1
    have hKm_anti : antiT Kmat =
        kOp (antiT L) (unitU m (antiT L) jtSeries) (unitU m L jtSeries) :=
      antiT_kOp L _ _
    rw [← e1, hKm_anti, hKm]
    have hmkc : m - (k * p + c) = (M - k) * p + (w - c) := by
      have : (M - k) * p + k * p = M * p := by rw [← Nat.add_mul]; congr 1; omega
      omega
    have hmkq : m - (k * p + q) = (M - k) * p + (w - q) := by
      have : (M - k) * p + k * p = M * p := by rw [← Nat.add_mul]; congr 1; omega
      omega
    rw [hmkc, hmkq, ext_mul]
    have hnd : ¬ p ∣ ((M - k) * p + (w - c)) := by
      intro hd
      have := (Nat.dvd_add_right (dvd_mul_left p (M - k))).1 hd
      exact absurd (Nat.le_of_dvd (by omega) this) (by omega)
    have hltMp : (M - k) * p + (w - c) < M * p := by
      have : (M - k + 1) * p ≤ M * p := Nat.mul_le_mul_right p (by omega)
      rw [Nat.add_mul, one_mul] at this; omega
    have hdiv : ((M - k) * p + (w - c)) / p = M - k := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hp, Nat.div_eq_of_lt (by omega), zero_add]
    have hsub : Finset.Ico ((M - k) * p + (w - q)) ((M - k + 1) * p) ⊆ Finset.range (m + 1) := by
      intro t ht
      simp only [Finset.mem_Ico, Finset.mem_range] at ht ⊢
      have : (M - k + 1) * p ≤ M * p := Nat.mul_le_mul_right p (by omega)
      omega
    rw [← Finset.sum_subset hsub (fun t ht hnt => by
      simp only [Finset.mem_Ico, not_and_or, not_le, not_lt] at hnt
      rcases hnt with h | h
      · rw [ext_mulMat, if_neg (by omega), mul_zero]
      · rw [hS _ t hltMp hnd (by rw [hdiv]; exact h), zero_mul])]
    have e_len : (M - k + 1) * p - ((M - k) * p + (w - q)) = p - (w - q) := by
      rw [Nat.add_mul, one_mul]; omega
    rw [Finset.sum_Ico_eq_sum_range, Finset.sum_Ico_eq_sum_range, e_len]
    refine Finset.sum_congr rfl fun t ht => ?_
    have ht' : t < p - (w - q) := Finset.mem_range.mp ht
    have htm : (M - k) * p + (w - q) + t < m + 1 := by
      have : (M - k + 1) * p ≤ M * p := Nat.mul_le_mul_right p (by omega)
      rw [Nat.add_mul, one_mul] at this; omega
    have e_mulMat : Operators.ext (mulMat m W⁻¹) ((M - k) * p + (w - q) + t)
        ((M - k) * p + (w - q)) = coeff t W⁻¹ := by
      rw [ext_mulMat, if_pos ⟨by omega, htm⟩]
      rw [show (M - k) * p + (w - q) + t - ((M - k) * p + (w - q)) = t by omega]
    have e_shift : Operators.ext (projOp m (antiT L) jtSeries) ((M - k) * p + (w - c))
        ((M - k) * p + (w - q) + t) =
        Operators.ext (projOp m (antiT L) jtSeries) (p + (w - c)) (p + ((w - q) + t)) := by
      have hnd0 : ¬ p ∣ (p + (w - c)) := by
        intro hd
        have := (Nat.dvd_add_right (dvd_refl p)).1 hd
        exact absurd (Nat.le_of_dvd (by omega) this) (by omega)
      have hsh := hPer.shift (p + (w - c)) (p + ((w - q) + t)) hnd0 (by omega) (M - k - 1)
        (by
          have : (M - k) * p = p + (M - k - 1) * p := by
            conv_lhs => rw [show M - k = 1 + (M - k - 1) by omega, Nat.add_mul, one_mul]
          omega)
      have eA : p + (w - c) + (M - k - 1) * p = (M - k) * p + (w - c) := by
        conv_rhs => rw [show M - k = 1 + (M - k - 1) by omega, Nat.add_mul, one_mul]
        ring
      have eB : p + ((w - q) + t) + (M - k - 1) * p = (M - k) * p + (w - q) + t := by
        conv_rhs => rw [show M - k = 1 + (M - k - 1) by omega, Nat.add_mul, one_mul]
        ring
      rwa [eA, eB] at hsh
    rw [e_mulMat, e_shift, show (w - q) + t - (w - q) = t by omega]
  rw [eval_at j hj1 hjM, eval_at i hi1 hiM]

/-- **Nonpivot columns of `𝒦^-` are band-invariant across `1 ≤ j < M`**. -/
theorem kOp_nonpivot_head_invariant_turn {m w M p : ℕ} (hm : m = M * p + w) (hp : 0 < p)
    (hwp : w < p) {L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
    {C I : Finset (Fin (m + 1))} (hL : IsPaddedInverse (mulMat m jtSeries) L C I)
    (h0 : (0 : Fin (m + 1)) ∉ C) (hlast : Fin.last m ∉ I)
    (hS : StripRows (projOp m L jtSeries) p M)
    (hPer : StripPeriodicFrom (projOp m L jtSeries) p M p)
    {j i q c : ℕ} (hj1 : 1 ≤ j) (hjM : j < M) (hi1 : 1 ≤ i) (hiM : i < M)
    (hq : q ≤ w) (hc : c < w) :
    let Kmat := kOp (antiT L) (unitU m (antiT L) jtSeries) (unitU m L jtSeries)
    Operators.ext Kmat (j * p + q) (j * p + c) =
      Operators.ext Kmat (i * p + q) (i * p + c) := by
  obtain ⟨hL', h0', hl'⟩ := board_antiT hL h0 hlast
  have key := kOp_nonpivot_head_invariant hm hp hwp hL' h0' hl'
    (by rwa [antiT_antiT]) (by rwa [antiT_antiT]) hj1 hjM hi1 hiM hq hc
  rwa [antiT_antiT] at key

/-- **`P *ᵥ v = 𝒦 *ᵥ (M_{W_B} *ᵥ v)`**. -/
theorem proj_mulVec_eq_kOp_mulVec {m : ℕ} {L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
    {C I : Finset (Fin (m + 1))} (hL : IsPaddedInverse (mulMat m jtSeries) L C I)
    (h0 : (0 : Fin (m + 1)) ∉ C) (hlast : Fin.last m ∉ I) (v_num W' : LambdaField⟦X⟧)
    (hW' : constantCoeff W' ≠ 0) :
    let W_B := jtSeries * unitU m L jtSeries * unitU m (antiT L) jtSeries
    projOp m L jtSeries *ᵥ coeffVec m (v_num * W'⁻¹) =
      kOp L (unitU m L jtSeries) (unitU m (antiT L) jtSeries) *ᵥ
        coeffVec m (W_B * W'⁻¹ * v_num) := by
  intro W_B
  obtain ⟨hL', h0', -⟩ := board_antiT hL h0 hlast
  have hH0 : constantCoeff (jtSeries : LambdaField⟦X⟧) ≠ 0 := by
    rw [constantCoeff_jtSeries]; exact one_ne_zero
  have hU : constantCoeff (unitU m L jtSeries) ≠ 0 := by
    rw [constantCoeff_unitU _ _ (hL.row_eq_zero 0 h0)]; exact one_ne_zero
  have hU' : constantCoeff (unitU m (antiT L) jtSeries) ≠ 0 := by
    rw [constantCoeff_unitU _ _ (hL'.row_eq_zero 0 h0')]; exact one_ne_zero
  have hWB : constantCoeff W_B ≠ 0 := by
    simp only [W_B, map_mul]; exact mul_ne_zero (mul_ne_zero hH0 hU) hU'
  have hk : projOp m L jtSeries * mulMat m W_B⁻¹ =
      kOp L (unitU m L jtSeries) (unitU m (antiT L) jtSeries) := by
    have := projOpOf_mul_inv_wOf L hH0 hU hU'
    rw [wOf, ← mul_assoc] at this
    exact this
  have hP : projOp m L jtSeries =
      kOp L (unitU m L jtSeries) (unitU m (antiT L) jtSeries) * mulMat m W_B := by
    rw [← hk, Matrix.mul_assoc, mulMat_inv_mul hWB, Matrix.mul_one]
  rw [hP, ← Matrix.mulVec_mulVec, mulMat_mulVec,
    show W_B * (v_num * W'⁻¹) = W_B * W'⁻¹ * v_num by ring]

/-- At a cut head `i`, `blk 𝒦 (i p) *ᵥ coeffVec w (bSeries W w x) = blk P (i p) *ᵥ x` when
`W_B` agrees with `W` through `w`. -/
theorem blk_kOp_bSeries_eq_blk_proj {m w i : ℕ}
    {L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField} {C I : Finset (Fin (m + 1))}
    (hL : IsPaddedInverse (mulMat m jtSeries) L C I) (h0 : (0 : Fin (m + 1)) ∉ C)
    (hlast : Fin.last m ∉ I) (hw : i + (w + 1) ≤ m + 1) (hc1 : IsCut L i)
    (hc2 : IsCut L (i + (w + 1))) {W : LambdaField⟦X⟧} (hW : constantCoeff W ≠ 0)
    (hWB_low : ∀ n ≤ w, coeff n (jtSeries * unitU m L jtSeries * unitU m (antiT L) jtSeries) =
      coeff n W)
    (x : LambdaField⟦X⟧) :
    blk (kOp L (unitU m L jtSeries) (unitU m (antiT L) jtSeries)) i i (w + 1) *ᵥ
        coeffVec w (bSeries W w (coeffVec w x)) =
      blk (projOp m L jtSeries) i i (w + 1) *ᵥ coeffVec w x := by
  obtain ⟨hL', h0', -⟩ := board_antiT hL h0 hlast
  have hH0 : constantCoeff (jtSeries : LambdaField⟦X⟧) ≠ 0 := by
    rw [constantCoeff_jtSeries]; exact one_ne_zero
  have hU : constantCoeff (unitU m L jtSeries) ≠ 0 := by
    rw [constantCoeff_unitU _ _ (hL.row_eq_zero 0 h0)]; exact one_ne_zero
  have hU' : constantCoeff (unitU m (antiT L) jtSeries) ≠ 0 := by
    rw [constantCoeff_unitU _ _ (hL'.row_eq_zero 0 h0')]; exact one_ne_zero
  set W_B := jtSeries * unitU m L jtSeries * unitU m (antiT L) jtSeries
  have hk : kOp L (unitU m L jtSeries) (unitU m (antiT L) jtSeries) =
      projOp m L jtSeries * mulMat m W_B⁻¹ := by
    have := projOpOf_mul_inv_wOf L hH0 hU hU'
    rw [wOf, ← mul_assoc] at this
    exact this.symm
  have hblk_k : blk (kOp L (unitU m L jtSeries) (unitU m (antiT L) jtSeries)) i i (w + 1) =
      blk (projOp m L jtSeries) i i (w + 1) * mulMat w W_B⁻¹ := by
    change _ = blk (projOpOf L jtSeries (unitU m L jtSeries)) i i (w + 1) * mulMat w W_B⁻¹
    rw [blk_kOp L _ _ hU hw hc1 hc2, ← projOpOf_mul_inv_wOf (blk L i i (w + 1)) hH0 hU hU',
      blk_projOpOf L jtSeries (unitU m L jtSeries) hw hc1 hc2, wOf, ← mul_assoc]
    rfl
  rw [hblk_k, ← Matrix.mulVec_mulVec, mulMat_mulVec]
  congr 1
  ext r
  simp only [coeffVec_apply]
  have hWB_ne : constantCoeff W_B ≠ 0 := by
    simp only [W_B, map_mul]
    exact mul_ne_zero (mul_ne_zero hH0 hU) hU'
  have hinv : ∀ n ≤ w, coeff n W_B⁻¹ = coeff n W⁻¹ :=
    Ribbon.coeff_inv_congr hWB_ne hW hWB_low
  rw [coeff_mul_congr (B := w + 1) (fun k hk => hinv k (by omega)) (fun _ _ => rfl) (by omega)]
  have hmul : coeff (r : ℕ) (W⁻¹ * bSeries W w (coeffVec w x)) =
      coeff (r : ℕ) (W⁻¹ * (W * ofVec w (coeffVec w x))) := by
    refine coeff_mul_congr (B := w + 1) (fun _ _ => rfl) (fun k hk => ?_) (by omega)
    simp only [bSeries, coeff_mk, if_pos (by omega : k ≤ w)]
  rw [hmul, ← mul_assoc, PowerSeries.inv_mul_cancel W hW, one_mul, coeff_ofVec_fin]
  rfl

/-- Helper: entries of `(W_B * W⁻¹) * (X ^ (j * p) * b)` on `[0, m]` when `W_B * W⁻¹` is gridded
below `M * p` with constant term `1` and `b` is supported below `w`. -/
theorem gridded_shift_bSeries_entries {m w M p j : ℕ} (hm : m = M * p + w) (hp : 0 < p)
    (hwp : w < p) (hj1 : 1 ≤ j) (hjM : j < M) {Q b : LambdaField⟦X⟧}
    (hQ0 : coeff 0 Q = 1) (hQ : GriddedBelow p (M * p) Q)
    (hb : ∀ n, w ≤ n → coeff n b = 0) :
    (∀ l, l < j * p → coeff l (Q * (X ^ (j * p) * b)) = 0) ∧
    (∀ r, r ≤ w → coeff (j * p + r) (Q * (X ^ (j * p) * b)) = coeff r b) ∧
    (∀ d r, d * p + r ≤ m → j ≤ d → w ≤ r → r < p → coeff (d * p + r) (Q * (X ^ (j * p) * b)) = 0) := by
  refine ⟨fun l hl => ?_, fun r hr => ?_, fun d r hdr hd hwr hrp => ?_⟩
  · rw [show Q * (X ^ (j * p) * b) = X ^ (j * p) * (Q * b) by ring,
      coeff_X_pow_mul', if_neg (by omega)]
  · rw [show Q * (X ^ (j * p) * b) = X ^ (j * p) * (Q * b) by ring,
      coeff_X_pow_mul', if_pos (by omega), Nat.add_sub_cancel_left, coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_eq_single 0]
    · simp [hQ0]
    · intro d hd hd0
      have hd_le : d ≤ r := Nat.le_of_lt_succ (Finset.mem_range.mp hd)
      have hd_lt : d < M * p := by
        have : p ≤ M * p := Nat.le_mul_of_pos_left p (by omega)
        omega
      by_cases hpd : p ∣ d
      · obtain ⟨q, hq⟩ := hpd
        have hq1 : 1 ≤ q := by
          rcases Nat.eq_zero_or_pos q with rfl | hq0
          · simp at hq; exact absurd hq hd0
          · exact hq0
        have hdp : p ≤ d := by rw [hq, mul_comm]; exact Nat.le_mul_of_pos_left p hq1
        exact False.elim ((Nat.not_lt_of_ge hdp) (by omega))
      · rw [hQ d hd_lt hpd, zero_mul]
    · simp
  · rw [show Q * (X ^ (j * p) * b) = X ^ (j * p) * (Q * b) by ring,
      coeff_X_pow_mul', if_pos (Nat.mul_le_mul_right p hd |>.trans (Nat.le_add_right _ _))]
    have e_sub : d * p + r - j * p = (d - j) * p + r := by
      rw [Nat.sub_mul]
      have : j * p ≤ d * p := Nat.mul_le_mul_right p hd
      omega
    rw [e_sub, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    refine Finset.sum_eq_zero fun s hs => ?_
    have hs' : s ≤ (d - j) * p + r := Finset.mem_range_succ_iff.mp hs
    have hltMp : s < M * p := by
      have : (d - j) * p + r ≤ (M - 1) * p + w := by
        have hdM : d ≤ M := by
          by_contra hcon
          have : (M + 1) * p ≤ d * p := Nat.mul_le_mul_right p (by omega)
          rw [Nat.add_mul, one_mul] at this; omega
        have : (d - j) * p ≤ (M - 1) * p := Nat.mul_le_mul_right p (by omega)
        rcases lt_or_eq_of_le (by omega : d - j ≤ M - 1) with hlt | heq
        · have : (d - j + 1) * p ≤ (M - 1) * p := Nat.mul_le_mul_right p hlt
          rw [Nat.add_mul, one_mul] at this; omega
        · rw [heq]; have : d = M := by omega
          subst this; omega
      have : (M - 1) * p + p = M * p := by
        calc
          (M - 1) * p + p = (M - 1 + 1) * p := by rw [Nat.add_mul, one_mul]
          _ = M * p := by rw [Nat.sub_add_cancel (by omega : 1 ≤ M)]
      omega
    by_cases hpd : p ∣ s
    · obtain ⟨q, hq⟩ := hpd
      have hqp : q ≤ d - j := by
        by_contra hcon
        have : (d - j + 1) * p ≤ q * p := Nat.mul_le_mul_right p (by omega)
        rw [Nat.add_mul, one_mul] at this
        rw [hq, mul_comm p q] at hs'
        omega
      have e_rem : (d - j) * p + r - s = (d - j - q) * p + r := by
        rw [hq, mul_comm p q, Nat.sub_mul]
        have : q * p ≤ (d - j) * p := Nat.mul_le_mul_right p hqp
        have : (d - j - q) * p = (d - j) * p - q * p := Nat.sub_mul _ _ _
        omega
      rw [e_rem, hb _ (by
        have : w ≤ (d - j - q) * p + r := by omega
        exact this), mul_zero]
    · rw [hQ s hltMp hpd, zero_mul]

/-- **Nonpivot head output on a gridded quotient at a cut end `j`** (`j = i - 1` on `Z = T_E`):
`P *ᵥ (z^{j p} b_x / W)` vanishes below `j p`, and on `J_j` equals `blk P (i p) *ᵥ x`. -/
theorem proj_nonpivot_cut_end {m w M p j i : ℕ} (hm : m = M * p + w) (hp : 0 < p) (hwp : w < p)
    {L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField} {C I : Finset (Fin (m + 1))}
    (hL : IsPaddedInverse (mulMat m jtSeries) L C I) (h0 : (0 : Fin (m + 1)) ∉ C)
    (hlast : Fin.last m ∉ I)
    (hj1 : 1 ≤ j) (hjM : j < M) (hi1 : 1 ≤ i) (hiM : i < M)
    (hcut_j : IsCut L (j * p + (w + 1))) (hc1 : IsCut L (i * p))
    (hc2 : IsCut L (i * p + (w + 1)))
    (hSB : StripBounds (projOp m L jtSeries)
      (kOp L (unitU m L jtSeries) (unitU m (antiT L) jtSeries)) p w M)
    (hS_turn : StripRows (projOp m (antiT L) jtSeries) p M)
    (hPer_turn : StripPeriodicFrom (projOp m (antiT L) jtSeries) p M p)
    {W : LambdaField⟦X⟧} (hW : constantCoeff W ≠ 0)
    (hWB_low : ∀ n ≤ w, coeff n (jtSeries * unitU m L jtSeries * unitU m (antiT L) jtSeries) =
      coeff n W)
    (hQuot : GriddedBelow p (M * p)
      (jtSeries * unitU m L jtSeries * unitU m (antiT L) jtSeries * W⁻¹))
    {x : LambdaField⟦X⟧} (hx : rhoRow w W ⬝ᵥ coeffVec w x = 0) :
    let ξ := (X : LambdaField⟦X⟧) ^ (j * p) * bSeries W w (coeffVec w x) * W⁻¹
    (∀ k (hk : k < m + 1), k < j * p →
      (projOp m L jtSeries *ᵥ coeffVec m ξ) ⟨k, hk⟩ = 0) ∧
    (fun q : Fin (w + 1) =>
      (projOp m L jtSeries *ᵥ coeffVec m ξ) ⟨j * p + q, by
        have : (j + 1) * p ≤ M * p := Nat.mul_le_mul_right p hjM
        rw [Nat.add_mul, one_mul] at this; have := q.2; omega⟩) =
      blk (projOp m L jtSeries) (i * p) (i * p) (w + 1) *ᵥ coeffVec w x := by
  intro ξ
  set W_B := jtSeries * unitU m L jtSeries * unitU m (antiT L) jtSeries
  set Kmat := kOp L (unitU m L jtSeries) (unitU m (antiT L) jtSeries)
  set bx := bSeries W w (coeffVec w x)
  have hbx_w : coeff w bx = 0 := coeff_bSeries_w_zero W w (coeffVec w x) hx
  have hbx_gt : ∀ n, w ≤ n → coeff n bx = 0 := fun n hn => by
    rcases hn.eq_or_lt with rfl | hgt
    · exact hbx_w
    · exact coeff_bSeries_of_gt W w (coeffVec w x) hgt
  have hQ0 : coeff 0 (W_B * W⁻¹) = 1 := by
    rw [coeff_zero_eq_constantCoeff_apply, map_mul, PowerSeries.constantCoeff_inv,
      ← coeff_zero_eq_constantCoeff_apply, ← coeff_zero_eq_constantCoeff_apply,
      hWB_low 0 (Nat.zero_le _)]
    exact mul_inv_cancel₀ (by simpa only [coeff_zero_eq_constantCoeff_apply] using hW)
  obtain ⟨hy_lt, hy_j, _⟩ := gridded_shift_bSeries_entries hm hp hwp hj1 hjM hQ0 hQuot hbx_gt
  have hpm := proj_mulVec_eq_kOp_mulVec hL h0 hlast (X ^ (j * p) * bx) W hW
  change projOp m L jtSeries *ᵥ coeffVec m ξ = Kmat *ᵥ coeffVec m (W_B * W⁻¹ * (X ^ (j * p) * bx))
    at hpm
  have hk_cut : ∀ k l, k < j * p + (w + 1) → j * p + (w + 1) ≤ l →
      Operators.ext Kmat k l = 0 := fun k l hk hl =>
    Grid.ext_eq_zero_of_cutAt (cutAt_kOp _ _ hcut_j) hk hl
  have hcol0 : ∀ k l, k < j * p → j * p ≤ l → l < j * p + w →
      Operators.ext Kmat k l = 0 := by
    intro k l hk hl1 hl2
    have hml : m - l < M * p := by
      have : p ≤ j * p := Nat.le_mul_of_pos_left p hj1
      have : p ≤ M * p := Nat.le_mul_of_pos_left p (by omega)
      omega
    have hl_div : l / p = j := by
      rw [show l = j * p + (l - j * p) by omega, Nat.add_comm, Nat.add_mul_div_right _ _ hp,
        Nat.div_eq_of_lt (by omega), zero_add]
    have hl_mod : l % p ≠ w := by
      rw [show l = j * p + (l - j * p) by omega, Nat.add_comm, Nat.add_mul_mod_self_right,
        Nat.mod_eq_of_lt (by omega)]
      omega
    exact hSB.colK k l hml hl_mod (by rw [hl_div]; exact hk)
  have hjw_le : j * p + (w + 1) ≤ m + 1 := by
    have : (j + 1) * p ≤ M * p := Nat.mul_le_mul_right p hjM
    rw [Nat.add_mul, one_mul] at this; omega
  have hiw_le : i * p + (w + 1) ≤ m + 1 := by
    have : (i + 1) * p ≤ M * p := Nat.mul_le_mul_right p hiM
    rw [Nat.add_mul, one_mul] at this; omega
  constructor
  · intro k hk hkj
    rw [congrFun hpm ⟨k, hk⟩]
    simp only [Matrix.mulVec, dotProduct, coeffVec_apply]
    refine Finset.sum_eq_zero fun l _ => ?_
    by_cases h1 : (l : ℕ) < j * p
    · rw [hy_lt l h1, mul_zero]
    · by_cases h2 : j * p + (w + 1) ≤ (l : ℕ)
      · have h0' := hk_cut k l (by omega) h2
        rw [Operators.ext_fin Kmat ⟨k, hk⟩ l] at h0'
        rw [h0', zero_mul]
      · by_cases hlw : (l : ℕ) = j * p + w
        · rw [hlw, show j * p + w = j * p + w from rfl, hy_j w le_rfl, hbx_w, mul_zero]
        · have h0' := hcol0 k l hkj (by omega) (by omega)
          rw [Operators.ext_fin Kmat ⟨k, hk⟩ l] at h0'
          rw [h0', zero_mul]
  · ext q
    have hq_le : (q : ℕ) ≤ w := Nat.lt_succ_iff.mp q.2
    have hrow : (projOp m L jtSeries *ᵥ coeffVec m ξ) ⟨j * p + q, by omega⟩ =
        (blk Kmat (j * p) (j * p) (w + 1) *ᵥ coeffVec w bx) q := by
      rw [congrFun hpm ⟨j * p + q, by omega⟩]
      simp only [Matrix.mulVec, dotProduct, coeffVec_apply]
      have hsub : Finset.univ.image (winEmb (m := m) (j * p) w hjw_le) =
          Finset.univ.filter fun l : Fin (m + 1) => j * p ≤ (l : ℕ) ∧ (l : ℕ) < j * p + (w + 1) := by
        ext l
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, winEmb,
          Fin.ext_iff]
        constructor
        · rintro ⟨c, hc⟩; rw [← hc]; exact ⟨by omega, by have := c.2; omega⟩
        · rintro ⟨h1, h2⟩
          refine ⟨⟨(l : ℕ) - j * p, by omega⟩, ?_⟩
          change j * p + ((l : ℕ) - j * p) = (l : ℕ)
          omega
      rw [← Finset.sum_subset (Finset.subset_univ
        (Finset.univ.image (winEmb (m := m) (j * p) w hjw_le)))
        (fun l _ hl => by
          have hl' : ¬ (j * p ≤ (l : ℕ) ∧ (l : ℕ) < j * p + (w + 1)) := by
            intro hv
            exact hl (hsub.symm ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩)
          rcases lt_or_ge (l : ℕ) (j * p) with h1 | h1
          · rw [hy_lt l h1, mul_zero]
          · have h2 : j * p + (w + 1) ≤ (l : ℕ) := by omega
            have h0' := hk_cut (j * p + q) l (by omega) h2
            rw [Operators.ext_fin Kmat ⟨j * p + q, by omega⟩ l] at h0'
            rw [h0', zero_mul])]
      rw [Finset.sum_image (fun a _ b _ hab => winEmb_injective (j * p) w hjw_le hab)]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [blk_apply_win Kmat hjw_le]
      simp only [winEmb, hy_j (c : ℕ) (Nat.lt_succ_iff.mp c.2)]
    rw [hrow, ← blk_kOp_bSeries_eq_blk_proj hL h0 hlast hiw_le hc1 hc2 hW hWB_low x]
    simp only [Matrix.mulVec, dotProduct, coeffVec_apply]
    refine Finset.sum_congr rfl fun c _ => ?_
    by_cases hcw : (c : ℕ) = w
    · have hc' : c = Fin.last w := Fin.ext hcw
      subst hc'
      change _ * coeff w bx = _ * coeff w bx
      rw [hbx_w, mul_zero, mul_zero]
    · have hc_lt : (c : ℕ) < w := by have := c.2; omega
      have hinv := kOp_nonpivot_head_invariant hm hp hwp hL h0 hlast hS_turn hPer_turn
        hj1 hjM hi1 hiM hq_le hc_lt
      change Operators.ext Kmat (j * p + (q : ℕ)) (j * p + (c : ℕ)) * coeff (c : ℕ) bx =
        Operators.ext Kmat (i * p + (q : ℕ)) (i * p + (c : ℕ)) * coeff (c : ℕ) bx
      rw [hinv]

/-- **Nonpivot head output on a gridded quotient at `j = 1`** (`1 < M`, even without a cut at
`p + w + 1`, using `StripBounds.colK` on shifted nonpivot columns). -/
theorem proj_nonpivot_first {m w M p i : ℕ} (hm : m = M * p + w) (hp : 0 < p) (hwp : w < p)
    {L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField} {C I : Finset (Fin (m + 1))}
    (hL : IsPaddedInverse (mulMat m jtSeries) L C I) (h0 : (0 : Fin (m + 1)) ∉ C)
    (hlast : Fin.last m ∉ I)
    (hi1 : 1 ≤ i) (hiM : i < M)
    (hcut_p : IsCut L p) (hc1 : IsCut L (i * p)) (hc2 : IsCut L (i * p + (w + 1)))
    (hSB : StripBounds (projOp m L jtSeries)
      (kOp L (unitU m L jtSeries) (unitU m (antiT L) jtSeries)) p w M)
    (hS_turn : StripRows (projOp m (antiT L) jtSeries) p M)
    (hPer_turn : StripPeriodicFrom (projOp m (antiT L) jtSeries) p M p)
    {W : LambdaField⟦X⟧} (hW : constantCoeff W ≠ 0)
    (hWB_low : ∀ n ≤ w, coeff n (jtSeries * unitU m L jtSeries * unitU m (antiT L) jtSeries) =
      coeff n W)
    (hQuot : GriddedBelow p (M * p)
      (jtSeries * unitU m L jtSeries * unitU m (antiT L) jtSeries * W⁻¹))
    {u : LambdaField⟦X⟧} (hu : rhoRow w W ⬝ᵥ coeffVec w u = 0) :
    let f₁ := (X : LambdaField⟦X⟧) ^ p * bSeries W w (coeffVec w u) * W⁻¹
    (∀ k (hk : k < m + 1), k < p →
      (projOp m L jtSeries *ᵥ coeffVec m f₁) ⟨k, hk⟩ = 0) ∧
    (fun q : Fin (w + 1) =>
      (projOp m L jtSeries *ᵥ coeffVec m f₁) ⟨p + q, by
        have : 2 * p ≤ M * p := Nat.mul_le_mul_right p (by omega)
        have := q.2; omega⟩) =
      blk (projOp m L jtSeries) (i * p) (i * p) (w + 1) *ᵥ coeffVec w u := by
  intro f₁
  set W_B := jtSeries * unitU m L jtSeries * unitU m (antiT L) jtSeries
  set Kmat := kOp L (unitU m L jtSeries) (unitU m (antiT L) jtSeries)
  set bu := bSeries W w (coeffVec w u)
  have hbu_w : coeff w bu = 0 := coeff_bSeries_w_zero W w (coeffVec w u) hu
  have hbu_gt : ∀ n, w ≤ n → coeff n bu = 0 := fun n hn => by
    rcases hn.eq_or_lt with rfl | hgt
    · exact hbu_w
    · exact coeff_bSeries_of_gt W w (coeffVec w u) hgt
  have hQ0 : coeff 0 (W_B * W⁻¹) = 1 := by
    rw [coeff_zero_eq_constantCoeff_apply, map_mul, PowerSeries.constantCoeff_inv,
      ← coeff_zero_eq_constantCoeff_apply, ← coeff_zero_eq_constantCoeff_apply,
      hWB_low 0 (Nat.zero_le _)]
    exact mul_inv_cancel₀ (by simpa only [coeff_zero_eq_constantCoeff_apply] using hW)
  have h1M : 1 < M := by omega
  obtain ⟨hy_lt, hy_j, hy_ge⟩ := gridded_shift_bSeries_entries hm hp hwp le_rfl h1M hQ0 hQuot hbu_gt
  have hpm := proj_mulVec_eq_kOp_mulVec hL h0 hlast (X ^ p * bu) W hW
  have hpm' : projOp m L jtSeries *ᵥ coeffVec m f₁ =
      Kmat *ᵥ coeffVec m (W_B * W⁻¹ * (X ^ (1 * p) * bu)) := by
    simpa only [f₁, one_mul] using hpm
  have hk_cutp : ∀ k l, k < p → p ≤ l → Operators.ext Kmat k l = 0 := fun k l hk hl =>
    Grid.ext_eq_zero_of_cutAt (cutAt_kOp _ _ hcut_p) hk hl
  have hw1_le : p + (w + 1) ≤ m + 1 := by
    have : 2 * p ≤ M * p := Nat.mul_le_mul_right p (by omega); omega
  have hiw_le : i * p + (w + 1) ≤ m + 1 := by
    have : (i + 1) * p ≤ M * p := Nat.mul_le_mul_right p hiM
    rw [Nat.add_mul, one_mul] at this; omega
  constructor
  · intro k hk hkp
    rw [hpm']
    simp only [Matrix.mulVec, dotProduct, coeffVec_apply]
    refine Finset.sum_eq_zero fun l _ => ?_
    by_cases h1 : (l : ℕ) < 1 * p
    · rw [hy_lt l h1, mul_zero]
    · have h0' := hk_cutp k l hkp (by omega)
      rw [Operators.ext_fin Kmat ⟨k, hk⟩ l] at h0'
      rw [h0', zero_mul]
  · ext q
    have hq_le : (q : ℕ) ≤ w := Nat.lt_succ_iff.mp q.2
    have hrow : (projOp m L jtSeries *ᵥ coeffVec m f₁) ⟨p + q, by omega⟩ =
        (blk Kmat (1 * p) (1 * p) (w + 1) *ᵥ coeffVec w bu) q := by
      rw [hpm']
      simp only [Matrix.mulVec, dotProduct, coeffVec_apply]
      have hsub : Finset.univ.image (winEmb (m := m) (1 * p) w (by simpa using hw1_le)) =
          Finset.univ.filter fun l : Fin (m + 1) => 1 * p ≤ (l : ℕ) ∧ (l : ℕ) < 1 * p + (w + 1) := by
        ext l
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, winEmb,
          Fin.ext_iff]
        constructor
        · rintro ⟨c, hc⟩; rw [← hc]; exact ⟨by omega, by have := c.2; omega⟩
        · rintro ⟨h1, h2⟩
          refine ⟨⟨(l : ℕ) - 1 * p, by omega⟩, ?_⟩
          change 1 * p + ((l : ℕ) - 1 * p) = (l : ℕ)
          omega
      rw [← Finset.sum_subset (Finset.subset_univ
        (Finset.univ.image (winEmb (m := m) (1 * p) w (by simpa using hw1_le))))
        (fun l _ hl => by
          have hl' : ¬ (1 * p ≤ (l : ℕ) ∧ (l : ℕ) < 1 * p + (w + 1)) := by
            intro hv
            exact hl (hsub.symm ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩)
          rcases lt_or_ge (l : ℕ) (1 * p) with h1 | h1
          · rw [hy_lt l h1, mul_zero]
          · have h2 : p + (w + 1) ≤ (l : ℕ) := by omega
            set d := (l : ℕ) / p
            set r := (l : ℕ) % p
            have hdr : d * p + r = (l : ℕ) := by
              rw [mul_comm]; exact Nat.div_add_mod l p
            have hrp : r < p := Nat.mod_lt _ hp
            have hd1 : 1 ≤ d := Nat.div_pos (by omega) hp
            by_cases hwr : w ≤ r
            · rw [← hdr, hy_ge d r (by omega) hd1 hwr hrp, mul_zero]
            · have hd2 : 2 ≤ d := by
                by_contra hcon
                have : d = 1 := by omega
                rw [this, one_mul] at hdr; omega
              have hml : m - (l : ℕ) < M * p := by
                have : 2 * p ≤ (l : ℕ) := by
                  have := Nat.mul_le_mul_right p hd2; omega
                have : (M - 2) * p + 2 * p = M * p := by
                  conv_lhs => rw [← Nat.add_mul, show M - 2 + 2 = M by omega]
                omega
              have h0' := hSB.colK (p + q) l hml (by omega : r ≠ w) (by
                show p + (q : ℕ) < d * p
                have : 2 * p ≤ d * p := Nat.mul_le_mul_right p hd2; omega)
              rw [Operators.ext_fin Kmat ⟨p + q, by omega⟩ l] at h0'
              rw [h0', zero_mul])]
      rw [Finset.sum_image (fun a _ b _ hab => winEmb_injective (1 * p) w _ hab)]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [blk_apply_win Kmat (by simpa only [one_mul] using hw1_le)]
      have hc := hy_j (c : ℕ) (Nat.lt_succ_iff.mp c.2)
      simp only [one_mul] at hc
      simp only [winEmb, one_mul, hc]
    rw [hrow, ← blk_kOp_bSeries_eq_blk_proj hL h0 hlast hiw_le hc1 hc2 hW hWB_low u]
    simp only [Matrix.mulVec, dotProduct, coeffVec_apply]
    refine Finset.sum_congr rfl fun c _ => ?_
    by_cases hcw : (c : ℕ) = w
    · have hc' : c = Fin.last w := Fin.ext hcw
      subst hc'
      change _ * coeff w bu = _ * coeff w bu
      rw [hbu_w, mul_zero, mul_zero]
    · have hc_lt : (c : ℕ) < w := by have := c.2; omega
      have hinv := kOp_nonpivot_head_invariant hm hp hwp hL h0 hlast hS_turn hPer_turn
        le_rfl h1M hi1 hiM hq_le hc_lt
      change Operators.ext Kmat (1 * p + (q : ℕ)) (1 * p + (c : ℕ)) * coeff (c : ℕ) bu =
        Operators.ext Kmat (i * p + (q : ℕ)) (i * p + (c : ℕ)) * coeff (c : ℕ) bu
      rw [hinv]

end NonpivotHead

end SkewRestorationClock.Compensation
