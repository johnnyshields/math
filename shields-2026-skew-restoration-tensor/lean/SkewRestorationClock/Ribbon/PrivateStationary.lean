/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Ribbon/PrivateStationary.lean (private-count and pole-threshold route for the ribbon private words)
import SkewRestorationClock.Ribbon.DriverSource
import SkewRestorationClock.Ribbon.Stationary
import SkewRestorationClock.Ribbon.WindowFlags
import SkewRestorationClock.Ribbon.Paired
import SkewRestorationClock.Ribbon.HeadCuts
import SkewRestorationClock.Operators.FormallyReal

/-!
# Stationarity of the mate's private windows

Formalizes `shields-2026-skew-restoration-clock.tex`, «Ribbon outers and stationary private
intervals» (`lem:stationary`, the second assertion of `lem:private-count`): "The two mate changes
are opposite by `lem:paired`. ... Therefore all upper entries agree and the common gauges within
each reading give identical flags by the upper witnesses."

Let `LF`, `LH` be proper padded inverses of `M_H` (`H` the Jacobi--Trudi series) with the same terminal
Schur complement, windows `a + i s` of length `ell`, `0 <= i <= M`, cut on both sides in the four
readings (`ChainCuts`), the principal blocks of the source projections stationary (`stp`, `stm`),
and the traces `tr (S_v B)` of the principal block of the mate's plus reading equal at the two ends
for every driver `z^v`, `v < ell` (`hΔ`: for `v >= 1` the equality of the end determinants, for
`v = 0` the equality of the end ranks).  Then

* `mate_blocks_upper_stationary`: the changes of the principal blocks of both mate readings between
  consecutive windows have vanishing upper triangle;
* `mate_flags_stationary`: the windows of both mate readings have equal selected rows and columns
  (`winSel`).

Sorry-free.
-/

namespace SkewRestorationClock.Ribbon

open PowerSeries Matrix SkewRestorationClock.Operators

/-- For `v >= n` the multiplication by `z^v` on `n` coefficients is zero, so every driver `z^v`
carries `DriverData`. -/
theorem driverData_large {K : Type*} [Field K] {n M : ℕ} (Bp Bm : ℕ → Matrix (Fin n) (Fin n) K) {v : ℕ}
    (hv : n ≤ v) : DriverData n M Bp Bm v := by
  have hT : shiftMat (K := K) n v = 0 := by
    ext a b
    simp only [shiftMat, Matrix.of_apply, Matrix.zero_apply]
    rw [if_neg]
    have := a.isLt
    omega
  refine ⟨⟨0, 0, 0, 0, fun _ _ _ => rfl, fun _ => rfl, fun _ _ _ => rfl, fun _ => rfl, ?_, ?_,
    fun i _ => ?_, ?_⟩⟩ <;> simp [hT]

section Mate

variable {m : ℕ} {LF LH : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
  {CF IF CH IH : Finset (Fin (m + 1))}

/-- **The upper triangle of the changes of the mate vanishes.** -/
theorem mate_blocks_upper_stationary
    (hF : IsPaddedInverse (mulMat m jtSeries) LF CF IF)
    (hH : IsPaddedInverse (mulMat m jtSeries) LH CH IH)
    (h0F : 0 ∉ CF) (h0H : 0 ∉ CH) (hlastF : Fin.last m ∉ IF) (hlastH : Fin.last m ∉ IH)
    (hχ : coeff m (valueV m LF jtSeries) = coeff m (valueV m LH jtSeries))
    {s ℓ a M : ℕ} (hs : 1 ≤ s) (hsℓ : s + ℓ ≤ m + 1) (hw : a + M * s + ℓ ≤ m + 1)
    (cFp : ChainCuts (projOp m LF jtSeries) s ℓ a M)
    (cFm : ChainCuts (projOp m (antiT LF) jtSeries) s ℓ a M)
    (stp : ∀ i ≤ M, blk (projOp m LF jtSeries) (a + i * s) (a + i * s) ℓ =
      blk (projOp m LF jtSeries) a a ℓ)
    (stm : ∀ i ≤ M, blk (projOp m (antiT LF) jtSeries) (a + i * s) (a + i * s) ℓ =
      blk (projOp m (antiT LF) jtSeries) a a ℓ)
    (hΔ : ∀ v, v < ℓ →
      Matrix.trace (shiftMat ℓ v * blk (projOp m LH jtSeries) (a + M * s) (a + M * s) ℓ) =
        Matrix.trace (shiftMat ℓ v * blk (projOp m LH jtSeries) (a + 0 * s) (a + 0 * s) ℓ)) :
    (∀ i < M, ∀ x y : Fin ℓ, x ≤ y →
      (blk (projOp m LH jtSeries) (a + (i + 1) * s) (a + (i + 1) * s) ℓ -
        blk (projOp m LH jtSeries) (a + i * s) (a + i * s) ℓ) x y = 0) ∧
    (∀ i < M, ∀ x y : Fin ℓ, x ≤ y →
      (blk (projOp m (antiT LH) jtSeries) (a + (i + 1) * s) (a + (i + 1) * s) ℓ -
        blk (projOp m (antiT LH) jtSeries) (a + i * s) (a + i * s) ℓ) x y = 0) := by
  have hH0 : constantCoeff jtSeries ≠ 0 := by rw [constantCoeff_jtSeries]; exact one_ne_zero
  have hsum := common_P_sum hF hH h0F h0H hlastF hlastH hH0 hχ (exists_letter_derivation m)
    (exists_variation m)
  have hblk : ∀ c : ℕ, blk (projOp m LH jtSeries) c c ℓ + blk (projOp m (antiT LH) jtSeries) c c ℓ =
      blk (projOp m LF jtSeries) c c ℓ + blk (projOp m (antiT LF) jtSeries) c c ℓ := by
    intro c
    rw [← blk_add, ← blk_add, hsum]
  have hopp : ∀ i < M, blk (projOp m (antiT LH) jtSeries) (a + (i + 1) * s) (a + (i + 1) * s) ℓ -
      blk (projOp m (antiT LH) jtSeries) (a + i * s) (a + i * s) ℓ =
      -(blk (projOp m LH jtSeries) (a + (i + 1) * s) (a + (i + 1) * s) ℓ -
        blk (projOp m LH jtSeries) (a + i * s) (a + i * s) ℓ) := by
    intro i hi
    have h1 := hblk (a + i * s)
    have h2 := hblk (a + (i + 1) * s)
    rw [stp i hi.le, stm i hi.le] at h1
    rw [stp (i + 1) hi, stm (i + 1) hi] at h2
    ext x y
    have h3 := congrFun (congrFun h1 x) y
    have h4 := congrFun (congrFun h2 x) y
    simp only [Matrix.add_apply] at h3 h4
    simp only [Matrix.sub_apply, Matrix.neg_apply]
    linear_combination h4 - h3
  have hdata : ∀ v, DriverData ℓ M (fun i => blk (projOp m LH jtSeries) (a + i * s) (a + i * s) ℓ)
      (fun i => blk (projOp m (antiT LH) jtSeries) (a + i * s) (a + i * s) ℓ) v := by
    intro v
    by_cases hv : ℓ ≤ v
    · exact driverData_large _ _ hv
    have hvℓ : v < ℓ := not_le.mp hv
    have htel : ∀ cp cm : LambdaField,
        cp * (Matrix.trace (shiftMat ℓ v *
              blk (projOp m LH jtSeries) (a + M * s) (a + M * s) ℓ) -
            Matrix.trace (shiftMat ℓ v * blk (projOp m LH jtSeries) (a + 0 * s) (a + 0 * s) ℓ)) +
          cm * (Matrix.trace (shiftMat ℓ v *
              blk (projOp m (antiT LH) jtSeries) (a + M * s) (a + M * s) ℓ) -
            Matrix.trace (shiftMat ℓ v *
              blk (projOp m (antiT LH) jtSeries) (a + 0 * s) (a + 0 * s) ℓ)) = 0 := fun cp cm =>
      htel_of_plus_end (shiftMat ℓ v) cp cm hsum (by simpa using stp M le_rfl)
        (by simpa using stm M le_rfl) (hΔ v hvℓ)
    rcases Nat.eq_zero_or_pos v with rfl | hvpos
    · exact driverData_of_source_cuts_zero hF hH h0F h0H hlastF hlastH hχ hs (by omega) hw cFp cFm
        stp stm (htel _ _)
    · exact driverData_of_source_cuts_pos hF hH h0F h0H hlastF hlastH hχ hvpos (by omega) hw cFp
        cFm stp stm (htel _ _)
  have key := stationary_all (K := LambdaField) M
    (fun i => blk (projOp m LH jtSeries) (a + i * s) (a + i * s) ℓ)
    (fun i => blk (projOp m (antiT LH) jtSeries) (a + i * s) (a + i * s) ℓ) hopp hdata
  refine ⟨fun i hi x y hxy => key i hi y x (by exact_mod_cast hxy), fun i hi x y hxy => ?_⟩
  have := key i hi y x (by exact_mod_cast hxy)
  rw [hopp i hi]
  simp [this]

/-- **The flags of the mate's windows are stationary.**  Under the hypotheses of
`mate_blocks_upper_stationary`, for windows of length `w + 1`, consecutive windows of each mate
reading have equal selected rows and columns. -/
theorem mate_flags_stationary
    (hF : IsPaddedInverse (mulMat m jtSeries) LF CF IF)
    (hH : IsPaddedInverse (mulMat m jtSeries) LH CH IH)
    (h0F : 0 ∉ CF) (h0H : 0 ∉ CH) (hlastF : Fin.last m ∉ IF) (hlastH : Fin.last m ∉ IH)
    (hχ : coeff m (valueV m LF jtSeries) = coeff m (valueV m LH jtSeries))
    {s w a M : ℕ} (hs : 1 ≤ s) (hsℓ : s + (w + 1) ≤ m + 1) (hw : a + M * s + (w + 1) ≤ m + 1)
    (cFp : ChainCuts (projOp m LF jtSeries) s (w + 1) a M)
    (cFm : ChainCuts (projOp m (antiT LF) jtSeries) s (w + 1) a M)
    (stp : ∀ i ≤ M, blk (projOp m LF jtSeries) (a + i * s) (a + i * s) (w + 1) =
      blk (projOp m LF jtSeries) a a (w + 1))
    (stm : ∀ i ≤ M, blk (projOp m (antiT LF) jtSeries) (a + i * s) (a + i * s) (w + 1) =
      blk (projOp m (antiT LF) jtSeries) a a (w + 1))
    (hΔ : ∀ v, v < w + 1 →
      Matrix.trace (shiftMat (w + 1) v *
          blk (projOp m LH jtSeries) (a + M * s) (a + M * s) (w + 1)) =
        Matrix.trace (shiftMat (w + 1) v *
          blk (projOp m LH jtSeries) (a + 0 * s) (a + 0 * s) (w + 1))) :
    ∀ i < M, ∀ (hw1 : a + i * s + (w + 1) ≤ m + 1) (hw2 : a + (i + 1) * s + (w + 1) ≤ m + 1),
      (winSel (a + (i + 1) * s) w hw2 CH = winSel (a + i * s) w hw1 CH ∧
        winSel (a + (i + 1) * s) w hw2 IH = winSel (a + i * s) w hw1 IH) ∧
      (winSel (a + (i + 1) * s) w hw2 (IH.map Fin.revPerm.toEmbedding) =
          winSel (a + i * s) w hw1 (IH.map Fin.revPerm.toEmbedding) ∧
        winSel (a + (i + 1) * s) w hw2 (CH.map Fin.revPerm.toEmbedding) =
          winSel (a + i * s) w hw1 (CH.map Fin.revPerm.toEmbedding)) := by
  have hH0 : constantCoeff jtSeries ≠ 0 := by rw [constantCoeff_jtSeries]; exact one_ne_zero
  obtain ⟨hp, hm⟩ := mate_blocks_upper_stationary hF hH h0F h0H hlastF hlastH hχ hs hsℓ hw cFp cFm
    stp stm hΔ
  obtain ⟨cHp, cHm⟩ := chainCuts_transfer hF hH h0F h0H hlastF hlastH hχ cFp cFm
  obtain ⟨hH', h0H', hlH'⟩ := board_antiT hH h0H hlastH
  have hUp : constantCoeff (unitU m LH jtSeries) ≠ 0 := by
    rw [constantCoeff_unitU LH jtSeries (hH.row_eq_zero 0 h0H)]; exact one_ne_zero
  have hUm : constantCoeff (unitU m (antiT LH) jtSeries) ≠ 0 := by
    rw [constantCoeff_unitU (antiT LH) jtSeries (hH'.row_eq_zero 0 h0H')]; exact one_ne_zero
  intro i hi hw1 hw2
  have e1 : a + i * s + (w + 1) = a + i * s + (w + 1) := rfl
  have hcp1 := isCut_of_cutAt_jt hH h0H (cHp.2.1 i hi.le)
  have hcp2 := isCut_of_cutAt_jt hH h0H (cHp.2.2 i hi.le)
  have hcp1' := isCut_of_cutAt_jt hH h0H (cHp.2.1 (i + 1) hi)
  have hcp2' := isCut_of_cutAt_jt hH h0H (cHp.2.2 (i + 1) hi)
  have hcm1 := isCut_of_cutAt_jt hH' h0H' (cHm.2.1 i hi.le)
  have hcm2 := isCut_of_cutAt_jt hH' h0H' (cHm.2.2 i hi.le)
  have hcm1' := isCut_of_cutAt_jt hH' h0H' (cHm.2.1 (i + 1) hi)
  have hcm2' := isCut_of_cutAt_jt hH' h0H' (cHm.2.2 (i + 1) hi)
  refine ⟨?_, ?_⟩
  · have := winSel_eq_of_upper_blk hH hw2 hw1 hcp1' hcp2' hcp1 hcp2 (unitU m LH jtSeries) hUp hH0
      (fun x y hxy => by
        have := hp i hi x y hxy
        rw [Matrix.sub_apply, sub_eq_zero] at this
        exact this)
    exact this
  · have := winSel_eq_of_upper_blk hH' hw2 hw1 hcm1' hcm2' hcm1 hcm2 (unitU m (antiT LH) jtSeries)
      hUm hH0 (fun x y hxy => by
        have := hm i hi x y hxy
        rw [Matrix.sub_apply, sub_eq_zero] at this
        exact this)
    exact this

end Mate

end SkewRestorationClock.Ribbon
