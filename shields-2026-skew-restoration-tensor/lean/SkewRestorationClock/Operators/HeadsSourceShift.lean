/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Operators/HeadsSourceShift.lean (spanning ribbon head inclusions)
import SkewRestorationClock.Operators.HeadsSourceEq

/-!
# Two source heads differ by a multiple of `E_0`

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`sec:heads`, `lem:neighbors`, `lem:transverse`): "The source has its own references with all
deviations zero."

For a source board `L` with the inclusions of `lem:include` at two windows `a`, `b`, in both
readings, the principal `𝒦`-blocks at `a` and `b` agree off the corner (`kblock_first_row`,
`kblock_last_col`), so they differ by their corner difference times the matrix unit at `(0, w)`
(`kblock_sub_corner`).  After the projection the difference is the corner difference times
`E_0 = e ⊗ ρ` for `W = H U U'` (`blk_projOp_sub_E0`): the two principal projection blocks of one
reading
differ by a multiple of `E_0`, whatever their corners.

Sorry-free.
-/

namespace SkewRestorationClock.Operators

open Matrix HahnSeries PowerSeries SkewGluing SkewRestorationClock.Ribbon

/-- **The principal `𝒦`-blocks at two windows differ by the corner difference at `(0, w)`.** -/
theorem kblock_sub_corner {m w a b a' b' : ℕ}
    {L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
    {C I C' I' : Finset (Fin (m + 1))}
    (hL : IsPaddedInverse (mulMat m jtSeries) L C I)
    (hL' : IsPaddedInverse (mulMat m jtSeries) (antiT L) C' I')
    (h0 : (0 : Fin (m + 1)) ∉ C) (h0' : (0 : Fin (m + 1)) ∉ C')
    (ha : a + (w + 1) + a' = m + 1) (hb : b + (w + 1) + b' = m + 1)
    (hca : IsCut L a) (hca' : IsCut L (a + (w + 1))) (hcb : IsCut L b)
    (hcb' : IsCut L (b + (w + 1))) (hc0 : IsCut L (w + 1)) (hc0' : IsCut (antiT L) (w + 1))
    (hIa : (Finset.univ.filter fun j => winEmb 0 w (by omega) j ∈ I) ⊆
      Finset.univ.filter fun j => winEmb a w (by omega) j ∈ I)
    (hCa : (Finset.univ.filter fun j => winEmb a w (by omega) j ∈ C) ⊆
      insert 0 (Finset.univ.filter fun j => winEmb 0 w (by omega) j ∈ C))
    (hIb : (Finset.univ.filter fun j => winEmb 0 w (by omega) j ∈ I) ⊆
      Finset.univ.filter fun j => winEmb b w (by omega) j ∈ I)
    (hCb : (Finset.univ.filter fun j => winEmb b w (by omega) j ∈ C) ⊆
      insert 0 (Finset.univ.filter fun j => winEmb 0 w (by omega) j ∈ C))
    (hIa' : (Finset.univ.filter fun j => winEmb 0 w (by omega) j ∈ I') ⊆
      Finset.univ.filter fun j => winEmb a' w (by omega) j ∈ I')
    (hCa' : (Finset.univ.filter fun j => winEmb a' w (by omega) j ∈ C') ⊆
      insert 0 (Finset.univ.filter fun j => winEmb 0 w (by omega) j ∈ C'))
    (hIb' : (Finset.univ.filter fun j => winEmb 0 w (by omega) j ∈ I') ⊆
      Finset.univ.filter fun j => winEmb b' w (by omega) j ∈ I')
    (hCb' : (Finset.univ.filter fun j => winEmb b' w (by omega) j ∈ C') ⊆
      insert 0 (Finset.univ.filter fun j => winEmb 0 w (by omega) j ∈ C')) :
    kOp (blk L a a (w + 1)) (unitU m L jtSeries) (unitU m (antiT L) jtSeries) -
        kOp (blk L b b (w + 1)) (unitU m L jtSeries) (unitU m (antiT L) jtSeries) =
      (blk L a a (w + 1) 0 (Fin.last w) - blk L b b (w + 1) 0 (Fin.last w)) •
        Matrix.vecMulVec (e0 w) (Pi.single (Fin.last w) (1 : LambdaField)) := by
  have hUc : constantCoeff (unitU m L jtSeries) = 1 := constantCoeff_unitU _ _ (hL.row_eq_zero 0 h0)
  have hUc' : constantCoeff (unitU m (antiT L) jtSeries) = 1 :=
    constantCoeff_unitU _ _ (hL'.row_eq_zero 0 h0')
  have hagree := unitU_blk_agree (H := jtSeries) L (w := w) (by omega) hc0
  have hagree' := unitU_blk_agree (H := jtSeries) (antiT L) (w := w) (by omega) hc0'
  ext i j
  by_cases hi : i = 0
  · by_cases hj : j = Fin.last w
    · subst hi; subst hj
      rw [Matrix.sub_apply, kOp_corner _ _ _ hUc hUc', kOp_corner _ _ _ hUc hUc']
      simp [Matrix.vecMulVec_apply, e0]
    · have x1 := kblock_last_col hL' h0' ha hca hca' hc0' (unitU m L jtSeries)
        (unitU m (antiT L) jtSeries) hagree' hIa' hCa' i j hj
      have x2 := kblock_last_col hL' h0' hb hcb hcb' hc0' (unitU m L jtSeries)
        (unitU m (antiT L) jtSeries) hagree' hIb' hCb' i j hj
      rw [Matrix.sub_apply, x1, x2]
      simp [Matrix.vecMulVec_apply, hj]
  · have x1 := kblock_first_row hL h0 (by omega) hca hca' hc0 (unitU m L jtSeries)
      (unitU m (antiT L) jtSeries) hagree hIa hCa i hi j
    have x2 := kblock_first_row hL h0 (by omega) hcb hcb' hc0 (unitU m L jtSeries)
      (unitU m (antiT L) jtSeries) hagree hIb hCb i hi j
    rw [Matrix.sub_apply, x1, x2]
    simp [Matrix.vecMulVec_apply, e0, hi]

theorem vecMulVec_single_mul_mulMat {K : Type*} [Field K] {w : ℕ} (W : K⟦X⟧) :
    Matrix.vecMulVec (e0 w) (Pi.single (Fin.last w) (1 : K)) * mulMat w W = E0 w W := by
  ext i j
  rw [Matrix.mul_apply, Finset.sum_eq_single (Fin.last w)]
  · have hj : (j : ℕ) ≤ w := Nat.lt_succ_iff.mp j.2
    simp [Matrix.vecMulVec_apply, E0, rhoRow, mulMat_apply, hj]
  · intro x _ hx
    simp [Matrix.vecMulVec_apply, hx]
  · simp

/-- **Two principal projection blocks of one reading differ by a multiple of `E_0`.** -/
theorem blk_projOp_sub_E0 {m w a b a' b' : ℕ}
    {L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
    {C I C' I' : Finset (Fin (m + 1))}
    (hL : IsPaddedInverse (mulMat m jtSeries) L C I)
    (hL' : IsPaddedInverse (mulMat m jtSeries) (antiT L) C' I')
    (h0 : (0 : Fin (m + 1)) ∉ C) (h0' : (0 : Fin (m + 1)) ∉ C')
    (ha : a + (w + 1) + a' = m + 1) (hb : b + (w + 1) + b' = m + 1)
    (hca : IsCut L a) (hca' : IsCut L (a + (w + 1))) (hcb : IsCut L b)
    (hcb' : IsCut L (b + (w + 1))) (hc0 : IsCut L (w + 1)) (hc0' : IsCut (antiT L) (w + 1))
    (hIa : (Finset.univ.filter fun j => winEmb 0 w (by omega) j ∈ I) ⊆
      Finset.univ.filter fun j => winEmb a w (by omega) j ∈ I)
    (hCa : (Finset.univ.filter fun j => winEmb a w (by omega) j ∈ C) ⊆
      insert 0 (Finset.univ.filter fun j => winEmb 0 w (by omega) j ∈ C))
    (hIb : (Finset.univ.filter fun j => winEmb 0 w (by omega) j ∈ I) ⊆
      Finset.univ.filter fun j => winEmb b w (by omega) j ∈ I)
    (hCb : (Finset.univ.filter fun j => winEmb b w (by omega) j ∈ C) ⊆
      insert 0 (Finset.univ.filter fun j => winEmb 0 w (by omega) j ∈ C))
    (hIa' : (Finset.univ.filter fun j => winEmb 0 w (by omega) j ∈ I') ⊆
      Finset.univ.filter fun j => winEmb a' w (by omega) j ∈ I')
    (hCa' : (Finset.univ.filter fun j => winEmb a' w (by omega) j ∈ C') ⊆
      insert 0 (Finset.univ.filter fun j => winEmb 0 w (by omega) j ∈ C'))
    (hIb' : (Finset.univ.filter fun j => winEmb 0 w (by omega) j ∈ I') ⊆
      Finset.univ.filter fun j => winEmb b' w (by omega) j ∈ I')
    (hCb' : (Finset.univ.filter fun j => winEmb b' w (by omega) j ∈ C') ⊆
      insert 0 (Finset.univ.filter fun j => winEmb 0 w (by omega) j ∈ C')) :
    blk (projOp m L jtSeries) a a (w + 1) - blk (projOp m L jtSeries) b b (w + 1) =
      (blk L a a (w + 1) 0 (Fin.last w) - blk L b b (w + 1) 0 (Fin.last w)) •
        E0 w (unitU m (antiT L) jtSeries * (jtSeries * unitU m L jtSeries)) := by
  have hUc : constantCoeff (unitU m L jtSeries) = 1 := constantCoeff_unitU _ _ (hL.row_eq_zero 0 h0)
  have hUc' : constantCoeff (unitU m (antiT L) jtSeries) = 1 :=
    constantCoeff_unitU _ _ (hL'.row_eq_zero 0 h0')
  have n1 : constantCoeff (unitU m L jtSeries) ≠ 0 := by rw [hUc]; exact one_ne_zero
  have n2 : constantCoeff (unitU m (antiT L) jtSeries) ≠ 0 := by rw [hUc']; exact one_ne_zero
  have ea := blk_projOpOf_eq_kOp_mul L jtSeries (unitU m L jtSeries) (unitU m (antiT L) jtSeries)
    (by omega) hca hca' n1 n2
  have eb := blk_projOpOf_eq_kOp_mul L jtSeries (unitU m L jtSeries) (unitU m (antiT L) jtSeries)
    (by omega) hcb hcb' n1 n2
  rw [blk_kOp L _ _ n1 (by omega) hca hca'] at ea
  rw [blk_kOp L _ _ n1 (by omega) hcb hcb'] at eb
  change blk (projOpOf L jtSeries (unitU m L jtSeries)) a a (w + 1) -
    blk (projOpOf L jtSeries (unitU m L jtSeries)) b b (w + 1) = _
  rw [ea, eb, ← Matrix.sub_mul,
    kblock_sub_corner hL hL' h0 h0' ha hb hca hca' hcb hcb' hc0 hc0' hIa hCa hIb hCb hIa' hCa' hIb'
      hCb',
    Matrix.smul_mul, vecMulVec_single_mul_mulMat]

end SkewRestorationClock.Operators
