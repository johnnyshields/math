/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.ProperWeights
import SkewRestorationBash.OrdinaryBalancedPrivateResidues

/-!
# Every raw private inverse entry is a polynomial over the proper determinant

The literal raw proper inverse of a read is the embedded negative inverse of the proper
Jacobi–Trudi matrix of the whole diagram.  Each entry is `Num / det`, with the same determinant
`det = det (h_{ξ_{i+1} - ζ_j})` for every entry, a polynomial `Num` of the weight
`∑ ξ - ∑ ζ - (j - i)` at the corner `(i, j)`, and `Num = 0` when that weight is negative.

Sorry-free.
-/

open scoped Matrix

namespace SkewRestorationBash

open MvPolynomial
open SkewGluing SkewCornerDescent.Matrix SkewAreaInduction
open SkewCoframeRigidity.Coframe (CohField)

variable {N : ℕ}

/-- The proper Jacobi–Trudi matrix of the whole of a read, over the original raws. -/
noncomputable def properJT (D : NoTailRead N) :
    Matrix (Fin (cellProfile D.diagram).1) (Fin (cellProfile D.diagram).1) Lambda :=
  Matrix.of fun i j => hh (wholeProperRowFlags (cellProfile D.diagram).2 i -
    wholeProperColFlags (cellProfile D.diagram).2 j)

/-- The total weight of the proper determinant. -/
noncomputable def properWeight (D : NoTailRead N) : ℤ :=
  ∑ i, wholeProperRowFlags (cellProfile D.diagram).2 i -
    ∑ i, wholeProperColFlags (cellProfile D.diagram).2 i

/-- **The raw private entries over one determinant.** -/
theorem private_raw_entry_form (D : NoTailRead N) (i j : Fin (N + 1)) :
    ∃ Num : Lambda,
      ordinaryPrivateRaw D i j =
        positiveRawEmbedding (originalMap Num / originalMap (properJT D).det) ∧
      (∀ d : ℕ, (d : ℤ) = properWeight D - ((j : ℤ) - i) →
        IsWeightedHomogeneous rawWeight Num d) ∧
      (properWeight D - ((j : ℤ) - i) < 0 → Num = 0) := by
  classical
  let P := (cellProfile D.diagram).2
  let rows := wholeProperRows P D.top
  let cols := wholeProperCols P D.top
  by_cases hfl : i ∈ Set.range cols ∧ j ∈ Set.range rows
  · obtain ⟨⟨u, rfl⟩, ⟨v, rfl⟩⟩ := hfl
    refine ⟨-(properJT D).adjugate u v, ?_, ?_, ?_⟩
    · change embeddedNegativeInverse rows cols (wholeProperInverse P) (cols u) (rows v) = _
      rw [embedded_entry_at_flags]
      have hmat : SkewRibbonPeriod.Response.srcMat (wholeProperRowFlags P) (wholeProperColFlags P) =
          (properJT D).map originalMap := rfl
      have hdet : ((properJT D).map originalMap).det = originalMap (properJT D).det :=
        (RingHom.map_det originalMap (properJT D)).symm
      have hadj : ((properJT D).map originalMap).adjugate =
          (properJT D).adjugate.map originalMap :=
        (RingHom.map_adjugate originalMap (properJT D)).symm
      unfold wholeProperInverse
      rw [Matrix.map_apply, hmat, Matrix.inv_def, Matrix.smul_apply, smul_eq_mul,
        Ring.inverse_eq_inv', hdet, hadj, Matrix.map_apply, map_neg, neg_div, map_neg,
        div_eq_inv_mul]
    · intro d hd
      have hrow : (((rows v).val : ℕ) : ℤ) = wholeProperRowFlags P v :=
        whole_proper_row_int P D.top v
      have hcol : (((cols u).val : ℕ) : ℤ) = wholeProperColFlags P u :=
        whole_proper_col_int P D.top u
      refine (adjugate_hh_weighted (fun i => wholeProperRowFlags P i)
        (fun i => wholeProperColFlags P i) u v d ?_).neg
      rw [hd]
      unfold properWeight
      rw [hrow, hcol]
    · intro hneg
      have hrow : (((rows v).val : ℕ) : ℤ) = wholeProperRowFlags P v :=
        whole_proper_row_int P D.top v
      have hcol : (((cols u).val : ℕ) : ℤ) = wholeProperColFlags P u :=
        whole_proper_col_int P D.top u
      have h0 : (properJT D).adjugate u v = 0 :=
        adjugate_hh_zero (fun i => wholeProperRowFlags P i) (fun i => wholeProperColFlags P i)
          u v (by
            unfold properWeight at hneg
            rw [hrow, hcol] at hneg
            linarith)
      rw [h0, neg_zero]
  · refine ⟨0, ?_, fun d _ => isWeightedHomogeneous_zero _ _ _, fun _ => rfl⟩
    have hz : ordinaryPrivateRaw D i j = 0 := by
      change embeddedNegativeInverse rows cols (wholeProperInverse P) i j = 0
      apply embedded_entry_zero
      by_contra hcon
      push Not at hcon
      exact hfl hcon
    rw [hz]
    simp

end SkewRestorationBash
