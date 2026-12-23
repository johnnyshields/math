/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.TerminalSimplex
import SkewRestorationBash.Exit.TerminalSpectrumActual

/-!
# The columns of the embedded inverse of an actual cap are independent

The nonzero columns of the embedded negative inverse of a `PhysicalCoframeCap` are the columns
`-P e_i`, `i` a retained input, and they are linearly independent: the retained inverse has the
raw matrix as a right inverse.  This discharges the hypothesis `hind` of `terminal_simplex_basis`
for a cap baseline.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewCoframeRigidity.Coframe (CohField)

/-- The nonzero columns of the embedded negative inverse of a cap are linearly independent. -/
theorem cap_columns_independent {n : ℕ} (B : PhysicalCoframeCap n) :
    LinearIndependent CohField
      (fun i : ↥(inFlags B.negativeInverse) => fun x => B.negativeInverse x i.1) := by
  classical
  have hflag : inFlags B.negativeInverse = B.rows := (cap_inFlags_outFlags B).1
  have hrows : LinearIndependent CohField
      (fun r : ↥B.rows => fun x => B.negativeInverse x r.1) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hcol : B.inverse *ᵥ g = 0 := by
      funext c
      have h1 := congrFun hg (B.colEmbedding c)
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h1
      have h2 : ∀ r : ↥B.rows, B.negativeInverse (B.colEmbedding c) r.1 = -B.inverse c r :=
        fun r => embedded_entry B.rowEmbedding B.colEmbedding B.inverse c r
      simp only [h2, mul_neg, Finset.sum_neg_distrib, neg_eq_zero] at h1
      simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]
      rw [← h1]
      exact Finset.sum_congr rfl fun r _ => mul_comm _ _
    have hg0 : g = 0 := by
      have := congrArg (fun v => (physicalRawMatrix (n + 1)).submatrix
        (Subtype.val : ↥B.rows → Fin (n + 1)) (Subtype.val : ↥B.cols → Fin (n + 1)) *ᵥ v) hcol
      simpa [Matrix.mulVec_mulVec, B.raw_mul_inverse] using this
    intro r
    exact congrFun hg0 r
  let e : ↥(inFlags B.negativeInverse) ≃ ↥B.rows :=
    Equiv.subtypeEquivRight (fun x => by rw [hflag])
  exact hrows.comp e e.injective

end SkewRestorationBash
