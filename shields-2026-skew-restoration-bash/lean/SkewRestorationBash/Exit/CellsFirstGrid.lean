/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.CellsEnterFinal

/-!
# The first-grid facts of the entering equation when neither direction starts

The paper: ``If neither starts, its two first heads are strictly free. A returned native head differs
from its zero reference by the common native gap \(E=\delta e_0\rho\); any nonnative first pair has
opposite rank-one terminal differences \(X_1^\pm=\pm u\rho\) by \cref{rs:terminal-first-defect}.  Both
changes vanish on \(t_d\).''

Each first head of the four reads is its native zero model plus a rank-one matrix whose row is the
defect row `ρ`.  The head facts are the hypotheses (they are the statements of
`rs:terminal-first-defect` and `subsec:singly-free-heads-h8`); the two decay hypotheses of
`cells_entering_exact` follow, and in fact hold exactly.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction
open SkewCoframeRigidity.Coframe (CohField)

/-- **The first-grid decay, neither start.** -/
theorem first_grid_decay_neither {w : ℕ} (S : ℕ) (N O : H8NativeRead w) (ρ : Fin (w + 1) → CohField)
    (hρw : ρ (Fin.last w) = 1)
    (H1 F1 Fr1 : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField)
    (hH : ∃ u, H1 = N.zeroModel + Matrix.vecMulVec u ρ)
    (hF : ∃ u, F1 = N.zeroModel + Matrix.vecMulVec u ρ)
    (hFr : ∃ u, Fr1 = O.zeroModel + Matrix.vecMulVec u ρ)
    (d : ℕ) (hd : d < w + 1) :
    (∀ i, centralInfinity S ((((N.zeroModel - O.zeroModel) - (F1 - Fr1)) *ᵥ tdVec w d hd ρ) i) < 1) ∧
    (∀ i, centralInfinity S (((H1 - F1) *ᵥ tdVec w d hd ρ) i) < 1) := by
  obtain ⟨uH, rfl⟩ := hH
  obtain ⟨uF, rfl⟩ := hF
  obtain ⟨uFr, rfl⟩ := hFr
  have k := fun u => rankOne_mulVec_td hd u ρ hρw
  have e1 : ((N.zeroModel - O.zeroModel) - ((N.zeroModel + Matrix.vecMulVec uF ρ) -
      (O.zeroModel + Matrix.vecMulVec uFr ρ))) = Matrix.vecMulVec uFr ρ - Matrix.vecMulVec uF ρ := by
    abel
  have e2 : (N.zeroModel + Matrix.vecMulVec uH ρ) - (N.zeroModel + Matrix.vecMulVec uF ρ) =
      Matrix.vecMulVec uH ρ - Matrix.vecMulVec uF ρ := by abel
  refine ⟨fun i => ?_, fun i => ?_⟩
  · rw [e1, Matrix.sub_mulVec, k, k]
    simp
  · rw [e2, Matrix.sub_mulVec, k, k]
    simp

end SkewRestorationBash
