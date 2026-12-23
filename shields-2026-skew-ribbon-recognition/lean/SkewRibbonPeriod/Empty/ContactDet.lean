-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Empty/ContactDet.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonPeriod.Empty.ContactEval
import SkewRibbonPeriod.Contacts.Leading.Unconditional

/-!
# Determinants of the proper boards in the contact setting

Supports `prop:empty-exit` in `shields-2026-skew-ribbon-period.tex` (`app:empty`), the case
`μ = 1`.

* A beta diagram whose rows below the top equal its interior columns (a ribbon: all adjacent
  overlaps minus one are zero) has an upper-triangular proper matrix with diagonal `h_0`, so its
  determinant is `(h_0)^n`, nonzero over `hSeries hr` (`h_0 = ν`).
* `contact_rigidity_ex` is `thm:contact-rigidity` together with the nonvanishing of the sorted
  boards of finitely many prescribed feasible pairs at the chosen generator function.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewCoframeRigidity.Coframe SkewCofactorIndependence

/-- A ribbon-type beta diagram has proper matrix of determinant `(h_0)^n`. -/
theorem det_properMatrix_ribbon {L : Type*} [Field L] (h : ℕ → L) {n : ℕ} (D : BetaDiagram (n + 1))
    (hD : ∀ i : Fin n, D.row i.succ = D.col i.castSucc) :
    (properMatrixOf h D).det = (h 0) ^ n := by
  have htri : (properMatrixOf h D).BlockTriangular id := by
    intro i j hij
    simp only [properMatrixOf, Matrix.of_apply, hD i]
    have : D.col i.castSucc - D.col j.castSucc < 0 := by
      have := D.col_strictAnti (Fin.castSucc_lt_castSucc_iff.mpr (show j < i from hij))
      omega
    simp [letterOf, this]
  rw [Matrix.det_of_upperTriangular htri]
  have hdiag : ∀ i : Fin n, properMatrixOf h D i i = h 0 := by
    intro i
    simp [properMatrixOf, hD i, letterOf]
  simp [hdiag]

end SkewRibbonPeriod
