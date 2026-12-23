-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/SourceReductionTagCoord.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/SourceReductionTagCoord.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/SourceReductionTagCoord.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.SourceReductionTagChain
import SkewRibbonRecognition.Completion.SourceReductionWeightMap

/-!
# The coefficient derivative commutes with the coordinate map

`shields-2026-skew-ribbon-recognition.tex` (proof of `rt:principal-star`, "Moving pivots and their
weighted budget"): for a spectator `t` the dot acts on the coefficients of the pivot-coordinate
polynomials.  For a letter `h_n` that is not a pivot, differentiating the coordinate image of a
polynomial of `Λ` along `h_n` is the coordinate image of its derivative (`dD_coord`).

Sorry-free.
-/

namespace SkewRibbonRecognition

open MvPolynomial SkewGluing SkewRibbonRecognition.Comparison

section coordD

variable {M : ℕ} (π : Fin M → ℕ+) (n : ℕ+) (hn : ∀ j, π j ≠ n)

theorem dh_X (m : ℕ+) : dh n (MvPolynomial.X m : Lambda) = if n = m then 1 else 0 := by
  classical
  show MvPolynomial.pderiv n (MvPolynomial.X m) = _
  rw [MvPolynomial.pderiv_X, Pi.single_apply]
  exact if_congr eq_comm rfl rfl

include hn in
theorem dD_coordFun (m : ℕ+) : dD n (coordFun π m) = coord π (dh n (MvPolynomial.X m)) := by
  classical
  rw [dh_X]
  by_cases h : ∃ j, π j = m
  · have h1 : coordFun π m = MvPolynomial.X h.choose := by unfold coordFun; rw [dif_pos h]
    have hnm : n ≠ m := fun e => hn h.choose (by rw [h.choose_spec, e])
    rw [h1, dD_X, if_neg hnm, map_zero]
  · have h1 : coordFun π m =
        MvPolynomial.C (algebraMap Lambda (FractionRing Lambda) (MvPolynomial.X m)) := by
      unfold coordFun; rw [dif_neg h]
    rw [h1, dD_C, dK_alg, dh_X]
    by_cases hnm : n = m
    · simp [hnm]
    · simp [hnm]

include hn in
theorem dD_coord (p : Lambda) : dD n (coord π p) = coord π (dh n p) := by
  classical
  induction p using MvPolynomial.induction_on with
  | C c =>
    have h1 : coord π (MvPolynomial.C c : Lambda) =
        MvPolynomial.C (algebraMap ℚ (FractionRing Lambda) c) := by
      simp [coord, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq]
    have h2 : dh n (MvPolynomial.C c : Lambda) = 0 := by
      show MvPolynomial.pderiv n (MvPolynomial.C c) = 0
      exact MvPolynomial.pderiv_C
    have h3 : algebraMap ℚ (FractionRing Lambda) c =
        algebraMap Lambda (FractionRing Lambda) (MvPolynomial.C c) := by
      rw [IsScalarTower.algebraMap_apply ℚ Lambda (FractionRing Lambda), MvPolynomial.algebraMap_eq]
    rw [h1, dD_C, h3, dK_alg, h2, map_zero, map_zero, map_zero]
  | add p r ihp ihr => rw [map_add, dD_add, ihp, ihr, map_add, map_add]
  | mul_X p m ih =>
    have hX : coord π (MvPolynomial.X m : Lambda) = coordFun π m := by
      simp [coord]
    rw [map_mul, hX, dD_mul, ih, dD_coordFun π n hn, Derivation.leibniz]
    simp only [smul_eq_mul, map_add, map_mul, hX]

end coordD

end SkewRibbonRecognition
