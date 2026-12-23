-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/CofacePK.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/CofacePK.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/CofacePK.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.TransposeChild
import SkewRibbonRecognition.Cofaces.RowRecordGen

/-!
# The numerator coefficient of a profile over arbitrary letters

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:transpose`.  Over a field `K` with an
alphabet `hk : ℤ → K` vanishing below zero, the numerator coefficient of a profile `P` is
`P_a = h_a - ∑_j h_{a - ζ_j} (T⁻¹ b)_j` with `T = (h_{ξ_i - ζ_j})` the proper Jacobi-Trudi matrix and
`b = (h_{ξ_i})`.  This generalizes `coeff_numerator_cofaceP`, which is for the letters of `Λ`.

* `cofacePK`, `coeff_numeratorOfProfile_cofacePK`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open PowerSeries SkewGluing SkewRibbonRecognition.Comparison SkewRibbonRecognition.Endpoints
  SkewCoframeRigidity SkewCofactorIndependence SkewCoframeRigidity.Coframe Matrix

section PK

variable {K : Type*} [Field K] (hk : ℤ → K) {n : ℕ} (P : Profile n)

/-- The numerator coefficient `P_a` over the letters `hk`. -/
noncomputable def cofacePK (a : ℤ) : K :=
  hk a - ∑ j, hk (a - properCols P j) *
    ((jtK hk (properRows P) (properCols P))⁻¹ *ᵥ fun i => hk (properRows P i)) j

variable (hneg : ∀ m < 0, hk m = 0)

include hneg in
theorem coeff_numeratorOfProfile_cofacePK (a : ℕ) (ha : (a : ℤ) < P.xi 0) :
    (numeratorOfProfile (fun m : ℕ => hk m) P).coeff a = cofacePK hk P a := by
  unfold numeratorOfProfile
  rw [numeratorOf_coeff, ite_eq_left (by have := span_betaDiagramOf P; omega),
    coframeOf_eq_uniPoly]
  unfold seriesOf
  rw [coeff_series_mul_uniPoly]
  have hvec : coframeVecOf (fun m : ℕ => hk m) (betaDiagramOf P) =
      -((jtK hk (properRows P) (properCols P))⁻¹ *ᵥ fun i => hk (properRows P i)) := by
    unfold coframeVecOf
    have e1 : properMatrixOf (fun m : ℕ => hk m) (betaDiagramOf P) =
        jtK hk (properRows P) (properCols P) := by
      ext i j
      change letterOf (fun m : ℕ => hk m) (P.xi i.succ - P.zeta j.castSucc) = hk _
      unfold letterOf
      by_cases h : P.xi i.succ - P.zeta j.castSucc < 0
      · simp [h, hneg _ h, jtK, properRows, properCols]
      · simp [h, jtK, properRows, properCols, max_eq_left (not_lt.mp h)]
    have e2 : topVecOf (fun m : ℕ => hk m) (betaDiagramOf P) = fun i => hk (properRows P i) := by
      funext i
      change letterOf (fun m : ℕ => hk m) (P.xi i.succ - P.zeta (Fin.last n)) = hk _
      rw [P.zeta_last, sub_zero]
      unfold letterOf
      by_cases h : P.xi i.succ < 0
      · simp [h, hneg _ h, properRows]
      · simp [h, properRows, max_eq_left (not_lt.mp h)]
    rw [e1, e2]
  have hlet : ∀ j : Fin n, letterOf (fun m : ℕ => hk m) ((a : ℤ) - colPos (betaDiagramOf P) j) =
      hk (a - properCols P j) := by
    intro j
    rw [colPos_betaDiagramOf]
    unfold letterOf
    by_cases h : (a : ℤ) - P.zeta j.castSucc < 0
    · simp [h, properCols, hneg _ h]
    · simp [h, properCols, max_eq_left (not_lt.mp h)]
  unfold cofacePK
  rw [hvec]
  simp only [hlet, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib, ← sub_eq_add_neg]
  congr 1
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

end PK

end SkewRibbonRecognition
