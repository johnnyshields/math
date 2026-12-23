/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewCoframeRigidity.OneOneSplice.ProductFormula
import SkewCoframeRigidity.OneOneSplice.Transfer
import SkewCoframeRigidity.FixedCap.BlockId

/-!
# The coframe observation of a literal `11`-cap

Formalizes `shields-2026-skew-coframe-rigidity.tex`, «Two caps at a literal `11`-splice»
(`sc:11-observations`, in the proof of `sc:11-two-cap`).  For a connected normalized `B` of span
`a`, a diagram `B'` with top row `a` and a literal right `11`-cap `K` at `a`, equality
`s_{K ⋆ B} = s_{K ⋆ B'}` of the physical splice functions gives that `B'` is connected and
normalized with the same proper determinant (`equal_data_of_splice_eq`) and the linear
observation `[z^e] H W_K (G_B - G_{B'}) = 0` over the raw field of the coherent letters: the
common nonzero determinants and signs of `sc:11-product` cancel.  Sorry-free.
-/

namespace SkewCoframeRigidity.OneOneSplice

open SkewCofactorIndependence SkewCoframeRigidity SkewCoframeRigidity.Coframe
  SkewCoframeRigidity.FixedCap Polynomial
open scoped Polynomial

variable {a k n : ℕ}

/-- **Equal splice functions at one cap determine the data of the second diagram**: if `B` is
connected and normalized and `s_{K ⋆ B} = s_{K ⋆ B'}`, then `B'` is connected and normalized, and
`B`, `B'` have the same proper determinant.  Connectedness and the span of `K ⋆ B'` are those of
`K ⋆ B` (equal functions of connected diagrams), and the signed proper corner of `K ⋆ B` is
`(-1)^{n+k} det T_K det T_B` (`properDet_splice`). -/
theorem equal_data_of_splice_eq (K : RightCap a k) {B B' : BetaDiagram (n + 1)}
    (hB : B.row 0 = a) (hB' : B'.row 0 = a) (hBn : IsNorm B) (hBc : B.Connected)
    (h : (splice K B hB).schur = (splice K B' hB').schur) :
    B'.Connected ∧ IsNorm B' ∧ B.cornerPolynomial = B'.cornerPolynomial := by
  have hDc := splice_connected K hB hBc
  have hEc : (splice K B' hB').Connected :=
    (splice K B hB).connected_of_schur_eq (splice K B' hB') hDc h
  have hB'c : B'.Connected := by
    refine ⟨by omega, fun i hi => ?_⟩
    have hi' := i.isLt
    have := hEc.2 ⟨k + i.val, by omega⟩ (by simp only; omega)
    rw [splice_col_B K hB' _ (by simp only; omega),
      splice_row_B K hB' _ (by simp only; omega)] at this
    have e1 : (⟨(⟨k + i.val, by omega⟩ : Fin (k + n + 1)).val - k, by simp only; omega⟩ : Fin (n + 1)) =
        i :=
      Fin.ext (by simp only; omega)
    have e2 : (⟨(⟨k + i.val, by omega⟩ : Fin (k + n + 1)).val + 1 - k, by simp only; omega⟩ :
        Fin (n + 1)) = ⟨i.val + 1, hi⟩ := Fin.ext (by simp only; omega)
    simp only [] at this
    rwa [e1, e2] at this
  have hlab := largestLabel_eq_of_schur_eq hDc hEc h
  have hn := splice_norm K hB hBn
  have hB'n : IsNorm B' := by
    unfold BetaDiagram.largestLabel at hlab
    rw [splice_row_zero K hB, splice_row_zero K hB', hn] at hlab
    have e : (splice K B' hB').col (Fin.last (k + n)) = B'.col (Fin.last n) := by
      change spliceCol K B' _ = _
      rw [spliceCol_bot K B' _ (by simp only [Fin.val_last]; omega)]
      exact congrArg B'.col (Fin.ext (by simp only [Fin.val_last]; omega))
    rw [e] at hlab
    show B'.col (Fin.last n) = 0
    omega
  refine ⟨hB'c, hB'n, ?_⟩
  obtain ⟨-, hcorner, -⟩ := coequal_data hDc h
  have hcor := congrArg (algebraMap CohRing CohField) hcorner
  rw [algebraMap_cohCorner, algebraMap_cohCorner] at hcor
  simp only [cornerOf, properDet_splice] at hcor
  have hK : ((-1 : CohField) ^ (k + n) * (properMatrixOf cohLetters K.diagram).det) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) K.properDet_diagram_ne_zero
  have hdet : (properMatrixOf cohLetters B).det = (properMatrixOf cohLetters B').det := by
    have : ((-1 : CohField) ^ (k + n) * (properMatrixOf cohLetters K.diagram).det) *
        (properMatrixOf cohLetters B).det =
        ((-1 : CohField) ^ (k + n) * (properMatrixOf cohLetters K.diagram).det) *
        (properMatrixOf cohLetters B').det := by
      linear_combination hcor
    exact mul_left_cancel₀ hK this
  rw [properMatrix_cohLetters, properMatrix_cohLetters, ← RingHom.map_det, ← RingHom.map_det] at hdet
  have hX := IsFractionRing.injective CohRing CohField hdet
  have hP := congrArg physSpec hX
  rw [physSpec_properDet, physSpec_properDet] at hP
  exact physInclude_injective hP

/-- **The observation of a literal `11`-cap** (`sc:11-observations`): equal physical splice
functions, with equal proper determinants, give `[z^e] H W_K (G_B - G_{B'}) = 0`. -/
theorem observation_of_schur_eq (K : RightCap a k) {B B' : BetaDiagram (n + 1)}
    (hB : B.row 0 = a) (hB' : B'.row 0 = a) (hBn : IsNorm B) (hBc : B.Connected)
    (h : (splice K B hB).schur = (splice K B' hB').schur) :
    PowerSeries.coeff K.terminal.toNat (letterSeries *
      ((K.W * (coframe B - coframe B') : CohField[X]) : PowerSeries CohField)) = 0 := by
  obtain ⟨hB'c, hB'n, hdet⟩ := equal_data_of_splice_eq K hB hB' hBn hBc h
  have hS := cohSchur_eq_of_schur_eq h
  have hS' : schurOf cohLetters (splice K B hB) = schurOf cohLetters (splice K B' hB') := by
    rw [← algebraMap_cohSchur, ← algebraMap_cohSchur, hS]
  rw [schurOf_splice_coh hB hBn hBc, schurOf_splice_coh hB' hB'n hB'c] at hS'
  have hcc : cornerOf cohLetters B = cornerOf cohLetters B' := by
    rw [cornerOf_cohLetters, cornerOf_cohLetters]
    congr 1
    apply cohCorner_eq_of_corner_eq
    unfold BetaDiagram.cornerCoefficient
    rw [hdet]
  rw [← hcc] at hS'
  have hne : cornerOf cohLetters K.diagram * cornerOf cohLetters B ≠ 0 :=
    mul_ne_zero K.cornerOf_diagram_ne_zero (cornerOf_cohLetters_ne_zero hBc)
  have := mul_left_cancel₀ hne hS'
  rw [mul_sub, Polynomial.coe_sub, mul_sub, map_sub, sub_eq_zero]
  exact this

end SkewCoframeRigidity.OneOneSplice
