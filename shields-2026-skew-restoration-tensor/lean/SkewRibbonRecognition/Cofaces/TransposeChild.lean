-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/TransposeChild.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/TransposeChild.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/TransposeChild.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.TransposeProfile
import SkewRibbonRecognition.Cofaces.ChildEquality
import SkewRibbonRecognition.Cofaces.CofaceP

/-!
# The antitranspose of an inserted-row child

Formalizes `shields-2026-skew-ribbon-recognition.tex`, appendix "Cofaces, two-copy identities, and
native residues" (`app:cofaces`, `ph:transpose`): the `P`-child comparison of a diagram `J`
transports to a `G`-child comparison on the antitransposed whole diagram.

The coefficients `cofaceG`, `cofaceP` of `ph:coface-data` are the coefficients of the right coframe
and the numerator over the letters of `Λ` (`coeff_rightCoframe_properCol`,
`coeff_numerator_cofaceP`).  `transpose_coframes` then reads `G†_a = (-1)^a ι(P_a)`, and the closed
forms of `ph:coface-data` for the two sides, a signed quotient of a connected child over its
retained blocks, are compared by connected primality (`child_equality_signed`): the deleted-column
child of `J†` has the function of the antitranspose of the inserted-row child of `J`, and the same
holds for the retained blocks (`transpose_child`).

Sorry-free.
-/

namespace SkewRibbonRecognition

open PowerSeries SkewGluing SkewRibbonRecognition.Comparison SkewRibbonRecognition.Endpoints
  SkewCoframeRigidity
  SkewCofactorIndependence SkewCoframeRigidity.Coframe Matrix

section Links

variable {n : ℕ} (P : Profile n)

theorem properMatrix_frac_eq :
    properMatrixOf fracLetters (betaDiagramOf P) = jtF (properRows P) (properCols P) := by
  ext i j
  change letterOf fracLetters (P.xi i.succ - P.zeta j.castSucc) =
    algebraMap Lambda (FractionRing Lambda) (hh (P.xi i.succ - P.zeta j.castSucc))
  unfold letterOf hh fracLetters lambdaLetters
  by_cases h : P.xi i.succ - P.zeta j.castSucc < 0 <;> simp [h]

theorem topVec_frac_eq :
    topVecOf fracLetters (betaDiagramOf P) = zeroCol (properRows P) := by
  funext i
  change letterOf fracLetters (P.xi i.succ - P.zeta (Fin.last n)) =
    algebraMap Lambda (FractionRing Lambda) (hh (P.xi i.succ))
  rw [P.zeta_last, sub_zero]
  unfold letterOf hh fracLetters lambdaLetters
  by_cases h : P.xi i.succ < 0 <;> simp [h]

/-- **`G_j` is the coefficient of the right coframe.** -/
theorem coeff_rightCoframe_properCol (j : Fin n) :
    (rightCoframe fracLetters P).coeff (properCols P j).toNat = cofaceG P j := by
  have hpos : ∀ j : Fin n, 0 < colPos (betaDiagramOf P) j := fun j => colPos_pos _ j
  have hinj : Function.Injective (colPos (betaDiagramOf P)) := fun a b h => by
    have := colPos_betaDiagramOf P a
    have := colPos_betaDiagramOf P b
    exact Fin.castSucc_injective _ (P.zeta_strictAnti.injective (by omega))
  have hcp : (colPos (betaDiagramOf P) j) = (properCols P j).toNat := by
    have := colPos_betaDiagramOf P j
    have := properCols_pos P j
    simp only [properCols] at *
    omega
  unfold rightCoframe
  rw [coframeOf_eq_uniPoly, ← hcp, uniPoly_coeff_apply _ _ hinj hpos]
  unfold coframeVecOf cofaceG
  rw [properMatrix_frac_eq, topVec_frac_eq]
  rfl

/-- **`P_a` is a coefficient of the numerator.** -/
theorem coeff_numerator_cofaceP (a : ℕ) (ha : (a : ℤ) < P.xi 0) :
    (numeratorOfProfile fracLetters P).coeff a = cofaceP P a := by
  unfold numeratorOfProfile
  rw [numeratorOf_coeff, ite_eq_left (by have := span_betaDiagramOf P; omega),
    coframeOf_eq_uniPoly]
  unfold seriesOf
  rw [coeff_series_mul_uniPoly]
  have hvec : coframeVecOf fracLetters (betaDiagramOf P) =
      -((jtF (properRows P) (properCols P))⁻¹ *ᵥ zeroCol (properRows P)) := by
    unfold coframeVecOf
    rw [properMatrix_frac_eq, topVec_frac_eq]
  have hlet : ∀ j : Fin n, letterOf fracLetters ((a : ℤ) - colPos (betaDiagramOf P) j) =
      algebraMap Lambda (FractionRing Lambda) (hh (a - properCols P j)) := by
    intro j
    rw [colPos_betaDiagramOf]
    unfold letterOf hh fracLetters lambdaLetters
    by_cases h : (a : ℤ) - P.zeta j.castSucc < 0 <;> simp [h, properCols]
  unfold cofaceP rowVecF
  rw [hvec, dotProduct]
  simp only [hlet, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib, ← sub_eq_add_neg]
  congr 1
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

end Links

section Child

theorem edgeComponents_antitranspose (D : Diagram) :
    edgeComponents (antitranspose D) = (edgeComponents D).image antitranspose := by
  rw [antitranspose_eq_rotate_transpose, edgeComponents_rotate, edgeComponents_transpose,
    Finset.image_image]
  refine Finset.image_congr fun C _ => ?_
  simp only [Function.comp_apply, antitranspose_eq_rotate_transpose]

/-- **`ph:transpose`, the inserted-row child.**  Let `J` be a connected diagram and `a` a value
strictly between `0` and the span of `J` that is not a row of `J`.  The inserted-row child `S` of
`P_a` over its retained blocks `D` (`coface_P_actual`), and the deleted-column child `S'` of the
coordinate `G†_a` of `J† = antitranspose J` over its retained blocks `D'` (`coface_G_actual`),
satisfy `s_{S'} = s_{antitranspose S}` and `s_{D'} = s_{antitranspose D}`: the `P`-child comparison
of `J` is the `G`-child comparison of `J†`, with strictly smaller area on both sides, and the signs
`(-1)^f = (-1)^{a+e}` agree. -/
theorem transpose_child {J : Diagram} (hJ : IsConnectedSkew J) {a : ℕ} (ha0 : 0 < a)
    (haN : (a : ℤ) < SkewGluing.span J) (hne : (a : ℤ) ∉ betaX J) :
    ∃ (m m' : ℕ) (S : Profile m) (S' : Profile m') (D D' : Diagram) (e f : ℕ)
      (jt : Fin (cellProfile (antitranspose J)).1),
      properCols (cellProfile (antitranspose J)).2 jt = a ∧
      IsConnectedSkew S.cells ∧ IsConnectedSkew S'.cells ∧ IsSkew D ∧ IsSkew D' ∧
      S.cells.card < (cellProfile J).2.cells.card ∧
      S'.cells.card < (cellProfile (antitranspose J)).2.cells.card ∧
      (∀ C ∈ edgeComponents D, span C < span S.cells) ∧
      (∀ C ∈ edgeComponents D', span C < span S'.cells) ∧
      cofaceP (cellProfile J).2 a = (-1) ^ e *
        algebraMap Lambda (FractionRing Lambda) (cellSchur S.cells) /
          algebraMap Lambda (FractionRing Lambda) (cellSchur D) ∧
      cofaceG (cellProfile (antitranspose J)).2 jt = (-1) ^ f *
        algebraMap Lambda (FractionRing Lambda) (cellSchur S'.cells) /
          algebraMap Lambda (FractionRing Lambda) (cellSchur D') ∧
      cellSchur S'.cells = cellSchur (antitranspose S.cells) ∧
      cellSchur D' = cellSchur (antitranspose D) ∧ (-1 : ℚ) ^ f = (-1) ^ (a + e) := by
  classical
  have hJ' := isConnectedSkew_antitranspose hJ
  have hsp := span_eq_xi_zero hJ
  have hne' : ∀ i, (cellProfile J).2.xi i ≠ (a : ℤ) := fun i hi =>
    hne (Endpoints.mem_betaX_iff.mpr ⟨i, hi⟩)
  have haN' : (a : ℤ) < (cellProfile J).2.xi 0 := by rw [← hsp]; exact haN
  obtain ⟨m, S, D, hS, hcard, hDspan, hD, hP⟩ :=
    coface_P_actual (cellProfile J).2 a (by exact_mod_cast ha0) hne' haN'
  -- the column of `J†`
  have hY : (a : ℤ) ∈ betaY (antitranspose J) :=
    (betaY_antitranspose_iff hJ (by exact_mod_cast ha0) haN).mpr hne
  obtain ⟨j0, hj0⟩ := Endpoints.mem_betaY_iff.mp hY
  have hjl : j0 ≠ Fin.last _ := by
    rintro rfl
    rw [Profile.zeta_last] at hj0
    omega
  obtain ⟨jt, rfl⟩ := Fin.exists_castSucc_eq.mpr hjl
  have hjt : properCols (cellProfile (antitranspose J)).2 jt = a := hj0
  obtain ⟨m', S', D', hS', hcard', hD'span, hD', hG⟩ :=
    coface_G_actual (cellProfile (antitranspose J)).2 jt
  -- the coefficient relation
  have hlink : cofaceG (cellProfile (antitranspose J)).2 jt =
      (-1) ^ a * lambdaInvol (cofaceP (cellProfile J).2 a) := by
    rw [← coeff_rightCoframe_properCol, hjt, Int.toNat_natCast,
      (transpose_coeff hJ).1 a, coeff_numerator_cofaceP _ a haN']
  set φ := algebraMap Lambda (FractionRing Lambda) with hφ
  generalize (Finset.univ.filter fun i : Fin (cellProfile J).1 =>
    properRows (cellProfile J).2 i < a).card = e at hP
  have hBspan : ∀ C ∈ edgeComponents (antitranspose D), span C < span (antitranspose S.cells) := by
    intro C hC
    rw [edgeComponents_antitranspose] at hC
    obtain ⟨C0, hC0, rfl⟩ := Finset.mem_image.mp hC
    rw [span_antitranspose, span_antitranspose]
    exact hDspan C0 hC0
  have hkey : (-1 : FractionRing Lambda) ^ ((cellProfile (antitranspose J)).1 - jt.val) *
        φ (cellSchur S'.cells) / φ (cellSchur D') =
      ((1 : ℚ) : FractionRing Lambda) * ((-1) ^ (a + e) * φ (cellSchur (antitranspose S.cells)) /
        φ (cellSchur (antitranspose D))) := by
    rw [← hG, hlink, hP, cellSchur_antitranspose, cellSchur_antitranspose]
    simp only [map_mul, map_div₀, map_pow, map_neg, map_one, lambdaInvol_algebraMap, hφ]
    push_cast
    rw [pow_add]
    ring
  obtain ⟨h1, h2, h3⟩ := child_equality_signed hS' (isConnectedSkew_antitranspose hS) hD'
    (isSkew_antitranspose hD) hD'span hBspan _ _ hkey
  refine ⟨m, m', S, S', D, D', e, (cellProfile (antitranspose J)).1 - jt.val, jt, hjt, hS, hS',
    hD, hD', hcard, hcard', hDspan, hD'span, hP, hG, h1, h2, ?_⟩
  have hsq : ∀ k : ℕ, ((-1 : ℚ) ^ k) * (-1) ^ k = 1 := fun k => by
    rw [← mul_pow]; simp
  have h3' : (-1 : ℚ) ^ ((cellProfile (antitranspose J)).1 - jt.val) * (-1) ^ (a + e) = 1 := by
    rw [← pow_add]; exact h3.symm
  calc (-1 : ℚ) ^ ((cellProfile (antitranspose J)).1 - jt.val)
      = (-1) ^ ((cellProfile (antitranspose J)).1 - jt.val) *
          ((-1) ^ (a + e) * (-1) ^ (a + e)) := by
        rw [hsq, mul_one]
    _ = (-1) ^ (a + e) := by rw [← mul_assoc, h3', one_mul]

end Child

end SkewRibbonRecognition
