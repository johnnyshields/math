/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonRecognition.Completion.SourceReductionSandwichE
import SkewRibbonRecognition.Completion.SourceReductionMaskSplit

/-!
# The mask on the bordered matrix

`shields-2026-skew-ribbon-recognition.tex` (proof of `rt:principal-star`, "The whole negative
mask"): "The remaining matrix is the full mask `(K_Q)_{ξ,ζ} = 1_{ξ-ζ<0} h_{Q+ξ-ζ}`, with its actual
raised units and negative zeros.  A tied raw letter occurs at every one of its actual positions."
The mask `labelMask ℓ ℓ' Q` of two labelings keeps the entries of `(h_{Q+ℓa-ℓ'b})` with a negative
difference of labels.  Its contraction `maskGlobal` on the profile is the sandwich of the mask on
the matrix of any labelings (`maskGlobal_eq_sandwich`), in particular on the bordered matrix of the
actual source (`e_maskGlobal_sandwich`), and, on a landing with equal global scalars, the mask
contractions of `E` and `U` agree (`maskGlobal_eq_of_landing`).

Sorry-free.
-/

namespace SkewRibbonRecognition

open Matrix Finset SkewGluing SkewRibbonRecognition.Comparison

section maskbordered

variable {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The mask of two labelings: the entries of `(h_{Q+ℓa-ℓ'b})` with `ℓ a - ℓ' b < 0`. -/
noncomputable def labelMask (ℓ ℓ' : ι → ℤ) (Q : ℤ) : Matrix ι ι Lambda :=
  Matrix.of fun a b => if ℓ a - ℓ' b < 0 then hh (Q + ℓ a - ℓ' b) else 0

/-- **The mask contraction as a sandwich of the matrix of two labelings.** -/
theorem maskGlobal_eq_sandwich (P : Profile n) (ℓ ℓ' : ι → ℤ) (hℓ : Function.Injective ℓ)
    (hℓ' : Function.Injective ℓ') (himg : Finset.univ.image ℓ = Finset.univ.image P.xi)
    (himg' : Finset.univ.image ℓ' = Finset.univ.image P.zeta) (Q : ℤ) (a b : ι)
    (ha : ℓ a = P.xi 0) (hb : ℓ' b = P.zeta (Fin.last n)) :
    maskGlobal P Q =
      (adjugate (Matrix.of fun a b : ι => hh (ℓ a - ℓ' b)) * labelMask ℓ ℓ' Q *
        adjugate (Matrix.of fun a b : ι => hh (ℓ a - ℓ' b))) b a := by
  obtain ⟨ρ, hρ⟩ := exists_equiv_of_labels P.xi P.xi_strictAnti.injective ℓ hℓ himg
  obtain ⟨γ, hγ⟩ := exists_equiv_of_labels P.zeta P.zeta_strictAnti.injective ℓ' hℓ' himg'
  have e1 : (Matrix.of fun a b : ι => hh (ℓ a - ℓ' b)) =
      (Comparison.jtMatrix P 0).submatrix ρ γ := by
    refine Matrix.ext fun a b => ?_; simp [Comparison.jtMatrix, hρ, hγ]
  have e2 : labelMask ℓ ℓ' Q = (maskMat P Q).submatrix ρ γ := by
    refine Matrix.ext fun a b => ?_; simp [labelMask, maskMat, hρ, hγ]
  rw [e1, e2, sandwich_submatrix]
  have h1 : γ b = Fin.last n := P.zeta_strictAnti.injective (by rw [hγ, hb])
  have h2 : ρ a = 0 := P.xi_strictAnti.injective (by rw [hρ, ha])
  rw [h1, h2]
  rfl

end maskbordered

section maskE

variable {μ : MarkedInner} (hl : μ.IsLegal) (hc : μ.case = .a) {s t : ℤ} (hph : μ.IsPhases s t)
  (hW : μ.W.Nonempty) {V : Diagram} (hV : IsConnectedSkew V)

/-- The mask on the bordered matrix of the actual source. -/
noncomputable def eMask (Q : ℤ) :
    Matrix ((Fin (eIM μ V).card) ⊕ Fin (betaX V).card)
      ((Fin (eIM μ V).card) ⊕ Fin (betaX V).card) (FractionRing Lambda) :=
  Matrix.of fun a b =>
    if eRows (μ := μ) (s := s) V a - eCols (μ := μ) (s := s) (t := t) V hl hc hph hW b < 0 then
      hΛ (Q + eRows (μ := μ) (s := s) V a -
        eCols (μ := μ) (s := s) (t := t) V hl hc hph hW b) else 0

include hl hc hph hW hV in
/-- **The mask contraction of the source is the sandwich of its bordered matrix.** -/
theorem e_maskGlobal_sandwich (Q : ℤ) (a b : (Fin (eIM μ V).card) ⊕ Fin (betaX V).card)
    (ha : eRows (μ := μ) (s := s) V a = (cellProfile (μ.compose V)).2.xi 0)
    (hb : eCols (μ := μ) (s := s) (t := t) V hl hc hph hW b =
      (cellProfile (μ.compose V)).2.zeta (Fin.last _)) :
    algebraMap Lambda (FractionRing Lambda) (maskGlobal (cellProfile (μ.compose V)).2 Q) =
      (adjugate (eBordered hl hc hph hW V) * eMask hl hc hph hW (V := V) Q *
        adjugate (eBordered hl hc hph hW V)) b a := by
  rw [maskGlobal_eq_sandwich (cellProfile (μ.compose V)).2
    (eRows (μ := μ) (s := s) V) (eCols (μ := μ) (s := s) (t := t) V hl hc hph hW)
    (eRows_injective hl hc hph hW hV) (eCols_injective hl hc hph hW hV)
    (eRows_image hl hc hph hW hV) (eCols_image hl hc hph hW hV) Q a b ha hb]
  set f := algebraMap Lambda (FractionRing Lambda)
  have hM : eBordered hl hc hph hW V =
      (Matrix.of fun a b => hh (eRows (μ := μ) (s := s) V a -
        eCols (μ := μ) (s := s) (t := t) V hl hc hph hW b)).map f := by
    rw [eBordered_eq_ofLabels hl hc hph hW]
    ext a b; simp [hΛ, f]
  have hK : eMask hl hc hph hW (V := V) Q =
      (labelMask (eRows (μ := μ) (s := s) V)
        (eCols (μ := μ) (s := s) (t := t) V hl hc hph hW) Q).map f := by
    ext a b
    simp only [eMask, labelMask, Matrix.of_apply, Matrix.map_apply]
    split_ifs <;> simp [hΛ, f]
  rw [hM, hK, ← RingHom.mapMatrix_apply, ← RingHom.map_adjugate, RingHom.mapMatrix_apply,
    ← Matrix.map_mul, ← Matrix.map_mul]
  rfl

include hl hc hph hW hV in
/-- **The mask contraction through the inverse of the bordered matrix.** -/
theorem e_maskGlobal_inv (hM : IsUnit (eBordered hl hc hph hW V).det) (Q : ℤ)
    (a b : (Fin (eIM μ V).card) ⊕ Fin (betaX V).card)
    (ha : eRows (μ := μ) (s := s) V a = (cellProfile (μ.compose V)).2.xi 0)
    (hb : eCols (μ := μ) (s := s) (t := t) V hl hc hph hW b =
      (cellProfile (μ.compose V)).2.zeta (Fin.last _)) :
    algebraMap Lambda (FractionRing Lambda) (maskGlobal (cellProfile (μ.compose V)).2 Q) =
      (eBordered hl hc hph hW V).det ^ 2 *
        ((eBordered hl hc hph hW V)⁻¹ * eMask hl hc hph hW (V := V) Q *
          (eBordered hl hc hph hW V)⁻¹) b a := by
  rw [e_maskGlobal_sandwich hl hc hph hW hV Q a b ha hb]
  have hadj : adjugate (eBordered hl hc hph hW V) =
      (eBordered hl hc hph hW V).det • (eBordered hl hc hph hW V)⁻¹ := by
    rw [Matrix.inv_def, smul_smul, Ring.mul_inverse_cancel _ hM, one_smul]
  rw [hadj]
  simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul]
  ring

end maskE

/-- **The mask contractions of the two sources of a landing agree** when their global scalars do. -/
theorem maskGlobal_eq_of_landing (L : LandingData)
    (hG : diagramGlobalScalar L.E L.Q = diagramGlobalScalar L.U L.Q) :
    maskGlobal (cellProfile L.E).2 L.Q = maskGlobal (cellProfile L.U).2 L.Q := by
  have hE : IsConnectedSkew L.E := L.legal.isConnectedSkew_compose L.connV
  have hU : IsConnectedSkew L.U := L.legal.isConnectedSkew_compose L.connV'
  have hs : cellSchur L.E = cellSchur L.U :=
    cellSchur_compose_eq L.legal L.connV L.connV' L.schur_eq
  rw [cellSchur_of_isConnectedSkew hE, cellSchur_of_isConnectedSkew hU] at hs
  have hspan : span L.E = span L.U := by
    unfold LandingData.E LandingData.U
    rw [← Nat.cast_inj (R := ℤ), MarkedInner.span_compose L.connV L.legal,
      MarkedInner.span_compose L.connV' L.legal, L.span_eq]
  have hS : (cellProfile L.E).2.xi 0 = (cellProfile L.U).2.xi 0 := by
    rw [← span_eq_xi_zero hE, ← span_eq_xi_zero hU, hspan]
  have := globalScalar_sub_eq _ _ hs hS L.Q
  unfold diagramGlobalScalar at hG
  linear_combination -this + hG

end SkewRibbonRecognition
