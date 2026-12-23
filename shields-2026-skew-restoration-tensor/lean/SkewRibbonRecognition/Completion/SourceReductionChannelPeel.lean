-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/SourceReductionChannelPeel.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/SourceReductionChannelPeel.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/SourceReductionChannelPeel.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.SourceReductionChannelExpand

/-!
# The four channels with the port scalars peeled off

`shields-2026-skew-ribbon-recognition.tex`, proof of `rt:principal-star` ("All four channels and
the tail observation"): the main parts of the two record vectors carry the scalars
`onePortU σ₀⁻¹` and `onePortL ρ₀⁻¹` in front of the unit-selector vectors, and the native parts
carry `η det 𝖳`.  `e_globalScalar_peeled` restates `e_globalScalar_channels` with those scalars
explicit and the four bilinear forms taken against the scalar-free vectors.

Sorry-free.
-/

namespace SkewRibbonRecognition

open Matrix Finset SkewGluing SkewRibbonRecognition.Comparison

section channelPeel

variable {μ : MarkedInner} (hl : μ.IsLegal) (hc : μ.case = .a) {s t : ℤ} (hph : μ.IsPhases s t)
  (hW : μ.W.Nonempty) {V : Diagram} (hV : IsConnectedSkew V)

/-- Scalar-free main left vector. -/
noncomputable def eLm1 (y0 : Fin (betaX V).card) :
    Matrix Unit ((Fin (eIM μ V).card) ⊕ Fin (betaX V).card) (FractionRing Lambda) :=
  (Matrix.of fun (_ : Unit) (y : Fin (betaX V).card) =>
      if y = y0 then (1 : FractionRing Lambda) else 0) *
    adjugate (natT hΛ μ.period (cutBp μ) (cutBm μ) (cutCp μ t) (cutCm μ) (portXs V)
      (portYs V) s t) *
    ((natR hΛ (cutBp μ) (cutBm μ) (cutCp μ t) (cutCm μ) (portXs V))⁻¹ *
      borderV (natN hΛ μ.period (cutBp μ) (cutBm μ) (cutCp μ t) (cutCm μ) (span V) rfl
        (eCM_card hl hc hph hW V))
        (natP hΛ μ.period (cutCp μ t) (cutCm μ) (span V) (eCM_card hl hc hph hW V)
          (portXs V) s))

/-- Native left seed vector. -/
noncomputable def eLn (p : Fin (eIM μ V).card) :
    Matrix Unit ((Fin (eIM μ V).card) ⊕ Fin (betaX V).card) (FractionRing Lambda) :=
  rowSel (R := FractionRing Lambda) (n := Fin (betaX V).card) (Sum.inl p) *
    borderE (natN hΛ μ.period (cutBp μ) (cutBm μ) (cutCp μ t) (cutCm μ) (span V) rfl
      (eCM_card hl hc hph hW V)) (Fin (betaX V).card)

/-- Scalar-free main right vector. -/
noncomputable def eRm1 (x0 : Fin (betaX V).card) :
    Matrix ((Fin (eIM μ V).card) ⊕ Fin (betaX V).card) Unit (FractionRing Lambda) :=
  borderU (natN hΛ μ.period (cutBp μ) (cutBm μ) (cutCp μ t) (cutCm μ) (span V) rfl
        (eCM_card hl hc hph hW V))
      (natQ0 hΛ μ.period (cutBp μ) (cutBm μ) (span V) rfl (portYs V) t) *
    (natS hΛ (cutBp μ) (cutBm μ) (cutCp μ t) (cutCm μ) (portYs V))⁻¹ *
    (adjugate (natT hΛ μ.period (cutBp μ) (cutBm μ) (cutCp μ t) (cutCm μ) (portXs V)
      (portYs V) s t) *
      (Matrix.of fun (x : Fin (betaX V).card) (_ : Unit) =>
        if x = x0 then (1 : FractionRing Lambda) else 0))

/-- Native right seed vector. -/
noncomputable def eRn (q : Fin (eIM μ V).card) :
    Matrix ((Fin (eIM μ V).card) ⊕ Fin (betaX V).card) Unit (FractionRing Lambda) :=
  borderE (natN hΛ μ.period (cutBp μ) (cutBm μ) (cutCp μ t) (cutCm μ) (span V) rfl
      (eCM_card hl hc hph hW V)) (Fin (betaX V).card) *
    colSel (R := FractionRing Lambda) (n := Fin (betaX V).card) (Sum.inl q)

include hl hc hph hW hV

/-- **The four channels, scalars peeled.**  The global scalar is `K₀²` times the four bilinear
forms of the scalar-free vectors weighted by `cU = onePortU σ₀⁻¹`, `cL = onePortL ρ₀⁻¹` and
`e = η det 𝖳`. -/
theorem e_globalScalar_peeled (Q : ℤ)
    (y0 : Fin (betaX V).card) (hy0 : portYs V y0 = 0)
    (i0 : Fin (cutBp μ).card) (p : Fin (eIM μ V).card) (hp : (p : ℕ) = i0)
    (hflag : (eCM μ t V).orderEmbOfFin (eCM_card hl hc hph hW V) p = 0)
    (x0 : Fin (betaX V).card) (hx0 : portXs V x0 = span V)
    (q' : Fin (cutBp μ).card) (q : Fin (eIM μ V).card)
    (hq : (q : ℕ) = (chainUnion (nativeBlock μ.period (cutBp μ) (cutBm μ)) (2 * span V)).card + q')
    (hqflag : (eIM μ V).orderEmbOfFin rfl q = μ.period * (span V : ℤ) + μ.width)
    (ha : eRows (μ := μ) (s := s) V (Sum.inl q) = (cellProfile (μ.compose V)).2.xi 0)
    (hb : eCols (μ := μ) (s := s) (t := t) V hl hc hph hW (Sum.inl p) =
      (cellProfile (μ.compose V)).2.zeta (Fin.last _)) :
    algebraMap Lambda (FractionRing Lambda) (diagramGlobalScalar (μ.compose V) Q) =
      eK0 hl hc hph hW (V := V) ^ 2 *
        (((onePortU hΛ (ordinaryNativeData hl hc hph hW).hcp t i0 *
              (nativeSigma hΛ (cutBp μ) (cutBm μ) (cutCp μ t) (cutCm μ) 0)⁻¹) *
            (onePortL hΛ (ordinaryNativeData hl hc hph hW).hcp s q' *
              (nativeRho hΛ (cutBp μ) (cutBm μ) (cutCp μ t) (cutCm μ) (span V))⁻¹)) *
            (eLm1 hl hc hph hW (V := V) y0 * eRaised hl hc hph hW (V := V) Q *
              eRm1 hl hc hph hW (V := V) x0) () () +
          (onePortU hΛ (ordinaryNativeData hl hc hph hW).hcp t i0 *
              (nativeSigma hΛ (cutBp μ) (cutBm μ) (cutCp μ t) (cutCm μ) 0)⁻¹) *
            (eEta (μ := μ) (s := s) (t := t) * (natT hΛ μ.period (cutBp μ) (cutBm μ)
              (cutCp μ t) (cutCm μ) (portXs V) (portYs V) s t).det) *
            (eLm1 hl hc hph hW (V := V) y0 * eRaised hl hc hph hW (V := V) Q *
              eRn hl hc hph hW (V := V) q) () () +
          (onePortL hΛ (ordinaryNativeData hl hc hph hW).hcp s q' *
              (nativeRho hΛ (cutBp μ) (cutBm μ) (cutCp μ t) (cutCm μ) (span V))⁻¹) *
            (eEta (μ := μ) (s := s) (t := t) * (natT hΛ μ.period (cutBp μ) (cutBm μ)
              (cutCp μ t) (cutCm μ) (portXs V) (portYs V) s t).det) *
            (eLn hl hc hph hW (V := V) p * eRaised hl hc hph hW (V := V) Q *
              eRm1 hl hc hph hW (V := V) x0) () () +
          (eEta (μ := μ) (s := s) (t := t) * (natT hΛ μ.period (cutBp μ) (cutBm μ)
              (cutCp μ t) (cutCm μ) (portXs V) (portYs V) s t).det) ^ 2 *
            (eLn hl hc hph hW (V := V) p * eRaised hl hc hph hW (V := V) Q *
              eRn hl hc hph hW (V := V) q) () ()) := by
  rw [e_globalScalar_records hl hc hph hW hV Q y0 hy0 i0 p hp hflag x0 hx0 q' q hq hqflag ha hb]
  congr 1
  set cU := onePortU hΛ (ordinaryNativeData hl hc hph hW).hcp t i0 *
    (nativeSigma hΛ (cutBp μ) (cutBm μ) (cutCp μ t) (cutCm μ) 0)⁻¹
  set cL := onePortL hΛ (ordinaryNativeData hl hc hph hW).hcp s q' *
    (nativeRho hΛ (cutBp μ) (cutBm μ) (cutCp μ t) (cutCm μ) (span V))⁻¹
  set e := eEta (μ := μ) (s := s) (t := t) * (natT hΛ μ.period (cutBp μ) (cutBm μ)
    (cutCp μ t) (cutCm μ) (portXs V) (portYs V) s t).det
  have hL : ∀ i, eLeftVec hl hc hph hW y0 i0 p i = (cU • eLm1 hl hc hph hW (V := V) y0 + e • eLn hl hc hph hW (V := V) p) () i := by
    intro i
    have : (Matrix.of fun (_ : Unit) (y : Fin (betaX V).card) =>
        if y = y0 then cU else (0 : FractionRing Lambda)) =
        cU • (Matrix.of fun (_ : Unit) (y : Fin (betaX V).card) =>
        if y = y0 then (1 : FractionRing Lambda) else 0) := by
      ext _ y; by_cases h : y = y0 <;> simp [h]
    unfold eLeftVec eLm1 eLn
    rw [this]
    simp only [Matrix.smul_mul, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.add_apply]
    rfl
  have hR : ∀ j, eRightVec hl hc hph hW x0 q' q j = (cL • eRm1 hl hc hph hW (V := V) x0 + e • eRn hl hc hph hW (V := V) q) j () := by
    intro j
    have : (Matrix.of fun (x : Fin (betaX V).card) (_ : Unit) =>
        if x = x0 then cL else (0 : FractionRing Lambda)) =
        cL • (Matrix.of fun (x : Fin (betaX V).card) (_ : Unit) =>
        if x = x0 then (1 : FractionRing Lambda) else 0) := by
      ext x _; by_cases h : x = x0 <;> simp [h]
    unfold eRightVec eRm1 eRn
    rw [this]
    simp only [Matrix.mul_smul, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    rfl
  simp only [hL, hR]
  rw [sum_bilinear_four]
  simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul]
  ring

end channelPeel

end SkewRibbonRecognition
