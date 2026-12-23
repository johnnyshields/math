-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/ActivationProofs5Ordinary.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/ActivationProofs5Ordinary.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/ActivationProofs5Ordinary.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.ActivationProofs4Source
import SkewRibbonRecognition.Completion.ActivationProofs

/-!
# The ordinary-case bridge to `GlobalScalarComparison'`

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:ordinary-activation` and
`ph:activation` (`app:physical`, `sec:comparison`).

The identity `B 𝒢_Q = 𝒲 s_{Row₂ ∘_ω E} + (∂_{h_w} B) s_E²` (`ordinaryActivation_proved`) has `B`,
`A`, `𝒲` and `∂_{h_w} B` computed from the finsets `B₊ = ordBp`, `C₊ = ordCp` and the phases
`(s, t)` alone.  At a matched pair with a common upper overlap and attachment case, and equal
mark lists, the two sides of the comparison therefore carry the same `B`, `𝒲`, `∂B`; the whole
parents agree by hypothesis and `s_E = s_U`, so `B 𝒢_Q(E) = B 𝒢_Q(U)`, and `B ≠ 0` (a unit sign
times a nonvanishing Jacobi-Trudi minor) cancels.

* `contactB_congr`, `markA_congr` : the contact minor and the mark determinant depend on the
  finsets only.
* `contactB_ne_zero` : `B ≠ 0` for an ordinary case-(a) finer.
* `globalScalar_eq_of_ordinary` : the ordinary-case `GlobalScalarComparison'`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewRibbonRecognition.Comparison

section Congr

variable {S S' T T' : Finset ℤ} {s t : ℤ}

theorem contactB_congr (hS : S = S') (hT : T = T') :
    contactB hh (decList S S.card) (decList T S.card) s t =
      contactB hh (decList S' S'.card) (decList T' S'.card) s t := by
  subst hS hT; rfl

theorem markA_congr (hS : S = S') (hT : T = T') :
    markA hh (decList S S.card) (decList T S.card) s t =
      markA hh (decList S' S'.card) (decList T' S'.card) s t := by
  subst hS hT; rfl

end Congr

section Ne

variable {μ : MarkedInner} {s t : ℤ}
variable (hμ : μ.IsLegal) (hW : μ.W.Nonempty) (hca : μ.case = .a) (hph : μ.IsPhases s t)
include hμ hW hca hph

/-- **The contact minor `B` of an ordinary case-(a) finer does not vanish.** -/
theorem contactB_ne_zero : contactB hh (srcB μ) (srcC μ t) s t ≠ 0 := by
  classical
  set φ := algebraMap Lambda (FractionRing Lambda) with hφdef
  have hφ : Function.Injective φ := IsFractionRing.injective _ _
  have hl : ∀ k, SkewCoframeRigidity.Coframe.letterOf Endpoints.fracLetters k = φ (hh k) :=
    fun k => by
    simp only [SkewCoframeRigidity.Coframe.letterOf, Endpoints.fracLetters,
      Comparison.lambdaLetters, SkewGluing.hh, hφdef]
    split_ifs <;> simp
  obtain ⟨uA, uB, -⟩ := ordBlocks_isUnit hμ hW hca hph
  have hH : φ (Matrix.of fun i j => hh (srcB μ i - srcC μ t j)).det ≠ 0 := by
    have e : φ.mapMatrix (Matrix.of fun i j => hh (srcB μ i - srcC μ t j)) =
        valA Endpoints.fracLetters (tcRow μ s) (tcCol μ t) := by
      ext i j
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, ← hl]
      rfl
    rw [RingHom.map_det, e]
    exact uA.ne_zero
  have hdet : (Matrix.of fun i j => hh (srcB μ i - srcC μ t j)).det ≠ 0 :=
    fun h => hH (by rw [h, map_zero])
  have hsign : (actMarkSign (srcB μ) (srcC μ t) s t : Lambda) ≠ 0 := by
    unfold actMarkSign
    simp
  unfold contactB
  exact mul_ne_zero hsign hdet

end Ne

section Bridge

variable {L : LandingData} {ω ω' : MarkedInner} {s t : ℤ}

/-- **The ordinary-case `GlobalScalarComparison'`.**  At a matched pair with a common upper overlap
and case (a), with the same phases `(s, t)` and the same mark lists `B₊`, `C₊`, the global
contractions of the two sources agree. -/
theorem globalScalar_eq_of_ordinary (h : ActivationHyp' L ω ω') (hW : ω.W.Nonempty)
    (hca : ω.case = .a) (hph : ω.IsPhases s t) (hph' : ω'.IsPhases s t)
    (hB : ordBp ω = ordBp ω') (hC : ordCp ω t = ordCp ω' t) :
    diagramGlobalScalar L.E L.Q = diagramGlobalScalar L.U L.Q := by
  obtain ⟨⟨hl, hl', hE, hU, hw, hw', hpar, -⟩, hWW, hcc⟩ := h
  have hW' : ω'.W.Nonempty := hWW ▸ hW
  have hca' : ω'.case = .a := hcc ▸ hca
  have hspan : span L.E = span L.U := by
    unfold LandingData.E LandingData.U
    rw [← Nat.cast_inj (R := ℤ), MarkedInner.span_compose L.connV L.legal,
      MarkedInner.span_compose L.connV' L.legal, L.span_eq]
  have e1 := ordinaryActivation_proved hl hW hca hph
  have e2 := ordinaryActivation_proved hl' hW' hca' hph'
  have hG1 : diagramGlobalScalar ω.E ((span ω.E : ℤ) - ω.width) = diagramGlobalScalar L.E L.Q := by
    unfold LandingData.Q LandingData.S; rw [hE, hw]
  have hG2 : diagramGlobalScalar ω'.E ((span ω'.E : ℤ) - ω'.width) =
      diagramGlobalScalar L.U L.Q := by
    unfold LandingData.Q LandingData.S; rw [hU, hw', ← hspan]
  rw [hG1] at e1
  rw [hG2] at e2
  have hBe : contactB hh (srcB ω) (srcC ω t) s t = contactB hh (srcB ω') (srcC ω' t) s t :=
    contactB_congr hB hC
  have hAe : markA hh (srcB ω) (srcC ω t) s t = markA hh (srcB ω') (srcC ω' t) s t :=
    markA_congr hB hC
  have hwe : ω.width = ω'.width := hw.trans hw'.symm
  have hk : ∀ (p : 0 < ω.width) (p' : 0 < ω'.width),
      dhZ (⟨ω'.width, p'⟩ : ℕ+) = dhZ (⟨ω.width, p⟩ : ℕ+) := fun p p' => by
    rw [show (⟨ω'.width, p'⟩ : ℕ+) = ⟨ω.width, p⟩ from Subtype.ext hwe.symm]
  have hs : cellSchur L.E = cellSchur L.U :=
    cellSchur_compose_eq L.legal L.connV L.connV' L.schur_eq
  have hpos : 0 < ω.width := by
    have := (ordWords hl hW hca hph).2.2.2.2.1; omega
  have hpos' : 0 < ω'.width := by
    have := (ordWords hl' hW' hca' hph').2.2.2.2.1; omega
  have hs1 : cellSchur ω.E = cellSchur L.E := by rw [hE]
  have hs2 : cellSchur ω'.E = cellSchur L.U := by rw [hU]
  rw [hs1] at e1
  rw [hs2, ← hs, ← hpar, ← hBe, ← hAe, hk hpos hpos'] at e2
  have hne := contactB_ne_zero hl hW hca hph
  exact mul_left_cancel₀ hne (e1.trans e2.symm)

end Bridge

end SkewRibbonRecognition
