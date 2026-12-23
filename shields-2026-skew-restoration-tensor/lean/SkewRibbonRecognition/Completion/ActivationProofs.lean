-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/ActivationProofs.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/ActivationProofs.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/ActivationProofs.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.Activation

/-!
# The activation lemma with a shared upper overlap, and the quotient-rule lemma

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:activation` and `ph:ordinary-activation`
(`sec:comparison`, `app:physical`), and the step `c_L c_R = ∂_{h_w}(A/B) = 𝒲/B²` of the proof of
`ph:ordinary-activation`.

* `ActivationHyp'` is `ActivationHyp` together with the common upper overlap `ω.W = ω'.W` and the
  common attachment case.  This is what `rt:preprocessing` hands over: the end windows of `E` and
  `U` agree as cell sets, and the mark-locality lemma transfers the full upper mark with the same
  `W₋` and the same case (the displacement changing by the translation `τ` of content zero).  The
  identity `B 𝒢_Q = 𝒲 s_{Row₂ ∘_ω E} + (∂_{h_w} B) s_E²` of `ph:ordinary-activation` has `B`, `𝒲`
  and `∂_{h_w} B` computed from `W` alone, so it compares `E` and `U` only when they carry the same
  `W`.  `ActivationHyp` constrains two arbitrary legal marks of the same width, so
  `GlobalScalarComparison` is, as stated, a comparison over more pairs than the paper's argument
  covers; `GlobalScalarComparison'` is the one the argument proves.
* `phActivation_of_globalScalar'` proves `PhActivation'` from `GlobalScalarComparison'`.
* `PhActivation.toShared` and `GlobalScalarComparison.toShared` record that the shared-overlap
  forms are consequences of the original ones.
* `derivation_sq_mul_eq` is the quotient rule `B² ∂x = B ∂A - A ∂B` for `A = B x`, valid over any
  commutative ring with a derivation.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewRibbonRecognition.Comparison

/-- The matched narrow upper comparison with a common upper overlap and attachment case: the
output of the mark-locality transfer of `rt:preprocessing`. -/
def ActivationHyp' (L : LandingData) (ω ω' : MarkedInner) : Prop :=
  ActivationHyp L ω ω' ∧ ω.W = ω'.W ∧ ω.case = ω'.case

/-- **`ph:activation`** at a matched pair with a common upper overlap. -/
def PhActivation' : Prop :=
  ∀ (L : LandingData) (ω ω' : MarkedInner), ActivationHyp' L ω ω' → ActivationStatement L

/-- The comparison of the whole global contractions at a matched pair with a common upper
overlap. -/
def GlobalScalarComparison' : Prop :=
  ∀ (L : LandingData) (ω ω' : MarkedInner), ActivationHyp' L ω ω' →
    diagramGlobalScalar L.E L.Q = diagramGlobalScalar L.U L.Q

theorem GlobalScalarComparison.toShared (hG : GlobalScalarComparison) :
    GlobalScalarComparison' :=
  fun L ω ω' h => hG L ω ω' h.1

theorem PhActivation.toShared (h : PhActivation) : PhActivation' :=
  fun L ω ω' hh => h L ω ω' hh.1

theorem phActivation_of_globalScalar' (hG : GlobalScalarComparison') : PhActivation' :=
  fun L ω ω' h =>
    ⟨currentEq_of_globalScalar_eq L (hG L ω ω' h), activation_mates h.1⟩

/-- The quotient rule for a quotient that exists in the ring: if `A = B x`, then
`B² ∂x = B ∂A - A ∂B`.  With `x = A/B` the Schur complement this is `∂_{h_w}(A/B) = 𝒲/B²`,
`𝒲 = B ∂A - A ∂B`. -/
theorem derivation_sq_mul_eq {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (D : Derivation ℤ R M) {A B x : R} (h : A = B * x) :
    B ^ 2 • D x = B • D A - A • D B := by
  subst h
  rw [Derivation.leibniz]
  simp only [smul_add, smul_smul, sq]
  abel

end SkewRibbonRecognition
