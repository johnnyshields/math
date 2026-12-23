/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonRecognition.Completion.LandingAssembly
import SkewRibbonRecognition.Completion.MatchedUpper

/-!
# The recognition assembly over the matched preprocessing

A parallel entry point to `recognition_of_landing_ribbon` that keeps the matched upper pair of
`rt:preprocessing`: the landing handed to the two finite comparisons carries `MatchedUpper L`, so
`ActivationStatement L` (`activationStatement_of_matched`) is available to them.  The existing
statements are untouched.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing

/-- `LandingReduction` with the matched upper pair kept. -/
def LandingReductionM : Prop :=
  ∀ (n : ℕ) (F H : Diagram) (χ ψ : Chart), OriginalCharts n F H χ ψ → χ.period = ψ.period →
    RibbonWidth χ ψ → ¬ LiteralInner χ ψ → ¬ DominoCase F χ →
    MainFiber H χ ∨ ∃ L : Comparison.LandingData, ¬ LineInner L.μ ∧ LandsOn χ ψ L ∧
      L.E.card < n ∧ MatchedUpper L

theorem landingReductionM_of (h1 : LowerLanding) (h2 : MatchedPreprocessing) :
    LandingReductionM := by
  intro n F H χ ψ h hp hrw _ _
  rcases h1 n F H χ ψ h hp hrw with hf | ⟨⟨C⟩⟩
  · exact Or.inl hf
  · rcases h2 n F H χ ψ h hp hrw C with hf | ⟨L, _, hl, hon, hc, hm⟩
    · exact Or.inl hf
    · exact Or.inr ⟨L, hl, hon, hc, hm⟩

/-- The ordinary/empty finite comparison with the matched pair in context. -/
def OrdinaryEmptyBranchM : Prop :=
  ∀ (n : ℕ) (F H : Diagram) (χ ψ : Chart), OriginalCharts n F H χ ψ → χ.period = ψ.period →
    RibbonWidth χ ψ → ∀ L : Comparison.LandingData, ¬ LineInner L.μ → LandsOn χ ψ L →
      L.E.card < n → MatchedUpper L → ¬ L.μ.case.IsMixed → MainFiber H χ

/-- The mixed finite comparison with the matched pair in context. -/
def MixedBranchM : Prop :=
  ∀ (n : ℕ) (F H : Diagram) (χ ψ : Chart), OriginalCharts n F H χ ψ → χ.period = ψ.period →
    RibbonWidth χ ψ → ∀ L : Comparison.LandingData, ¬ LineInner L.μ → LandsOn χ ψ L →
      L.E.card < n → MatchedUpper L → L.μ.case.IsMixed → MainFiber H χ

theorem nonliteral_of_landingM (hr : RibbonInheritance) (hl : LandingReductionM)
    (ho : OrdinaryEmptyBranchM) (hm : MixedBranchM) : NonliteralBranch := by
  intro n F H χ ψ h hp hlit hdom
  have hrw := hr n F H χ ψ h hp
  rcases hl n F H χ ψ h hp hrw hlit hdom with hf | ⟨L, hline, hon, hcard, hmu⟩
  · exact hf
  · by_cases hmix : L.μ.case.IsMixed
    · exact hm n F H χ ψ h hp hrw L hline hon hcard hmu hmix
    · exact ho n F H χ ψ h hp hrw L hline hon hcard hmu hmix

/-- **`thm:recognition` over the matched preprocessing.** -/
theorem recognition_of_landing_ribbon_matched (hp : PeriodRigidity) (h2 : MatchedPreprocessing)
    (ho : OrdinaryEmptyBranchM) (hm : MixedBranchM) : Recognition :=
  recognition_of_branches hp literalBranch dominoProbeLarge dominoProbeSmall
    (nonliteral_of_landingM ribbonInheritance (landingReductionM_of lowerLanding h2) ho hm)

end SkewRibbonRecognition
