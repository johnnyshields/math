/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonRecognition.Children.MateLanding
import SkewRibbonRecognition.Children.MixedFirstProducts

/-!
# Mixed first products in the original own fields

Formalizes the complete mixed child products in `ph:first-response`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing Comparison

/-- The full signed first-response child products for every active pair read in one own field. -/
def MixedFirstProductsInField (L : LandingData) : Prop :=
  ∀ {s t : ℕ}, L.μ.IsPhases (s : ℤ) (t : ℤ) → ∀ (σ : Fin (landingRows L).card),
    listOf (landingColsMix L s t) (landingRows L).card σ = s →
    ∀ j k : OutsideG L.μ.E L.μ.width,
    firstMatrix (landingPC L) (landingGC L) (landingF₁ L s t σ) (.inr j) (.inr k) ≠ 0 →
      let ε : ℤ := (L.μ.width : ℤ) - s - t
      HalfTurnPair L ∧ j.val + k.val = L.μ.period + s + t + L.δ ∧
        (L.δ < 0 → PrivateMixed L.μ L.δ j.val k.val) ∧
        ∃ c : ℚ,
          mixedEta L.μ s t * mixedQ L.μ.E (k.val + ε) =
            (c : FractionRing Lambda) * mixedG L.μ.E k.val / mixedGt L.μ.E t ∧
          mixedEta L.μ s t * mixedQ L.μ.E (j.val + ε) =
            ((-c : ℚ) : FractionRing Lambda) * mixedG L.μ.E j.val / mixedGt L.μ.E t ∧
          MixedRowChildProducts L.μ k.val (k.val + ε) c ∧
          MixedRowChildProducts L.μ j.val (j.val + ε) (-c)

/-- The mixed part of `ph:first-response` retains both original own fields, applying the physical
product calculation separately with each field's own matrix and active entries. -/
theorem mixed_active_child_products_both_fields {n : ℕ} {F H : Diagram} {χ ψ : Chart} {L : LandingData}
    (hb : BranchCtx n F H χ ψ L) (hcur : CurrentEq L) (hc : L.μ.case = .d) :
    MixedFirstProductsInField L ∧
      ∃ L' : LandingData, L'.μ = L.μ ∧ L'.V = L.V' ∧ L'.V' = L.V ∧ L'.w = L.w ∧
        L'.E = L.U ∧ L'.U = L.E ∧ CurrentEq L' ∧ MixedFirstProductsInField L' := by
  refine ⟨fun hp σ hσ j k hne => mixed_active_child_products_of_current hb hcur hc hp σ hσ j k hne, ?_⟩
  obtain ⟨L', hμ, hV, hV', hw, hE, hU, hcur', _, hb'⟩ := mate_landing_of_current hb hcur
  exact ⟨L', hμ, hV, hV', hw, hE, hU, hcur', fun hp σ hσ j k hne =>
    mixed_active_child_products_of_current hb' hcur' (hμ ▸ hc) hp σ hσ j k hne⟩

end SkewRibbonRecognition
