/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonRecognition.Children.MixedTwoCopyChildrenCurrent
import SkewRibbonRecognition.Children.MateLanding

/-!
# The complete mixed two-copy comparison in the original own fields

Formalizes `ph:two-copy-equation` in `shields-2026-skew-ribbon-recognition.tex`.
Both source presentations are rebuilt before evaluating the two response rows.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing Comparison SkewRibbonPeriod

/-- The paired physical equations with their actual second responses and both zero-row child
consequences, computed separately in the supplied own field. -/
def MixedTwoCopyInField (L : LandingData) (n : ℕ) : Prop :=
  ∀ {s t : ℕ}, L.μ.IsPhases (s : ℤ) (t : ℤ) → ∀ (σ : Fin (landingRows L).card),
    listOf (landingColsMix L s t) (landingRows L).card σ = s →
    ∀ (j k : OutsideG L.μ.E L.μ.width), PrivateMixed L.μ L.δ j.val k.val →
    firstMatrix (landingPC L) (landingGC L) (landingF₁ L s t σ) (.inr j) (.inr k) ≠ 0 →
    ∃ (c : ℚ) (b₂j b₂k : FractionRing Lambda), c ≠ 0 ∧
      firstMatrix (landingPC L) (landingGC L) (landingF₁ L s t σ) (.inr j) (.inr k) =
        -(c : CoordField (LandingCoords L)) ∧
      MixedTwoCopyResponse L s t σ j b₂j ∧ MixedTwoCopyResponse L s t σ k b₂k ∧
      mixedEta L.μ s t * mixedQ (twoCopy L.μ) (2 * L.μ.period + L.μ.width - (j.val - L.δ)) =
        (c : FractionRing Lambda) * mixedG (twoCopy L.μ) (L.μ.period + k.val) / mixedGt L.μ.E t - b₂j ∧
      mixedEta L.μ s t * mixedQ (twoCopy L.μ) (2 * L.μ.period + L.μ.width - (k.val - L.δ)) =
        -(c : FractionRing Lambda) * mixedG (twoCopy L.μ) (L.μ.period + j.val) / mixedGt L.μ.E t - b₂k ∧
      (b₂j = 0 → MixedTwoCopyChildren L n s t j.val k.val c) ∧
      (b₂k = 0 → MixedTwoCopyChildren L n s t k.val j.val (-c))

/-- The signed identities and the two conditional child conclusions at an actual current. -/
theorem mixed_twoCopy_in_field_of_current {n : ℕ} {F H : Diagram} {χ ψ : Chart} {L : LandingData}
    (hb : BranchCtx n F H χ ψ L) (hcur : CurrentEq L) (hc : L.μ.case = .d) :
    MixedTwoCopyInField L n := by
  intro s t hp σ hσ j k hpriv hne
  obtain ⟨c, b₂j, b₂k, hcn, hentry, hbj, hbk, hej, hek⟩ :=
    mixed_twoCopy_physical_of_current hb hcur hc hp σ hσ j k hpriv hne
  have hline := (mixed_active_line_of_current hb hcur hc hp σ hσ j k hne).1
  have ej : 2 * L.μ.period + L.μ.width - (j.val - L.δ) =
      L.μ.period + k.val + (L.μ.width - (s : ℤ) - t) := by omega
  have ek : 2 * L.μ.period + L.μ.width - (k.val - L.δ) =
      L.μ.period + j.val + (L.μ.width - (s : ℤ) - t) := by omega
  rw [← ej] at hej
  rw [← ek] at hek
  have hph := hasPhases_of_isPhases hc hp
  refine ⟨c, b₂j, b₂k, hcn, hentry, hbj, hbk, hej, hek, ?_, ?_⟩
  · intro hzero
    rw [hzero, sub_zero] at hej
    exact mixed_twoCopy_children_of_zero hb hc hph j k hpriv hcn hej
  · intro hzero
    rw [hzero, sub_zero] at hek
    exact mixed_twoCopy_children_of_zero hb hc hph k j (privateMixed_swap hpriv)
      (neg_ne_zero.mpr hcn) (by simpa only [Rat.cast_neg] using hek)

/-- Both own fields satisfy the physical equations and their conditional child/product claims;
no identification of either field's matrix, pivots, or evaluations is made. -/
theorem mixed_twoCopy_both_fields {n : ℕ} {F H : Diagram} {χ ψ : Chart} {L : LandingData}
    (hb : BranchCtx n F H χ ψ L) (hcur : CurrentEq L) (hc : L.μ.case = .d) :
    MixedTwoCopyInField L n ∧
      ∃ L' : LandingData, L'.μ = L.μ ∧ L'.V = L.V' ∧ L'.V' = L.V ∧ L'.w = L.w ∧
        L'.E = L.U ∧ L'.U = L.E ∧ CurrentEq L' ∧ MixedTwoCopyInField L' n := by
  refine ⟨mixed_twoCopy_in_field_of_current hb hcur hc, ?_⟩
  obtain ⟨L', hμ, hV, hV', hw, hE, hU, hcur', _, hb'⟩ := mate_landing_of_current hb hcur
  exact ⟨L', hμ, hV, hV', hw, hE, hU, hcur', mixed_twoCopy_in_field_of_current hb' hcur' (hμ ▸ hc)⟩

end SkewRibbonRecognition
