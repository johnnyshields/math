-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Aligned/LiftSection/WindowOrientTransfer.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Aligned/LiftSection/WindowOrientTransfer.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Aligned/LiftSection/WindowOrientTransfer.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Aligned.LiftSection.InductionInjective
import SkewRibbonPeriod.Aligned.LiftSection.PositiveWindowsCompose
import SkewRibbonPeriod.Aligned.LiftSection.InductionStatement

/-!
# The matched end windows of two composites read on the inners of their marks

Formalizes `shields-2026-skew-ribbon-period.tex`, "A returned section realizes the whole
polynomial" (`prop:noncell-realization`, `eq:capped-core-quotient`): "the first and last `d`
windows lie in the matched `q` windows".

For legal marks `ζ₁`, `ζ₂` of one period `d` and connected outers `V₁`, `V₂`, the first `d - 1`
entries of the two lists of a composite `ζ ∘ V` are those of the inner `ζ.E`
(`first_window_iff`).  Hence the matched end windows of two composites at any `q ≥ d` give the
window comparison `InnerWindows` of the inners of the marks and of their half-turns
(`innerWindows_of_matched`).  Checked by `scripts/check_window_orient.py`.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing SkewGluing.MarkedInner

/-- **The window comparison of two inners at the period `d`.**  The entries of the upper list of
`I` strictly between `0` and `d` lie in that of `J`, and the entries of the lower list of `J`
below `d` lie in that of `I`. -/
def InnerWindows (I J : Diagram) (d : ℤ) : Prop :=
  (∀ x ∈ betaX I, 0 < x → x < d → x ∈ betaX J) ∧ ∀ y ∈ betaY J, y < d → y ∈ betaY I

/-- **The first window of a composite is the first window of the inner of its mark.**  The two
lists of `ω ∘ D` agree with those of `ω.E` strictly below the period. -/
theorem first_window_iff {ω : MarkedInner} (hω : ω.IsLegal) {D : Diagram} (hD : IsConnectedSkew D) :
    (∀ x : ℤ, 0 < x → x < ω.period → (x ∈ betaX (ω.compose D) ↔ x ∈ betaX ω.E)) ∧
      ∀ y : ℤ, y < ω.period → (y ∈ betaY (ω.compose D) ↔ y ∈ betaY ω.E) := by
  have hEc : IsConnectedSkew ω.E := hω.1.1
  have hc : IsConnectedSkew (ω.compose D) := hω.isConnectedSkew_compose hD
  have hspan := MarkedInner.span_compose hD hω
  have hD1 : (1 : ℤ) ≤ span D := by exact_mod_cast span_pos hD
  have hw : (0 : ℤ) ≤ ω.width := by positivity
  have hspE := hω.1.span_eq
  have hper : 0 < ω.period := hω.period_pos
  have hF : ω.period ≤ (span (ω.compose D) : ℤ) := by nlinarith
  constructor
  · intro x h0 hlt
    rw [betaX_iff_word hc, betaX_iff_word hEc,
      hω.wordB_compose_first hD (by omega) (by omega)]
    constructor
    · rintro (h | ⟨-, -, h3⟩)
      · omega
      · exact Or.inr ⟨by omega, by omega, h3⟩
    · rintro (h | ⟨-, -, h3⟩)
      · omega
      · exact Or.inr ⟨by omega, by omega, h3⟩
  · intro y hlt
    rw [betaY_iff_word hc, betaY_iff_word hEc]
    by_cases h0 : y ≤ 0
    · constructor
      · rintro (h | ⟨h1, -, -⟩)
        · exact Or.inl h
        · omega
      · rintro (h | ⟨h1, -, -⟩)
        · exact Or.inl h
        · omega
    · rw [hω.wordA_compose_first hD (by omega) (by omega)]
      constructor
      · rintro (h | ⟨-, -, h3⟩)
        · omega
        · exact Or.inr ⟨by omega, by omega, h3⟩
      · rintro (h | ⟨-, -, h3⟩)
        · omega
        · exact Or.inr ⟨by omega, by omega, h3⟩

/-- The end window of two translated composites reads on the inners of their marks. -/
theorem innerWindows_of_endWindow {ζ₁ ζ₂ : MarkedInner} (h₁ : ζ₁.IsLegal) (h₂ : ζ₂.IsLegal)
    (hp : ζ₁.period = ζ₂.period) {V₁ V₂ : Diagram} (hV₁ : IsConnectedSkew V₁)
    (hV₂ : IsConnectedSkew V₂) (t₁ t₂ : ℤ × ℤ) {q : ℕ} (hq : ζ₁.period ≤ q)
    (h : EndWindow (translate t₁ (ζ₁.compose V₁)) (translate t₂ (ζ₂.compose V₂)) q) :
    InnerWindows ζ₁.E ζ₂.E ζ₁.period := by
  have hc₁ : IsConnectedSkew (ζ₁.compose V₁) := h₁.isConnectedSkew_compose hV₁
  have hc₂ : IsConnectedSkew (ζ₂.compose V₂) := h₂.isConnectedSkew_compose hV₂
  have f₁ := first_window_iff h₁ hV₁
  have f₂ := first_window_iff h₂ hV₂
  refine ⟨fun x hx h0 hlt => ?_, fun y hy hlt => ?_⟩
  · have hx₁ : x ∈ betaX (translate t₁ (ζ₁.compose V₁)) := by
      rw [mem_betaX_translate hc₁]; exact (f₁.1 x h0 hlt).2 hx
    have := h.1 x hx₁ h0 (by omega)
    rw [mem_betaX_translate hc₂] at this
    exact (f₂.1 x h0 (by omega)).1 this
  · have hy₂ : y ∈ betaY (translate t₂ (ζ₂.compose V₂)) := by
      rw [mem_betaY_translate hc₂]; exact (f₂.2 y (by omega)).2 hy
    have := h.2 y hy₂
    rw [mem_betaY_translate hc₁] at this
    exact (f₁.2 y hlt).1 this

/-- **The matched end windows of two composites at `q ≥ d` give the window comparison of the
inners, and of their half-turns.** -/
theorem innerWindows_of_matched {ζ₁ ζ₂ : MarkedInner} (h₁ : ζ₁.IsLegal) (h₂ : ζ₂.IsLegal)
    (hp : ζ₁.period = ζ₂.period) {V₁ V₂ : Diagram} (hV₁ : IsConnectedSkew V₁)
    (hV₂ : IsConnectedSkew V₂) (t₁ t₂ : ℤ × ℤ) {q : ℕ} (hq : ζ₁.period ≤ q)
    (hM : MatchedEndWindows (translate t₁ (ζ₁.compose V₁)) (translate t₂ (ζ₂.compose V₂)) q) :
    InnerWindows ζ₁.E ζ₂.E ζ₁.period ∧
      InnerWindows (SkewGluing.rotate ζ₁.E) (SkewGluing.rotate ζ₂.E) ζ₁.period := by
  refine ⟨innerWindows_of_endWindow h₁ h₂ hp hV₁ hV₂ t₁ t₂ hq hM.1, ?_⟩
  have e₁ : SkewGluing.rotate (translate t₁ (ζ₁.compose V₁)) =
      translate (-t₁) (ζ₁.rotate.compose (SkewGluing.rotate V₁)) := by
    rw [rotate_translate_diagram, MarkedInner.rotate_compose hV₁.2.1]
  have e₂ : SkewGluing.rotate (translate t₂ (ζ₂.compose V₂)) =
      translate (-t₂) (ζ₂.rotate.compose (SkewGluing.rotate V₂)) := by
    rw [rotate_translate_diagram, MarkedInner.rotate_compose hV₂.2.1]
  have h2 : EndWindow (translate (-t₁) (ζ₁.rotate.compose (SkewGluing.rotate V₁)))
      (translate (-t₂) (ζ₂.rotate.compose (SkewGluing.rotate V₂))) q := by
    rw [← e₁, ← e₂]; exact hM.2
  have hp' : ζ₁.rotate.period = ζ₂.rotate.period := by
    rw [period_rotate, period_rotate]; exact hp
  have hq' : ζ₁.rotate.period ≤ q := by rw [period_rotate]; exact hq
  have key := innerWindows_of_endWindow (isLegal_rotate h₁) (isLegal_rotate h₂) hp'
    (isConnectedSkew_rotate hV₁) (isConnectedSkew_rotate hV₂) _ _ hq' h2
  rw [period_rotate] at key
  exact key

end SkewRibbonPeriod
