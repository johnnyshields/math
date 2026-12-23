-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Aligned/LiftSection/LiteralCoreDescent.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Aligned/LiftSection/LiteralCoreDescent.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Aligned/LiftSection/LiteralCoreDescent.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Aligned.LiftSection.PositiveQuotientCompose

/-!
# The matched end windows descend through a coincident factor

Formalizes `shields-2026-skew-ribbon-period.tex`, "A returned section realizes the whole
polynomial" (`prop:noncell-realization`, `eq:capped-core-quotient`): "the matched windows descend
at the level of both boundary endpoints."

If `E = ζ ∘ V₁` and `U = ζ ∘ V₂` (up to translation) for an empty or ordinary-(a) coincident `ζ` of
period `d`, the matched end windows of `(E, U)` at `d q'` give the matched end windows of
`(V₁, V₂)` at `q'` (`matchedEndWindows_descend`): the residue class of `ζ` carries the quotient
lists, the first end descends through the phase `σ` and the half-turn end through the phase
`w - σ` (`residueQuotient_rotate`).  Checked by `scripts/check_literal_agrees_recursion.py`.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing SkewGluing.MarkedInner

/-- **One end window descends through a residue quotient.** -/
theorem endWindow_descend {E U V₁ V₂ : Diagram} {d σ : ℤ} {q q' : ℕ} (hd : 0 < d) (hσ0 : 0 ≤ σ)
    (hσd : σ < d) (hq : (q : ℤ) = d * q') (hE : ResidueQuotient E d σ V₁)
    (hU : ResidueQuotient U d σ V₂) (h : EndWindow E U q) : EndWindow V₁ V₂ q' := by
  refine ⟨fun x hx h0 h1 => ?_, fun y hy => ?_⟩
  · have hxE : d * x + σ ∈ betaX E := ((hE.1 _).2 ⟨x, hx, rfl⟩).1
    have hp : 0 < d * x + σ := by nlinarith
    have hl : d * x + σ < q := by
      rw [hq]; nlinarith
    have hxU := h.1 _ hxE hp hl
    obtain ⟨x', hx', e⟩ := (hU.1 _).1 ⟨hxU, ⟨x, by ring⟩⟩
    have : x = x' := mul_left_cancel₀ hd.ne' (by linarith)
    rwa [this]
  · have hyU : d * y + σ ∈ betaY U := ((hU.2 _).2 ⟨y, hy, rfl⟩).1
    have hyE := h.2 _ hyU
    obtain ⟨y', hy', e⟩ := (hE.2 _).1 ⟨hyE, ⟨y, by ring⟩⟩
    have : y = y' := mul_left_cancel₀ hd.ne' (by linarith)
    rwa [this]

/-- A coincident mark has width below its period. -/
theorem CoinA.width_lt_period {ω : MarkedInner} {σ : ℤ} (h : CoinA ω σ) :
    (ω.width : ℤ) < ω.period := by
  rcases h.2 with ⟨hW, -⟩ | ⟨hW, -, -⟩
  · have := MarkedInner.width_eq_zero_of_eq_empty hW
    have hp := h.1.period_pos
    rw [this]; simpa using hp
  · have := MarkedInner.IsLegalNonempty.width_lt_period ⟨h.1, hW⟩
    have e : ω.widthZ = (ω.width : ℤ) := rfl
    omega

/-- A coincident mark has its phase between zero and its width. -/
theorem CoinA.phase_le_width {ω : MarkedInner} {σ : ℤ} (h : CoinA ω σ) :
    0 ≤ σ ∧ σ ≤ ω.width := by
  by_cases hw : ω.width = 0
  · rw [h.phase_zero hw, hw]; simp
  · have := h.phase_range (Nat.pos_of_ne_zero hw)
    omega

/-- **The matched end windows descend through a coincident factor.** -/
theorem matchedEndWindows_descend {ζ : MarkedInner} {σ : ℤ} (hζ : CoinA ζ σ) {V₁ V₂ : Diagram}
    (h₁ : IsConnectedSkew V₁) (h₂ : IsConnectedSkew V₂) (t₁ t₂ : ℤ × ℤ) {q q' : ℕ}
    (hq : (q : ℤ) = ζ.period * q')
    (hM : MatchedEndWindows (translate t₁ (ζ.compose V₁)) (translate t₂ (ζ.compose V₂)) q) :
    MatchedEndWindows V₁ V₂ q' := by
  have hd : 0 < ζ.period := hζ.legal.period_pos
  obtain ⟨hs0, hsw⟩ := hζ.phase_le_width
  have hwd := hζ.width_lt_period
  have hC₁ : IsConnectedSkew (ζ.compose V₁) := hζ.legal.isConnectedSkew_compose h₁
  have hC₂ : IsConnectedSkew (ζ.compose V₂) := hζ.legal.isConnectedSkew_compose h₂
  have hT₁ := isConnectedSkew_translate t₁ hC₁
  have hT₂ := isConnectedSkew_translate t₂ hC₂
  have hR₁ := residueQuotient_translate_coinA hζ h₁ t₁
  have hR₂ := residueQuotient_translate_coinA hζ h₂ t₂
  refine ⟨endWindow_descend hd hs0 (by linarith) hq hR₁ hR₂ hM.1, ?_⟩
  have hs₁ : ((span (translate t₁ (ζ.compose V₁)) : ℕ) : ℤ) =
      (span V₁ : ℕ) * ζ.period + ζ.width := by
    rw [span_translate]; exact span_compose h₁ hζ.legal
  have hs₂ : ((span (translate t₂ (ζ.compose V₂)) : ℕ) : ℤ) =
      (span V₂ : ℕ) * ζ.period + ζ.width := by
    rw [span_translate]; exact span_compose h₂ hζ.legal
  have hrot₁ := residueQuotient_rotate hT₁ h₁ hs₁ rfl hR₁
  have hrot₂ := residueQuotient_rotate hT₂ h₂ hs₂ rfl hR₂
  exact endWindow_descend hd (by linarith) (by linarith) hq hrot₁ hrot₂ hM.2

/-- **A literal quotient through the descended mark reattaches through the fine mark.**  If
`η ∘ C = ζ ∘ (μ ∘ γ C)` for every connected `C` (an aligned reassociation, with `γ` the identity or
the antitransposition) and `V₁` is a translate of `μ ∘ J`, then `ζ ∘ V₁` is a translate of
`η ∘ γ J`. -/
theorem literal_of_reassociation {ζ η μ : MarkedInner} {V : Diagram} {γ : Diagram → Diagram}
    (hR : IsReassociation ζ η V μ γ) {J V₁ : Diagram} (hJ : IsConnectedSkew J)
    (hV₁ : ∃ v, V₁ = translate v (μ.compose J)) :
    ∃ t, ζ.compose V₁ = translate t (η.compose (γ J)) := by
  obtain ⟨v, rfl⟩ := hV₁
  have hC : IsConnectedSkew (μ.compose J) := hR.legal.isConnectedSkew_compose hJ
  have hγ : γ (γ J) = J := by
    rcases hR.gamma with rfl | ⟨rfl, -⟩
    · rfl
    · exact antitranspose_antitranspose
  have hγc : IsConnectedSkew (γ J) := by
    rcases hR.gamma with rfl | ⟨rfl, -⟩
    · exact hJ
    · exact isConnectedSkew_antitranspose hJ
  refine ⟨ζ.outerShift v, ?_⟩
  rw [compose_translate_outer v hC.2.1 ζ, hR.compose_eq _ hγc, hγ]

end SkewRibbonPeriod
