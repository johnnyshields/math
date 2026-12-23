-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Aligned/CappedCore.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Aligned/CappedCore.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Aligned/CappedCore.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Aligned.DistinctRealization
import SkewRibbonPeriod.Aligned.NoncellComposite

/-!
# The capped core quotient

Formalizes `eq:capped-core-quotient` of `prop:noncell-realization` in
`shields-2026-skew-ribbon-period.tex` (`app:aligned`) at the level of Schur functions:
`s_{E₀} = s_{J₀ ∘_{η₀} U₀}` for a connected `J₀` of span `k + b`.

When the fine phases are not distinct, the fine mark `η` is empty or coincident, and
`lem:marked-core` gives a core mark `η₀` with `η₀.E = Core U`, the same period and width, and
`Core (D ∘_η U) = η₀.compose (Core D)` up to translation for every connected outer of span at least
two.  So `⟨Core C, η₀⟩` is a proper chart of `Core H`, and `core_chart_of_any` gives a proper
chart of `Core F` whose inner is `Core E`.  The two cores are Schur-equal of the original area,
`prop:core-full` gives their class full fibers, and `prop:class-quotient` supplies `J₀`.  The
paper's induction on `q` is `class_quotient`'s.

`NoncellCoreLift` is what remains of `prop:noncell-realization`: given the core quotient, the
original `E` is itself a fine composite `J ∘_η U`.  In the paper this is `lem:conormal-caps`
(the first and last `q` windows of `E` are those of `U`) followed by `eq:empty-section` and
`eq:positive-section`, which restore the common betas of `E` on the selected residue and give
`P = Q_J`.  `noncell_composite_of_lift` derives `NoncellComposite` from it.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing SkewMarkedFactor MvPolynomial

/-- The fine mark is empty or coincident when its phases are not distinct. -/
theorem collapse_of_not_distinct {η : MarkedInner} (hη : η.IsLegal) (h : ¬ DistinctPhases η) :
    η.W = ∅ ∨ ∃ s t, η.IsPhases s t ∧ s = t := by
  by_cases hW : η.W = ∅
  · exact Or.inl hW
  · obtain ⟨s, t, hph⟩ :=
      MarkedInner.IsLegalNonempty.exists_phases ⟨hη, Finset.nonempty_iff_ne_empty.mpr hW⟩
    refine Or.inr ⟨s, t, hph, ?_⟩
    by_contra hst
    exact h ⟨s, t, hph, hst⟩

/-- **`eq:capped-core-quotient`.**  In the zero-offset branch with non-distinct fine phases, the
core mark `η₀` of the fine mark has `s_{Core E} = s_{J₀ ∘_{η₀} Core U}` for a connected `J₀` of
span `k + b`. -/
theorem capped_core_quotient {n : ℕ} {F H : Diagram} {χ χ' : Chart} {k b u : ℕ}
    (hset : AlignedSetting n F H χ') (hyp : FullImageHyp F H χ χ' k b u)
    (hdist : ¬ DistinctPhases χ'.ω) :
    ∃ η₀ : MarkedInner, η₀.IsLegal ∧ η₀.E = coreDiagram χ'.ω.E ∧ η₀.period = χ'.ω.period ∧
      η₀.width = χ'.ω.width ∧
      (∀ D : Diagram, IsConnectedSkew D → 2 ≤ span D →
        ∃ v : ℤ × ℤ, coreDiagram (χ'.ω.compose D) = translate v (η₀.compose (coreDiagram D))) ∧
      ∃ J₀ : Diagram, IsConnectedSkew J₀ ∧ span J₀ = k + b ∧
        cellSchur (coreDiagram χ.ω.E) = cellSchur (η₀.compose J₀) := by
  obtain ⟨hJ, -, hn, -⟩ := hset
  obtain ⟨hχ, hχ', hF, hH, hs, -, -, hk, hp, hw, hu, hbk, -⟩ := hyp
  have hJB : JointBelow n := hJ.toJointBelow
  have hFc : IsConnectedSkew F := connected_of_isChartOf hχ hF
  have hHc : IsConnectedSkew H := connected_of_isChartOf hχ' hH
  set η := χ'.ω with hη
  have hηl : η.IsLegal := hχ'.2.2.2
  have hηE : IsConnectedSkew η.E := hηl.1.1
  obtain ⟨η₀, h0l, h0E, h0p, h0w, -, hcol⟩ := markedCore hχ'.2.2.1 hηl
  have hcoll := collapse_of_not_distinct hηl hdist
  have hcol' : ∀ D : Diagram, IsConnectedSkew D → 2 ≤ span D →
      ∃ v : ℤ × ℤ, coreDiagram (η.compose D) = translate v (η₀.compose (coreDiagram D)) :=
    fun D hD hD2 => hcol D hD hD2 hcoll
  refine ⟨η₀, h0l, h0E, h0p, h0w, hcol', ?_⟩
  have hCspan : 2 ≤ span χ'.D := two_le_span_of_two_le_card hχ'.1 hχ'.2.1
  obtain ⟨v, hv⟩ := hcol' χ'.D hχ'.1 hCspan
  set C' : Diagram := coreDiagram χ'.D with hC'
  let ψ' : Chart := ⟨C', η₀⟩
  have hψ' : ψ'.IsProperLegal := by
    refine ⟨coreDiagram_isConnectedSkew hχ'.1, ?_, ?_, h0l⟩
    · change 2 ≤ (coreDiagram χ'.D).card
      rw [card_coreDiagram hχ'.1]; exact hχ'.2.1
    · change 2 ≤ η₀.E.card
      rw [h0E, card_coreDiagram hηE]; exact hχ'.2.2.1
  have hcoreH : coreDiagram H = coreDiagram χ'.parent := by
    obtain ⟨tH, htH⟩ := hH
    rw [htH]; exact coreDiagram_translate (connected_of_chart_parent hχ') tH
  have hψ'H : ψ'.IsChartOf (coreDiagram H) := ⟨v, by rw [hcoreH]; exact hv⟩
  obtain ⟨ψ, hψ, hψF, hψp, hψw, -, ⟨uE, huE⟩⟩ := core_chart_of_any hχ
  have hcoreF : coreDiagram F = coreDiagram χ.parent := by
    obtain ⟨tF, htF⟩ := hF
    rw [htF]; exact coreDiagram_translate (connected_of_chart_parent hχ) tF
  rw [← hcoreF] at hψF
  have hsc : cellSchur (coreDiagram F) = cellSchur (coreDiagram H) :=
    cellSchur_coreDiagram_eq hFc hHc hs
  have hpar : ∀ {X : Diagram} {φ : Chart}, φ.IsChartOf X → cellSchur φ.parent = cellSchur X := by
    intro X φ hφ
    obtain ⟨t, rfl⟩ := hφ
    rw [cellSchur_translate]
  have hcardpar : ψ.parent.card = n := by
    obtain ⟨t, ht⟩ := hψF
    have h1 := congrArg Finset.card ht
    rw [card_coreDiagram hFc, SkewGluing.card_translate] at h1
    omega
  have hzF := zeroFreeDiagram_coreDiagram hFc
  have hcardF : (coreDiagram F).card = n := by rw [card_coreDiagram hFc]; exact hn
  have hfull : FullFibers (cellSchur ψ.parent) := by
    rw [hpar hψF]
    have hroot : HasProperChart (coreDiagram F) := ⟨ψ, hψ, hψF⟩
    rcases core_full (by rw [hcardF]; exact hJB) hzF with ⟨hno, -⟩ | ⟨-, h⟩
    · exact absurd hroot hno
    · exact fullFibers_of_fullFiberClass (coreDiagram_isConnectedSkew hFc) h hroot
  have hq0 : 0 < χ'.period := hηl.period_pos
  have hψ'per : ψ'.period = χ'.period := h0p
  obtain ⟨J₀, hJ₀c, hJ₀sp, hJ₀s⟩ := class_quotient hJB hψ hψ' hcardpar.le
    (by rw [hpar hψF, hpar hψ'H]; exact hsc) hfull hk (by rw [hψp, hψ'per]; exact hp) hbk
    (by
      rw [hψw, hψ'per, hw]
      change ((b * χ'.period.toNat + u : ℕ) : ℤ) = b * χ'.period + (η₀.width : ℤ)
      rw [h0w, ← hu]
      push_cast
      rw [Int.toNat_of_nonneg hq0.le])
  exact ⟨J₀, hJ₀c, hJ₀sp, by rw [← hJ₀s, huE, cellSchur_translate]⟩

/-- **The core lift** (statement): in the noncell zero-offset branch, a core quotient
`s_{Core E} = s_{J₀ ∘_{η₀} Core U}` lifts to a fine composite `s_E = s_{J ∘_η U}`. -/
def NoncellCoreLift : Prop :=
  ∀ (n : ℕ) (F H : Diagram) (χ χ' : Chart) (k b u : ℕ) (P L : Lambda) (R : ℕ+),
    AlignedSetting n F H χ' → FullImageHyp F H χ χ' k b u → (R : ℕ) = k + b →
    FullImageData χ χ' u P L R → ¬ DistinctPhases χ'.ω → NoncellInterior χ' →
    ∀ η₀ : MarkedInner, η₀.IsLegal → η₀.E = coreDiagram χ'.ω.E → η₀.period = χ'.ω.period →
      η₀.width = χ'.ω.width →
      (∀ D : Diagram, IsConnectedSkew D → 2 ≤ span D →
        ∃ v : ℤ × ℤ, coreDiagram (χ'.ω.compose D) = translate v (η₀.compose (coreDiagram D))) →
      ∀ J₀ : Diagram, IsConnectedSkew J₀ → span J₀ = k + b →
        cellSchur (coreDiagram χ.ω.E) = cellSchur (η₀.compose J₀) →
        ∃ J : Diagram, IsConnectedSkew J ∧ cellSchur χ.ω.E = cellSchur (χ'.ω.compose J)

/-- **`NoncellComposite`**, from the core lift and `eq:capped-core-quotient`. -/
theorem noncell_composite_of_lift (h : NoncellCoreLift) : NoncellComposite := by
  intro n F H χ χ' k b u P L R hset hyp hR hdata hdist hnc
  obtain ⟨η₀, h0l, h0E, h0p, h0w, hcol, J₀, hJ₀, hJ₀s, hJ₀E⟩ :=
    capped_core_quotient hset hyp hdist
  exact h n F H χ χ' k b u P L R hset hyp hR hdata hdist hnc η₀ h0l h0E h0p h0w hcol J₀ hJ₀ hJ₀s
    hJ₀E

end SkewRibbonPeriod
