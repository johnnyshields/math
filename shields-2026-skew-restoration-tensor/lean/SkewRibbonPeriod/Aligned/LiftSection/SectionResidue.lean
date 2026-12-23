-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Aligned/LiftSection/SectionResidue.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Aligned/LiftSection/SectionResidue.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Aligned/LiftSection/SectionResidue.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Aligned.CappedCore
import SkewRibbonPeriod.Aligned.LiftSection.QuotientResidue

/-!
# The residue data of the source in the aligned setting

Formalizes `shields-2026-skew-ribbon-period.tex`, "A returned section realizes the whole
polynomial" (`prop:noncell-realization`, `eq:capped-core-quotient`): "The core lists on this
residue are exactly `q X_{J₀} + ρ`".

In the zero-offset branch with non-distinct fine phases and an empty fine mark, the source
`E = χ.ω.E` carries `ResidueData` for the core of a connected `J` of span `k + b`: the core charts
of `capped_core_quotient` satisfy the hypotheses of `class_quotient_lists`, the list-level quotient
is read on the core of `E`, and the common betas of `E` are restored.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing SkewMarkedFactor

/-- **Residue data from a list-level quotient of the core.**  If the entries of the lists of the
core of `E` divisible by `q` are `q` times those of `J`, then `E` carries `ResidueData` for the
core of `J`. -/
theorem ResidueData.of_core_listQuot {q R : ℕ} {J E : Diagram} (hq : 0 < q) (hJ : IsConnectedSkew J)
    (hspanJ : span J = R) (hE : IsConnectedSkew E) (hspanE : span E = R * q)
    (h : ListQuot (coreDiagram E) q J) : ResidueData q R (coreDiagram J) E := by
  have hq0 : (q : ℤ) ≠ 0 := by exact_mod_cast hq.ne'
  have hX := betaX_coreDiagram hE
  have hY := betaY_coreDiagram hE
  have hJX := betaX_coreDiagram hJ
  have hJY := betaY_coreDiagram hJ
  refine ⟨hq, coreDiagram_isConnectedSkew hJ, ?_, hE, hspanE, ?_, ?_, ?_, ?_⟩
  · rw [span_coreDiagram hJ, hspanJ]
  · intro x hx hd
    by_cases hy : x ∈ betaY E
    · exact Or.inl hy
    · right
      obtain ⟨x', hx', rfl⟩ := (h.1 x).1 ⟨by rw [hX]; exact Finset.mem_sdiff.2 ⟨hx, hy⟩, hd⟩
      refine ⟨x', ?_, rfl⟩
      rw [hJX]
      refine Finset.mem_sdiff.2 ⟨hx', fun hmem => ?_⟩
      have := ((h.2 (q * x')).2 ⟨x', hmem, rfl⟩).1
      rw [hY] at this
      exact hy (Finset.mem_sdiff.1 this).1
  · intro y hy hd
    by_cases hx : y ∈ betaX E
    · exact Or.inl hx
    · right
      obtain ⟨y', hy', rfl⟩ := (h.2 y).1 ⟨by rw [hY]; exact Finset.mem_sdiff.2 ⟨hy, hx⟩, hd⟩
      refine ⟨y', ?_, rfl⟩
      rw [hJY]
      refine Finset.mem_sdiff.2 ⟨hy', fun hmem => ?_⟩
      have := ((h.1 (q * y')).2 ⟨y', hmem, rfl⟩).1
      rw [hX] at this
      exact hx (Finset.mem_sdiff.1 this).1
  · intro x' hx'
    rw [hJX] at hx'
    have h1 := ((h.1 (q * x')).2 ⟨x', (Finset.mem_sdiff.1 hx').1, rfl⟩).1
    rw [hX] at h1
    exact Finset.mem_sdiff.1 h1
  · intro y' hy'
    rw [hJY] at hy'
    have h1 := ((h.2 (q * y')).2 ⟨y', (Finset.mem_sdiff.1 hy').1, rfl⟩).1
    rw [hY] at h1
    exact Finset.mem_sdiff.1 h1

/-- **The residue data of the source** in the zero-offset branch with non-distinct fine phases and
an empty fine mark. -/
theorem empty_source_residueData {n : ℕ} {F H : Diagram} {χ χ' : Chart} {k b u : ℕ}
    (hset : AlignedSetting n F H χ') (hyp : FullImageHyp F H χ χ' k b u)
    (hdist : ¬ DistinctPhases χ'.ω) (hu : u = 0) :
    ∃ J : Diagram, IsConnectedSkew J ∧ span J = k + b ∧
      ResidueData χ'.period.toNat (k + b) (coreDiagram J) χ.ω.E := by
  obtain ⟨hJ, -, hn, -⟩ := hset
  obtain ⟨hχ, hχ', hF, hH, hs, -, -, hk, hp, hw, hu', hbk, -⟩ := hyp
  have hJB : JointBelow n := hJ.toJointBelow
  have hFc : IsConnectedSkew F := connected_of_isChartOf hχ hF
  have hHc : IsConnectedSkew H := connected_of_isChartOf hχ' hH
  set η := χ'.ω with hη
  have hηl : η.IsLegal := hχ'.2.2.2
  obtain ⟨η₀, h0l, h0E, h0p, h0w, -, hcol⟩ := markedCore hχ'.2.2.1 hηl
  have hcoll := collapse_of_not_distinct hηl hdist
  have hcol' : ∀ D : Diagram, IsConnectedSkew D → 2 ≤ span D →
      ∃ v : ℤ × ℤ, coreDiagram (η.compose D) = translate v (η₀.compose (coreDiagram D)) :=
    fun D hD hD2 => hcol D hD hD2 hcoll
  have hCspan : 2 ≤ span χ'.D := two_le_span_of_two_le_card hχ'.1 hχ'.2.1
  obtain ⟨v, hv⟩ := hcol' χ'.D hχ'.1 hCspan
  set C' : Diagram := coreDiagram χ'.D with hC'
  let ψ' : Chart := ⟨C', η₀⟩
  have hψ' : ψ'.IsProperLegal := by
    refine ⟨coreDiagram_isConnectedSkew hχ'.1, ?_, ?_, h0l⟩
    · change 2 ≤ (coreDiagram χ'.D).card
      rw [card_coreDiagram hχ'.1]; exact hχ'.2.1
    · change 2 ≤ η₀.E.card
      rw [h0E, card_coreDiagram hηl.1.1]; exact hχ'.2.2.1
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
  have hQ : QuotientHyp n ψ ψ' k b := by
    refine ⟨hψ, hψ', hcardpar.le, by rw [hpar hψF, hpar hψ'H]; exact hsc, hfull, hk,
      by rw [hψp, hψ'per]; exact hp, hbk, ?_⟩
    rw [hψw, hψ'per, hw]
    change ((b * χ'.period.toNat + u : ℕ) : ℤ) = b * χ'.period + (η₀.width : ℤ)
    rw [h0w, ← hu']
    push_cast
    rw [Int.toNat_of_nonneg hq0.le]
  have h0 : ψ'.ω.width = 0 := by
    change η₀.width = 0
    rw [h0w, hu', hu]
  obtain ⟨J, hJc, hJs, hL⟩ := class_quotient_lists hJB hQ
  have hL := hL h0
  have hE : IsConnectedSkew χ.ω.E := hχ.2.2.2.1.1
  have hψE : IsConnectedSkew ψ.ω.E := hψ.2.2.2.1.1
  have hLcore : ListQuot (coreDiagram χ.ω.E) ψ'.period J := by
    refine listQuot_of_translate (coreDiagram_isConnectedSkew hE) uE ?_
    rw [← huE]; exact hL
  have hper : ψ'.period = (χ'.period.toNat : ℤ) := by
    rw [hψ'per, Int.toNat_of_nonneg hq0.le]
  rw [hper] at hLcore
  have hspan : (span χ.ω.E : ℤ) = ((k + b) * χ'.period.toNat : ℕ) := by
    have h1 := hQ.span_E h0
    rw [hψ'per] at h1
    have h2 : span ψ.ω.E = span (coreDiagram χ.ω.E) := by
      rw [huE, span_translate]
    rw [← span_coreDiagram hE, ← h2, h1]
    push_cast
    rw [Int.toNat_of_nonneg hq0.le]
  refine ⟨J, hJc, hJs, ResidueData.of_core_listQuot ?_ hJc hJs hE (by exact_mod_cast hspan) hLcore⟩
  have := hQ.proper₂.two_le_period
  have h3 : (χ'.period.toNat : ℤ) = χ'.period := hχ'.period_toNat
  rw [hψ'per] at this
  omega

end SkewRibbonPeriod
