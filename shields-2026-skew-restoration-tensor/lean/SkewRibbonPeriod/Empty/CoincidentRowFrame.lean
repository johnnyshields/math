-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Empty/CoincidentRowFrame.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Empty/CoincidentRowFrame.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Empty/CoincidentRowFrame.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Coincident.Entry.HatPhase
import SkewRibbonPeriod.Empty.ZeroRemainderGrid

/-!
# The ordinary-(a) row frame of a coincident line chart

Formalizes `shields-2026-skew-ribbon-period.tex`, appendix "Positive coincident attachment phases"
(`app:coincident`, after `lem:mark-pair` and at the end of `lem:one-coincident-entry`): "Full
transports put both in the ordinary-(a) row frame."

A source-minimal chart with a coincident mark on a line outer is carried, by whole
antitransposition and the full-hat gauge of `lem:hat-dual`, to a source-minimal case-(a) chart
with a row outer on a transport of its parent, keeping the period, the width, the outer span and
the coincidence of the phases (`coincident_row_frame`).

* `exists_chart_anti_score`: a chart of `X` gives a chart of `AT X` of the same score, so source
  minimality passes to the antitranspose (`isSourceMinimal_anti`).
* `dual_isPhases_coin`: the full-hat dual of a coincident case-(a) mark has the same coincident
  phase; its offsets are those of the mark raised by one.
* `isSourceMinimal_dual`: the dual chart `⟨AT D, dual ω⟩` has the same parent and score.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing SkewGluing.MarkedInner Coincident.Hat

/-- **A chart of the antitranspose with the same score.** -/
theorem exists_chart_anti_score {κ : Chart} {X : Diagram} (hκ : κ.IsProperLegal)
    (hX : κ.IsChartOf X) :
    ∃ κ' : Chart, κ'.IsProperLegal ∧ κ'.IsChartOf (antitranspose X) ∧ κ'.score = κ.score := by
  by_cases hW : κ.ω.W.Nonempty
  · obtain ⟨h1, h2⟩ := chart_anti hκ hW hX
    refine ⟨_, h1, h2, ?_⟩
    change toLex (κ.ω.anti.width, span κ.ω.anti.E) = toLex (κ.ω.width, span κ.ω.E)
    rw [width_anti, anti_E, span_antitranspose]
  have hW0 : κ.ω.W = ∅ := Finset.not_nonempty_iff_eq_empty.mp hW
  have e := hκ.eq_emptyMarkH hW0
  obtain ⟨hD, hc, hE, hω⟩ := hκ
  have hEc : IsConnectedSkew κ.ω.E := hω.1.1
  refine ⟨⟨antitranspose κ.D, emptyMarkH (antitranspose κ.ω.E)⟩,
    ⟨isConnectedSkew_antitranspose hD, by rw [card_antitranspose]; exact hc,
      by change 2 ≤ (antitranspose κ.ω.E).card; rw [card_antitranspose]; exact hE,
      emptyMarkH_isLegal (isConnectedSkew_antitranspose hEc)⟩, ?_, ?_⟩
  · obtain ⟨t, rfl⟩ := hX
    refine ⟨atVec t, ?_⟩
    rw [antitranspose_translate]
    congr 1
    change antitranspose (κ.ω.compose κ.D) = _
    conv_lhs => rw [e]
    exact antitranspose_compose_emptyMarkH hEc hD
  · have hw : κ.ω.width = 0 := by simp [width, span, contents, hW0]
    change toLex ((emptyMarkH (antitranspose κ.ω.E)).width,
      span (emptyMarkH (antitranspose κ.ω.E)).E) = toLex (κ.ω.width, span κ.ω.E)
    rw [hw, width_eq_zero_of_eq_empty rfl]
    change toLex (0, span (antitranspose κ.ω.E)) = _
    rw [span_antitranspose]

/-- A chart of the minimal score is source-minimal. -/
theorem isSourceMinimal_of_score {χ ρ : Chart} {X : Diagram} (hχ : χ.IsSourceMinimal X)
    (hρ : ρ.IsProperLegal) (hρX : ρ.IsChartOf X) (hs : ρ.score = χ.score) :
    ρ.IsSourceMinimal X :=
  ⟨hρ, hρX, fun κ h1 h2 => hs ▸ hχ.2.2 κ h1 h2⟩

/-- **Source minimality passes to the antitranspose.** -/
theorem isSourceMinimal_anti_of {χ ρ : Chart} {X : Diagram} (hχ : χ.IsSourceMinimal X)
    (hρ : ρ.IsProperLegal) (hρX : ρ.IsChartOf (antitranspose X)) (hs : ρ.score = χ.score) :
    ρ.IsSourceMinimal (antitranspose X) := by
  refine ⟨hρ, hρX, fun κ h1 h2 => ?_⟩
  obtain ⟨κ', k1, k2, k3⟩ := exists_chart_anti_score h1 h2
  rw [antitranspose_antitranspose] at k2
  rw [hs, ← k3]
  exact hχ.2.2 κ' k1 k2

/-- **The full-hat dual of a coincident case-(a) mark is coincident**, with the same phase. -/
theorem dual_isPhases_coin {ω : MarkedInner} (h : ω.IsLegalNonempty) (hc : ω.case = .a)
    (hf : FullSpanHat ω) {s : ℤ} (hph : ω.IsPhases s s) : (dual ω).IsPhases s s := by
  obtain ⟨hs1, hs2, ht1, ht2, hS, hT⟩ := hph
  have hwz := dual_widthZ hf
  have eLo : ∀ a, (dual ω).dLo a = ω.dLo a + 1 := by
    intro a; unfold dLo; rw [dual_period, dual_rowShift]; simp [dual_lo]; ring
  have eHi : ∀ a, (dual ω).dHi a = ω.dHi a + 1 := by
    intro a; unfold dHi; rw [dual_period, dual_rowShift]; simp [dual_hi]; ring
  rw [IsPhases, hwz]
  refine ⟨hs1, by omega, by omega, ht2, fun a ha0 ha1 => ?_, fun a ha0 ha1 => ?_⟩
  · have b := offsets_a h hc ha0 ha1
    have hTa := hT a ha0 ha1
    unfold TailLower
    unfold TailUpper at hTa
    rw [eLo, eHi]
    constructor
    · rintro (h1 | h1)
      · by_contra hcon; have := hTa.mpr (by omega); omega
      · omega
    · intro h1
      left
      by_contra hcon
      have := hTa.mp (Or.inl (by omega))
      omega
  · have b := offsets_a h hc ha0 ha1
    have hSa := hS a ha0 ha1
    unfold TailUpper
    unfold TailLower at hSa
    rw [eLo, eHi]
    constructor
    · rintro (h1 | h1)
      · omega
      · by_contra hcon; have := hSa.mpr (by omega); omega
    · intro h1
      right
      by_contra hcon
      have := hSa.mp (Or.inr (by omega))
      omega

/-- A coincident mark is ordinary, nonempty, and has one phase `s` with `1 ≤ s < w`. -/
theorem coincident_data {ω : MarkedInner} (hω : ω.IsLegal) (hk : markKind ω = .coincident) :
    ω.W.Nonempty ∧ ∃ s : ℤ, ω.IsPhases s s ∧ (ω.case = .a ∨ ω.case = .b) := by
  have hW : ω.W.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro h
    unfold markKind at hk
    rw [if_pos (by simp [width, span, contents, h])] at hk
    exact absurd hk (by decide)
  have hl : ω.IsLegalNonempty := ⟨hω, hW⟩
  obtain ⟨s, t, hph⟩ := hl.exists_phases
  obtain ⟨e1, e2⟩ := phase_eq hl hph
  have hst : s = t := by
    rw [← e1, ← e2]
    unfold markKind at hk
    split_ifs at hk with h1 h2
    · exact h2
  subst hst
  refine ⟨hW, s, hph, ?_⟩
  rcases hc : ω.case with _ | _ | _ | _
  · exact Or.inl rfl
  · exact Or.inr rfl
  · exfalso; have := hl.phases_lt (Or.inl hc) hph; omega
  · exfalso; have := hl.phases_lt (Or.inr hc) hph; omega

/-- The data of a chart in the coincident row frame. -/
structure CoinRowFrame (S : Diagram) (χS : Chart) (p : ℤ) (u m : ℕ) : Prop where
  minimal : χS.IsSourceMinimal S
  case_a : χS.ω.case = .a
  outer_row : IsRowDiagram χS.D
  outer_span : span χS.D = m
  period : χS.ω.period = p
  width : χS.ω.width = u
  phases : ∃ s : ℤ, χS.ω.IsPhases s s

/-- The case-(a) step: a row outer stays, a column outer is turned by the full-hat gauge and
whole antitransposition. -/
theorem coin_row_frame_a {P : Diagram} {χ : Chart} (hχ : χ.IsSourceMinimal P)
    (hc : χ.ω.case = .a) (hW : χ.ω.W.Nonempty) {s : ℤ} (hph : χ.ω.IsPhases s s)
    (hl : IsLine χ.D) :
    ∃ (S : Diagram) (χS : Chart), IsTransportOf S P ∧
      CoinRowFrame S χS χ.ω.period χ.ω.width (span χ.D) := by
  rcases hl with hr | hcol
  · exact ⟨P, χ, ⟨0, Or.inl (SkewGluing.translate_zero).symm⟩, ⟨hχ, hc, hr, rfl, rfl, rfl,
      ⟨s, hph⟩⟩⟩
  have hχ0 := hχ
  obtain ⟨⟨hD, hDc, hEc, hω⟩, ⟨t, ht⟩, -⟩ := hχ
  have hl : χ.ω.IsLegalNonempty := ⟨hω, hW⟩
  have hf : FullSpanHat χ.ω := fullSpanHat_of_phase_le hl hc hph le_rfl
  have hdl : (dual χ.ω).IsLegal := dual_isLegal hl hc hf
  have hdW : (dual χ.ω).W.Nonempty := dual_W_nonempty hf
  -- the dual chart on the same parent
  set ρ : Chart := ⟨antitranspose χ.D, dual χ.ω⟩ with hρ
  have hρp : ρ.IsProperLegal := ⟨isConnectedSkew_antitranspose hD,
    by rw [card_antitranspose]; exact hDc, hEc, hdl⟩
  have hρP : ρ.IsChartOf P := ⟨t, by rw [ht]; congr 1; exact compose_dual hD.2.1 hc⟩
  have hρs : ρ.score = χ.score := by
    change toLex ((dual χ.ω).width, span (dual χ.ω).E) = toLex (χ.ω.width, span χ.ω.E)
    rw [dual_width hf, dual_E]
  have hρmin := isSourceMinimal_of_score hχ0 hρp hρP hρs
  -- whole antitransposition
  obtain ⟨h1, h2⟩ := chart_anti hρp hdW hρP
  have hmin := isSourceMinimal_anti_of hρmin h1 h2 (by
    change toLex ((dual χ.ω).anti.width, span (dual χ.ω).anti.E) = _
    rw [width_anti, anti_E, span_antitranspose]; rfl)
  refine ⟨antitranspose P, _, ⟨0, Or.inr (SkewGluing.translate_zero).symm⟩, ⟨hmin, ?_, ?_, ?_,
    ?_, ?_, ⟨s, ?_⟩⟩⟩
  · change (dual χ.ω).case.anti = .a; rw [dual_case]; rfl
  · change IsRowDiagram (antitranspose χ.D); exact isRowDiagram_antitranspose hcol
  · change span (antitranspose χ.D) = span χ.D; exact span_antitranspose
  · change (dual χ.ω).anti.period = χ.ω.period; rw [period_anti, dual_period]
  · change (dual χ.ω).anti.width = χ.ω.width; rw [width_anti, dual_width hf]
  · exact IsLegalNonempty.isPhases_anti (⟨hdl, hdW⟩ : (dual χ.ω).IsLegalNonempty)
      (dual_isPhases_coin hl hc hf hph)

end SkewRibbonPeriod
