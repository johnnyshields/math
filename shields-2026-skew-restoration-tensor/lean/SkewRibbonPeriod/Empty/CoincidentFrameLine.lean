-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Empty/CoincidentFrameLine.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Empty/CoincidentFrameLine.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Empty/CoincidentFrameLine.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Empty.CoincidentRowFrame
import SkewRibbonPeriod.Reduction.CoincidentCoreChain
import SkewRibbonPeriod.Reduction.DescentCharge
import SkewRibbonPeriod.Reduction.CoreChartOffset
import SkewRibbonPeriod.Empty.MixedCoreOffset
import SkewRibbonPeriod.Empty.SeamRows
import SkewRibbonPeriod.Empty.SeamSplit

/-!
# The reader frame of a coincident line chart

Formalizes `shields-2026-skew-ribbon-period.tex`, appendix "Positive coincident attachment phases"
(`app:coincident`, `lem:coincident-width` and `lem:one-coincident-entry`): "Then `2 ≤ u < g`,
`w = u + k g` with `k ≥ 1` ... Full transports put both in the ordinary-(a) row frame."

Given the coincident side's outer is a line, the frame of the reader is assembled from the
comparison alone.

* `coin_row_frame`: a source-minimal coincident chart on a line outer is carried to the
  ordinary-(a) row frame on a transport of its parent, case (b) through whole antitransposition
  (`chart_anti`) and case (a) by `coin_row_frame_a`.
* `coin_reader_frame`: with `g` the gcd of the two periods, `A`, `B` the cofactors, the frame of
  the reader.  `u < g` is the zero-offset chain of the core (`zeroOffsetChain_of_descentChain`,
  `u < D₀ ∣ g`), and `w = u + k g` with `k ≥ 1` is `eq:coincident-charge` along the same descent
  chain (`descent_charge`), with `k = m A - j B` from the two spans.  The counterpart offset is
  nonzero: for an ordinary counterpart by `core_chart_offset` and its distinct phases, for a mixed
  one by `mixed_core_offset`.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing SkewGluing.MarkedInner SkewMarkedFactor

/-- A transport of the antitranspose is a transport. -/
theorem IsTransportOf.of_anti {S P : Diagram} (h : IsTransportOf S (antitranspose P)) :
    IsTransportOf S P := by
  obtain ⟨t, h | h⟩ := h
  · exact ⟨t, Or.inr h⟩
  · exact ⟨t, Or.inl (by rw [h, antitranspose_antitranspose])⟩

/-- **The coincident row frame of a line chart**, in either ordinary case. -/
theorem coin_row_frame {P : Diagram} {χ : Chart} (hχ : χ.IsSourceMinimal P)
    (hk : markKind χ.ω = .coincident) (hl : IsLine χ.D) :
    ∃ (S : Diagram) (χS : Chart), IsTransportOf S P ∧
      CoinRowFrame S χS χ.ω.period χ.ω.width (span χ.D) := by
  obtain ⟨hW, s, hph, hc | hc⟩ := coincident_data hχ.1.2.2.2 hk
  · exact coin_row_frame_a hχ hc hW hph hl
  have hln : χ.ω.IsLegalNonempty := ⟨hχ.1.2.2.2, hW⟩
  obtain ⟨h1, h2⟩ := chart_anti hχ.1 hW hχ.2.1
  have hmin := isSourceMinimal_anti_of hχ h1 h2 (by
    change toLex (χ.ω.anti.width, span χ.ω.anti.E) = _
    rw [width_anti, anti_E, span_antitranspose]; rfl)
  have hWa : (χ.ω.anti).W.Nonempty := by rw [anti_W]; exact hW.image _
  obtain ⟨S, χS, hT, hfr⟩ := coin_row_frame_a (χ := ⟨χ.D, χ.ω.anti⟩) hmin
    (by change χ.ω.case.anti = .a; rw [hc]; rfl) hWa (hln.isPhases_anti hph) hl
  refine ⟨S, χS, hT.of_anti, ?_⟩
  have e1 : χ.ω.anti.period = χ.ω.period := period_anti _
  have e2 : χ.ω.anti.width = χ.ω.width := width_anti _
  change CoinRowFrame S χS χ.ω.anti.period χ.ω.anti.width (span χ.D) at hfr
  rwa [e1, e2] at hfr

/-- **The core chart of a distinct counterpart**, with nonzero offset once ordinary. -/
theorem counterpart_core_chart {ρ : Chart} (hρ : ρ.IsProperLegal)
    (hk : markKind ρ.ω = .distinct) :
    ∃ ψ : Chart, ψ.IsProperLegal ∧ ψ.IsChartOf (coreDiagram ρ.parent) ∧
      ψ.period = ρ.period ∧ ψ.ω.width = ρ.ω.width ∧
      (ψ.ω.IsOrdinary → readoutOffset ψ.ω ≠ 0) := by
  by_cases hm : ρ.ω.case.IsMixed
  · exact mixed_core_offset hρ hm
  have ho : ρ.ω.IsOrdinary := hm
  have hw : ρ.ω.width ≠ 0 := by
    intro h; unfold markKind at hk; simp [h] at hk
  have hne : phaseS ρ.ω ≠ phaseT ρ.ω := by
    intro h; unfold markKind at hk; simp [hw, h] at hk
  have hW : ρ.ω.W.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]; intro h; exact hw (width_eq_zero_of_eq_empty h)
  have hl : ρ.ω.IsLegalNonempty := ⟨hρ.2.2.2, hW⟩
  obtain ⟨s, t, hph⟩ := hl.exists_phases
  obtain ⟨e1, e2⟩ := phase_eq hl hph
  have hst : s ≠ t := by rw [← e1, ← e2]; exact hne
  have hθ : readoutOffset ρ.ω ≠ 0 := by
    by_cases ha : ρ.ω.case = .a
    · rw [readoutOffset_case_a hl ha hph]; omega
    have hb : ρ.ω.case = .b := by
      unfold MarkedInner.IsOrdinary AttachCase.IsMixed at ho
      cases hc : ρ.ω.case <;> simp_all
    rw [readoutOffset_case_b hl hb (hl.isPhases_anti hph)]; omega
  obtain ⟨ψ, h1, h2, h3, h4, h5⟩ := core_chart_offset hρ ho hW
  refine ⟨ψ, h1, h2, h3, h4, fun hψo => ?_⟩
  have := h5 hψo
  intro h0
  rw [h0, abs_zero] at this
  exact hθ (abs_eq_zero.mp this.symm)

/-- **The core chart of a positive counterpart**: its offset is nonzero for a distinct mark and
zero for a coincident one, once the core mark is ordinary. -/
theorem counterpart_core_any {ρ : Chart} (hρ : ρ.IsProperLegal) (hk : markKind ρ.ω ≠ .empty) :
    ∃ ψ : Chart, ψ.IsProperLegal ∧ ψ.IsChartOf (coreDiagram ρ.parent) ∧
      ψ.period = ρ.period ∧ ψ.ω.width = ρ.ω.width ∧
      (ψ.ω.IsOrdinary → (markKind ρ.ω = .distinct → readoutOffset ψ.ω ≠ 0) ∧
        (markKind ρ.ω = .coincident → readoutOffset ψ.ω = 0)) := by
  by_cases hc : markKind ρ.ω = .coincident
  · have ho : ρ.ω.IsOrdinary := fun hm => by
      rw [markKind_distinct_of_mixed hρ hm] at hc; exact absurd hc (by decide)
    obtain ⟨hW, -⟩ := coincident_data hρ.2.2.2 hc
    obtain ⟨ψ, h1, h2, h3, h4, h5⟩ := core_chart_offset hρ ho hW
    refine ⟨ψ, h1, h2, h3, h4, fun hψo => ⟨fun h => absurd (h.symm.trans hc) (by decide),
      fun _ => ?_⟩⟩
    have := h5 hψo
    rw [readoutOffset_eq_zero_of_coincident hρ.2.2.2 ho hc, abs_zero] at this
    exact abs_eq_zero.mp this
  · have hd : markKind ρ.ω = .distinct := by
      cases h : markKind ρ.ω
      · exact absurd h hk
      · exact absurd h hc
      · rfl
    obtain ⟨ψ, h1, h2, h3, h4, h5⟩ := counterpart_core_chart hρ hd
    exact ⟨ψ, h1, h2, h3, h4, fun hψo => ⟨fun _ => h5 hψo,
      fun h => absurd (h.symm.trans hd) (by decide)⟩⟩

/-- A source-minimal coincident case-(a) chart on a transport of a parent, with ribbon outer. -/
structure CoinFrame (S : Diagram) (χS : Chart) (p : ℤ) (u m : ℕ) : Prop where
  minimal : χS.IsSourceMinimal S
  case_a : χS.ω.case = .a
  outer_ribbon : interior χS.D = ∅
  outer_span : span χS.D = m
  period : χS.ω.period = p
  width : χS.ω.width = u
  phases : ∃ s : ℤ, χS.ω.IsPhases s s

theorem CoinRowFrame.toCoinFrame {S : Diagram} {χS : Chart} {p : ℤ} {u m : ℕ}
    (h : CoinRowFrame S χS p u m) : CoinFrame S χS p u m :=
  ⟨h.minimal, h.case_a, (interior_eq_empty_iff_card_eq_span h.minimal.1.1.1).2
    (card_eq_span_of_line (Or.inl h.outer_row)), h.outer_span, h.period, h.width, h.phases⟩

/-- **The coincident case-(a) frame of a ribbon chart**: a source-minimal coincident chart on a
ribbon outer is carried, by whole antitransposition in case (b), to a source-minimal case-(a) chart
on the same outer and a transport of its parent. -/
theorem coin_ribbon_frame {P : Diagram} {χ : Chart} (hχ : χ.IsSourceMinimal P)
    (hk : markKind χ.ω = .coincident) (hI : interior χ.D = ∅) :
    ∃ (S : Diagram) (χS : Chart), IsTransportOf S P ∧ χS.D = χ.D ∧
      CoinFrame S χS χ.ω.period χ.ω.width (span χ.D) := by
  obtain ⟨hW, s, hph, hc | hc⟩ := coincident_data hχ.1.2.2.2 hk
  · exact ⟨P, χ, ⟨0, Or.inl (SkewGluing.translate_zero).symm⟩, rfl,
      ⟨hχ, hc, hI, rfl, rfl, rfl, ⟨s, hph⟩⟩⟩
  have hln : χ.ω.IsLegalNonempty := ⟨hχ.1.2.2.2, hW⟩
  obtain ⟨h1, h2⟩ := chart_anti hχ.1 hW hχ.2.1
  have hmin := isSourceMinimal_anti_of hχ h1 h2 (by
    change toLex (χ.ω.anti.width, span χ.ω.anti.E) = _
    rw [width_anti, anti_E, span_antitranspose]; rfl)
  refine ⟨antitranspose P, ⟨χ.D, χ.ω.anti⟩, ⟨0, Or.inr (SkewGluing.translate_zero).symm⟩, rfl,
    ⟨hmin, by change χ.ω.case.anti = .a; rw [hc]; rfl, hI, rfl, period_anti _, width_anti _,
      ⟨s, hln.isPhases_anti hph⟩⟩⟩

/-- **The arithmetic of the coincident frame** (`lem:coincident-width`, `lem:one-coincident-entry`).
`κ` is a source-minimal coincident chart, `ρ` a source-minimal positive chart on a Schur-equal
parent, and neither period divides the other; `χS` is a coincident case-(a) chart with ribbon outer
on a transport `S` of the parent of `κ`, of the same period, width and outer span.  With `g` the gcd
of the periods and `p = A g`, `q = B g`: `2 ≤ u < g`, the span equation `m A g + u = j B g + w`, and
`u < w` for a distinct `ρ`, `w = u` for a coincident one. -/
theorem coin_frame_arith {n : ℕ} (hJ : JointBelow n) {P Q S : Diagram}
    {κ ρ χS : Chart} (hκ : κ.IsSourceMinimal P) (hρ : ρ.IsSourceMinimal Q) (hPn : P.card = n)
    (hs : cellSchur P = cellSchur Q) (hk' : markKind ρ.ω ≠ .empty)
    (hnd1 : ¬ κ.period ∣ ρ.period) (hnd2 : ¬ ρ.period ∣ κ.period) (hSP : IsTransportOf S P)
    (cr : CoinFrame S χS κ.ω.period κ.ω.width (span κ.D)) :
    ∃ A B g : ℕ,
      κ.period = ((A * g : ℕ) : ℤ) ∧ ρ.period = ((B * g : ℕ) : ℤ) ∧ 2 ≤ A ∧ 2 ≤ B ∧
      Nat.Coprime A B ∧ 2 ≤ κ.ω.width ∧ κ.ω.width < g ∧
      HasPHeights S g κ.ω.width ∧ span S = span κ.D * A * g + κ.ω.width ∧
      (phaseS χS.ω = phaseT χS.ω ∧ 0 < phaseS χS.ω ∧ phaseS χS.ω < κ.ω.width) ∧
      span κ.D * A * g + κ.ω.width = span ρ.D * B * g + ρ.ω.width ∧
      (markKind ρ.ω = .distinct → κ.ω.width < ρ.ω.width) ∧
      (markKind ρ.ω = .coincident → ρ.ω.width = κ.ω.width) := by
  -- the two periods and their gcd
  have hp2 : 2 ≤ κ.period := period_ge_two hκ.1
  have hq2 : 2 ≤ ρ.period := period_ge_two hρ.1
  set pn := κ.period.toNat with hpn
  set qn := ρ.period.toNat with hqn
  have hpc : κ.period = (pn : ℤ) := (Int.toNat_of_nonneg (by omega)).symm
  have hqc : ρ.period = (qn : ℤ) := (Int.toNat_of_nonneg (by omega)).symm
  have hpn0 : 2 ≤ pn := by have := hpc ▸ hp2; omega
  have hqn0 : 2 ≤ qn := by have := hqc ▸ hq2; omega
  set g := Nat.gcd pn qn with hg
  have hg0 : 0 < g := Nat.gcd_pos_of_pos_left _ (by omega)
  set A := pn / g with hA
  set B := qn / g with hB
  have hAg : A * g = pn := Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
  have hBg : B * g = qn := Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)
  have hcop : Nat.Coprime A B := Nat.coprime_div_gcd_div_gcd hg0
  clear_value A B
  have hA2 : 2 ≤ A := by
    by_contra h
    have hA1 : A = 1 := by
      rcases Nat.lt_or_ge A 1 with h0 | h0
      · have : A = 0 := by omega
        rw [this, zero_mul] at hAg; omega
      · omega
    apply hnd1
    rw [hpc, hqc]
    exact Int.natCast_dvd_natCast.mpr (by rw [← hAg, hA1, one_mul]; exact Nat.gcd_dvd_right _ _)
  have hB2 : 2 ≤ B := by
    by_contra h
    have hB1 : B = 1 := by
      rcases Nat.lt_or_ge B 1 with h0 | h0
      · have : B = 0 := by omega
        rw [this, zero_mul] at hBg; omega
      · omega
    apply hnd2
    rw [hpc, hqc]
    exact Int.natCast_dvd_natCast.mpr (by rw [← hBg, hB1, one_mul]; exact Nat.gcd_dvd_left _ _)
  -- the frame chart and its coincident phase
  obtain ⟨s, hph⟩ := cr.phases
  have hχS := cr.minimal
  obtain ⟨⟨hD, hDc, hEc, hω⟩, ⟨t, hSt⟩, -⟩ := hχS
  obtain ⟨hs1, hs2, -, hs4, -, -⟩ := id hph
  have hwz : (χS.ω.width : ℤ) = χS.ω.widthZ := rfl
  have hW : χS.ω.W.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro h
    have := width_eq_zero_of_eq_empty h
    omega
  have hl' : χS.ω.IsLegalNonempty := ⟨hω, hW⟩
  have hD2 : 2 ≤ span χS.D := two_le_span_of_two_le_card hD hDc
  obtain ⟨ψ, hψ, hψF, hψper, hψa, hψW, hψw, -, ⟨v, hψD⟩, hψph⟩ :=
    core_chart_coin_phases hl' hD hD2 cr.case_a hph rfl
  -- the cores
  have hPc : IsConnectedSkew P := connected_of_isChartOf hκ.1 hκ.2.1
  have hQc : IsConnectedSkew Q := connected_of_isChartOf hρ.1 hρ.2.1
  have eS : coreDiagram S = coreDiagram (χS.ω.compose χS.D) := by
    rw [hSt]; exact coreDiagram_translate (hω.isConnectedSkew_compose hD) t
  have eP := coreDiagram_of_transport hPc hSP
  rw [← eS] at hψF
  have hψl : ψ.ω.IsLegalNonempty := ⟨hψ.2.2.2, hψW⟩
  have hψo : ψ.ω.IsOrdinary := by
    unfold MarkedInner.IsOrdinary AttachCase.IsMixed; simp [hψa]
  have hψ0 : readoutOffset ψ.ω = 0 := by
    unfold readoutOffset
    simp only [hψa, reduceCtorEq, ite_false]
    rw [ordTheta_eq_phases hψl hψph, sub_self]
  have hψI : interior ψ.D = ∅ := by
    rw [hψD]
    exact (interior_translate_eq_empty v).2 (interior_coreDiagram_eq_empty hD cr.outer_ribbon)
  -- the counterpart core chart
  obtain ⟨ψ', hψ', hψ'F, hψ'per, hψ'w, hψ'θ⟩ := counterpart_core_any hρ.1 hk'
  obtain ⟨t', hQt⟩ := hρ.2.1
  have hρP : IsConnectedSkew ρ.parent := hρ.1.2.2.2.isConnectedSkew_compose hρ.1.1
  have eQ : coreDiagram Q = coreDiagram ρ.parent := by
    rw [hQt]; exact coreDiagram_translate hρP t'
  rw [← eQ] at hψ'F
  have hsc : cellSchur (coreDiagram S) = cellSchur (coreDiagram Q) := by
    rw [eP]; exact cellSchur_coreDiagram_eq hPc hQc hs
  have hcard : (coreDiagram S).card = n := by rw [eP, card_coreDiagram hPc]; exact hPn
  have hFF : FullFiberClass (coreDiagram S) := by
    have hz : ZeroFreeDiagram (coreDiagram S) := by
      rw [eP]; exact zeroFreeDiagram_coreDiagram hPc
    rcases core_full (by rw [hcard]; exact hJ) hz with ⟨hno, -⟩ | ⟨-, h⟩
    · exact absurd ⟨ψ, hψ, hψF⟩ hno
    · exact h
  have hpA : ψ.period = κ.period := by
    change ψ.ω.period = _; rw [hψper, cr.period]; rfl
  have hnd1' : ¬ ψ.period ∣ ψ'.period := by rw [hpA, hψ'per]; exact hnd1
  have hnd2' : ¬ ψ'.period ∣ ψ.period := by rw [hpA, hψ'per]; exact hnd2
  obtain ⟨g', hch, -⟩ := fresh_descent_chain n hJ _ _ ψ ψ' hψ hψF hψ' hψ'F hsc hcard hFF
    hnd1' hnd2'
  obtain ⟨D₀, d1, d2, hz⟩ := zeroOffsetChain_of_descentChain hch hψ hψF hψo hψ0 hψI
  obtain ⟨-, hψ'o, hcharge⟩ := descent_charge hch hψ hψ' hψo hψ0
  -- `u < g`
  set u := κ.ω.width with hu
  have hψu : ψ.ω.width = u := by rw [hψw, cr.width]
  rw [hψu] at hz hcharge
  have huD := (hasPHeights_of_chain hz).2.1
  have hD₀g : D₀ ∣ g := by
    rw [hpA, hpc] at d1
    rw [hψ'per, hqc] at d2
    exact Nat.dvd_gcd (Int.natCast_dvd_natCast.mp d1) (Int.natCast_dvd_natCast.mp d2)
  have hug : u < g := lt_of_lt_of_le huD (Nat.le_of_dvd hg0 hD₀g)
  have hu2 : 2 ≤ u := by rw [← cr.width]; omega
  -- the counterpart width
  set w := ρ.ω.width with hw
  rw [hψ'w] at hcharge
  obtain ⟨hθd, hθc⟩ := hψ'θ hψ'o
  -- the two spans
  set m := span κ.D with hm
  set j := span ρ.D with hj
  have hspS : span S = m * pn + u := by
    rw [hSt, span_translate]
    have e := span_compose hD hω
    have : ((span (χS.ω.compose χS.D) : ℕ) : ℤ) = ((m * pn + u : ℕ) : ℤ) := by
      rw [e, cr.outer_span, cr.period, cr.width]; push_cast
      change (m : ℤ) * κ.period + u = _
      rw [hpc]
    exact_mod_cast this
  have hspQ : span Q = j * qn + w := by
    rw [hQt, span_translate]
    have e := span_compose hρ.1.1 hρ.1.2.2.2
    have : ((span ρ.parent : ℕ) : ℤ) = ((j * qn + w : ℕ) : ℤ) := by
      change ((span (ρ.ω.compose ρ.D) : ℕ) : ℤ) = _
      rw [e]; push_cast
      change (j : ℤ) * ρ.period + w = _
      rw [hqc]
    exact_mod_cast this
  have hspPQ : span P = span Q := span_eq_of_cellSchur_eq hPc hQc hs
  have hspS0 := hspS
  have hSc : IsConnectedSkew S := by
    rw [hSt]; exact isConnectedSkew_translate t (hω.isConnectedSkew_compose hD)
  have hspS' : span S = m * A * g + u := by rw [hspS0, mul_assoc, hAg]
  have hPg : HasPHeights S g u := hasPHeights_of_core_chain hSc hz hD₀g hg0 hug hspS'
  rw [span_of_transport hSP] at hspS
  have heq : m * A * g + u = j * B * g + w := by
    rw [mul_assoc, mul_assoc, hAg, hBg, ← hspS, ← hspQ, hspPQ]
  refine ⟨A, B, g, by rw [hAg]; exact hpc, by rw [hBg]; exact hqc, hA2, hB2,
    hcop, hu2, hug, hPg, hspS', ?_, heq, fun hd => ?_, fun hc => ?_⟩
  · obtain ⟨e1, e2⟩ := phase_eq hl' hph
    rw [e1, e2]
    refine ⟨rfl, by omega, ?_⟩
    rw [← cr.width]; omega
  · have := abs_pos.mpr (hθd hd)
    omega
  · rw [hθc hc, abs_zero, zero_add] at hcharge
    omega

/-- **The data of the reader frame of a coincident line chart**: `coin_frame_arith` in the
ordinary-(a) row frame. -/
theorem coin_frame_data {n : ℕ} (hJ : JointBelow n) {P Q : Diagram}
    {κ ρ : Chart} (hκ : κ.IsSourceMinimal P) (hρ : ρ.IsSourceMinimal Q) (hPn : P.card = n)
    (hs : cellSchur P = cellSchur Q) (hk : markKind κ.ω = .coincident)
    (hk' : markKind ρ.ω ≠ .empty) (hl : IsLine κ.D)
    (hnd1 : ¬ κ.period ∣ ρ.period) (hnd2 : ¬ ρ.period ∣ κ.period) :
    ∃ (S : Diagram) (χS : Chart) (A B g : ℕ),
      CoinRowFrame S χS κ.ω.period κ.ω.width (span κ.D) ∧ IsTransportOf S P ∧
      κ.period = ((A * g : ℕ) : ℤ) ∧ ρ.period = ((B * g : ℕ) : ℤ) ∧ 2 ≤ A ∧ 2 ≤ B ∧
      Nat.Coprime A B ∧ 2 ≤ κ.ω.width ∧ κ.ω.width < g ∧
      (phaseS χS.ω = phaseT χS.ω ∧ 0 < phaseS χS.ω ∧ phaseS χS.ω < κ.ω.width) ∧
      span κ.D * A * g + κ.ω.width = span ρ.D * B * g + ρ.ω.width ∧
      (markKind ρ.ω = .distinct → κ.ω.width < ρ.ω.width) ∧
      (markKind ρ.ω = .coincident → ρ.ω.width = κ.ω.width) := by
  obtain ⟨S, χS, hSP, cr⟩ := coin_row_frame hκ hk hl
  obtain ⟨A, B, g, h1, h2, h3, h4, h5, h6, h7, -, -, h8⟩ :=
    coin_frame_arith hJ hκ hρ hPn hs hk' hnd1 hnd2 hSP cr.toCoinFrame
  exact ⟨S, χS, A, B, g, cr, hSP, h1, h2, h3, h4, h5, h6, h7, h8⟩

/-- **The frame of the reader for a coincident line chart against a distinct counterpart**
(`lem:one-coincident-entry`): the regime `L = m A = j B + k`, `k ≥ 1`. -/
theorem coin_reader_frame {n : ℕ} (hJ : JointBelow n) {P Q : Diagram}
    {κ ρ : Chart} (hκ : κ.IsSourceMinimal P) (hρ : ρ.IsSourceMinimal Q) (hPn : P.card = n)
    (hs : cellSchur P = cellSchur Q) (hk : markKind κ.ω = .coincident)
    (hk' : markKind ρ.ω = .distinct) (hl : IsLine κ.D)
    (hnd1 : ¬ κ.period ∣ ρ.period) (hnd2 : ¬ ρ.period ∣ κ.period) :
    ∃ (S : Diagram) (χS : Chart) (A B g u m j k L r : ℕ),
      ReaderFrame S χS A B g u m j k L r ∧ IsTransportOf S P ∧
      κ.period = ((A * g : ℕ) : ℤ) ∧ ρ.period = ((B * g : ℕ) : ℤ) ∧ κ.ω.width = u := by
  obtain ⟨S, χS, A, B, g, cr, hSP, hA, hB, hA2, hB2, hcop, hu2, hug, hph, heq, hd, -⟩ :=
    coin_frame_data hJ hκ hρ hPn hs hk (by rw [hk']; decide) hl hnd1 hnd2
  have hwu := hd hk'
  set m := span κ.D
  set j := span ρ.D
  have hm2 : 2 ≤ m := two_le_span_of_two_le_card hκ.1.1 hκ.1.2.1
  have hj2 : 2 ≤ j := two_le_span_of_two_le_card hρ.1.1 hρ.1.2.1
  have hlt : j * B < m * A := by
    by_contra hc
    have : m * A * g ≤ j * B * g := Nat.mul_le_mul_right g (by omega)
    omega
  refine ⟨S, χS, A, B, g, κ.ω.width, m, j, m * A - j * B, m * A, m * A - B,
    ⟨cr.minimal, cr.case_a, cr.outer_row, cr.outer_span, hm2, by rw [cr.period]; exact hA,
      cr.width, hu2, hug, hph, hA2, hB2, hcop, rfl,
      Or.inr ⟨hm2, hj2, by omega, by omega⟩, rfl⟩, hSP, hA, hB, rfl⟩

/-- A mark that is neither empty nor coincident is distinct. -/
theorem markKind_distinct {η : MarkedInner} (h1 : markKind η ≠ .empty)
    (h2 : markKind η ≠ .coincident) : markKind η = .distinct := by
  cases h : markKind η
  · exact absurd h h1
  · exact absurd h h2
  · rfl

/-- **The coincident-side outer is a line** (`lem:one-coincident-entry`, "The coincident-side
outer is a line"), the clause of the indicator argument the frame rests on. -/
def OneCoincidentLine : Prop :=
  ∀ {n : ℕ} {F H : Diagram} {χ χ' : Chart} (c : Comparison n F H χ χ'), ¬ c.q ∣ c.p →
    OneCoincidentCase c →
      (markKind χ.ω = .coincident → IsLine χ.D) ∧ (markKind χ'.ω = .coincident → IsLine χ'.D)

/-- **`OneCoincidentFrame`** from the line outer of the coincident side. -/
theorem oneCoincidentFrame_of_line (hL : OneCoincidentLine) : OneCoincidentFrame := by
  intro n F H χ χ' c hnd hcase
  have hl := hL c hnd hcase
  obtain ⟨he, he', hcoin, hnot, -⟩ := hcase
  have hp2 : 2 ≤ χ.period := period_ge_two c.minF.1
  have hq2 : 2 ≤ χ'.period := period_ge_two c.minH.1
  have hlt := c.larger
  have hnd' : ¬ χ.period ∣ χ'.period := fun h => by
    have := Int.le_of_dvd (by omega) h; omega
  have hnd2 : ¬ χ'.period ∣ χ.period := fun h => by
    apply hnd
    have e1 : χ.period = (c.p : ℤ) := (Int.toNat_of_nonneg (by omega)).symm
    have e2 : χ'.period = (c.q : ℤ) := (Int.toNat_of_nonneg (by omega)).symm
    rw [e1, e2] at h
    exact Int.natCast_dvd_natCast.mp h
  have hFc : IsConnectedSkew F := connected_of_isChartOf c.minF.1 c.minF.2.1
  have hHc : IsConnectedSkew H := connected_of_isChartOf c.minH.1 c.minH.2.1
  rcases hcoin with hk | hk
  · have hk' := markKind_distinct he' fun h => hnot ⟨hk, h⟩
    obtain ⟨S, χS, A, B, g, u, m, j, k, L, r, hfr, hSP, hA, hB, hu⟩ :=
      coin_reader_frame c.joint c.minF c.minH c.area c.schur hk hk' (hl.1 hk) hnd' hnd2
    exact ⟨S, χS, A, B, g, u, m, j, k, L, r, hfr, Or.inl ⟨hk, hSP, hA, hB, hu⟩⟩
  · have hk' := markKind_distinct he fun h => hnot ⟨h, hk⟩
    have hHn : H.card = n := by
      rw [← c.area]; exact card_eq_of_cellSchur_eq hFc hHc.1 c.schur.symm
    obtain ⟨S, χS, A, B, g, u, m, j, k, L, r, hfr, hSP, hA, hB, hu⟩ :=
      coin_reader_frame c.joint c.minH c.minF hHn c.schur.symm hk hk' (hl.2 hk) hnd2 hnd'
    exact ⟨S, χS, A, B, g, u, m, j, k, L, r, hfr, Or.inr ⟨hk, hSP, hA, hB, hu⟩⟩

/-- A row of `B μ` cells is `Row_μ ∘_∅ Row_B` up to translation. -/
theorem row_eq_compose {D : Diagram} (hD : IsConnectedSkew D) (hDr : IsRowDiagram D) {B μ : ℕ}
    (hB : 2 ≤ B) (hμ : 1 ≤ μ) (hc : D.card = B * μ) :
    ∃ v : ℤ × ℤ,
      D = translate v ((emptyMarkH (rowCells 0 (B : ℤ))).compose (rowCells 0 (μ : ℤ))) := by
  have hV : IsConnectedSkew (rowCells 0 (B : ℤ)) := isConnectedSkew_rowCells (by omega)
  have hVB : (rowCells 0 (B : ℤ)).card = B := SkewGluing.card_rowCells B
  have hT : IsConnectedSkew (rowCells 0 (μ : ℤ)) := isConnectedSkew_rowCells (by omega)
  have hTk : (rowCells 0 (μ : ℤ)).card = μ := SkewGluing.card_rowCells μ
  have hTr : IsRowDiagram (rowCells 0 (μ : ℤ)) :=
    ⟨0, fun x hx => (mem_rowCells.mp (show (x.1, x.2) ∈ rowCells 0 (μ : ℤ) from hx)).1⟩
  have hVr : IsRowDiagram (rowCells 0 (B : ℤ)) :=
    ⟨0, fun x hx => (mem_rowCells.mp (show (x.1, x.2) ∈ rowCells 0 (B : ℤ) from hx)).1⟩
  have hK := (emptyMarkH_isLegal hV).isConnectedSkew_compose hT
  have hKr : IsRowDiagram ((emptyMarkH (rowCells 0 (B : ℤ))).compose (rowCells 0 (μ : ℤ))) := by
    have hp := cellProfile_compose_row hV hVr (by rw [hVB]; exact hB) hT
    have h1 := (cellProfile_spec hK).1
    have h2 := (cellProfile_spec hT).1
    rw [hp] at h1
    rw [numRows_eq_one_of_isRow hT.2.1 hTr] at h2
    simp only at h1
    exact isRowDiagram_of_numRows_eq_one (by omega)
  have hKc : ((emptyMarkH (rowCells 0 (B : ℤ))).compose (rowCells 0 (μ : ℤ))).card = B * μ := by
    have := card_compose_empty_ribbon_inner (ω := emptyMarkH (rowCells 0 (B : ℤ)))
      (isRibbon_of_interior hV (by
        change interior (rowCells 0 (B : ℤ)) = ∅
        rw [interior_eq_empty_iff_card_eq_span hV.1]
        exact card_eq_span_of_line (Or.inl hVr)))
      ⟨rfl, rfl, rfl⟩ hT.2.1
    rw [this, hTk]; change μ * (rowCells 0 (B : ℤ)).card = B * μ; rw [hVB, mul_comm]
  exact eq_translate_of_row hK hD hKr hDr (by rw [hc, hKc])

/-- **A line outer of `B μ` cells, `μ ≥ 2`, carries the line factor `V_B`.** -/
theorem line_factor {D : Diagram} (hD : IsConnectedSkew D) (hl : IsLine D) {B μ : ℕ}
    (hB : 2 ≤ B) (hμ : 2 ≤ μ) (hc : D.card = B * μ) :
    (∃ (D₁ : Diagram) (v : ℤ × ℤ), IsConnectedSkew D₁ ∧ interior D₁ = ∅ ∧ 2 ≤ D₁.card ∧
        D = translate v ((emptyMarkH (rowCells 0 (B : ℤ))).compose D₁)) ∨
      (∃ (D₁ : Diagram) (v : ℤ × ℤ), IsConnectedSkew D₁ ∧ interior D₁ = ∅ ∧ 2 ≤ D₁.card ∧
        D = translate v ((emptyMarkH (antitranspose (rowCells 0 (B : ℤ)))).compose D₁)) := by
  have hT : IsConnectedSkew (rowCells 0 (μ : ℤ)) := isConnectedSkew_rowCells (by omega)
  have hTr : IsRowDiagram (rowCells 0 (μ : ℤ)) :=
    ⟨0, fun x hx => (mem_rowCells.mp (show (x.1, x.2) ∈ rowCells 0 (μ : ℤ) from hx)).1⟩
  have hTI : interior (rowCells 0 (μ : ℤ)) = ∅ := by
    rw [interior_eq_empty_iff_card_eq_span hT.1]; exact card_eq_span_of_line (Or.inl hTr)
  have hV : IsConnectedSkew (rowCells 0 (B : ℤ)) := isConnectedSkew_rowCells (by omega)
  rcases hl with hr | hcol
  · obtain ⟨v, hv⟩ := row_eq_compose hD hr hB (by omega) hc
    exact Or.inl ⟨rowCells 0 (μ : ℤ), v, hT, hTI, by rw [SkewGluing.card_rowCells]; exact hμ, hv⟩
  · have hDa := isConnectedSkew_antitranspose hD
    obtain ⟨v, hv⟩ := row_eq_compose hDa (isRowDiagram_antitranspose hcol) hB (by omega : 1 ≤ μ)
      (by rw [card_antitranspose]; exact hc)
    refine Or.inr ⟨antitranspose (rowCells 0 (μ : ℤ)), atVec v, isConnectedSkew_antitranspose hT,
      (interior_antitranspose_eq_empty hT.1).2 hTI,
      by rw [card_antitranspose, SkewGluing.card_rowCells]; exact hμ, ?_⟩
    have h1 : D = antitranspose (antitranspose D) := antitranspose_antitranspose.symm
    rw [h1, hv, antitranspose_translate,
      MarkedInner.antitranspose_compose_of_isLegal (emptyMarkH_isLegal hV) hT, emptyMarkH_anti hV]
    have := compose_emptyMarks_antitranspose (D := antitranspose (rowCells 0 (μ : ℤ)))
      (isConnectedSkew_antitranspose hT).2.1 (antitranspose (rowCells 0 (B : ℤ)))
    rw [antitranspose_antitranspose] at this
    rw [this]

/-- An empty mark on a translate composes to a translate. -/
theorem emptyMarkH_translate_compose (u : ℤ × ℤ) (X : Diagram) {T : Diagram} (hT : T.Nonempty) :
    (emptyMarkH (translate u X)).compose T = translate u ((emptyMarkH X).compose T) :=
  compose_translate_inner (ω := emptyMarkH (translate u X)) (ω₀ := emptyMarkH X) u rfl
    (by change (∅ : Diagram) = (∅ : Diagram).image (· + u); exact (Finset.image_empty _).symm)
    (by change vH (translate u X) = vH X; exact vH_translate u X) rfl hT

/-- **An outer line split with factor `V_B` in normal form.** -/
theorem lineSplit_normal {D : Diagram} {B : ℕ} (h : OuterLineSplit D B) :
    (∃ (D₁ : Diagram) (v : ℤ × ℤ), IsConnectedSkew D₁ ∧ interior D₁ = ∅ ∧ 2 ≤ D₁.card ∧
        D = translate v ((emptyMarkH (rowCells 0 (B : ℤ))).compose D₁)) ∨
      (∃ (D₁ : Diagram) (v : ℤ × ℤ), IsConnectedSkew D₁ ∧ interior D₁ = ∅ ∧ 2 ≤ D₁.card ∧
        D = translate v ((emptyMarkH (antitranspose (rowCells 0 (B : ℤ)))).compose D₁)) := by
  obtain ⟨T, V, v, hT, hTI, hT2, hV, hVl, hVc, hD⟩ := h
  rcases hVl with hr | hcol
  · obtain ⟨u, hu⟩ := exists_translate_rowCells_of_isRow hV hr
    rw [hVc] at hu
    refine Or.inl ⟨T, v + u, hT, hTI, hT2, ?_⟩
    rw [hD, hu, emptyMarkH_translate_compose u _ hT.2.1, SkewGluing.translate_translate]
  · have hVa := isConnectedSkew_antitranspose hV
    obtain ⟨u, hu⟩ := exists_translate_rowCells_of_isRow hVa (isRowDiagram_antitranspose hcol)
    rw [card_antitranspose, hVc] at hu
    have hV' : V = translate (atVec u) (antitranspose (rowCells 0 (B : ℤ))) := by
      rw [← antitranspose_translate, ← hu, antitranspose_antitranspose]
    refine Or.inr ⟨T, v + atVec u, hT, hTI, hT2, ?_⟩
    rw [hD, hV', emptyMarkH_translate_compose _ _ hT.2.1, SkewGluing.translate_translate]

/-- **The larger-period outer is a line or carries the line factor `V_B`** (`lem:mark-pair` and
the paragraph after it, "the row orientation gives `B₀`-divisibility of every actual row length,
and the column orientation gives its genuine column version"), with `B = q / gcd(p, q)`: the
clause of the indicator argument the two-coincident split rests on. -/
def TwoCoincidentLine : Prop :=
  ∀ {n : ℕ} {F H : Diagram} {χ χ' : Chart} (c : Comparison n F H χ χ'), ¬ c.q ∣ c.p →
    markKind χ.ω = .coincident → markKind χ'.ω = .coincident →
      IsLine χ.D ∨ OuterLineSplit χ.D (c.q / Nat.gcd c.p c.q)

/-- The cofactors of the gcd of two periods neither of which divides the other. -/
theorem gcd_cofactors {p q : ℕ} (hq : 0 < q) (h1 : ¬ q ∣ p) (h2 : ¬ p ∣ q) :
    2 ≤ p / Nat.gcd p q ∧ 2 ≤ q / Nat.gcd p q ∧
      q / Nat.gcd p q * p = p / Nat.gcd p q * q := by
  have hgp := Nat.gcd_dvd_left p q
  have hgq := Nat.gcd_dvd_right p q
  have hp1 := Nat.div_mul_cancel hgp
  have hq1 := Nat.div_mul_cancel hgq
  generalize Nat.gcd p q = g at hgp hgq hp1 hq1 ⊢
  generalize p / g = a at hp1 ⊢
  generalize q / g = b at hq1 ⊢
  subst hp1 hq1
  refine ⟨?_, ?_, by ring⟩
  · by_contra h
    interval_cases a
    · exact h1 (by simp)
    · exact h2 (by rw [one_mul]; exact Dvd.intro_left _ rfl)
  · by_contra h
    interval_cases b
    · simp at hq
    · exact h1 (by rw [one_mul]; exact Dvd.intro_left _ rfl)

/-- **`TwoCoincidentSplit`** from the line outer of the larger-period side. -/
theorem twoCoincidentSplit_of_line (hL : TwoCoincidentLine) : TwoCoincidentSplit := by
  intro n F H χ χ' c hnd hk hk'
  have hp2 : 2 ≤ χ.period := period_ge_two c.minF.1
  have hq2 : 2 ≤ χ'.period := period_ge_two c.minH.1
  have hlt := c.larger
  have e1 : χ.period = (c.p : ℤ) := (Int.toNat_of_nonneg (by omega)).symm
  have e2 : χ'.period = (c.q : ℤ) := (Int.toNat_of_nonneg (by omega)).symm
  have hnd' : ¬ χ.period ∣ χ'.period := fun h => by
    have := Int.le_of_dvd (by omega) h; omega
  have hnd2 : ¬ χ'.period ∣ χ.period := fun h => by
    apply hnd
    rw [e1, e2] at h
    exact Int.natCast_dvd_natCast.mp h
  rcases hL c hnd hk hk' with hl | hsplit
  swap
  · -- the line factor `V_B`, `B = q / gcd(p, q)`
    left
    have hq0 : 0 < c.q := c.q_pos
    have hpq : ¬ c.p ∣ c.q := fun h => absurd (Nat.le_of_dvd hq0 h) (by have := c.q_lt_p; omega)
    obtain ⟨hA2, hB2, he⟩ := gcd_cofactors hq0 hnd hpq
    refine ⟨c.p / Nat.gcd c.p c.q, c.q / Nat.gcd c.p c.q, hA2, hB2, ?_, lineSplit_normal hsplit⟩
    rw [e1, e2]; exact_mod_cast he
  obtain ⟨S, χS, A, B, g, cr, hSP, hA, hB, hA2, hB2, hcop, hu2, hug, hph, heq, -, hw⟩ :=
    coin_frame_data c.joint c.minF c.minH c.area c.schur hk (by rw [hk']; decide) hl hnd' hnd2
  rw [hw hk'] at heq
  set m := span χ.D
  set j := span χ'.D
  have hg : 0 < g := by omega
  have hmj : m * A = j * B := by
    have : m * A * g = j * B * g := by omega
    exact Nat.eq_of_mul_eq_mul_right hg this
  have hBm : B ∣ m := (Nat.Coprime.dvd_mul_right hcop.symm).mp ⟨j, by rw [hmj, mul_comm]⟩
  obtain ⟨μ, hμ⟩ := hBm
  have hm2 : 2 ≤ m := two_le_span_of_two_le_card c.minF.1.1 c.minF.1.2.1
  have hμ1 : 1 ≤ μ := by
    rcases Nat.eq_zero_or_pos μ with h | h
    · rw [h, mul_zero] at hμ; omega
    · exact h
  rcases Nat.lt_or_ge μ 2 with hμ2 | hμ2
  · -- `μ = 1`: the frame of the reader with `L = A B`
    have hμ1' : μ = 1 := by omega
    rw [hμ1', mul_one] at hμ
    right
    refine ⟨S, χS, A, B, g, χ.ω.width, m, A, 0, m * A, m * A - B,
      ⟨cr.minimal, cr.case_a, cr.outer_row, cr.outer_span, hm2, by rw [cr.period]; exact hA,
        cr.width, hu2, hug, hph, hA2, hB2, hcop, rfl, Or.inl ⟨by rw [hμ, mul_comm], hμ⟩, rfl⟩,
      Or.inl ⟨hk, hSP, hA, hB, rfl⟩⟩
  · -- `μ ≥ 2`: the line factor `V_B`
    left
    have hcard : χ.D.card = B * μ := by
      rw [card_eq_span_of_line hl]; exact hμ
    refine ⟨A, B, hA2, hB2, ?_, line_factor c.minF.1.1 hl hB2 hμ2 hcard⟩
    rw [hA, hB]; push_cast; ring

end SkewRibbonPeriod
