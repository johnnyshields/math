-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Reduction/One/WideRowCore.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Reduction/One/WideRowCore.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Reduction/One/WideRowCore.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Reduction.One.MixedCoreGap
import SkewRibbonPeriod.Reduction.OneClauses.CoinHeights
import SkewRibbonPeriod.Reduction.CounterpartCharge

/-!
# The charge of the counterpart from the core of the coincident source

Formalizes `shields-2026-skew-ribbon-period.tex`, appendix "Positive coincident attachment phases"
(`app:coincident`, `lem:coincident-width`, `eq:coincident-charge`): "The other reconstructed core
mark is ordinary; if its actual offset is `θ` and its original width is `w`, then `w ≥ u`,
`|θ| = w - u`."

`SourceCore` is what the charge argument consumes of the coincident source: an ordinary
offset-zero proper legal chart of period `A g` and width `u` on its core, a full-fiber core of the
joint area.  It comes from a `ReaderFrame` (`frame_core_chart`) and from a `CoinFrame`, whose outer
is only a ribbon (`sourceCore_of_coinFrame`).

* `unsigned_charge_core`: an ordinary counterpart has `|θ| + u = w`.
* `gap_mixed_core`: a mixed counterpart with phases `s, t` has `(s - t) + u = w`; its core chart keeps
  the gap (`mixed_core_gap`).

**Differs from the paper's route.**  The two arguments are `counterpart_unsigned_charge` over the
source core instead of the frame, so that a source whose outer is not yet known to be a line is
covered.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing SkewGluing.MarkedInner SkewMarkedFactor

/-- The core data of the coincident source consumed by the charge argument. -/
def SourceCore (n : ℕ) (S : Diagram) (A g u : ℕ) : Prop :=
  ∃ ψ : Chart, ψ.IsProperLegal ∧ ψ.IsChartOf (coreDiagram S) ∧
    ψ.period = ((A * g : ℕ) : ℤ) ∧ ψ.ω.width = u ∧ ψ.ω.IsOrdinary ∧ readoutOffset ψ.ω = 0 ∧
    (coreDiagram S).card = n ∧ FullFiberClass (coreDiagram S)

/-- `SourceCore` from a reader frame. -/
theorem sourceCore_of_reader {n : ℕ} (hJ : JointBelow n) {S P : Diagram} {χS : Chart}
    {A B g u m j k L r : ℕ} (hfr : ReaderFrame S χS A B g u m j k L r) (hSP : IsTransportOf S P)
    (hPc : IsConnectedSkew P) (hPn : P.card = n) : SourceCore n S A g u := by
  obtain ⟨ψ, h1, h2, h3, h4, h5, h6, -, h8, h9⟩ := frame_core_chart hJ hfr hSP hPc hPn
  exact ⟨ψ, h1, h2, h3, h4, h5, h6, h8, h9⟩

/-- `SourceCore` from a ribbon-outer frame of the coincident source. -/
theorem sourceCore_of_coinFrame {n : ℕ} (hJ : JointBelow n) {S P : Diagram} {χS : Chart}
    {A g u m : ℕ} (cf : CoinFrame S χS ((A * g : ℕ) : ℤ) u m) (hu2 : 2 ≤ u) (hm2 : 2 ≤ m)
    (hphase : phaseS χS.ω = phaseT χS.ω) (hSP : IsTransportOf S P) (hPc : IsConnectedSkew P)
    (hPn : P.card = n) : SourceCore n S A g u := by
  obtain ⟨hχS, ⟨t, hSt⟩, -⟩ := cf.minimal
  have hwpos : 0 < χS.ω.width := by rw [cf.width]; omega
  have hW : χS.ω.W.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro h
    have : χS.ω.width = 0 := by simp [width, span, contents, h]
    omega
  have hl : χS.ω.IsLegalNonempty := ⟨hχS.2.2.2, hW⟩
  obtain ⟨s, t', hph⟩ := hl.exists_phases
  have hst : s = t' := by
    obtain ⟨e1, e2⟩ := phase_eq hl hph
    rw [← e1, ← e2]
    exact hphase
  have hD2 : 2 ≤ span χS.D := by rw [cf.outer_span]; exact hm2
  obtain ⟨ψ, hψ, hψF, hψper, hψa, hψW, hψw, -, ⟨v, hψD⟩, hψph⟩ :=
    core_chart_coin_phases hl hχS.1 hD2 cf.case_a hph hst
  have eS : coreDiagram S = coreDiagram (χS.ω.compose χS.D) := by
    rw [hSt]; exact coreDiagram_translate (hχS.2.2.2.isConnectedSkew_compose hχS.1) t
  have eP := coreDiagram_of_transport hPc hSP
  rw [← eS] at hψF
  have hψl : ψ.ω.IsLegalNonempty := ⟨hψ.2.2.2, hψW⟩
  have hψo : ψ.ω.IsOrdinary := by
    unfold MarkedInner.IsOrdinary AttachCase.IsMixed; simp [hψa]
  have hψ0 : readoutOffset ψ.ω = 0 := by
    rw [readoutOffset_case_a hψl hψa hψph, hst, sub_self]
  have hcard : (coreDiagram S).card = n := by rw [eP, card_coreDiagram hPc]; exact hPn
  have hFF : FullFiberClass (coreDiagram S) := by
    have hz : ZeroFreeDiagram (coreDiagram S) := by
      rw [eP]; exact zeroFreeDiagram_coreDiagram hPc
    rcases core_full (by rw [hcard]; exact hJ) hz with ⟨hno, -⟩ | ⟨-, h⟩
    · exact absurd ⟨ψ, hψ, hψF⟩ hno
    · exact h
  refine ⟨ψ, hψ, hψF, ?_, by rw [hψw, cf.width], hψo, hψ0, hcard, hFF⟩
  change ψ.ω.period = _; rw [hψper]; exact cf.period

/-- **`eq:coincident-charge`, unsigned.**  An ordinary original counterpart `ρ` of period `B g`
has `|θ| + u = w`. -/
theorem unsigned_charge_core {n : ℕ} (hJ : JointBelow n) {S P Q : Diagram} {ρ : Chart}
    {A B g u : ℕ} (hc : SourceCore n S A g u) (hA2 : 2 ≤ A) (hB2 : 2 ≤ B)
    (hcop : Nat.Coprime A B) (hg : 0 < g) (hu2 : 2 ≤ u) (hSP : IsTransportOf S P)
    (hPc : IsConnectedSkew P) (hρ : ρ.IsProperLegal) (hρQ : ρ.IsChartOf Q)
    (hs : cellSchur P = cellSchur Q) (hper : ρ.period = ((B * g : ℕ) : ℤ))
    (hρo : ρ.ω.IsOrdinary) : |readoutOffset ρ.ω| + (u : ℤ) = ρ.ω.width := by
  obtain ⟨ψ, hψ, hψF, hpA, hψw, hψo, hψ0, hcard, hFF⟩ := hc
  have hQc : IsConnectedSkew Q := connected_of_isChartOf hρ hρQ
  obtain ⟨tQ, hQ⟩ := hρQ
  have eQ : coreDiagram Q = coreDiagram ρ.parent := by
    rw [hQ]; exact coreDiagram_translate (connected_of_chart_parent hρ) tQ
  have hsc : cellSchur (coreDiagram S) = cellSchur (coreDiagram Q) := by
    rw [coreDiagram_of_transport hPc hSP]; exact cellSchur_coreDiagram_eq hPc hQc hs
  have hcore : ∃ ψ' : Chart, ψ'.IsProperLegal ∧ ψ'.IsChartOf (coreDiagram Q) ∧
      ψ'.ω.period = ρ.ω.period ∧ ψ'.ω.width = ρ.ω.width ∧
      (ρ.ω.W.Nonempty → ψ'.ω.IsOrdinary → |readoutOffset ψ'.ω| = |readoutOffset ρ.ω|) := by
    by_cases hW : ρ.ω.W.Nonempty
    · obtain ⟨ψ', h1, h2, h3, h4, h5⟩ := core_chart_offset hρ hρo hW
      exact ⟨ψ', h1, by rw [eQ]; exact h2, h3, h4, fun _ ho => h5 ho⟩
    · obtain ⟨-, -, -, -, ψ', -, hψ', -, hψ'F, -, hψ'per, -, hψ'w, -, -, -, -⟩ :=
        coreChartPair_all mixedCoreChart hρ hρ ⟨tQ, hQ⟩ ⟨tQ, hQ⟩ rfl
      exact ⟨ψ', hψ', hψ'F, hψ'per, hψ'w, fun h => absurd h hW⟩
  obtain ⟨ψ', hψ', hψ'F, hψ'per, hψ'w, hψ'o⟩ := hcore
  have hpB : ψ'.period = ((B * g : ℕ) : ℤ) := by
    change ψ'.ω.period = _; rw [hψ'per]; exact hper
  have hnd1 : ¬ ψ.period ∣ ψ'.period := by
    rw [hpA, hpB]; exact not_dvd_of_coprime hA2 hcop hg
  have hnd2 : ¬ ψ'.period ∣ ψ.period := by
    rw [hpA, hpB]; exact not_dvd_of_coprime hB2 hcop.symm hg
  obtain ⟨g', hch, -⟩ := fresh_descent_chain n hJ _ _ ψ ψ' hψ hψF hψ' hψ'F hsc hcard hFF hnd1 hnd2
  obtain ⟨-, ho', hc⟩ := descent_charge hch hψ hψ' hψo hψ0
  rw [hψw, hψ'w] at hc
  have hW : ρ.ω.W.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro h
    have : ρ.ω.width = 0 := by simp [width, span, contents, h]
    have := abs_nonneg (readoutOffset ψ'.ω)
    omega
  rw [hψ'o hW ho'] at hc
  exact hc

/-- **`eq:coincident-charge` for a mixed counterpart.**  A mixed original counterpart `ρ` of period
`B g`, with phases `s, t`, has `(s - t) + u = w`. -/
theorem gap_mixed_core {n : ℕ} (hJ : JointBelow n) {S P Q : Diagram} {ρ : Chart}
    {A B g u : ℕ} (hc : SourceCore n S A g u) (hA2 : 2 ≤ A) (hB2 : 2 ≤ B)
    (hcop : Nat.Coprime A B) (hg : 0 < g) (hSP : IsTransportOf S P)
    (hPc : IsConnectedSkew P) (hρ : ρ.IsProperLegal) (hρQ : ρ.IsChartOf Q)
    (hs : cellSchur P = cellSchur Q) (hper : ρ.period = ((B * g : ℕ) : ℤ))
    (hm : ρ.ω.case.IsMixed) {s t : ℤ} (hph : ρ.ω.IsPhases s t) :
    (s - t) + (u : ℤ) = ρ.ω.width := by
  obtain ⟨ψ, hψ, hψF, hpA, hψw, hψo, hψ0, hcard, hFF⟩ := hc
  have hQc : IsConnectedSkew Q := connected_of_isChartOf hρ hρQ
  obtain ⟨tQ, hQ⟩ := hρQ
  have eQ : coreDiagram Q = coreDiagram ρ.parent := by
    rw [hQ]; exact coreDiagram_translate (connected_of_chart_parent hρ) tQ
  have hsc : cellSchur (coreDiagram S) = cellSchur (coreDiagram Q) := by
    rw [coreDiagram_of_transport hPc hSP]; exact cellSchur_coreDiagram_eq hPc hQc hs
  obtain ⟨ψ', h1, h2, h3, h4, h5⟩ := mixed_core_gap hρ hm hph
  have hψ'F : ψ'.IsChartOf (coreDiagram Q) := by rw [eQ]; exact h2
  have hpB : ψ'.period = ((B * g : ℕ) : ℤ) := by
    have : ψ'.period = ρ.period := h3
    rw [this]; exact hper
  have hnd1 : ¬ ψ.period ∣ ψ'.period := by
    rw [hpA, hpB]; exact not_dvd_of_coprime hA2 hcop hg
  have hnd2 : ¬ ψ'.period ∣ ψ.period := by
    rw [hpA, hpB]; exact not_dvd_of_coprime hB2 hcop.symm hg
  obtain ⟨g', hch, -⟩ := fresh_descent_chain n hJ _ _ ψ ψ' hψ hψF h1 hψ'F hsc hcard hFF hnd1 hnd2
  obtain ⟨-, ho', hc⟩ := descent_charge hch hψ h1 hψo hψ0
  rw [hψw, h4, h5 ho'] at hc
  exact hc

end SkewRibbonPeriod
