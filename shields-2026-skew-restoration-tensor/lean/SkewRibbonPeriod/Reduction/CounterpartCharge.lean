-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Reduction/CounterpartCharge.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Reduction/CounterpartCharge.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Reduction/CounterpartCharge.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Reduction.CoincidentClock
import SkewRibbonPeriod.Reduction.CoreChartOffset

/-!
# The coincident charge of the original counterpart

Formalizes `shields-2026-skew-ribbon-period.tex`, appendix "Positive coincident attachment phases"
(`app:coincident`, `lem:coincident-width`, `eq:coincident-charge`): "The other reconstructed core
mark is ordinary; if its actual offset is `θ` and its original width is `w`, then `w ≥ u`,
`|θ| = w - u`", and (`lem:one-coincident-entry`) "The wider side has an original row outer".

* `frame_core_chart`: the core chart of the frame chart of the coincident source is ordinary of
  offset zero with a ribbon outer, and the core class has full fibers.
* `counterpart_unsigned_charge`: an ordinary original counterpart of the coincident source has
  `|θ| + u = w`.  The core chart of the counterpart keeps `|θ|` (`core_chart_offset`), and the
  descent chain between the two cores carries the charge (`descent_charge`).
* `CounterpartLineOuter` and `CounterpartChargeSign` are the two remaining clauses of
  `CoincidentCounterpartCharge`: the counterpart outer is a line, and the sign of `θ` is that of
  the read-outer line.  `coincidentCounterpartCharge_of` assembles the charge from them, and
  `counterpartChargeSign_of_coincident` discharges the sign whenever the counterpart mark is
  itself coincident (offset zero), which is the two-coincident regime.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing SkewGluing.MarkedInner SkewMarkedFactor

/-- **The core chart of the frame chart.** -/
theorem frame_core_chart {n : ℕ} (hJ : JointBelow n) {S P : Diagram} {χS : Chart}
    {A B g u m j k L r : ℕ} (hfr : ReaderFrame S χS A B g u m j k L r) (hSP : IsTransportOf S P)
    (hPc : IsConnectedSkew P) (hPn : P.card = n) :
    ∃ ψ : Chart, ψ.IsProperLegal ∧ ψ.IsChartOf (coreDiagram S) ∧
      ψ.period = ((A * g : ℕ) : ℤ) ∧ ψ.ω.width = u ∧ ψ.ω.IsOrdinary ∧ readoutOffset ψ.ω = 0 ∧
      interior ψ.D = ∅ ∧ (coreDiagram S).card = n ∧ FullFiberClass (coreDiagram S) := by
  obtain ⟨hχS, ⟨t, hSt⟩, -⟩ := hfr.minimal
  have hwpos : 0 < χS.ω.width := by rw [hfr.width]; have := hfr.width_two; omega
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
    exact hfr.coincident.1
  have hD2 : 2 ≤ span χS.D := by rw [hfr.outer_span]; exact hfr.outer_two
  obtain ⟨ψ, hψ, hψF, hψper, hψa, hψW, hψw, -, ⟨v, hψD⟩, hψph⟩ :=
    core_chart_coin_phases hl hχS.1 hD2 hfr.case_a hph hst
  have eS : coreDiagram S = coreDiagram (χS.ω.compose χS.D) := by
    rw [hSt]; exact coreDiagram_translate (hχS.2.2.2.isConnectedSkew_compose hχS.1) t
  have eP := coreDiagram_of_transport hPc hSP
  rw [← eS] at hψF
  have hψl : ψ.ω.IsLegalNonempty := ⟨hψ.2.2.2, hψW⟩
  have hψo : ψ.ω.IsOrdinary := by
    unfold MarkedInner.IsOrdinary AttachCase.IsMixed; simp [hψa]
  have hψ0 : readoutOffset ψ.ω = 0 := by
    rw [readoutOffset_case_a hψl hψa hψph, hst, sub_self]
  have hψI : interior ψ.D = ∅ := by
    rw [hψD]
    refine (interior_translate_eq_empty v).2 (interior_coreDiagram_eq_empty hχS.1 ?_)
    exact (interior_eq_empty_iff_card_eq_span hχS.1.1).2
      (card_eq_span_of_line (Or.inl hfr.outer_row))
  have hcard : (coreDiagram S).card = n := by rw [eP, card_coreDiagram hPc]; exact hPn
  have hFF : FullFiberClass (coreDiagram S) := by
    have hz : ZeroFreeDiagram (coreDiagram S) := by
      rw [eP]; exact zeroFreeDiagram_coreDiagram hPc
    rcases core_full (by rw [hcard]; exact hJ) hz with ⟨hno, -⟩ | ⟨-, h⟩
    · exact absurd ⟨ψ, hψ, hψF⟩ hno
    · exact h
  refine ⟨ψ, hψ, hψF, ?_, by rw [hψw, hfr.width], hψo, hψ0, hψI, hcard, hFF⟩
  change ψ.ω.period = _; rw [hψper]; exact hfr.period

/-- **`eq:coincident-charge`, unsigned.**  An ordinary original counterpart `ρ` of the coincident
source, of period `B g`, has `|θ| + u = w`. -/
theorem counterpart_unsigned_charge {n : ℕ} (hJ : JointBelow n) {S P Q : Diagram} {χS ρ : Chart}
    {A B g u m j k L r : ℕ} (hfr : ReaderFrame S χS A B g u m j k L r) (hSP : IsTransportOf S P)
    (hPc : IsConnectedSkew P) (hPn : P.card = n) (hρ : ρ.IsProperLegal) (hρQ : ρ.IsChartOf Q)
    (hs : cellSchur P = cellSchur Q) (hper : ρ.period = ((B * g : ℕ) : ℤ))
    (hρo : ρ.ω.IsOrdinary) : |readoutOffset ρ.ω| + (u : ℤ) = ρ.ω.width := by
  have hg : 0 < g := by have := hfr.width_two; have := hfr.width_lt; omega
  obtain ⟨ψ, hψ, hψF, hpA, hψw, hψo, hψ0, -, hcard, hFF⟩ := frame_core_chart hJ hfr hSP hPc hPn
  have hQc : IsConnectedSkew Q := connected_of_isChartOf hρ hρQ
  obtain ⟨tQ, hQ⟩ := hρQ
  have eQ : coreDiagram Q = coreDiagram ρ.parent := by
    rw [hQ]; exact coreDiagram_translate (connected_of_chart_parent hρ) tQ
  have hsc : cellSchur (coreDiagram S) = cellSchur (coreDiagram Q) := by
    rw [coreDiagram_of_transport hPc hSP]; exact cellSchur_coreDiagram_eq hPc hQc hs
  -- a core chart of the counterpart, keeping the period and the width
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
    rw [hpA, hpB]; exact not_dvd_of_coprime hfr.A_two hfr.coprime hg
  have hnd2 : ¬ ψ'.period ∣ ψ.period := by
    rw [hpA, hpB]; exact not_dvd_of_coprime hfr.B_two hfr.coprime.symm hg
  obtain ⟨g', hch, -⟩ := fresh_descent_chain n hJ _ _ ψ ψ' hψ hψF hψ' hψ'F hsc hcard hFF hnd1 hnd2
  obtain ⟨-, ho', hc⟩ := descent_charge hch hψ hψ' hψo hψ0
  rw [hψw, hψ'w] at hc
  have hW : ρ.ω.W.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro h
    have : ρ.ω.width = 0 := by simp [width, span, contents, h]
    have := hfr.width_two
    have := abs_nonneg (readoutOffset ψ'.ω)
    omega
  rw [hψ'o hW ho'] at hc
  exact hc

/-- A line outer reads out as `h_J` or as `ι h_J`. -/
theorem readoutOuter_line {η : MarkedInner} {D : Diagram} (hD : IsConnectedSkew D) (hl : IsLine D) :
    readoutOuter η D = hPos D.card ∨ readoutOuter η D = schurInvolution (hPos D.card) := by
  unfold readoutOuter
  rcases cellSchur_line hD hl with e | e <;> split_ifs <;> rw [e]
  · exact Or.inr rfl
  · exact Or.inl rfl
  · exact Or.inl (schurInvolution_involutive _)
  · exact Or.inr rfl

/-- **`LineCharge` from the unsigned charge**, the line outer and the sign of the offset. -/
theorem lineCharge_of_unsigned {η : MarkedInner} {D : Diagram} {u : ℕ} (hD : IsConnectedSkew D)
    (hl : IsLine D) (habs : |readoutOffset η| + (u : ℤ) = η.width)
    (hsgn : (readoutOuter η D = hPos D.card → 0 ≤ readoutOffset η) ∧
      (readoutOuter η D = schurInvolution (hPos D.card) → readoutOffset η ≤ 0)) :
    LineCharge η D u := by
  refine ⟨hl, ?_⟩
  rcases readoutOuter_line (η := η) hD hl with e | e
  · have := hsgn.1 e
    rw [abs_of_nonneg this] at habs
    exact Or.inl ⟨e, by omega⟩
  · have := hsgn.2 e
    rw [abs_of_nonpos this] at habs
    exact Or.inr ⟨e, by omega⟩

/-- A coincident ordinary mark has read-outer offset zero. -/
theorem readoutOffset_eq_zero_of_coincident {η : MarkedInner} (hη : η.IsLegal)
    (ho : η.IsOrdinary) (hk : markKind η = .coincident) : readoutOffset η = 0 := by
  have hw : η.width ≠ 0 := by
    intro h; unfold markKind at hk; rw [if_pos h] at hk; exact absurd hk (by decide)
  have hst : phaseS η = phaseT η := by
    unfold markKind at hk; rw [if_neg hw] at hk
    by_contra h; rw [if_neg h] at hk; exact absurd hk (by decide)
  have hW : η.W.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]; intro h; apply hw; simp [width, span, contents, h]
  have hl : η.IsLegalNonempty := ⟨hη, hW⟩
  obtain ⟨s, t, hph⟩ := hl.exists_phases
  obtain ⟨e1, e2⟩ := phase_eq hl hph
  have hst' : s = t := by rw [← e1, ← e2]; exact hst
  by_cases hb : η.case = .b
  · rw [readoutOffset_case_b hl hb (hl.isPhases_anti hph), hst', sub_self]
  · have ha : η.case = .a := by
      unfold MarkedInner.IsOrdinary AttachCase.IsMixed at ho
      cases hc : η.case <;> simp_all
    rw [readoutOffset_case_a hl ha hph, hst', sub_self]

/-- **The line outer of the counterpart** (`lem:one-coincident-entry`, "The wider side has an
original row outer"; `lem:mark-pair`, "actual same-selector line outers"): an ordinary original
counterpart of the coincident source has a line outer. -/
def CounterpartLineOuter : Prop :=
  ∀ {n : ℕ} {F H : Diagram} {χ χ' : Chart} (c : Comparison n F H χ χ') (S : Diagram) (χS : Chart)
    (A B g u m j k L r : ℕ), ¬ c.q ∣ c.p → CoincidentCase c →
    CoincidentSource c S χS A B g u m j k L r →
      (markKind χ.ω = .coincident → IsTransportOf S F → χ'.ω.IsOrdinary → IsLine χ'.D) ∧
      (markKind χ'.ω = .coincident → IsTransportOf S H → χ.ω.IsOrdinary → IsLine χ.D)

/-- **The sign of the counterpart offset** (`lem:one-coincident-entry`, "`s = t + k g`"): with
exactly one coincident mark, on a line outer, the offset of an ordinary counterpart has the sign
of the read-outer line.  With two coincident marks the counterpart has offset zero
(`readoutOffset_eq_zero_of_coincident`), so no sign is owed there. -/
def CounterpartChargeSign : Prop :=
  ∀ {n : ℕ} {F H : Diagram} {χ χ' : Chart} (c : Comparison n F H χ χ') (S : Diagram) (χS : Chart)
    (A B g u m j k L r : ℕ), ¬ c.q ∣ c.p → OneCoincidentCase c →
    CoincidentSource c S χS A B g u m j k L r →
      (markKind χ.ω = .coincident → IsTransportOf S F → χ'.ω.IsOrdinary → IsLine χ'.D →
        (readoutOuter χ'.ω χ'.D = hPos χ'.D.card → 0 ≤ readoutOffset χ'.ω) ∧
        (readoutOuter χ'.ω χ'.D = schurInvolution (hPos χ'.D.card) → readoutOffset χ'.ω ≤ 0)) ∧
      (markKind χ'.ω = .coincident → IsTransportOf S H → χ.ω.IsOrdinary → IsLine χ.D →
        (readoutOuter χ.ω χ.D = hPos χ.D.card → 0 ≤ readoutOffset χ.ω) ∧
        (readoutOuter χ.ω χ.D = schurInvolution (hPos χ.D.card) → readoutOffset χ.ω ≤ 0))

/-- The sign clause holds at offset zero. -/
theorem sign_of_offset_zero {η : MarkedInner} {D : Diagram} (h : readoutOffset η = 0) :
    (readoutOuter η D = hPos D.card → 0 ≤ readoutOffset η) ∧
      (readoutOuter η D = schurInvolution (hPos D.card) → readoutOffset η ≤ 0) :=
  ⟨fun _ => h.ge, fun _ => h.le⟩

/-- **`CoincidentCounterpartCharge` from the line outer and the sign.** -/
theorem coincidentCounterpartCharge_of (hL : CounterpartLineOuter) (hS : CounterpartChargeSign) :
    CoincidentCounterpartCharge := by
  intro n F H χ χ' c S χS A B g u m j k L r hnd hcase hsrc
  have hFc : IsConnectedSkew F := connected_of_isChartOf c.minF.1 c.minF.2.1
  have hHc : IsConnectedSkew H := connected_of_isChartOf c.minH.1 c.minH.2.1
  have hHn : H.card = n := by
    rw [← c.area]; exact card_eq_of_cellSchur_eq hFc hHc.1 c.schur.symm
  obtain ⟨l1, l2⟩ := hL c S χS A B g u m j k L r hnd hcase hsrc
  refine ⟨fun hk hT hq ho => ?_, fun hk hT hp ho => ?_⟩
  · have habs := counterpart_unsigned_charge c.joint hsrc.frame hT hFc c.area c.minH.1
      c.minH.2.1 c.schur hq ho
    refine lineCharge_of_unsigned c.minH.1.1 (l1 hk hT ho) habs ?_
    rcases hcase with h1 | ⟨-, h2⟩
    · exact (hS c S χS A B g u m j k L r hnd h1 hsrc).1 hk hT ho (l1 hk hT ho)
    · exact sign_of_offset_zero
        (readoutOffset_eq_zero_of_coincident c.minH.1.2.2.2 ho h2)
  · have habs := counterpart_unsigned_charge c.joint hsrc.frame hT hHc hHn c.minF.1
      c.minF.2.1 c.schur.symm hp ho
    refine lineCharge_of_unsigned c.minF.1.1 (l2 hk hT ho) habs ?_
    rcases hcase with h1 | ⟨h2, -⟩
    · exact (hS c S χS A B g u m j k L r hnd h1 hsrc).2 hk hT ho (l2 hk hT ho)
    · exact sign_of_offset_zero
        (readoutOffset_eq_zero_of_coincident c.minF.1.2.2.2 ho h2)

/-- **`eq:all-coincident-clocks`** from the line outer and the sign of the counterpart. -/
theorem coincidentClock_of_line_sign (hL : CounterpartLineOuter) (hS : CounterpartChargeSign) :
    CoincidentClock :=
  coincidentClock_of_charge (coincidentCounterpartCharge_of hL hS)

/-- **`thm:reduction`**, with the clock reduced to the line outer and the sign of the
counterpart. -/
theorem reduction_of_counterpart (hAR : AlignedReconstruction) (hRC : RibbonClassification)
    (hEmp : EmptyExit) (hZ1 : ZeroRemainderOneEmpty) (hZ2 : ZeroRemainderLines)
    (hF : OneCoincidentFrame) (hT : TwoCoincidentSplit) (hMC : CoincidentMarkedClass)
    (hL : CounterpartLineOuter) (hS : CounterpartChargeSign) (hSync : ClockSynchronization)
    {n : ℕ} {F H : Diagram} {χ χ' : Chart} (c : Comparison n F H χ χ') : HardDomain c :=
  reduction_of_coincident_parts_chain hAR hRC hEmp hZ1 hZ2 hF hT hMC
    (coincidentClock_of_line_sign hL hS) hSync c

end SkewRibbonPeriod
