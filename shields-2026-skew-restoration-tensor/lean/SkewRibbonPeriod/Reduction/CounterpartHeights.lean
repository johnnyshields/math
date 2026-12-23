-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Reduction/CounterpartHeights.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Reduction/CounterpartHeights.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Reduction/CounterpartHeights.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Reduction.TopSeamProof
import SkewRibbonPeriod.Reduction.CounterpartCharge
import SkewRibbonPeriod.Reduction.CounterpartCorner

/-!
# `𝒫(g, u)` on a coincident counterpart

Formalizes `shields-2026-skew-ribbon-period.tex`, appendix "Positive coincident attachment phases"
(`app:coincident`, `lem:coincident-width`): "If the distinguished side's actual outer is a ribbon,
both original parents have `𝒫(g, u)` ... The coincident native remains nonline after the actual
marked-core construction ... Continue stripping zero-offset lower factors until the native line
alternative", and the paragraph after it: "If both marks are coincident ... The two widths lie in
`[2, g - 1]` and are congruent modulo `g`, hence equal."

* `coincident_ordinary`: a coincident mark is ordinary (a mixed mark has `t < s`).
* `coin_core_chart`: an ordinary coincident chart over a ribbon outer has a core chart that is
  ordinary of read-outer offset zero over a ribbon outer, of the same period and width; case (b) is
  read through whole antitransposition, which fixes the core.
* `coreChain_of_coin`: such a chart, against a Schur-equal parent carrying a proper legal chart of a
  period neither dividing nor divided by its own, makes its core a `ZeroOffsetChain` whose index
  divides both periods (`fresh_descent_chain`, `zeroOffsetChain_of_descentChain`).
* `counterpartHeights_of_two`: in the two-coincident regime the counterpart's coincident chart is
  such a chart (its outer is a ribbon, `counterpart_outer_ribbon`), so the counterpart has
  `𝒫(g, w)`; `w < g` and `g ∣ w - u` give `w = u`.
* `CounterpartHeightsOne`: the one-coincident regime, a named input, and `counterpartHeights_of`.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing SkewGluing.MarkedInner SkewMarkedFactor

/-- **A coincident mark is ordinary.** -/
theorem coincident_ordinary {η : MarkedInner} (hη : η.IsLegal) (hk : markKind η = .coincident) :
    η.IsOrdinary := by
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
  intro hmix
  have := hl.phases_lt hmix hph
  omega

/-- **The core chart of a coincident chart over a ribbon outer.** -/
theorem coin_core_chart {ρ : Chart} (hρ : ρ.IsProperLegal) (hk : markKind ρ.ω = .coincident)
    (hI : interior ρ.D = ∅) :
    ∃ ψ : Chart, ψ.IsProperLegal ∧ ψ.IsChartOf (coreDiagram ρ.parent) ∧ ψ.period = ρ.period ∧
      ψ.ω.width = ρ.ω.width ∧ ψ.ω.IsOrdinary ∧ readoutOffset ψ.ω = 0 ∧ interior ψ.D = ∅ := by
  have ho := coincident_ordinary hρ.2.2.2 hk
  have hw : ρ.ω.width ≠ 0 := by
    intro h; unfold markKind at hk; rw [if_pos h] at hk; exact absurd hk (by decide)
  have hW : ρ.ω.W.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]; intro h; apply hw; simp [width, span, contents, h]
  have hD2 : 2 ≤ span ρ.D := by
    have := (interior_eq_empty_iff_card_eq_span hρ.1.1).1 hI
    have := hρ.2.1; omega
  -- the coincident phases of a chart of case (a)
  have key : ∀ σ : Chart, σ.IsProperLegal → σ.ω.case = .a → markKind σ.ω = .coincident →
      σ.D = ρ.D → coreDiagram σ.parent = coreDiagram ρ.parent → σ.period = ρ.period →
      σ.ω.width = ρ.ω.width →
      ∃ ψ : Chart, ψ.IsProperLegal ∧ ψ.IsChartOf (coreDiagram ρ.parent) ∧ ψ.period = ρ.period ∧
        ψ.ω.width = ρ.ω.width ∧ ψ.ω.IsOrdinary ∧ readoutOffset ψ.ω = 0 ∧ interior ψ.D = ∅ := by
    intro σ hσ ha hkσ hD hcore hper hwid
    have hwσ : σ.ω.width ≠ 0 := by rw [hwid]; exact hw
    have hWσ : σ.ω.W.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]; intro h; apply hwσ; simp [width, span, contents, h]
    have hl : σ.ω.IsLegalNonempty := ⟨hσ.2.2.2, hWσ⟩
    obtain ⟨s, t, hph⟩ := hl.exists_phases
    have hst : s = t := by
      obtain ⟨e1, e2⟩ := phase_eq hl hph
      have : phaseS σ.ω = phaseT σ.ω := by
        unfold markKind at hkσ; rw [if_neg hwσ] at hkσ
        by_contra h; rw [if_neg h] at hkσ; exact absurd hkσ (by decide)
      rw [← e1, ← e2]; exact this
    obtain ⟨ψ, hψ, hψF, hψper, hψa, hψW, hψw, -, ⟨v, hψD⟩, hψph⟩ :=
      core_chart_coin_phases hl hσ.1 (by rw [hD]; exact hD2) ha hph hst
    have hψl : ψ.ω.IsLegalNonempty := ⟨hψ.2.2.2, hψW⟩
    refine ⟨ψ, hψ, by rw [← hcore]; exact hψF, ?_, by rw [hψw, hwid], ?_, ?_, ?_⟩
    · change ψ.ω.period = _; rw [hψper]; exact hper
    · unfold MarkedInner.IsOrdinary AttachCase.IsMixed; simp [hψa]
    · rw [readoutOffset_case_a hψl hψa hψph, hst, sub_self]
    · rw [hψD]
      exact (interior_translate_eq_empty v).2 (interior_coreDiagram_eq_empty hσ.1 (by rw [hD]; exact hI))
  by_cases hb : ρ.ω.case = .b
  · have hat := hρ.at hW
    have hP : IsConnectedSkew ρ.parent := connected_of_chart_parent hρ
    refine key ρ.at hat (at_case_a hb) (by change markKind ρ.ω.anti = _; rw [markKind_anti]; exact hk)
      rfl ?_ (Chart.at_period ρ) (MarkedInner.width_anti ρ.ω)
    rw [Chart.at_parent hρ ho, coreDiagram_antitranspose hP]
  · have ha : ρ.ω.case = .a := by
      unfold MarkedInner.IsOrdinary AttachCase.IsMixed at ho
      cases hc : ρ.ω.case <;> simp_all
    exact key ρ hρ ha hk rfl rfl rfl rfl

/-- **Zero-offset descent from a coincident chart over a ribbon outer.** -/
theorem coreChain_of_coin {n : ℕ} (hJ : JointBelow n) {P Q : Diagram} {ρ ρ' : Chart}
    (hρ : ρ.IsProperLegal) (hρP : ρ.IsChartOf P) (hk : markKind ρ.ω = .coincident)
    (hI : interior ρ.D = ∅) (hPn : P.card = n) (hρ' : ρ'.IsProperLegal) (hρ'Q : ρ'.IsChartOf Q)
    (hs : cellSchur P = cellSchur Q) (hnd1 : ¬ ρ.period ∣ ρ'.period)
    (hnd2 : ¬ ρ'.period ∣ ρ.period) :
    ∃ D₀ : ℕ, (D₀ : ℤ) ∣ ρ.period ∧ (D₀ : ℤ) ∣ ρ'.period ∧
      ZeroOffsetChain (coreDiagram P) D₀ ρ.ω.width := by
  have hPc : IsConnectedSkew P := connected_of_isChartOf hρ hρP
  have hQc : IsConnectedSkew Q := connected_of_isChartOf hρ' hρ'Q
  obtain ⟨tP, hPt⟩ := hρP
  have eP : coreDiagram P = coreDiagram ρ.parent := by
    rw [hPt]; exact coreDiagram_translate (connected_of_chart_parent hρ) tP
  obtain ⟨ψ, hψ, hψF, hψper, hψw, hψo, hψ0, hψI⟩ := coin_core_chart hρ hk hI
  rw [← eP] at hψF
  obtain ⟨-, -, -, -, ψ', -, hψ', -, hψ'F, -, hψ'per, -, -, -, -, -, -⟩ :=
    coreChartPair_all mixedCoreChart hρ' hρ' hρ'Q hρ'Q rfl
  have hsc : cellSchur (coreDiagram P) = cellSchur (coreDiagram Q) :=
    cellSchur_coreDiagram_eq hPc hQc hs
  have hcard : (coreDiagram P).card = n := by rw [card_coreDiagram hPc]; exact hPn
  have hFF : FullFiberClass (coreDiagram P) := by
    have hz : ZeroFreeDiagram (coreDiagram P) := zeroFreeDiagram_coreDiagram hPc
    rcases core_full (by rw [hcard]; exact hJ) hz with ⟨hno, -⟩ | ⟨-, h⟩
    · exact absurd ⟨ψ, hψ, hψF⟩ hno
    · exact h
  have hp1 : ψ'.period = ρ'.period := hψ'per
  have hn1 : ¬ ψ.period ∣ ψ'.period := by rw [hψper, hp1]; exact hnd1
  have hn2 : ¬ ψ'.period ∣ ψ.period := by rw [hψper, hp1]; exact hnd2
  obtain ⟨g', hch, -⟩ := fresh_descent_chain n hJ _ _ ψ ψ' hψ hψF hψ' hψ'F hsc hcard hFF hn1 hn2
  obtain ⟨D₀, d1, d2, hz⟩ := zeroOffsetChain_of_descentChain hch hψ hψF hψo hψ0 hψI
  rw [hψw] at hz
  exact ⟨D₀, by rw [← hψper]; exact d1, by rw [← hp1]; exact d2, hz⟩

/-- **`𝒫(g, u)` on a counterpart with a coincident chart.**  `S` is a transport of `P`, Schur-equal
to `Q`; `Q`, of area `n`, carries an original coincident chart `ρ` of period `B g`, and `P` carries
a proper legal chart `ρ'` of period `A g`.  The width of `ρ` is `u`. -/
theorem counterpart_heights_coin {n : ℕ} {F H : Diagram} {χ χ' : Chart}
    (c : Comparison n F H χ χ') {S P Q : Diagram} {χS ρ ρ' : Chart} {A B g u m j k L r : ℕ}
    (hnd : ¬ c.q ∣ c.p) (hcase : CoincidentCase c)
    (hsrc : CoincidentSource c S χS A B g u m j k L r) (hSP : IsTransportOf S P)
    (hPc : IsConnectedSkew P) (hρ : ρ.IsProperLegal) (hρQ : ρ.IsChartOf Q) (hQn : Q.card = n)
    (hs : cellSchur P = cellSchur Q) (hper : ρ.period = ((B * g : ℕ) : ℤ))
    (hk : markKind ρ.ω = .coincident) (hρ' : ρ'.IsProperLegal) (hρ'P : ρ'.IsChartOf P)
    (hper' : ρ'.period = ((A * g : ℕ) : ℤ)) : HasPHeights Q g u ∧ ρ.ω.width = u := by
  have hfr := hsrc.frame
  have hg : 0 < g := by have := hfr.width_two; have := hfr.width_lt; omega
  have hQc : IsConnectedSkew Q := connected_of_isChartOf hρ hρQ
  have hI := counterpart_outer_ribbon c hnd hcase hsrc hSP hPc hρ hρQ hs hper
  have hn1 : ¬ ρ.period ∣ ρ'.period := by
    rw [hper, hper']; exact not_dvd_of_coprime hfr.B_two hfr.coprime.symm hg
  have hn2 : ¬ ρ'.period ∣ ρ.period := by
    rw [hper, hper']; exact not_dvd_of_coprime hfr.A_two hfr.coprime hg
  obtain ⟨D₀, d1, d2, hz⟩ := coreChain_of_coin c.joint hρ hρQ hk hI hQn hρ' hρ'P hs.symm hn1 hn2
  rw [hper] at d1
  rw [hper'] at d2
  have hdvd : D₀ ∣ g := by
    have e1 : D₀ ∣ B * g := Int.natCast_dvd_natCast.mp d1
    have e2 : D₀ ∣ A * g := Int.natCast_dvd_natCast.mp d2
    have e3 := Nat.dvd_gcd e2 e1
    rwa [Nat.gcd_mul_right, hfr.coprime, one_mul] at e3
  have hwD := (hasPHeights_of_chain hz).2.1
  have hDg := Nat.le_of_dvd hg hdvd
  have hwd := counterpart_width_dvd hfr hSP hPc hρ hρQ hs hper
  have hug := hfr.width_lt
  have hwu : ρ.ω.width = u := by
    obtain ⟨c', hc'⟩ := hwd
    have h1 : ((ρ.ω.width : ℕ) : ℤ) < g := by exact_mod_cast (show ρ.ω.width < g by omega)
    have h2 : ((u : ℕ) : ℤ) < g := by exact_mod_cast hug
    have h3 : c' = 0 := by
      rcases lt_trichotomy c' 0 with h | h | h
      · have : (g : ℤ) * c' ≤ -g := by nlinarith
        omega
      · exact h
      · have : (g : ℤ) ≤ g * c' := by nlinarith
        omega
    rw [h3, mul_zero] at hc'
    omega
  rw [hwu] at hz
  have hspan : span Q = L * g + u := by
    rw [← span_eq_of_cellSchur_eq hPc hQc hs, ← span_of_transport hSP, hfr.span_eq]
  exact ⟨hasPHeights_of_core_chain hQc hz hdvd hg hug hspan, hwu⟩

end SkewRibbonPeriod
