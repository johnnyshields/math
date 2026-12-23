-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Reduction/OneClauses/CoinHeights.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Reduction/OneClauses/CoinHeights.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Reduction/OneClauses/CoinHeights.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Reduction.One.PairHeightsTwo
import SkewRibbonPeriod.Reduction.Two.TwoCounterpartBands

/-!
# `𝒫(g, u)` and height two on the distinct counterpart of a ribbon-outer coincident source

Formalizes `shields-2026-skew-ribbon-period.tex`, appendix "Positive coincident attachment phases"
(`lem:one-coincident-entry`): "On the wide side strengthen the zero-offset height induction in
`lem:coincident-width` by requiring height at least two on internal marked bands."

`heights_of_coinFrame_two` is `heights_of_frame_two` with the source frame a `CoinFrame` (a ribbon
outer, `2 ≤ m`) in place of a `ReaderFrame` (a row outer): the row outer enters that proof only
through `interior χS.D = ∅`.

**Differs from the paper's route.**  The paper reads the wide-side height induction after the
coincident outer has been put in row form; here the outer is only a ribbon.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing SkewGluing.MarkedInner SkewMarkedFactor

/-- **`𝒫(g, u)` on the second parent of the frame of the coincident source**, from the pair
induction.  `S` is a transport of `P`, Schur-equal to `Q`, and `Q` carries a proper legal chart `ρ`
of period `B g` with a ribbon outer. -/
theorem heights_of_coinFrame_two (hL : LinePrimeHeights) {n : ℕ} (hJ : JointBelow n)
    {S P Q : Diagram} {χS ρ : Chart} {A B g u m : ℕ}
    (cf : CoinFrame S χS ((A * g : ℕ) : ℤ) u m) (hA2 : 2 ≤ A) (hB2 : 2 ≤ B)
    (hcop : Nat.Coprime A B) (hu2 : 2 ≤ u) (hug : u < g) (hm2 : 2 ≤ m)
    (hphase : phaseS χS.ω = phaseT χS.ω) (hspS : span S = m * A * g + u)
    (hSP : IsTransportOf S P) (hPc : IsConnectedSkew P) (hPn : P.card = n)
    (hρ : ρ.IsProperLegal) (hρQ : ρ.IsChartOf Q) (hs : cellSchur P = cellSchur Q)
    (hper : ρ.period = ((B * g : ℕ) : ℤ)) (hρI : interior ρ.D = ∅) :
    HasPHeights Q g u ∧ BandTwo Q g u := by
  obtain ⟨hχS, ⟨t, hSt⟩, -⟩ := cf.minimal
  have hg : 0 < g := by have := hu2; have := hug; omega
  have hwpos : 0 < χS.ω.width := by rw [cf.width]; have := hu2; omega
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
  have hSc : IsConnectedSkew S := by
    rw [hSt]; exact isConnectedSkew_translate t (hχS.2.2.2.isConnectedSkew_compose hχS.1)
  have eS : coreDiagram S = coreDiagram (χS.ω.compose χS.D) := by
    rw [hSt]; exact coreDiagram_translate (hχS.2.2.2.isConnectedSkew_compose hχS.1) t
  have eP := coreDiagram_of_transport hPc hSP
  rw [← eS] at hψF
  have hψl : ψ.ω.IsLegalNonempty := ⟨hψ.2.2.2, hψW⟩
  have hψo : ψ.ω.IsOrdinary := by
    unfold MarkedInner.IsOrdinary AttachCase.IsMixed; simp [hψa]
  have hψ0 : readoutOffset ψ.ω = 0 := by
    unfold readoutOffset
    simp only [hψa, reduceCtorEq, ite_false]
    rw [ordTheta_eq_phases hψl hψph, hst, sub_self]
  have hψI : interior ψ.D = ∅ := by
    rw [hψD]
    refine (interior_translate_eq_empty v).2 (interior_coreDiagram_eq_empty hχS.1 ?_)
    exact cf.outer_ribbon
  have hQc : IsConnectedSkew Q := connected_of_isChartOf hρ hρQ
  obtain ⟨-, -, -, -, ψ', -, hψ', -, hψ'F, -, hψ'per, -, -, -, hRo, -, -⟩ :=
    coreChartPair_all mixedCoreChart hρ hρ hρQ hρQ rfl
  have hsc : cellSchur (coreDiagram S) = cellSchur (coreDiagram Q) := by
    rw [eP]; exact cellSchur_coreDiagram_eq hPc hQc hs
  have hcard : (coreDiagram S).card = n := by rw [eP, card_coreDiagram hPc]; exact hPn
  have hFF : FullFiberClass (coreDiagram S) := by
    have hz : ZeroFreeDiagram (coreDiagram S) := by
      rw [eP]; exact zeroFreeDiagram_coreDiagram hPc
    rcases core_full (by rw [hcard]; exact hJ) hz with ⟨hno, -⟩ | ⟨-, h⟩
    · exact absurd ⟨ψ, hψ, hψF⟩ hno
    · exact h
  have hpA : ψ.period = ((A * g : ℕ) : ℤ) := by change ψ.ω.period = _; rw [hψper]; exact cf.period
  have hpB : ψ'.period = ((B * g : ℕ) : ℤ) := by rw [hψ'per]; exact hper
  have hnd1 : ¬ ψ.period ∣ ψ'.period := by
    rw [hpA, hpB]; exact not_dvd_of_coprime hA2 hcop hg
  have hnd2 : ¬ ψ'.period ∣ ψ.period := by
    rw [hpA, hpB]; exact not_dvd_of_coprime hB2 hcop.symm hg
  obtain ⟨g', hch, -⟩ := fresh_descent_chain n hJ _ _ ψ ψ' hψ hψF hψ' hψ'F hsc hcard hFF hnd1 hnd2
  have hψ'I : interior ψ'.D = ∅ := interior_eq_empty_of_coreOuter hρ.1 hψ'.1 hRo hρI
  obtain ⟨D₀, d1, d2, -, pQ, -, bQ⟩ := descentChain_heights_pair_two hL hch hsc hψ hψF hψ' hψ'F hψo hψ0 hψI hψ'I
  rw [hψw, cf.width] at pQ bQ
  rw [hpA] at d1
  rw [hpB] at d2
  have e1 : D₀ ∣ A * g := Int.natCast_dvd_natCast.mp d1
  have e2 : D₀ ∣ B * g := Int.natCast_dvd_natCast.mp d2
  have e3 := Nat.dvd_gcd e1 e2
  rw [Nat.gcd_mul_right, hcop, one_mul] at e3
  have hspan : span Q = m * A * g + u := by
    rw [← span_eq_of_cellSchur_eq hPc hQc hs, ← span_of_transport hSP, hspS]
  obtain ⟨e, he⟩ := e3
  have hcq := hasPHeights_of_core hQc pQ
  have hbq : BandTwo Q D₀ u := by
    refine bQ.of_heights pQ.2.1.le (span_coreDiagram hQc).symm (fun n hn => ?_)
    rw [span_coreDiagram hQc] at hn
    exact (height_coreDiagram hQc hn).symm
  have he0 : 0 < e := Nat.pos_of_ne_zero (by rintro rfl; simp at he; omega)
  rw [show D₀ * e = e * D₀ from Nat.mul_comm _ _] at he
  subst he
  have hmod : span Q % (e * D₀) = u := by
    rw [hspan, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hug]
  exact ⟨hcq.group he0 hmod, BandTwo.group hcq hbq he0 hmod⟩



end SkewRibbonPeriod
