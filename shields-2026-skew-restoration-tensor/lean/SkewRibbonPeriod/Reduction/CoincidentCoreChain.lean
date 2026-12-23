-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Reduction/CoincidentCoreChain.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Reduction/CoincidentCoreChain.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Reduction/CoincidentCoreChain.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Reduction.CoincidentParts
import SkewRibbonPeriod.Reduction.ZeroOffsetDescent
import SkewRibbonPeriod.Reduction.CoreCoinPhases
import SkewRibbonPeriod.Reduction.FreshDescent.Chain
import SkewRibbonPeriod.Reduction.CoreChartAll
import SkewRibbonPeriod.Reduction.MixedCore

/-!
# The core of the coincident source is a zero-offset chain over a ribbon

Formalizes `shields-2026-skew-ribbon-period.tex`, appendix "Positive coincident attachment phases"
(`app:coincident`, `lem:coincident-width`): "The coincident native remains nonline after the actual
marked-core construction.  The core class has full fibers. ... Choose a fresh common minimum of
period `d` dividing both current periods.  Its lower factor is ordinary ... Integrality makes both
offsets zero. ... Continue stripping zero-offset lower factors until the native line alternative.
The distinguished terminal line has width zero.  If `D₀` is the product stripped, then `D₀ ∣ g`."

The frame chart of the coincident source `S` is ordinary (a) with coincident phases and a row outer.
Its core chart (`core_chart_coin_phases`) keeps the period, the width and the coincident phases,
so its read-outer offset vanishes, and its outer, the core of a row, is a ribbon.  The core of `S`
is the core of the coincident parent, which is Schur-equal to the core of the other parent; that
class has full fibers (`core_full`), and the other parent's core carries a core chart of the other
original period (`coreChartPair_all`).  The periods `A g`, `B g` with `A`, `B` coprime and at least
two do not divide each other, so `fresh_descent_chain` applies, and
`zeroOffsetChain_of_descentChain` reads off a `ZeroOffsetChain` of width `u` whose index divides
`A g` and `B g`, hence `g`.

`coincidentCoreChain : CoincidentCoreChain`, and `reduction_of_coincident_parts_chain`, the
reduction with the chain discharged.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing SkewGluing.MarkedInner SkewMarkedFactor

theorem coreDiagram_of_transport {S P : Diagram} (hP : IsConnectedSkew P)
    (h : IsTransportOf S P) : coreDiagram S = coreDiagram P := by
  obtain ⟨t, rfl | rfl⟩ := h
  · exact coreDiagram_translate hP t
  · rw [coreDiagram_translate (isConnectedSkew_antitranspose hP) t,
      coreDiagram_antitranspose hP]

theorem interior_coreDiagram_eq_empty {D : Diagram} (hD : IsConnectedSkew D)
    (hI : interior D = ∅) : interior (coreDiagram D) = ∅ := by
  have hC := coreDiagram_isConnectedSkew hD
  rw [interior_eq_empty_iff_card_eq_span hC.1, card_coreDiagram hD, span_coreDiagram hD]
  exact (interior_eq_empty_iff_card_eq_span hD.1).1 hI

theorem not_dvd_of_coprime {A B g : ℕ} (hA : 2 ≤ A) (hco : Nat.Coprime A B) (hg : 0 < g) :
    ¬ (((A * g : ℕ) : ℤ) ∣ ((B * g : ℕ) : ℤ)) := by
  intro h
  have h1 : A * g ∣ B * g := Int.natCast_dvd_natCast.mp h
  have h2 : A ∣ B := Nat.dvd_of_mul_dvd_mul_right hg h1
  have h3 : A = 1 := Nat.Coprime.eq_one_of_dvd hco h2
  omega

/-- **Zero-offset descent from the frame of the coincident source.**  `S` is a transport of a
parent `P` of area `n`, Schur-equal to `Q`, and `Q` carries a proper legal chart of period `B g`. -/
theorem coreChain_of_frame {n : ℕ} (hJ : JointBelow n) {S P Q : Diagram} {χS ρ : Chart}
    {A B g u m j k L r : ℕ} (hfr : ReaderFrame S χS A B g u m j k L r) (hSP : IsTransportOf S P)
    (hPc : IsConnectedSkew P) (hPn : P.card = n) (hρ : ρ.IsProperLegal) (hρQ : ρ.IsChartOf Q)
    (hs : cellSchur P = cellSchur Q) (hper : ρ.period = ((B * g : ℕ) : ℤ)) :
    ∃ D₀ : ℕ, D₀ ∣ g ∧ ZeroOffsetChain (coreDiagram S) D₀ u := by
  obtain ⟨hχS, ⟨t, hSt⟩, -⟩ := hfr.minimal
  have hg : 0 < g := by have := hfr.width_two; have := hfr.width_lt; omega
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
  -- the core of `S`
  have hSc : IsConnectedSkew S := by
    rw [hSt]; exact isConnectedSkew_translate t (hχS.2.2.2.isConnectedSkew_compose hχS.1)
  have eS : coreDiagram S = coreDiagram (χS.ω.compose χS.D) := by
    rw [hSt]; exact coreDiagram_translate (hχS.2.2.2.isConnectedSkew_compose hχS.1) t
  have eP := coreDiagram_of_transport hPc hSP
  rw [← eS] at hψF
  -- offset zero, ordinary
  have hψl : ψ.ω.IsLegalNonempty := ⟨hψ.2.2.2, hψW⟩
  have hψo : ψ.ω.IsOrdinary := by
    unfold MarkedInner.IsOrdinary AttachCase.IsMixed; simp [hψa]
  have hψ0 : readoutOffset ψ.ω = 0 := by
    unfold readoutOffset
    simp only [hψa, reduceCtorEq, ite_false]
    rw [ordTheta_eq_phases hψl hψph, hst, sub_self]
  -- the outer of the core chart is a ribbon
  have hψI : interior ψ.D = ∅ := by
    rw [hψD]
    refine (interior_translate_eq_empty v).2 (interior_coreDiagram_eq_empty hχS.1 ?_)
    exact (interior_eq_empty_iff_card_eq_span hχS.1.1).2
      (card_eq_span_of_line (Or.inl hfr.outer_row))
  -- the other side
  have hQc : IsConnectedSkew Q := connected_of_isChartOf hρ hρQ
  obtain ⟨-, -, -, -, ψ', -, hψ', -, hψ'F, -, hψ'per, -, -, -, -, -, -⟩ :=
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
  have hpA : ψ.period = ((A * g : ℕ) : ℤ) := by change ψ.ω.period = _; rw [hψper]; exact hfr.period
  have hpB : ψ'.period = ((B * g : ℕ) : ℤ) := by rw [hψ'per]; exact hper
  have hnd1 : ¬ ψ.period ∣ ψ'.period := by
    rw [hpA, hpB]; exact not_dvd_of_coprime hfr.A_two hfr.coprime hg
  have hnd2 : ¬ ψ'.period ∣ ψ.period := by
    rw [hpA, hpB]; exact not_dvd_of_coprime hfr.B_two hfr.coprime.symm hg
  obtain ⟨g', hch, -⟩ := fresh_descent_chain n hJ _ _ ψ ψ' hψ hψF hψ' hψ'F hsc hcard hFF hnd1 hnd2
  obtain ⟨D₀, d1, d2, hz⟩ := zeroOffsetChain_of_descentChain hch hψ hψF hψo hψ0 hψI
  rw [hψw, hfr.width] at hz
  refine ⟨D₀, ?_, hz⟩
  rw [hpA] at d1
  rw [hpB] at d2
  have e1 : D₀ ∣ A * g := Int.natCast_dvd_natCast.mp d1
  have e2 : D₀ ∣ B * g := Int.natCast_dvd_natCast.mp d2
  have e3 := Nat.dvd_gcd e1 e2
  rwa [Nat.gcd_mul_right, hfr.coprime, one_mul] at e3

/-- **`lem:coincident-width`, zero-offset descent.** -/
theorem coincidentCoreChain : CoincidentCoreChain := by
  intro n F H χ χ' c S χS A B g u m j k L r _ _ hS
  have hFc : IsConnectedSkew F := connected_of_isChartOf c.minF.1 c.minF.2.1
  have hHc : IsConnectedSkew H := connected_of_isChartOf c.minH.1 c.minH.2.1
  rcases hS.side with ⟨-, hT, -, hq, -⟩ | ⟨-, hT, -, hp, -⟩
  · exact coreChain_of_frame c.joint hS.frame hT hFc c.area c.minH.1 c.minH.2.1 c.schur hq
  · have hHn : H.card = n := by
      rw [← c.area]; exact card_eq_of_cellSchur_eq hFc hHc.1 c.schur.symm
    exact coreChain_of_frame c.joint hS.frame hT hHc hHn c.minF.1 c.minF.2.1 c.schur.symm hp

/-- **`thm:reduction`**, with the coincident core chain discharged. -/
theorem reduction_of_coincident_parts_chain (hAR : AlignedReconstruction)
    (hRC : RibbonClassification) (hEmp : EmptyExit) (hZ1 : ZeroRemainderOneEmpty)
    (hZ2 : ZeroRemainderLines) (hF : OneCoincidentFrame) (hT : TwoCoincidentSplit)
    (hMC : CoincidentMarkedClass) (hCl : CoincidentClock) (hSync : ClockSynchronization)
    {n : ℕ} {F H : Diagram} {χ χ' : Chart} (c : Comparison n F H χ χ') : HardDomain c :=
  reduction_of_coincident_parts hAR hRC hEmp hZ1 hZ2 hF hT coincidentCoreChain hMC hCl hSync c

end SkewRibbonPeriod
