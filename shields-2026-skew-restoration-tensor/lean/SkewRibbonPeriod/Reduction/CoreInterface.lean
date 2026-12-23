-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Reduction/CoreInterface.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Reduction/CoreInterface.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Reduction/CoreInterface.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Reduction.FreshDescent.OneLine
import SkewRibbonPeriod.Core.CoreFull
import SkewRibbonPeriod.Core.CoreDiagram

/-!
# Core charts of the two original marks

Formalizes `shields-2026-skew-ribbon-period.tex`, section "Reduction of the original comparison"
(`sec:reduction`, `prop:line-entry`, `prop:coprime-exit`): "take the actual whole cores".

`CoreChartPair F H χ χ'` is what the exits consume from the marked-core reduction
(`lem:marked-core`): zero-free cores of `F` and `H`, with Schur-equal functions, and a proper
legal chart of each core of the period and width of the original chart, whose native is the core
of the original native and whose outer has the original outer's function (up to `ι`) or the
function of its core (coincident and empty marks).  `CoreChartPairR2.terminal` applies
`fresh_descent` to the two cores.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing

/-- The outer of a core chart: the original outer up to antitransposition, or the core of it. -/
def CoreOuter (D D' : Diagram) : Prop :=
  SameFnUpToAT D D' ∨ cellSchur D' = cellSchur (coreDiagram D)

structure CoreChartPairR2 (R R' : Diagram → Diagram → Prop) (F H : Diagram) (χ χ' : Chart) :
    Prop where
  zeroFreeF : ZeroFreeDiagram (coreDiagram F)
  zeroFreeH : ZeroFreeDiagram (coreDiagram H)
  schur : cellSchur (coreDiagram F) = cellSchur (coreDiagram H)
  chart : ∃ ψ ψ' : Chart, ψ.IsProperLegal ∧ ψ'.IsProperLegal ∧
    ψ.IsChartOf (coreDiagram F) ∧ ψ'.IsChartOf (coreDiagram H) ∧
    ψ.period = χ.period ∧ ψ'.period = χ'.period ∧
    ψ.ω.width = χ.ω.width ∧ ψ'.ω.width = χ'.ω.width ∧
    R χ.D ψ.D ∧ R' χ'.D ψ'.D ∧
    (∃ u, ψ.ω.E = translate u (coreDiagram χ.ω.E)) ∧
    (∃ u, ψ'.ω.E = translate u (coreDiagram χ'.ω.E))

/-- The pair of core charts with the outer relation `CoreOuter`. -/
abbrev CoreChartPairR (R : Diagram → Diagram → Prop) (F H : Diagram) (χ χ' : Chart) : Prop :=
  CoreChartPairR2 R R F H χ χ'

abbrev CoreChartPair (F H : Diagram) (χ χ' : Chart) : Prop := CoreChartPairR CoreOuter F H χ χ'

/-- The pair of core charts at distinct phases: the outer is the original one up to `ι`. -/
abbrev CoreChartPairDistinct (F H : Diagram) (χ χ' : Chart) : Prop :=
  CoreChartPairR SameFnUpToAT F H χ χ'

/-- Applying `fresh_descent` to the two whole cores. -/
theorem CoreChartPairR2.terminal {n : ℕ} {R R' : Diagram → Diagram → Prop} {F H : Diagram}
    {χ χ' : Chart}
    (hJ : JointBelow n) (hFn : F.card = n) (hFc : IsConnectedSkew F) (hHc : IsConnectedSkew H)
    (d : CoreChartPairR2 R R' F H χ χ') (hnd1 : ¬ χ.period ∣ χ'.period)
    (hnd2 : ¬ χ'.period ∣ χ.period) :
    ∃ (ψ ψ' : Chart), ψ.IsProperLegal ∧ ψ'.IsProperLegal ∧ ψ.IsChartOf (coreDiagram F) ∧
      ψ'.IsChartOf (coreDiagram H) ∧ ψ.period = χ.period ∧ ψ'.period = χ'.period ∧
      ψ.ω.width = χ.ω.width ∧ ψ'.ω.width = χ'.ω.width ∧
      R χ.D ψ.D ∧ R' χ'.D ψ'.D ∧
      (∃ u, ψ.ω.E = translate u (coreDiagram χ.ω.E)) ∧
      (∃ u, ψ'.ω.E = translate u (coreDiagram χ'.ω.E)) ∧
      TerminalLine n (coreDiagram F) (coreDiagram H) ψ ψ' := by
  obtain ⟨ψ, ψ', hp, hp', hF, hH, hper, hper', hw, hw', ho, ho', hE, hE'⟩ := d.chart
  have hcard : (coreDiagram F).card = n := by rw [card_coreDiagram hFc]; exact hFn
  have hFF : FullFiberClass (coreDiagram F) := by
    rcases core_full (by rw [hcard]; exact hJ) d.zeroFreeF with ⟨hno, -⟩ | ⟨-, h⟩
    · exact absurd ⟨ψ, hp, hF⟩ hno
    · exact h
  refine ⟨ψ, ψ', hp, hp', hF, hH, hper, hper', hw, hw', ho, ho', hE, hE', ?_⟩
  exact fresh_descent n hJ _ _ ψ ψ' hp hF hp' hH d.schur hcard hFF
    (by rw [hper, hper']; exact hnd1) (by rw [hper, hper']; exact hnd2)

/-- **Coprime periods on the cores.**  With coprime periods `q < p`, `2 ≤ q`, nothing is stripped, so
the core charts themselves have line natives in a common axis. -/
theorem CoreChartPairR2.coprime_axis {n : ℕ} {R R' : Diagram → Diagram → Prop} {F H : Diagram}
    {χ χ' : Chart}
    (hχ : χ.IsProperLegal) (hχ' : χ'.IsProperLegal)
    (hJ : JointBelow n) (hFn : F.card = n) (hFc : IsConnectedSkew F) (hHc : IsConnectedSkew H)
    (d : CoreChartPairR2 R R' F H χ χ') (hcop : Nat.Coprime χ.period.toNat χ'.period.toNat)
    (hq2 : 2 ≤ χ'.period.toNat) (hlt : χ'.period.toNat < χ.period.toNat) :
    ∃ ψ ψ' : Chart, ψ.IsProperLegal ∧ ψ'.IsProperLegal ∧ ψ.IsChartOf (coreDiagram F) ∧
      ψ'.IsChartOf (coreDiagram H) ∧ ψ.period = χ.period ∧ ψ'.period = χ'.period ∧
      ψ.ω.width = χ.ω.width ∧ ψ'.ω.width = χ'.ω.width ∧
      R χ.D ψ.D ∧ R' χ'.D ψ'.D ∧
      (∃ u, ψ.ω.E = translate u (coreDiagram χ.ω.E)) ∧
      (∃ u, ψ'.ω.E = translate u (coreDiagram χ'.ω.E)) ∧
      CommonAxis ψ.ω.E ψ'.ω.E := by
  have hp : 0 < χ.period := hχ.2.2.2.period_pos
  have hq : 0 < χ'.period := hχ'.2.2.2.period_pos
  have hn1 : ¬ χ.period ∣ χ'.period := fun h =>
    Nat.not_dvd_of_pos_of_lt (by omega) hlt ((dvd_iff_toNat hp hq).1 h)
  have hn2 : ¬ χ'.period ∣ χ.period := fun h => by
    have h1 := (dvd_iff_toNat hq hp).1 h
    have : χ'.period.toNat ∣ Nat.gcd χ.period.toNat χ'.period.toNat :=
      Nat.dvd_gcd h1 dvd_rfl
    rw [hcop] at this
    have := Nat.le_of_dvd one_pos this
    omega
  obtain ⟨ψ, ψ', hψ, hψ', hψF, hψ'H, hper, hper', hw, hw', ho, ho', hE, hE', hT⟩ :=
    d.terminal hJ hFn hFc hHc hn1 hn2
  obtain ⟨g, P, Q, Ft, Ht, χt, χt', hg, hP, hQ, ht, ht', htF, htH, hPt, hQt, hax, hD, hD',
    hs, hF, hH, hg1⟩ := hT.stripped
  have hgp : g ∣ χ.period.toNat := ⟨P, by
    have := congrArg Int.toNat hP
    rw [Int.toNat_natCast, hper] at this; rw [this]; ring⟩
  have hgq : g ∣ χ'.period.toNat := ⟨Q, by
    have := congrArg Int.toNat hQ
    rw [Int.toNat_natCast, hper'] at this; rw [this]; ring⟩
  have : g = 1 := Nat.eq_one_of_dvd_coprimes hcop hgp hgq
  obtain ⟨-, -, rfl, rfl⟩ := hg1 this
  exact ⟨χt, χt', hψ, hψ', hψF, hψ'H, hper, hper', hw, hw', ho, ho', hE, hE', hax⟩

end SkewRibbonPeriod
