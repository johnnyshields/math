/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Probes/Cases.lean (spanning ribbon head inclusions (prop:spanning chain))
import SkewRestorationClock.Statements.Probes
import SkewMarkedFactor.DiscreteComparison
import SkewRibbonPeriod.OuterIndependent

/-!
# The cases of `lem:probes`

Formalizes `shields-2026-skew-restoration-clock.tex`, «Smaller comparisons with both charts
given» (`sec:probes`, `lem:probes`): the proof splits on the source chart into four cases, by the
inner and by the interior `D⁻` of the outer.

* a line inner on the source: `LemProbesLine`, the inner comparison is settled (`lemProbesLine`);
* `D⁻` has a component of span at least two, that is, is not discrete: `LemProbesCorner`
  (`lemProbesCorner`);
* `D⁻` is nonempty and discrete: proved here from the discrete-outer comparison
  (`discreteProbes`), with the new charts keeping both marks;
* `D⁻` is empty, the outers are ribbons: `LemProbesRibbon` (`lemProbesRibbon`).

The three other cases are stated as the probe the paper constructs: new charts with the original
marks, strictly smaller area, and equal function.  `probe_sourceMinimal` shows that a probe that
keeps the source mark of a nonline source-minimal chart is source-minimal, and `lemProbes_of_cases`
assembles `lem:probes` from the four cases.
-/

namespace SkewRestorationClock

open SkewGluing

/-- A probe of a charted pair that keeps both marks: the marked inners of the new pair are the
original ones. -/
def KeepsMarks (χ χ' ψ ψ' : Chart) : Prop := ψ.ω = χ.ω ∧ ψ'.ω = χ'.ω

/-- **`lem:probes`, line inner on the source.**  A charted pair whose source inner lies in one row
or one column has settled inner comparison. -/
def LemProbesLine : Prop :=
  ∀ (p : ℕ) (χ χ' : Chart), ChartedPair p χ χ' → LineInner χ.ω → InnerSettled χ χ'

/-- **`lem:probes`, a component of `D⁻` of span at least two.**  For a charted pair that is not
settled and whose source outer has a nonline inner and an interior with two adjacent cells, the
two substituted components on the two sides give a probe with the original marks. -/
def LemProbesCorner : Prop :=
  ∀ (p : ℕ) (χ χ' : Chart), ChartedPair p χ χ' → ¬ InnerSettled χ χ' → ¬ LineInner χ.ω →
    ¬ DiscreteInterior χ.D →
      ∃ ψ ψ' : Chart, ProbeOf p χ χ' ψ ψ' ∧ KeepsMarks χ χ' ψ ψ'

/-- **`lem:probes`, empty `D⁻`.**  For a charted pair that is not settled, whose outers are not
both dominoes, with a nonline source inner and an outer with empty interior (a ribbon), the
domino or hook probes give a probe with the original marks. -/
def LemProbesRibbon : Prop :=
  ∀ (p : ℕ) (χ χ' : Chart), ChartedPair p χ χ' → ¬ InnerSettled χ χ' →
    ¬ (IsDominoOuter χ.D ∧ IsDominoOuter χ'.D) → ¬ LineInner χ.ω →
    southeastInterior χ.D = ∅ →
      ∃ ψ ψ' : Chart, ProbeOf p χ χ' ψ ψ' ∧ KeepsMarks χ χ' ψ ψ'

/-- The inner marks of two equal marked inners are equal up to whole rotation. -/
theorem InnerEquiv.refl (ω : MarkedInner) : InnerEquiv ω ω :=
  Or.inl (MarkedInner.equivTranslate_refl ω)

/-- A probe that keeps the source mark of a nonline source-minimal chart, with a proper legal new
chart, is source-minimal. -/
theorem probe_sourceMinimal {χ ψ : Chart} (hχ : χ.IsSourceMinimal χ.parent)
    (hnl : ¬ LineInner χ.ω) (hψ : ψ.IsProperLegal) (hω : ψ.ω = χ.ω) :
    ψ.IsSourceMinimal ψ.parent := by
  obtain ⟨X, ω⟩ := ψ
  change ω = χ.ω at hω
  subst hω
  exact Chart.IsSourceMinimal.outer_independent hχ hnl hψ.1 hψ.2.1

/-- A proper legal chart is a proper readout-legal chart. -/
theorem properLegal_readout {χ : Chart} (h : χ.IsProperLegal) : χ.IsProperReadoutLegal :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.readoutLegal⟩

/-- **`lem:probes`, discrete nonempty `D⁻`.**  For a charted pair of pitch `p` whose source outer
has a nonempty discrete interior, the probe outers of the discrete-outer comparison, attached to
the original marks, form a probe. -/
theorem discreteProbes {p : ℕ} {χ χ' : Chart} (hpair : ChartedPair p χ χ')
    (hI : DiscreteInterior χ.D) (hN : (southeastInterior χ.D).Nonempty) :
    ∃ ψ ψ' : Chart, ProbeOf p χ χ' ψ ψ' ∧ KeepsMarks χ χ' ψ ψ' := by
  obtain ⟨hχ, hχ', hs⟩ := hpair
  have hper : χ'.period = χ.period := by rw [hχ.2, hχ'.2]
  have hd := SkewMarkedFactor.discrete_probe_pair (properLegal_readout hχ.1)
    (properLegal_readout hχ'.1) hI hN hs hper
  set X := SkewMarkedFactor.discreteProbeOuter χ χ.ω with hX
  set X' := SkewMarkedFactor.discreteProbeOuter χ χ'.ω with hX'
  have hpos : 0 < χ.ω.period := hχ.1.2.2.2.period_pos
  have hpl : (⟨X, χ.ω⟩ : Chart).IsProperLegal :=
    ⟨hd.properLeft.1, hd.properLeft.2.1, hχ.1.2.2.1, hχ.1.2.2.2⟩
  have hpl' : (⟨X', χ'.ω⟩ : Chart).IsProperLegal :=
    ⟨hd.properRight.1, hd.properRight.2.1, hχ'.1.2.2.1, hχ'.1.2.2.2⟩
  have hp1 : (⟨X, χ.ω⟩ : Chart).period = (p : ℤ) := hχ.2
  have hp2 : (⟨X', χ'.ω⟩ : Chart).period = (p : ℤ) := hχ'.2
  have hsch : cellSchur (⟨X', χ'.ω⟩ : Chart).parent = cellSchur (⟨X, χ.ω⟩ : Chart).parent :=
    hd.schurEq.symm
  have hlt : (⟨X, χ.ω⟩ : Chart).parent.card < χ.parent.card := by
    have h1 := hd.smaller
    have h2 : 0 < χ.period.toNat := by
      change 0 < χ.ω.period.toNat
      omega
    exact lt_of_lt_of_le (Nat.lt_add_of_pos_right h2) h1
  exact ⟨⟨X, χ.ω⟩, ⟨X', χ'.ω⟩, ⟨⟨⟨hpl, hp1⟩, ⟨hpl', hp2⟩, hsch⟩, hlt, InnerEquiv.refl _,
    InnerEquiv.refl _⟩, rfl, rfl⟩

/-- **`lem:probes`, from the three cases that are not proved here.**  The line case settles the
inner comparison; the other three cases supply a probe with the original marks, which is
source-minimal when the source is. -/
theorem lemProbes_of_cases (hL : LemProbesLine) (hC : LemProbesCorner) (hR : LemProbesRibbon) :
    LemProbes := by
  intro p χ χ' hpair hs hd
  have hkeep : ∀ ψ ψ' : Chart, ProbeOf p χ χ' ψ ψ' → KeepsMarks χ χ' ψ ψ' → ¬ LineInner χ.ω →
      ∃ ψ ψ' : Chart, ProbeOf p χ χ' ψ ψ' ∧
        (χ.IsSourceMinimal χ.parent → ψ.IsSourceMinimal ψ.parent) :=
    fun ψ ψ' hq hk hnl =>
      ⟨ψ, ψ', hq, fun hm => probe_sourceMinimal hm hnl hq.1.1.1 hk.1⟩
  by_cases hl : LineInner χ.ω
  · exact absurd (hL p χ χ' hpair hl) hs
  by_cases hI : DiscreteInterior χ.D
  · by_cases hN : (southeastInterior χ.D).Nonempty
    · obtain ⟨ψ, ψ', hq, hk⟩ := discreteProbes hpair hI hN
      exact hkeep ψ ψ' hq hk hl
    · obtain ⟨ψ, ψ', hq, hk⟩ := hR p χ χ' hpair hs hd hl (Finset.not_nonempty_iff_eq_empty.mp hN)
      exact hkeep ψ ψ' hq hk hl
  · obtain ⟨ψ, ψ', hq, hk⟩ := hC p χ χ' hpair hs hl hI
    exact hkeep ψ ψ' hq hk hl

end SkewRestorationClock
