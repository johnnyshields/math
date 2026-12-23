/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Domino/ProbesReduction.lean (spanning ribbon head inclusions (prop:spanning chain))
import SkewRestorationClock.Domino.CollectiveReduction

/-!
# A reduction by probes exists

Formalizes `shields-2026-skew-restoration-clock.tex`, «Smaller comparisons with both charts given»
(`sec:probes`, `lem:probes`): "Unless the inner comparison is settled or both outers are dominoes,
it reduces to a charted pair of strictly smaller occupied area at `p` with the same respective
marked inners up to whole rotation.  If the original source chart is source-minimal, so is the new
one."

`exists_reducesMin`: given `LemProbes`, every charted pair with a source-minimal source chart
has a reduction (`ReducesMin`) ending at settled pairs or at domino pairs satisfying a predicate
`Pass` that holds of every domino pair with a source-minimal source.  The induction is on the
occupied area of the source parent.

Sorry-free.
-/

namespace SkewRestorationClock.Domino

open SkewGluing

/-- **A reduction by probes exists.**  Given `lem:probes`, a charted pair of pitch `p` whose source
chart is source-minimal reduces (`ReducesMin`) to settled pairs and domino pairs, provided every
domino pair with a source-minimal source satisfies `Pass`. -/
theorem exists_reducesMin (hP : LemProbes) (Pass : Chart → Chart → Prop)
    (hbase : ∀ (p : ℕ) (χ χ' : Chart), ChartedPair p χ χ' → χ.IsSourceMinimal χ.parent →
      IsDominoOuter χ.D → IsDominoOuter χ'.D → Pass χ χ') :
    ∀ (p : ℕ) (χ χ' : Chart), ChartedPair p χ χ' → χ.IsSourceMinimal χ.parent →
      ReducesMin p Pass χ χ' := by
  suffices H : ∀ n : ℕ, ∀ (p : ℕ) (χ χ' : Chart), χ.parent.card = n → ChartedPair p χ χ' →
      χ.IsSourceMinimal χ.parent → ReducesMin p Pass χ χ' by
    exact fun p χ χ' => H _ p χ χ' rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro p χ χ' hn hpair hmin
    by_cases hs : SkewRestorationClock.InnerSettled χ χ'
    · exact .settled hs
    by_cases hd : IsDominoOuter χ.D ∧ IsDominoOuter χ'.D
    · exact .domino hd.1 hd.2 (hbase p χ χ' hpair hmin hd.1 hd.2)
    obtain ⟨ψ, ψ', hq, hm⟩ := hP p χ χ' hpair hs hd
    exact .step hq (fun h => hm h) (ih ψ.parent.card (hn ▸ hq.2.1) p ψ ψ' rfl hq.1 (hm hmin))

/-- **Conditional collective generation for every mate whose domino bases pass.**  Given `lem:probes`: if every
domino pair with a source-minimal source passes the test (`DominoBasePass`), then every proper legal
pitch-`p` chart of a connected Schur mate has `H ∈ 𝓕(ω, s_D)`; conditional on `thm:pitch`,
`lem:order-two` and `lem:smaller`. -/
theorem thmFiber_of_allBasesPass (hThm : ThmPitch) (hO : LemOrderTwo) (hSm : LemSmaller)
    (hP : LemProbes)
    (hbase : ∀ (p : ℕ) (χ χ' : Chart), ChartedPair p χ χ' → χ.IsSourceMinimal χ.parent →
      IsDominoOuter χ.D → IsDominoOuter χ'.D → DominoBasePass χ χ') :
    ∀ (F H : Diagram) (χ χ' : Chart) (p : ℕ), χ.IsSourceMinimal F → χ.period = p →
      IsConnectedSkew H → cellSchur H = cellSchur F → IsProperLegalOfPitch χ' p →
      χ'.IsChartOf H → H ∈ markedFiber χ.ω (cellSchur χ.D) := by
  intro F H χ χ' p hχ hp hH hs hχ' hcH
  have hpair : ChartedPair p χ χ' := by
    obtain ⟨a, ha⟩ := hχ.2.1
    obtain ⟨b, hb⟩ := hcH
    refine ⟨⟨hχ.1, hp⟩, hχ', ?_⟩
    rw [hb, ha, cellSchur_translate, cellSchur_translate] at hs
    exact hs
  have hmin : χ.IsSourceMinimal χ.parent := by
    obtain ⟨a, ha⟩ := hχ.2.1
    rw [ha] at hχ
    exact (Chart.isSourceMinimal_translate_iff _ _ _).mp hχ
  exact thmCollective_domino hThm hO hSm F H χ χ' p hχ hp hH hs hχ' hcH
    ⟨p, exists_reducesMin hP _ hbase p χ χ' hpair hmin, hpair⟩

end SkewRestorationClock.Domino
