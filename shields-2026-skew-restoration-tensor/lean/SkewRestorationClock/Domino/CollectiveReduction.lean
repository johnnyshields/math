/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Domino/CollectiveReduction.lean (spanning ribbon head inclusions (prop:spanning chain))
import SkewRestorationClock.Domino.CollectiveBase

/-!
# Conditional collective generation for a passing reduction

Combines `lem:probes` with the generation test in `sec:shifts`: if each domino
comparison in a reduction passes the test, the mate lies in the prescribed fiber.

`ReducesMin` is the reduction by probes of `Statements.Probes` that keeps the source-minimality of
the charts: a probe of a source-minimal chart is source-minimal (`lem:probes`), and the base
comparisons are those of source-minimal charts.  `settled_of_reducesMin` is the induction.
`thmCollective_domino` is `ThmCollective` for the predicate "some reduction of the charted pair by
probes has only passing domino bases (`DominoBasePass`)"; it takes `ThmPitch`, `LemOrderTwo` and
`LemSmaller` as hypotheses.

Sorry-free.
-/

namespace SkewRestorationClock.Domino

open SkewGluing

/-- A reduction of a charted pair by probes that carries the source-minimality of the source
chart, ending at settled pairs or at domino pairs that satisfy `Pass`. -/
inductive ReducesMin (p : ℕ) (Pass : Chart → Chart → Prop) : Chart → Chart → Prop
  | settled {χ χ' : Chart} : SkewRestorationClock.InnerSettled χ χ' → ReducesMin p Pass χ χ'
  | domino {χ χ' : Chart} : IsDominoOuter χ.D → IsDominoOuter χ'.D → Pass χ χ' →
      ReducesMin p Pass χ χ'
  | step {χ χ' ψ ψ' : Chart} : ProbeOf p χ χ' ψ ψ' →
      (χ.IsSourceMinimal χ.parent → ψ.IsSourceMinimal ψ.parent) → ReducesMin p Pass ψ ψ' →
      ReducesMin p Pass χ χ'

/-- The induction on a reduction that carries source-minimality: if a passing domino comparison of
a source-minimal chart settles the inner comparison, so does every reduction. -/
theorem settled_of_reducesMin {p : ℕ} {Pass : Chart → Chart → Prop}
    (hPass : ∀ χ χ', χ.IsSourceMinimal χ.parent → Pass χ χ' →
      SkewRestorationClock.InnerSettled χ χ') {χ χ' : Chart} (h : ReducesMin p Pass χ χ')
    (hmin : χ.IsSourceMinimal χ.parent) : SkewRestorationClock.InnerSettled χ χ' := by
  induction h with
  | settled hs => exact hs
  | domino _ _ hp => exact hPass _ _ hmin hp
  | step hq hm _ ih => exact InnerSettled.of_probe hq (ih (hm hmin))

/-- **Conditional collective generation for the domino test.**  Let `F = D ∘_ω E` be a proper legal source-minimal
chart of pitch `p` and `H` a connected Schur mate with a proper legal pitch-`p` chart `χ'`.  If a
reduction of the charted pair by probes has only passing domino bases (`DominoBasePass`: the
test of the generation test, or parents that are translates of one another), then
`H ∈ 𝓕(ω, s_D)`.  Conditional on `thm:pitch`, `lem:order-two` and `lem:smaller`. -/
theorem thmCollective_domino (hThm : ThmPitch) (hO : LemOrderTwo) (hSm : LemSmaller) :
    ThmCollective fun χ χ' => ∃ p, ReducesMin p DominoBasePass χ χ' ∧ ChartedPair p χ χ' := by
  intro F H χ χ' p hχ hp hH hs hχ' hcH ⟨q, hred, hpair⟩
  obtain ⟨hχp, hχ'p, -⟩ := hpair
  have hmin : χ.IsSourceMinimal χ.parent := by
    obtain ⟨a, ha⟩ := hχ.2.1
    rw [ha] at hχ
    exact (Chart.isSourceMinimal_translate_iff _ _ _).mp hχ
  exact lemFixedMark χ χ' q F H hχp hχ'p hχ.2.1 hcH hs
    (settled_of_reducesMin (fun _ _ hm hp' => innerSettled_of_dominoBasePass hThm hO hSm hm hp')
      hred hmin)

end SkewRestorationClock.Domino
