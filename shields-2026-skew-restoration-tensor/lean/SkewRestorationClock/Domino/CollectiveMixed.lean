/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Domino/CollectiveMixed.lean (spanning ribbon head inclusions (prop:spanning chain))
import SkewRestorationClock.Domino.ReadoutDerivation
import SkewRestorationClock.Domino.ProbesReduction

/-!
# Conditional collective generation with `lem:order-two` reduced to its mixed case

Formalizes `shields-2026-skew-restoration-clock.tex`, «The leading levels on the pitch cycle»
(`sec:shifts`, `lem:order-two`).

`lemOrderTwo`: `LemOrderTwo` from `ThmPitch` and `LemOrderTwoMixed`: the ordinary charts are
excluded by the seat-kind argument and the readout (`samePitchReadout`).
`thmCollective_domino_mixed`, `thmFiber_of_allBasesPass_mixed`: the collective theorems with the
inputs `ThmPitch`, `LemOrderTwoMixed`, `LemSmaller` (and `LemProbes`).

Sorry-free.
-/

namespace SkewRestorationClock.Domino

open SkewGluing

/-- **`lem:order-two`**, from `thm:pitch` and its mixed case. -/
theorem lemOrderTwo (hThm : ThmPitch) (hM : LemOrderTwoMixed) : LemOrderTwo :=
  lemOrderTwo_of hThm (samePitchReadout hThm) hM

/-- **Conditional collective generation**, from `thm:pitch`, `lem:order-two` for mixed charts and `lem:smaller`. -/
theorem thmCollective_domino_mixed (hThm : ThmPitch) (hM : LemOrderTwoMixed)
    (hSm : LemSmaller) :
    ThmCollective fun χ χ' => ∃ p, ReducesMin p DominoBasePass χ χ' ∧ ChartedPair p χ χ' :=
  thmCollective_domino hThm (lemOrderTwo hThm hM) hSm

/-- **Conditional collective generation for every mate whose domino bases pass**, from `thm:pitch`, `lem:probes`,
`lem:order-two` for mixed charts and `lem:smaller`. -/
theorem thmFiber_of_allBasesPass_mixed (hThm : ThmPitch) (hM : LemOrderTwoMixed)
    (hSm : LemSmaller) (hP : LemProbes)
    (hbase : ∀ (p : ℕ) (χ χ' : Chart), ChartedPair p χ χ' → χ.IsSourceMinimal χ.parent →
      IsDominoOuter χ.D → IsDominoOuter χ'.D → DominoBasePass χ χ') :
    ∀ (F H : Diagram) (χ χ' : Chart) (p : ℕ), χ.IsSourceMinimal F → χ.period = p →
      IsConnectedSkew H → cellSchur H = cellSchur F → IsProperLegalOfPitch χ' p →
      χ'.IsChartOf H → H ∈ markedFiber χ.ω (cellSchur χ.D) :=
  thmFiber_of_allBasesPass hThm (lemOrderTwo hThm hM) hSm hP hbase

end SkewRestorationClock.Domino
