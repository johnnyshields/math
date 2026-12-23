/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Domino/PeriodSumSchur.lean (neutral strip)
import SkewRestorationClock.Domino.Common
import SkewRestorationClock.Domino.PeriodSumDomino
import SkewRestorationClock.Domino.Variation

/-!
# `lem:period-sum` for two Schur-equal profiles

Formalizes `shields-2026-skew-restoration-clock.tex`, «Two-copy comparisons and prime pitch»
(`sec:domino`, `lem:period-sum`).

For two profiles `P_F`, `P_H` with equal Schur functions and span at least `2p - 1`, and four domino
strips over the generic heat `jtSeries` (source, turned source, mate, turned mate) whose finite
signals are the signals `U = 1 - L 𝓗` of the proper padded inverses of `P_F`, of `antiT` of it, and
of the transported ones of `P_H`, `eq:period-sum` holds modulo `t²` on every positive input
(`period_sum_schur`).  The common paired product is `hW_of_schur_eq`.

Sorry-free.
-/

namespace SkewRestorationClock.Domino

open SkewRestorationClock.Operators PowerSeries

/-- **`lem:period-sum` for Schur-equal profiles.** -/
theorem period_sum_schur {r : ℕ} (PF PH : SkewGluing.Profile (r + 1)) (hS : PF.schur = PH.schur)
    {p : ℕ} (hp : 0 < p) (hspan : 2 * p ≤ Prof.span PF + 1)
    (S₁ S₂ S₃ S₄ : DominoStrip LambdaField p jtSeries)
    (hU : ∃ hm : Prof.span PH = Prof.span PF,
      S₁.U = unitU (Prof.span PF) (Prof.properPaddedInverse PF) jtSeries ∧
      S₂.U = unitU (Prof.span PF) (antiT (Prof.properPaddedInverse PF)) jtSeries ∧
      S₃.U = unitU (Prof.span PF) (hm ▸ Prof.properPaddedInverse PH) jtSeries ∧
      S₄.U = unitU (Prof.span PF) (antiT (hm ▸ Prof.properPaddedInverse PH)) jtSeries)
    {k : ℕ} (hk : 1 ≤ k) {n : ℕ} (hn : n < 2 * p) :
    coeff n ((cycApply (cycProj S₁.L jtSeries S₁.û) (X ^ k) +
        cycApply (cycProj S₂.L jtSeries S₂.û) (X ^ k)) -
      (cycApply (cycProj S₃.L jtSeries S₃.û) (X ^ k) +
        cycApply (cycProj S₄.L jtSeries S₄.û) (X ^ k))) = 0 := by
  obtain ⟨hm, h1, h2, h3, h4⟩ := hU
  obtain ⟨hm', hW⟩ := hW_of_schur_eq PF PH hS
  refine period_sum_domino hp (by simp [constantCoeff_jtSeries]) (hder_jtSeries p) S₁ S₂ S₃ S₄
    ?_ hk hn
  intro n hn'
  rw [h1, h2, h3, h4]
  exact hW n (by omega)

end SkewRestorationClock.Domino
