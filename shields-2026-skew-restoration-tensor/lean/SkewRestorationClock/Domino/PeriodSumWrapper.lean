/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Domino/PeriodSumWrapper.lean (neutral strip)
import SkewRestorationClock.Domino.PeriodSumDominoCharts
import SkewRestorationClock.Domino.AdjointPhase
import SkewRestorationClock.Domino.NeutralSquare

/-!
# `lem:period-sum`: the full statement for domino charts

Formalizes `shields-2026-skew-restoration-clock.tex`, «Two-copy comparisons and prime pitch»
(`sec:domino`, `lem:period-sum`).

Besides `eq:period-sum` (`lem_period_sum_domino`), the lemma asserts that each projection is adjoint
for its own pairing `[z^w] W x y` and that at `t = 0` its positive output rows are those of the
true initial proper period of its chart.  `AnyStrip.exists_paddedInverse` and `turned_paddedInverse`
give the first (the adjoint of the padded inverse of a strip is the padded inverse of the reflected
swapped selections, over `K((t))`).  `chart_middle_block` gives the second: the middle block
(positions `p, …, 2p - 1`) of the proper padded inverse of the chart is the padded inverse of the
Toeplitz block, i.e. of the phase square at `t = 0`, for the neutral phases.

Sorry-free.
-/

namespace SkewRestorationClock.Domino

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators PowerSeries

theorem AnyStrip.exists_paddedInverse {K : Type*} [Field K] {p : ℕ} {H : K⟦X⟧}
    (S : AnyStrip K p H) :
    ∃ C I : Finset (Fin p), IsPaddedInverse (phaseMat p H) S.L C I := by
  cases S with
  | inp S => exact ⟨S.C, S.I, S.hL⟩
  | out S => exact ⟨S.C, S.I, S.hL⟩

/-- **The middle block of the proper padded inverse of a domino chart.** -/
theorem chart_middle_block {B : Diagram} (hB : IsConnectedSkew B) {p w : ℕ} (hp : 2 ≤ p)
    (hw : w < p) (hN : span B = 2 * p + w) (hV : (diagramVariesSet B p).card ≤ 2) :
    ∃ hm : 2 * p ≤ Prof.span (cellProfile B).2,
      IsPaddedInverse (toeplitzBlock p)
        (Matrix.of fun k i => Prof.properPaddedInverse (cellProfile B).2
          (posMid (cellProfile B).2 hm k) (posMid (cellProfile B).2 hm i))
        (neutralC (cellProfile B).2 p) (neutralI (cellProfile B).2 p) := by
  obtain ⟨-, hH1, hH2⟩ := domino_word_facts hB hp hw hN hV
  have hm : 2 * p ≤ Prof.span (cellProfile B).2 := by rw [span_cellProfile hB, hN]; omega
  exact ⟨hm, midPaddedInverse (cellProfile B).2 (by omega) hm
    (by rw [heightB_cellProfile hB (by omega)]; exact hH1)
    (by rw [heightB_cellProfile hB (by omega)]; exact hH2)⟩

/-- **`lem:period-sum` for two Schur-equal domino charts, full statement.**  The four strips of
`lem_period_sum_domino`, each with its adjoint over `K((t))` (`turned_paddedInverse`). -/
theorem lem_period_sum_domino_full {r p w : ℕ} {F H : Diagram} (hF : IsConnectedSkew F)
    (hH : IsConnectedSkew H) (hp : 2 ≤ p) (hw : w < p)
    (hNF : span F = 2 * p + w) (hNH : span H = 2 * p + w)
    (hVF : (diagramVariesSet F p).card ≤ 2) (hVH : (diagramVariesSet H p).card ≤ 2)
    {PF PH : Profile (r + 1)} (hcF : cellProfile F = ⟨r + 1, PF⟩)
    (hcH : cellProfile H = ⟨r + 1, PH⟩) (hS : PF.schur = PH.schur) :
    ∃ S₁ S₂ S₃ S₄ : AnyStrip LambdaField p jtSeries,
      (∀ k : ℕ, 1 ≤ k → ∀ n : ℕ, n < 2 * p →
        coeff n ((cycApply (cycProj S₁.L jtSeries S₁.û) (X ^ k) +
            cycApply (cycProj S₂.L jtSeries S₂.û) (X ^ k)) -
          (cycApply (cycProj S₃.L jtSeries S₃.û) (X ^ k) +
            cycApply (cycProj S₄.L jtSeries S₄.û) (X ^ k))) = 0) ∧
      (∀ S ∈ ({S₁, S₂, S₃, S₄} : Set (AnyStrip LambdaField p jtSeries)), ∃ C I : Finset (Fin p),
        SkewRestorationClock.Operators.IsPaddedInverse
          ((phaseMat p jtSeries).map (HahnSeries.ofPowerSeries ℤ LambdaField))
          (dag (reflect p w hw)
            (fun i => Units.mk0 ((HahnSeries.ofPowerSeries ℤ LambdaField) X ^ carry w i)
              (pow_ne_zero _ laurent_X_ne_zero))
            (S.L.map (HahnSeries.ofPowerSeries ℤ LambdaField)))
          (I.map (reflect p w hw).toEmbedding) (C.map (reflect p w hw).toEmbedding)) := by
  obtain ⟨S₁, S₂, S₃, S₄, h⟩ := lem_period_sum_domino hF hH hp hw hNF hNH hVF hVH hcF hcH hS
  refine ⟨S₁, S₂, S₃, S₄, h, ?_⟩
  intro S _
  obtain ⟨C, I, hL⟩ := S.exists_paddedInverse
  exact ⟨C, I, turned_paddedInverse hw hL⟩

end SkewRestorationClock.Domino
