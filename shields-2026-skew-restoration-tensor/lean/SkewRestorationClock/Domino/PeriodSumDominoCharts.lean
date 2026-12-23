/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Domino/PeriodSumDominoCharts.lean (neutral strip)
import SkewRestorationClock.Domino.TurnedStrip
import SkewRestorationClock.Domino.PeriodSumAny

/-!
# `lem:period-sum` for two Schur-equal domino charts

Formalizes `shields-2026-skew-restoration-clock.tex`, «Two-copy comparisons and prime pitch»
(`sec:domino`, `lem:period-sum`, `eq:period-sum`).

`lem_period_sum_domino`: for two connected diagrams `F`, `H` of span `2p + w` (`2 ≤ p`, `w < p`)
with at most two varying labeled residues each and profiles `P_F`, `P_H` of equal Schur functions,
there are four strips (source, turned source, mate, turned mate), each of either seat kind, with
`(P₁ + P₂) z^k = (P₃ + P₄) z^k` through degree `2p - 1`, for every `k ≥ 1`.

Sorry-free.
-/

namespace SkewRestorationClock.Domino

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators PowerSeries

/-- `unitU` of the antitranspose is invariant under transport of the matrix. -/
theorem unitU_antiT_cast {K : Type*} [Field K] {m m' : ℕ} (h : m' = m) (g : K⟦X⟧)
    (L : Matrix (Fin (m' + 1)) (Fin (m' + 1)) K) :
    unitU m (antiT (h ▸ L)) g = unitU m' (antiT L) g := by
  subst h; rfl

theorem lem_period_sum_domino {r p w : ℕ} {F H : Diagram} (hF : IsConnectedSkew F)
    (hH : IsConnectedSkew H) (hp : 2 ≤ p) (hw : w < p)
    (hNF : span F = 2 * p + w) (hNH : span H = 2 * p + w)
    (hVF : (diagramVariesSet F p).card ≤ 2) (hVH : (diagramVariesSet H p).card ≤ 2)
    {PF PH : Profile (r + 1)} (hcF : cellProfile F = ⟨r + 1, PF⟩)
    (hcH : cellProfile H = ⟨r + 1, PH⟩)
    (hS : PF.schur = PH.schur) :
    ∃ S₁ S₂ S₃ S₄ : AnyStrip LambdaField p jtSeries, ∀ k : ℕ, 1 ≤ k → ∀ n : ℕ, n < 2 * p →
      coeff n ((cycApply (cycProj S₁.L jtSeries S₁.û) (X ^ k) +
          cycApply (cycProj S₂.L jtSeries S₂.û) (X ^ k)) -
        (cycApply (cycProj S₃.L jtSeries S₃.û) (X ^ k) +
          cycApply (cycProj S₄.L jtSeries S₄.û) (X ^ k))) = 0 := by
  obtain ⟨S₁, h1, -⟩ := anyStrip_exists hF hp hw hNF hVF
  obtain ⟨S₂, h2, -⟩ := turnedStrip_exists hF hp hw hNF hVF
  obtain ⟨S₃, h3, -⟩ := anyStrip_exists hH hp hw hNH hVH
  obtain ⟨S₄, h4, -⟩ := turnedStrip_exists hH hp hw hNH hVH
  rw [hcF] at h1 h2
  rw [hcH] at h3 h4
  have hspF := span_cellProfile hF
  rw [hcF] at hspF
  obtain ⟨hm, -⟩ := hW_of_schur_eq PF PH hS
  refine ⟨S₁, S₂, S₃, S₄, fun k hk n hn => ?_⟩
  refine period_sum_schur_any PF PH hS (by omega) (by simp only at hspF; omega) S₁ S₂ S₃ S₄
    ⟨hm, h1, h2, ?_, ?_⟩ hk hn
  · rw [h3]; exact (unitU_cast hm jtSeries _).symm
  · rw [h4]; exact (unitU_antiT_cast hm jtSeries _).symm

end SkewRestorationClock.Domino
