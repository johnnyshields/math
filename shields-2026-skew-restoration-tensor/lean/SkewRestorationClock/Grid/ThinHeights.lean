/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Grid/ThinHeights.lean (private return on a chart source (privateReturnFinal_chart_source), N3 adapter)
import SkewRestorationClock.Grid.ThinCuts

/-!
# The six heights of the source word at a thin head

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`lem:span-head`, whose local form takes the heights of the source word at the head).

`thin_heights`: for a proper legal chart `χ` of pitch `p` of `F = translate u PF.cells` and a thin
head `j` of the outer (`ThinAt χ.D j`), with `M = M' + 1 = span χ.D` and `w = χ.ω.width`, the
profile `PF` has span `M p + w` and the heights of `PF.cells` at `w`, `M p - 1`, `j p - 1`,
`j p + w`, `(M - j) p + w` and `(M - j) p - 1` are all `1`: the six hypotheses `hA`, `hB`,
`hC`, `hD`, `hE`, `hF'` of `lem_span_head_incl_local`.

Sorry-free.
-/

namespace SkewRestorationClock.Grid

open SkewGluing SkewRestorationClock.Words SkewRestorationClock SkewRestorationClock.Operators
  SkewRestorationClock.Ribbon SkewRestorationClock.Strip

/-- **The six heights of the source word at a thin head.** -/
theorem thin_heights {F : Diagram} {χ : Chart} {p : ℕ} (hχ : IsProperLegalOfPitch χ p)
    (hF : χ.IsChartOf F) {n : ℕ} (PF : Profile (n + 1)) (u : ℤ × ℤ)
    (hFeq : F = translate u PF.cells) {M' : ℕ} (hM' : span χ.D = M' + 1) {j : ℕ} (hj1 : 1 ≤ j)
    (hjM : j < M' + 1) (hth : ThinAt χ.D j) :
    Prof.span PF = (M' + 1) * p + χ.ω.width ∧
      heightB PF.cells χ.ω.width = 1 ∧ heightB PF.cells ((M' + 1) * p - 1) = 1 ∧
      heightB PF.cells (j * p - 1) = 1 ∧ heightB PF.cells (j * p + χ.ω.width) = 1 ∧
      heightB PF.cells ((M' + 1 - j) * p + χ.ω.width) = 1 ∧
      heightB PF.cells ((M' + 1 - j) * p - 1) = 1 := by
  obtain ⟨hspanF, -, hM, hp, hw⟩ := hχ.span_data hF
  have hFc : IsConnectedSkew F := by
    obtain ⟨t, ht⟩ := hF
    rw [ht]; exact isConnectedSkew_translate t (parentConnected hχ.1)
  have hspanP : Prof.span PF = (M' + 1) * p + χ.ω.width := by
    rw [← hM', ← hspanF, hFeq, SkewGluing.span_translate]
    unfold Prof.span
    exact (Prof.span_cells (P := PF)).symm
  refine ⟨hspanP, ?_⟩
  obtain ⟨-, -, -, -, hfacts⟩ := chart_facts hFc hχ.1 hF hχ.2 rfl hp hM hw hspanF
  have hhF : ∀ k, k ≤ Prof.span PF → heightB PF.cells k = heightB F k := by
    intro k hk
    rw [hFeq, heightB_translate PF.isConnectedSkew_cells u (by
      unfold Prof.span at hk; rw [Prof.span_cells]; exact hk)]
  have hD1 : IsConnectedSkew χ.D := hχ.1.1
  have hDfirst : heightB χ.D 0 = 1 := by
    simp [heightB, wordHeight, wordY_zero, wordX_zero]
  have hDlast : heightB χ.D M' = 1 := by
    have := heightB_pred hD1
    rwa [hM', Nat.add_sub_cancel] at this
  have hw1 : ∀ k, k < M' + 1 → heightB F (k * p + χ.ω.width) = heightB χ.D k := fun k hk =>
    ((hfacts k (by omega)).1).symm
  have hw2 : ∀ k, k < M' + 1 → heightB F ((k + 1) * p - 1) = heightB χ.D k := fun k hk =>
    ((hfacts k (by omega)).2.1.symm.trans ((hfacts k (by omega)).1.symm))
  obtain ⟨hth1, hth2, hth3, hth4⟩ := hth
  rw [hM'] at hth3 hth4
  have hMj : 1 ≤ M' + 1 - j := by omega
  have hp0 : 1 ≤ p := by omega
  have hjp : 1 ≤ j * p := Nat.mul_pos (by omega) hp0
  have hMjp : 1 ≤ (M' + 1 - j) * p := Nat.mul_pos hMj hp0
  have hle1 : j * p ≤ (M' + 1) * p := Nat.mul_le_mul_right p hjM.le
  have hle2 : (M' + 1 - j) * p ≤ (M' + 1) * p := Nat.mul_le_mul_right p (by omega)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hhF _ (by omega), show χ.ω.width = 0 * p + χ.ω.width by omega, hw1 0 (by omega)]
    exact hDfirst
  · rw [hhF _ (by omega)]
    have := hw2 M' (by omega)
    rw [this]; exact hDlast
  · rw [hhF _ (by omega)]
    have := hw2 (j - 1) (by omega)
    rw [Nat.sub_add_cancel hj1] at this
    rw [this]; exact hth1
  · rw [hhF _ (by omega), hw1 j hjM]; exact hth2
  · rw [hhF _ (by omega), hw1 _ (by omega)]; exact hth3
  · rw [hhF _ (by omega)]
    have := hw2 (M' + 1 - j - 1) (by omega)
    rw [Nat.sub_add_cancel hMj] at this
    rw [this]; exact hth4

/-- **Instance of `thin_heights`** at the chart `(rowFive, thinOuter)`, head `1`, source
`thinParentProfile`: every hypothesis discharged. -/
theorem thin_heights_rowFive :
    Prof.span thinParentProfile = (4 + 1) * 4 + (Chart.mk thinOuter rowFive).ω.width ∧
      heightB thinParentProfile.cells (Chart.mk thinOuter rowFive).ω.width = 1 ∧
      heightB thinParentProfile.cells ((4 + 1) * 4 - 1) = 1 ∧
      heightB thinParentProfile.cells (1 * 4 - 1) = 1 ∧
      heightB thinParentProfile.cells (1 * 4 + (Chart.mk thinOuter rowFive).ω.width) = 1 ∧
      heightB thinParentProfile.cells ((4 + 1 - 1) * 4 + (Chart.mk thinOuter rowFive).ω.width)
        = 1 ∧
      heightB thinParentProfile.cells ((4 + 1 - 1) * 4 - 1) = 1 :=
  thin_heights (F := (Chart.mk thinOuter rowFive).parent) (χ := Chart.mk thinOuter rowFive)
    (p := 4)
    ⟨⟨thinOuter_connected, by decide +kernel, by decide +kernel, rowFive_legal⟩, rowFive_period⟩
    ⟨0, SkewGluing.translate_zero.symm⟩ thinParentProfile (0, -12) thinParent_eq (M' := 4)
    thinOuter_span (j := 1) le_rfl (by norm_num) thinOuter_thinAt

end SkewRestorationClock.Grid
