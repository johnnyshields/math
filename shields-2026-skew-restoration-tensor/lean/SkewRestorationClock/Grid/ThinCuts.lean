/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Grid/ThinCuts.lean (spanning ribbon head inclusions (prop:spanning chain))
import SkewRestorationClock.Probes.ThinEnter
import SkewRestorationClock.Grid.ThinChartExists

/-!
# The cuts of the source and of every Schur mate at a thin head

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`lem:enter`, the cuts it uses) and «Whole components and the two end windows» (`lem:windows`).

`thin_cuts`: for a proper legal chart `χ` of pitch `p` of `F`, a connected diagram `H` with the
skew Schur function of `F`, and a thin head `j` of the outer (`ThinAt χ.D j`), the proper padded
inverses of the source profile and of the profile of `H`, and their antidiagonal transposes, have a
cut at each of `j p`, `j p + w + 1`, `s' = (M' + 1 - j) p`, `s' + w + 1` and `w + 1`.  These are the
twelve cut hypotheses of `lem_enter_mate` at the windows `j p` and `s'`.

The source cuts are the balance of the flags of `F` at the single-cell diagonals of the outer
(`isCut_properPadded`); the cuts of the mate follow from those of the source and the equality of
the Schur functions (`isCut_transfer`).  The mate is not assumed to be a composition: this is the
only place the mate enters, and no other property of it is used.

Sorry-free.
-/

namespace SkewRestorationClock.Grid

open SkewGluing SkewRestorationClock.Words SkewRestorationClock SkewRestorationClock.Operators
  SkewRestorationClock.Ribbon SkewRestorationClock.Strip PowerSeries

/-- **The twelve cuts of `lem:enter` at a thin head, for the source and every Schur mate.** -/
theorem thin_cuts {F : Diagram} {χ : Chart} {p : ℕ} (hχ : IsProperLegalOfPitch χ p)
    (hF : χ.IsChartOf F) {H : Diagram} (hH : IsConnectedSkew H) (hS : cellSchur H = cellSchur F)
    {r : ℕ} (PH : Profile (r + 1)) (v : ℤ × ℤ) (hHeq : H = translate v PH.cells)
    {M' : ℕ} (hM' : span χ.D = M' + 1) {j : ℕ} (hj1 : 1 ≤ j) (hjM : j < M' + 1)
    (hth : ThinAt χ.D j) :
    ∃ (PF : Profile (r + 1)) (u : ℤ × ℤ) (hm : Prof.span PF = Prof.span PH),
      F = translate u PF.cells ∧ PF.schur = PH.schur ∧
      ∀ d, (d = j * p ∨ d = j * p + (χ.ω.width + 1) ∨ d = (M' + 1 - j) * p ∨
          d = (M' + 1 - j) * p + (χ.ω.width + 1) ∨ d = χ.ω.width + 1) →
        IsCut (hm ▸ Prof.properPaddedInverse PF) d ∧
          IsCut (antiT (hm ▸ Prof.properPaddedInverse PF)) d ∧
          IsCut (Prof.properPaddedInverse PH) d ∧
          IsCut (antiT (Prof.properPaddedInverse PH)) d := by
  obtain ⟨hspanF, -, hM, hp, hw⟩ := hχ.span_data hF
  have hFc : IsConnectedSkew F := by
    obtain ⟨t, ht⟩ := hF
    rw [ht]; exact isConnectedSkew_translate t (parentConnected hχ.1)
  obtain ⟨m, PF, u, hFeq⟩ := hFc.exists_profile
  have hrows : numRows F = m + 1 := by rw [hFeq]; exact numRows_translate_cells PF u
  have hrowsH : numRows H = r + 1 + 1 := by rw [hHeq]; exact numRows_translate_cells PH v
  have hrowsEq : numRows H = numRows F := numRows_eq_of_cellSchur_eq hH hFc hS
  obtain rfl : m = r + 1 := by omega
  have hspanP : Prof.span PF = (M' + 1) * p + χ.ω.width := by
    rw [← hM', ← hspanF, hFeq, SkewGluing.span_translate]
    unfold Prof.span
    exact (Prof.span_cells (P := PF)).symm
  have hSch : PF.schur = PH.schur := by
    have h1 : cellSchur F = PF.schur := by rw [hFeq, cellSchur_translate, cellSchur_cells]
    have h2 : cellSchur H = PH.schur := by rw [hHeq, cellSchur_translate, cellSchur_cells]
    rw [← h1, ← h2, hS]
  have hsp : SkewGluing.span PF.cells = SkewGluing.span PH.cells :=
    span_eq_of_cellSchur_eq PF.isConnectedSkew_cells PH.isConnectedSkew_cells
      (by rw [cellSchur_cells, cellSchur_cells]; exact hSch)
  have hm : Prof.span PF = Prof.span PH := by
    have h1 := Prof.span_cells (P := PF)
    have h2 := Prof.span_cells (P := PH)
    unfold Prof.span
    omega
  refine ⟨PF, u, hm, hFeq, hSch, ?_⟩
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
  have hpos : 0 < SkewGluing.span PF.cells := by
    have := PF.isConnectedSkew_cells
    have h := span_eq_of_isConnectedSkew this
    have h2 := minContent_le (maxContent_mem this.2.1)
    omega
  set L : ℕ+ := ⟨SkewGluing.span PF.cells, hpos⟩ with hLdef
  obtain ⟨CF, IF, hFpad, h0F, hlF, hχF⟩ := board_of_profile PF L rfl (Prof.span PH) hm
  obtain ⟨CH, IH, hHpad, h0H, hlH, hχH⟩ := board_of_profile PH L hsp (Prof.span PH) rfl
  have hχ' : coeff (Prof.span PH) (valueV (Prof.span PH) (hm ▸ Prof.properPaddedInverse PF)
      jtSeries) = coeff (Prof.span PH) (valueV (Prof.span PH) (Prof.properPaddedInverse PH)
        jtSeries) := by
    rw [hχF, hχH, hSch]
  have hcut : ∀ d, 1 ≤ d → d ≤ Prof.span PF → heightB F (d - 1) = 1 →
      IsCut (hm ▸ Prof.properPaddedInverse PF) d := fun d hd1 hd2 hh =>
    (isCut_cast hm _).mpr (isCut_properPadded PF hd1 hd2 (by rw [hhF _ (by omega)]; exact hh))
  have hjp : j * p + (M' + 1 - j) * p = (M' + 1) * p := by rw [← Nat.add_mul]; congr 1; omega
  have hj1p : 1 ≤ j * p := Nat.mul_pos (by omega) (by omega)
  have hMjp : 1 ≤ (M' + 1 - j) * p := Nat.mul_pos hMj (by omega)
  have a1 : IsCut (hm ▸ Prof.properPaddedInverse PF) (j * p) := by
    refine hcut _ hj1p (by omega) ?_
    have := hw2 (j - 1) (by omega)
    rw [Nat.sub_add_cancel hj1] at this
    rw [this]; exact hth1
  have a2 : IsCut (hm ▸ Prof.properPaddedInverse PF) (j * p + (χ.ω.width + 1)) := by
    refine hcut _ (by omega) (by have := Nat.mul_le_mul_right p hjM.le; nlinarith) ?_
    rw [show j * p + (χ.ω.width + 1) - 1 = j * p + χ.ω.width by omega, hw1 j hjM]; exact hth2
  have a3 : IsCut (hm ▸ Prof.properPaddedInverse PF) ((M' + 1 - j) * p) := by
    refine hcut _ hMjp (by omega) ?_
    have := hw2 (M' + 1 - j - 1) (by omega)
    rw [Nat.sub_add_cancel hMj] at this
    rw [this]; exact hth4
  have a4 : IsCut (hm ▸ Prof.properPaddedInverse PF) ((M' + 1 - j) * p + (χ.ω.width + 1)) := by
    refine hcut _ (by omega) (by omega) ?_
    rw [show (M' + 1 - j) * p + (χ.ω.width + 1) - 1 = (M' + 1 - j) * p + χ.ω.width by omega,
      hw1 _ (by omega)]; exact hth3
  have a0 : IsCut (hm ▸ Prof.properPaddedInverse PF) (χ.ω.width + 1) := by
    refine hcut _ (by omega) (by omega) ?_
    rw [show χ.ω.width + 1 - 1 = 0 * p + χ.ω.width by omega, hw1 0 (by omega)]; exact hDfirst
  have a5 : IsCut (hm ▸ Prof.properPaddedInverse PF) (j * p + (M' + 1 - j) * p) := by
    rw [hjp]
    refine hcut _ (by nlinarith) (by omega) ?_
    have := hw2 M' (by omega)
    rw [this]; exact hDlast
  have hss : j * p + (M' + 1 - j) * p + (χ.ω.width + 1) = Prof.span PH + 1 := by omega
  have both : ∀ d, IsCut (hm ▸ Prof.properPaddedInverse PF) d →
      IsCut (antiT (hm ▸ Prof.properPaddedInverse PF)) d →
      IsCut (hm ▸ Prof.properPaddedInverse PF) d ∧
        IsCut (antiT (hm ▸ Prof.properPaddedInverse PF)) d ∧
        IsCut (Prof.properPaddedInverse PH) d ∧ IsCut (antiT (Prof.properPaddedInverse PH)) d :=
    fun d c1 c2 => by
      obtain ⟨t1, t2⟩ := isCut_transfer hFpad hHpad h0F h0H hlF hlH hχ' c1 c2
      exact ⟨c1, c2, t1, t2⟩
  intro d hd
  rcases hd with rfl | rfl | rfl | rfl | rfl
  · exact both _ a1 (isCut_antiT_of _ (by omega) (by
      rw [show Prof.span PH + 1 - j * p = (M' + 1 - j) * p + (χ.ω.width + 1) by omega]; exact a4))
  · exact both _ a2 (isCut_antiT_of _ (by omega) (by
      rw [show Prof.span PH + 1 - (j * p + (χ.ω.width + 1)) = (M' + 1 - j) * p by omega]; exact a3))
  · exact both _ a3 (isCut_antiT_of _ (by omega) (by
      rw [show Prof.span PH + 1 - (M' + 1 - j) * p = j * p + (χ.ω.width + 1) by omega]; exact a2))
  · exact both _ a4 (isCut_antiT_of _ (by omega) (by
      rw [show Prof.span PH + 1 - ((M' + 1 - j) * p + (χ.ω.width + 1)) = j * p by omega]; exact a1))
  · exact both _ a0 (isCut_antiT_of _ (by omega) (by
      rw [show Prof.span PH + 1 - (χ.ω.width + 1) = j * p + (M' + 1 - j) * p by omega]; exact a5))

/-- The profile of the composite `rowFive ∘ thinOuter`: rows `5, 9, 9, 5`, overlaps minus one
`1, 5, 1`, span `21`. -/
def thinParentProfile : Profile 3 where
  r := ![5, 9, 9, 5]
  g := ![1, 5, 1]
  r_pos := by decide
  g_lt_castSucc := by decide
  g_lt_succ := by decide

set_option maxRecDepth 100000 in
theorem thinParent_eq :
    (Chart.mk thinOuter rowFive).parent = translate (0, -12) thinParentProfile.cells := by
  decide +kernel

theorem thinParent_connected : IsConnectedSkew (Chart.mk thinOuter rowFive).parent := by
  rw [thinParent_eq]; exact isConnectedSkew_translate _ thinParentProfile.isConnectedSkew_cells

/-- **Instance of `thin_cuts`**: the chart `(rowFive, thinOuter)` of pitch `4` (width `1`, outer
span `5`), its head `1`, with the composite itself as the mate.  Every hypothesis of `thin_cuts`
is discharged: the proper legal chart of pitch `4`, the chart relation, the thin head `1`, the
profile of the mate, and the span relation. -/
theorem thin_cuts_rowFive :
    ∃ (PF : Profile 3) (u : ℤ × ℤ) (hm : Prof.span PF = Prof.span thinParentProfile),
      (Chart.mk thinOuter rowFive).parent = translate u PF.cells ∧
        PF.schur = thinParentProfile.schur ∧
        ∀ d, (d = 1 * 4 ∨ d = 1 * 4 + ((Chart.mk thinOuter rowFive).ω.width + 1) ∨
            d = (4 + 1 - 1) * 4 ∨
            d = (4 + 1 - 1) * 4 + ((Chart.mk thinOuter rowFive).ω.width + 1) ∨
            d = (Chart.mk thinOuter rowFive).ω.width + 1) →
          IsCut (hm ▸ Prof.properPaddedInverse PF) d ∧
            IsCut (antiT (hm ▸ Prof.properPaddedInverse PF)) d ∧
            IsCut (Prof.properPaddedInverse thinParentProfile) d ∧
            IsCut (antiT (Prof.properPaddedInverse thinParentProfile)) d :=
  thin_cuts (F := (Chart.mk thinOuter rowFive).parent) (χ := Chart.mk thinOuter rowFive) (p := 4)
    ⟨⟨thinOuter_connected, by decide +kernel, by decide +kernel, rowFive_legal⟩, rowFive_period⟩
    ⟨0, SkewGluing.translate_zero.symm⟩ thinParent_connected rfl thinParentProfile (0, -12)
    thinParent_eq (M' := 4) thinOuter_span (j := 1) le_rfl (by norm_num) thinOuter_thinAt

end SkewRestorationClock.Grid
