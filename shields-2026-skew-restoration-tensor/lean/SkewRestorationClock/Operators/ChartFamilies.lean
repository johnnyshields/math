/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Operators/ChartFamilies.lean (nonspanning ribbon head inclusions (ribbonSelInclNonspanning))
import SkewRestorationClock.Operators.TiedNeutral
import SkewRestorationClock.Operators.TiedIncl
import SkewRestorationClock.Operators.TiedLists
import SkewRestorationClock.Operators.TiedMiddleSource
import SkewRestorationClock.Operators.UniqueEndMateAll
import SkewRestorationClock.Ribbon.ChartStationary

/-!
# The board families of `lem:unique-end` from the chart

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`sec:heads`): for a proper legal chart of pitch `p` and width `w` with a ribbon outer of length `M`,
the four boards `L_F`, `antiT L_F`, `L_H`, `antiT L_H` are cut at every `j p` and `j p + w + 1`
(`chart_cut_families`), and the source blocks at the internal windows are stationary once all internal
source heads have the same lists (`source_blocks_stationary`).

Sorry-free.
-/

namespace SkewRestorationClock.Operators

open Matrix PowerSeries SkewGluing SkewRestorationClock.Ribbon SkewRestorationClock.Words

theorem isCut_top {m : ℕ} (L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField) :
    IsCut L (m + 1) := by
  intro k l hk hl
  unfold Operators.ext
  rw [dif_neg (by omega)]

theorem cut_family_of_head {m M p w : ℕ} (hm : m = M * p + w)
    (L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField) (h0 : IsCut L (w + 1))
    (h0' : IsCut (antiT L) (w + 1))
    (hall : ∀ i, i < M → IsCut L (i * p) ∧ IsCut L (i * p + (w + 1))) :
    ∀ t, (∃ j, j ≤ M ∧ t = j * p) → IsCut L t ∧ IsCut L (t + (w + 1)) := by
  rintro t ⟨j, hj, rfl⟩
  by_cases hjM : j < M
  · exact hall j hjM
  · have hjeq : j = M := by omega
    subst hjeq
    have := isCut_of_antiT_cut L (d := w + 1) (by omega) h0'
    have e : m + 1 - (w + 1) = j * p := by omega
    rw [e] at this
    refine ⟨this, ?_⟩
    have e2 : j * p + (w + 1) = m + 1 := by omega
    rw [e2]; exact isCut_top _

/-- **The cuts of the four boards at `j p` and `j p + w + 1`, `j ≤ M`.** -/
theorem chart_cut_families {F : Diagram} {χ : Chart} {p : ℕ} (hχ : IsProperLegalOfPitch χ p)
    (hF : χ.IsChartOf F) (hD : IsRibbon χ.D) {r r' : ℕ} (PF : Profile (r + 1))
    (PH : Profile (r' + 1)) (v : ℤ × ℤ) (hFeq : F = translate v PF.cells)
    (hS : PF.schur = PH.schur) :
    ∃ hm : Prof.span PH = Prof.span PF,
      (∀ t, (∃ j, j ≤ span χ.D ∧ t = j * p) →
        IsCut (Prof.properPaddedInverse PF) t ∧
          IsCut (Prof.properPaddedInverse PF) (t + (χ.ω.width + 1))) ∧
      (∀ t, (∃ j, j ≤ span χ.D ∧ t = j * p) →
        IsCut (antiT (Prof.properPaddedInverse PF)) t ∧
          IsCut (antiT (Prof.properPaddedInverse PF)) (t + (χ.ω.width + 1))) ∧
      (∀ t, (∃ j, j ≤ span χ.D ∧ t = j * p) →
        IsCut (hm ▸ Prof.properPaddedInverse PH) t ∧
          IsCut (hm ▸ Prof.properPaddedInverse PH) (t + (χ.ω.width + 1))) ∧
      (∀ t, (∃ j, j ≤ span χ.D ∧ t = j * p) →
        IsCut (antiT (hm ▸ Prof.properPaddedInverse PH)) t ∧
          IsCut (antiT (hm ▸ Prof.properPaddedInverse PH)) (t + (χ.ω.width + 1))) := by
  obtain ⟨hspanF, -, hM, hp, hwp⟩ := hχ.span_data hF
  have hspanP : Prof.span PF = span χ.D * p + χ.ω.width := by
    rw [← hspanF, hFeq, SkewGluing.span_translate]
    unfold Prof.span
    exact (Prof.span_cells (P := PF)).symm
  have hhead := fun i (hi : i < span χ.D) => chart_head_cuts hχ hF hD PF PH v hFeq hS hi
  obtain ⟨hm, -⟩ := hhead 0 (by omega)
  have hw1 : ∀ i (hi : i < span χ.D), i * p + χ.ω.width + 1 = i * p + (χ.ω.width + 1) :=
    fun i _ => by omega
  have get : ∀ i (hi : i < span χ.D),
      (IsCut (Prof.properPaddedInverse PF) (i * p) ∧
        IsCut (Prof.properPaddedInverse PF) (i * p + (χ.ω.width + 1)) ∧
        IsCut (antiT (Prof.properPaddedInverse PF)) (i * p) ∧
        IsCut (antiT (Prof.properPaddedInverse PF)) (i * p + (χ.ω.width + 1))) ∧
      (IsCut (hm ▸ Prof.properPaddedInverse PH) (i * p) ∧
        IsCut (hm ▸ Prof.properPaddedInverse PH) (i * p + (χ.ω.width + 1)) ∧
        IsCut (antiT (hm ▸ Prof.properPaddedInverse PH)) (i * p) ∧
        IsCut (antiT (hm ▸ Prof.properPaddedInverse PH)) (i * p + (χ.ω.width + 1))) := by
    intro i hi
    obtain ⟨hm', hA, hB⟩ := hhead i hi
    have : hm' = hm := rfl
    subst this
    rw [hw1 i hi] at hA hB
    exact ⟨hA, hB⟩
  have z0 := get 0 (by omega)
  simp only [zero_mul, zero_add] at z0
  obtain ⟨⟨f1, f2, f3, f4⟩, ⟨h1, h2, h3, h4⟩⟩ := z0
  have hmP : Prof.span PF = span χ.D * p + χ.ω.width := hspanP
  refine ⟨hm, ?_, ?_, ?_, ?_⟩
  · exact cut_family_of_head hmP _ f2 f4 (fun i hi => ⟨(get i hi).1.1, (get i hi).1.2.1⟩)
  · refine cut_family_of_head hmP _ f4 ?_ (fun i hi => ⟨(get i hi).1.2.2.1, (get i hi).1.2.2.2⟩)
    rw [antiT_antiT]; exact f2
  · exact cut_family_of_head hmP _ h2 h4 (fun i hi => ⟨(get i hi).2.1, (get i hi).2.2.1⟩)
  · refine cut_family_of_head hmP _ h4 ?_ (fun i hi => ⟨(get i hi).2.2.2.1, (get i hi).2.2.2.2⟩)
    rw [antiT_antiT]; exact h2

/-- **The source inclusions of `lem:include` at every internal window.** -/
theorem chart_source_incl {F : Diagram} {χ : Chart} {p : ℕ} (hχ : IsProperLegalOfPitch χ p)
    (hF : χ.IsChartOf F) {r : ℕ} (PF : Profile (r + 1)) (v : ℤ × ℤ)
    (hFeq : F = translate v PF.cells) :
    ∀ CF IF : Finset (Fin (Prof.span PF + 1)),
      IsPaddedInverse (mulMat (Prof.span PF) jtSeries) (Prof.properPaddedInverse PF) CF IF →
      ∀ t, (∃ j, 1 ≤ j ∧ j < span χ.D ∧ t = j * p) → ∀ hws : t + (χ.ω.width + 1) ≤ Prof.span PF + 1,
        InclAt CF IF t χ.ω.width hws := by
  intro CF IF hsel t ⟨j, hj1, hjM, ht⟩ hws
  subst ht
  obtain ⟨hspanF, -, hM, hp, hwp⟩ := hχ.span_data hF
  have hspanP : Prof.span PF = span χ.D * p + χ.ω.width := by
    rw [← hspanF, hFeq, SkewGluing.span_translate]
    unfold Prof.span
    exact (Prof.span_cells (P := PF)).symm
  have hB := PF.isConnectedSkew_cells
  have hN' : SkewGluing.span PF.cells = span χ.D * p + χ.ω.width := by
    rw [Prof.span_cells]; exact hspanP
  obtain ⟨R, C, hSW⟩ := slotWords_of_varies hB hp hM hwp hN'
    (varies_le_two_of_chartOf hχ hF hB v hFeq)
  have := hsrcIncl_short PF hSW (by omega) hspanP (le_refl χ.ω.width) hj1 hjM hws CF IF hsel
  obtain ⟨⟨a1, a2⟩, ⟨a3, a4⟩⟩ := this
  exact ⟨a1, a2, a3, a4⟩

/-- **The source blocks at the internal windows are stationary** when no internal head of the mate
spans (`hnosp`): in both readings. -/
theorem chart_source_stat {F : Diagram} {χ : Chart} {p : ℕ} (hchart : IsProperLegalOfPitch χ p)
    (hF' : χ.IsChartOf F) (hD : IsRibbon χ.D) {r r' : ℕ} (PF : Profile (r + 1))
    (PH : Profile (r' + 1)) (v : ℤ × ℤ) (hFeq : F = translate v PF.cells)
    (hS : PF.schur = PH.schur) (hm : Prof.span PH = Prof.span PF) (hw0 : 0 < χ.ω.width)
    (hnosp : ∀ t, 1 ≤ t → t < span χ.D →
      blk (hm ▸ Prof.properPaddedInverse PH) (t * p) (t * p) (χ.ω.width + 1) 0
        (Fin.last χ.ω.width) = 0 ∧
      blk (antiT (hm ▸ Prof.properPaddedInverse PH)) (t * p) (t * p) (χ.ω.width + 1) 0
        (Fin.last χ.ω.width) = 0) :
    ∀ t, (∃ j, 1 ≤ j ∧ j + 1 < span χ.D ∧ t = j * p) →
      blk (projOp (Prof.span PF) (Prof.properPaddedInverse PF) jtSeries) (t + p) (t + p)
          (χ.ω.width + 1) =
        blk (projOp (Prof.span PF) (Prof.properPaddedInverse PF) jtSeries) t t (χ.ω.width + 1) ∧
      blk (projOp (Prof.span PF) (antiT (Prof.properPaddedInverse PF)) jtSeries) (t + p) (t + p)
          (χ.ω.width + 1) =
        blk (projOp (Prof.span PF) (antiT (Prof.properPaddedInverse PF)) jtSeries) t t
          (χ.ω.width + 1) := by
  classical
  rintro t ⟨j, hj1, hjM, rfl⟩
  have hneutral := source_heads_eq_of_nospan hchart hF' hD PF PH v hFeq hS hm hw0 hnosp
  obtain ⟨hspanF, -, hM, hp, hwp⟩ := hchart.span_data hF'
  have hspanP : Prof.span PF = span χ.D * p + χ.ω.width := by
    rw [← hspanF, hFeq, SkewGluing.span_translate]
    unfold Prof.span
    exact (Prof.span_cells (P := PF)).symm
  set w := χ.ω.width with hww
  set M := span χ.D with hMM
  obtain ⟨hm', hcF, hcG, -, -⟩ := chart_cut_families hchart hF' hD PF PH v hFeq hS
  have hF := Prof.isPaddedInverse_properPaddedInverse PF
  obtain ⟨hF2, h0F2, -⟩ := board_antiT hF (Prof.properPadded_zero_notMem PF)
    (Prof.properPadded_last_notMem PF)
  have hwin : ∀ i, i ≤ M → i * p + (w + 1) ≤ Prof.span PF + 1 := by
    intro i hi
    have : i * p ≤ M * p := Nat.mul_le_mul_right p hi
    omega
  have hposj : ∀ i, 1 ≤ i → 0 < i * p := fun i hi => Nat.mul_pos (by omega) (by omega)
  have hltj : ∀ i, i < M → i * p + w < Prof.span PF := by
    intro i hi
    have : i * p < M * p := Nat.mul_lt_mul_of_pos_right hi (by omega)
    omega
  have wsel : ∀ i i' (h1 : 1 ≤ i) (h2 : i < M) (h1' : 1 ≤ i') (h2' : i' < M),
      winSel (i * p) w (hwin i h2.le) (Finset.univ.image (Prof.properCol PF)) =
        winSel (i' * p) w (hwin i' h2'.le) (Finset.univ.image (Prof.properCol PF)) ∧
      winSel (i * p) w (hwin i h2.le) (Finset.univ.image (Prof.properRow PF)) =
        winSel (i' * p) w (hwin i' h2'.le) (Finset.univ.image (Prof.properRow PF)) := by
    intro i i' h1 h2 h1' h2'
    have e := (hneutral i h1 h2).trans (hneutral i' h1' h2').symm
    constructor
    · apply Finset.map_injective Fin.valEmbedding
      rw [winSel_cols_map PF (hwin i h2.le) (hposj i h1),
        winSel_cols_map PF (hwin i' h2'.le) (hposj i' h1')]
      exact congrArg Prod.snd e
    · apply Finset.map_injective Fin.valEmbedding
      rw [winSel_rows_map PF (hwin i h2.le) (hltj i h2),
        winSel_rows_map PF (hwin i' h2'.le) (hltj i' h2')]
      exact congrArg Prod.fst e
  have hmul : (j + 1) * p = j * p + p := by ring
  have hcuts := fun i (hi : i ≤ M) => (hcF (i * p) ⟨i, hi, rfl⟩)
  have hcutsG := fun i (hi : i ≤ M) => (hcG (i * p) ⟨i, hi, rfl⟩)
  constructor
  · have hw1 := hwin (j + 1) (by omega)
    rw [hmul] at hw1
    have := blk_projOp_eq_of_winSel hF (hwin (j + 1) (by omega)) (hwin j (by omega))
      (by rw [hmul]; exact (hcuts (j + 1) (by omega)).1 |> fun h => by simpa [hmul] using h)
      (by simpa [hmul] using (hcuts (j + 1) (by omega)).2) (hcuts j (by omega)).1
      (hcuts j (by omega)).2 (wsel (j + 1) j (by omega) hjM hj1 (by omega)).1
      (wsel (j + 1) j (by omega) hjM hj1 (by omega)).2
    rw [hmul] at this
    exact this
  · have reflSel : ∀ i (hi : i ≤ M) (S : Finset (Fin (Prof.span PF + 1))),
        winSel (i * p) w (hwin i hi) (S.map Fin.revPerm.toEmbedding) =
          (winSel ((M - i) * p) w (hwin (M - i) (Nat.sub_le M i)) S).map
            Fin.revPerm.toEmbedding := by
      intro i hi S
      have hmi : (M - i) * p + i * p = M * p := by rw [← Nat.add_mul]; congr 1; omega
      have h1 : (Prof.span PF - i * p - w) + (w + 1) ≤ Prof.span PF + 1 := by omega
      rw [winSel_map_rev S (hwin i hi) h1 (by omega)]
      rw [winSel_congr_pos (by omega : Prof.span PF - i * p - w = (M - i) * p) h1
        (hwin (M - i) (Nat.sub_le M i)) S]
    have hmj : M - (j + 1) + 1 = M - j := by omega
    have wr := wsel (M - (j + 1)) (M - j) (by omega) (by omega) (by omega) (by omega)
    have := blk_projOp_eq_of_winSel hF2 (hwin (j + 1) (by omega)) (hwin j (by omega))
      (by simpa [hmul] using (hcutsG (j + 1) (by omega)).1)
      (by simpa [hmul] using (hcutsG (j + 1) (by omega)).2) (hcutsG j (by omega)).1
      (hcutsG j (by omega)).2
      (by rw [reflSel (j + 1) (by omega), reflSel j (by omega)]
          exact congrArg (fun S => S.map Fin.revPerm.toEmbedding) wr.2)
      (by rw [reflSel (j + 1) (by omega), reflSel j (by omega)]
          exact congrArg (fun S => S.map Fin.revPerm.toEmbedding) wr.1)
    rw [hmul] at this
    exact this

/-- **The data of the chart for the loss path.** -/
theorem chart_loss_data {F : Diagram} {χ : Chart} {p : ℕ} (hχ : IsProperLegalOfPitch χ p)
    (hF' : χ.IsChartOf F) {r r' : ℕ} (PF : Profile (r + 1)) (PH : Profile (r' + 1)) (v : ℤ × ℤ)
    (hFeq : F = translate v PF.cells) (hS : PF.schur = PH.schur)
    (hm : Prof.span PH = Prof.span PF) :
    Prof.span PF = span χ.D * p + χ.ω.width ∧ 1 ≤ p ∧ 2 ≤ span χ.D ∧
    (0 : Fin (Prof.span PF + 1)) ∉ Finset.univ.image (Prof.properCol PF) ∧
    coeff (Prof.span PF) (valueV (Prof.span PF) (Prof.properPaddedInverse PF) jtSeries) =
      coeff (Prof.span PF) (valueV (Prof.span PF) (hm ▸ Prof.properPaddedInverse PH) jtSeries) := by
  obtain ⟨hspanF, -, hM, hp, hwp⟩ := hχ.span_data hF'
  have hspanP : Prof.span PF = span χ.D * p + χ.ω.width := by
    rw [← hspanF, hFeq, SkewGluing.span_translate]
    unfold Prof.span
    exact (Prof.span_cells (P := PF)).symm
  refine ⟨hspanP, by omega, hM, Prof.properPadded_zero_notMem PF, ?_⟩
  have hsp : SkewGluing.span PF.cells = SkewGluing.span PH.cells :=
    span_eq_of_cellSchur_eq PF.isConnectedSkew_cells PH.isConnectedSkew_cells
      (by rw [cellSchur_cells, cellSchur_cells]; exact hS)
  have hpos : 0 < SkewGluing.span PF.cells := by
    have := PF.isConnectedSkew_cells
    have h := span_eq_of_isConnectedSkew this
    have h2 := minContent_le (maxContent_mem this.2.1)
    omega
  set L : ℕ+ := ⟨SkewGluing.span PF.cells, hpos⟩ with hLdef
  obtain ⟨CF, IF, hF, h0F, hlF, hχF⟩ := board_of_profile PF L rfl (Prof.span PF) rfl
  obtain ⟨CH, IH, hH, h0H, hlH, hχH⟩ := board_of_profile PH L hsp (Prof.span PF) hm
  rw [hχF, hχH, hS]

end SkewRestorationClock.Operators
