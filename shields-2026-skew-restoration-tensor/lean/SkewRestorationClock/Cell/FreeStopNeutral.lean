/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Cell/FreeStopNeutral.lean (dependency closure of the cell admission)
import SkewRestorationClock.Operators.TiedNeutral
import SkewRestorationClock.Operators.Tied2HeadSel
import SkewRestorationClock.Operators.TiedWindow
import SkewRestorationClock.Operators.Tied2CapDerive

/-!
# Neutral source heads from the cuts and corners at two windows

Formalizes `shields-2026-skew-restoration-clock.tex`, «Ribbon outers and stationary private intervals»
(`sec:ribbon-outer`) and «Heads» (`lem:unique-end`): "all these heads are then one neutral choice".

* `source_heads_eq_loc`: the source head `J` has the same row and column lists as the head `1`, from the
  cuts of the source board and of its turn at the windows `0`, `1`, `J`, and the vanishing of the source
  corners at the heads `1` and `J`.  No ribbon hypothesis and no mate enter (`source_heads_eq_of_nospan` with
  the cuts and the corners as hypotheses).
* `head_sel_eq_loc`: `head_sel_eq` with the neutrality hypothesis at the four heads `j`, `j'`, `M - j`,
  `M - j'` only.

`source_mate_corner_data_win` (`TiedWindow`) already has the cuts as hypotheses (`WinCuts`) and no ribbon
hypothesis; the source corners at a head are the mate corners there.

Sorry-free.
-/

namespace SkewRestorationClock.Operators

open Matrix HahnSeries PowerSeries SkewGluing SkewRestorationClock.Ribbon SkewRestorationClock.Words

/-- **`head_sel_eq` with the neutrality at four heads.** -/
theorem head_sel_eq_loc {r : ℕ} (PF : Profile (r + 1)) {M p w j j' : ℕ}
    (hspan : Prof.span PF = M * p + w) (hp : 1 ≤ p) (hj : 1 ≤ j) (hjM : j < M) (hj' : 1 ≤ j')
    (hjM' : j' < M)
    (hneutral : ∀ i, 1 ≤ i → i < M → (i = j ∨ i = j' ∨ i = M - j ∨ i = M - j') →
      headLists (wordX PF.cells) (wordY PF.cells) p w i =
        headLists (wordX PF.cells) (wordY PF.cells) p w 1)
    (hwj : j * p + (w + 1) ≤ Prof.span PF + 1) (hwj' : j' * p + (w + 1) ≤ Prof.span PF + 1) :
    winSel (j * p) w hwj (Finset.univ.image (Prof.properCol PF)) =
        winSel (j' * p) w hwj' (Finset.univ.image (Prof.properCol PF)) ∧
      winSel (j * p) w hwj (Finset.univ.image (Prof.properRow PF)) =
        winSel (j' * p) w hwj' (Finset.univ.image (Prof.properRow PF)) ∧
      winSel (j * p) w hwj ((Finset.univ.image (Prof.properCol PF)).map Fin.revPerm.toEmbedding) =
        winSel (j' * p) w hwj' ((Finset.univ.image (Prof.properCol PF)).map
          Fin.revPerm.toEmbedding) ∧
      winSel (j * p) w hwj ((Finset.univ.image (Prof.properRow PF)).map Fin.revPerm.toEmbedding) =
        winSel (j' * p) w hwj' ((Finset.univ.image (Prof.properRow PF)).map
          Fin.revPerm.toEmbedding) := by
  have hjp : ∀ i, i ≤ M → i * p ≤ M * p := fun i hi => Nat.mul_le_mul_right p hi
  have hMi : ∀ i, i ≤ M → (M - i) * p + i * p = M * p := fun i hi => by
    rw [← Nat.add_mul]; congr 1; omega
  have hlist : ∀ i, 1 ≤ i → i < M → (i = j ∨ i = j' ∨ i = M - j ∨ i = M - j') → ∀ q,
      ((q ∈ (headLists (wordX PF.cells) (wordY PF.cells) p w i).1 ↔
          q ∈ (headLists (wordX PF.cells) (wordY PF.cells) p w j).1) ∧
        (q ∈ (headLists (wordX PF.cells) (wordY PF.cells) p w i).2 ↔
          q ∈ (headLists (wordX PF.cells) (wordY PF.cells) p w j).2)) := by
    intro i hi1 hiM hiS q
    rw [hneutral i hi1 hiM hiS, hneutral j hj hjM (by omega)]
    exact ⟨Iff.rfl, Iff.rfl⟩
  have key : ∀ a b : ℕ, 1 ≤ a → a < M → (a = j ∨ a = j' ∨ a = M - j ∨ a = M - j') → 1 ≤ b → b < M →
      (b = j ∨ b = j' ∨ b = M - j ∨ b = M - j') →
      ∀ (hwa : a * p + 0 + (w + 1) ≤ Prof.span PF + 1) (hwb : b * p + 0 + (w + 1) ≤ Prof.span PF + 1),
      winSel (a * p + 0) w hwa (Finset.univ.image (Prof.properCol PF)) =
          winSel (b * p + 0) w hwb (Finset.univ.image (Prof.properCol PF)) ∧
        winSel (a * p + 0) w hwa (Finset.univ.image (Prof.properRow PF)) =
          winSel (b * p + 0) w hwb (Finset.univ.image (Prof.properRow PF)) := by
    intro a b ha haM haS hb hbM hbS hwa hwb
    exact winSel_eq_of_headLists PF (p := p) (w := w) (j := a) (j' := b) (r₀ := 0) (len := w) hwa hwb
      (by have := Nat.mul_pos ha (show 0 < p by omega); omega)
      (by have := Nat.mul_pos hb (show 0 < p by omega); omega)
      (by have := hjp a haM.le; have := Nat.mul_lt_mul_of_pos_right haM (show 0 < p by omega); omega)
      (by have := Nat.mul_lt_mul_of_pos_right hbM (show 0 < p by omega); omega) (by omega)
      (fun q _ _ => by
        have x1 := hlist a ha haM haS q
        have x2 := hlist b hb hbM hbS q
        exact ⟨x1.1.trans x2.1.symm, x1.2.trans x2.2.symm⟩)
  have hw1 : (M - j) * p + 0 + (w + 1) ≤ Prof.span PF + 1 := by
    have := hMi j hjM.le; have := Nat.mul_pos hj (show 0 < p by omega); omega
  have hw2 : (M - j') * p + 0 + (w + 1) ≤ Prof.span PF + 1 := by
    have := hMi j' hjM'.le; have := Nat.mul_pos hj' (show 0 < p by omega); omega
  have hrev1 : (Prof.span PF - j * p - w) + (w + 1) ≤ Prof.span PF + 1 := by
    have := hjp j hjM.le; omega
  have hrev2 : (Prof.span PF - j' * p - w) + (w + 1) ≤ Prof.span PF + 1 := by
    have := hjp j' hjM'.le; omega
  have e1 : Prof.span PF - j * p - w = (M - j) * p + 0 := by
    have := hMi j hjM.le; omega
  have e2 : Prof.span PF - j' * p - w = (M - j') * p + 0 := by
    have := hMi j' hjM'.le; omega
  have hk := key j j' hj hjM (by omega) hj' hjM' (by omega) (by simpa using hwj) (by simpa using hwj')
  have hkr := key (M - j) (M - j') (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hw1 hw2
  refine ⟨by simpa using hk.1, by simpa using hk.2, ?_, ?_⟩
  · rw [SkewRestorationClock.Ribbon.winSel_map_rev _ hwj hrev1 (by omega),
      SkewRestorationClock.Ribbon.winSel_map_rev _ hwj' hrev2 (by omega)]
    rw [winSel_congr_pos e1 hrev1 hw1, winSel_congr_pos e2 hrev2 hw2, hkr.1]
  · rw [SkewRestorationClock.Ribbon.winSel_map_rev _ hwj hrev1 (by omega),
      SkewRestorationClock.Ribbon.winSel_map_rev _ hwj' hrev2 (by omega)]
    rw [winSel_congr_pos e1 hrev1 hw1, winSel_congr_pos e2 hrev2 hw2, hkr.2]

/-- **The source head `J` is the head `1`, from the cuts and the corners at two windows.** -/
theorem source_heads_eq_loc {F : Diagram} {χ : Chart} {p : ℕ}
    (hchart : IsProperLegalOfPitch χ p) (hF' : χ.IsChartOf F) {r : ℕ}
    (PF : Profile (r + 1)) (v : ℤ × ℤ) (hFeq : F = translate v PF.cells) (hw0 : 0 < χ.ω.width)
    {J : ℕ}
    (hcuts : ∀ i, i < span χ.D → (i = 0 ∨ i = 1 ∨ i = J) →
      IsCut (Prof.properPaddedInverse PF) (i * p) ∧
      IsCut (Prof.properPaddedInverse PF) (i * p + (χ.ω.width + 1)) ∧
      IsCut (antiT (Prof.properPaddedInverse PF)) (i * p) ∧
      IsCut (antiT (Prof.properPaddedInverse PF)) (i * p + (χ.ω.width + 1)))
    (hcorner : ∀ t, 1 ≤ t → t < span χ.D → (t = 1 ∨ t = J) →
      blk (Prof.properPaddedInverse PF) (t * p) (t * p) (χ.ω.width + 1) 0 (Fin.last χ.ω.width) = 0) :
    ∀ j, 1 ≤ j → j < span χ.D → j = J →
      headLists (wordX PF.cells) (wordY PF.cells) p χ.ω.width j =
        headLists (wordX PF.cells) (wordY PF.cells) p χ.ω.width 1 := by
  obtain ⟨hspanF, -, hM, hp, hwp⟩ := hchart.span_data hF'
  have hspanP : Prof.span PF = span χ.D * p + χ.ω.width := by
    rw [← hspanF, hFeq, SkewGluing.span_translate]
    unfold Prof.span
    exact (Prof.span_cells (P := PF)).symm
  have hB := PF.isConnectedSkew_cells
  have hN' : SkewGluing.span PF.cells = span χ.D * p + χ.ω.width := by
    rw [Prof.span_cells]; exact hspanP
  obtain ⟨R, C, hSW⟩ := slotWords_of_varies hB hp hM hwp hN'
    (varies_le_two_of_chartOf hchart hF' hB v hFeq)
  set CF := Finset.univ.image (Prof.properCol PF) with hCFdef
  set IF := Finset.univ.image (Prof.properRow PF) with hIFdef
  have hF := Prof.isPaddedInverse_properPaddedInverse PF
  have h0F := Prof.properPadded_zero_notMem PF
  have hlF := Prof.properPadded_last_notMem PF
  obtain ⟨hF2, h0F2, -⟩ := board_antiT hF h0F hlF
  obtain ⟨hCF, hIF⟩ := padded_sel_unique hF (Prof.isPaddedInverse_properPaddedInverse PF)
  set w := χ.ω.width with hww
  set M := span χ.D with hMM
  have hc0 : IsCut (Prof.properPaddedInverse PF) (w + 1) := by
    obtain ⟨-, c2, -, -⟩ := hcuts 0 (by omega) (by omega)
    simpa using c2
  have hc0' : IsCut (antiT (Prof.properPaddedInverse PF)) (w + 1) := by
    obtain ⟨-, -, -, c4⟩ := hcuts 0 (by omega) (by omega)
    simpa using c4
  have hwin : ∀ t, t < M → t * p + (w + 1) ≤ Prof.span PF + 1 := by
    intro t ht
    have : t * p ≤ M * p := Nat.mul_le_mul_right p ht.le
    omega
  have hUc : PowerSeries.constantCoeff (unitU (Prof.span PF) (Prof.properPaddedInverse PF)
      jtSeries) ≠ 0 := by
    rw [constantCoeff_unitU _ _ (hF.row_eq_zero 0 h0F)]; exact one_ne_zero
  have hUc' : PowerSeries.constantCoeff (unitU (Prof.span PF)
      (antiT (Prof.properPaddedInverse PF)) jtSeries) ≠ 0 := by
    rw [constantCoeff_unitU _ _ (hF2.row_eq_zero 0 h0F2)]; exact one_ne_zero
  intro j hj1 hjM hjJ
  have hl1 : 1 < M := by omega
  -- equal principal `𝒦`-blocks, then equal window blocks
  have hI := hsrcIncl_of_slotWords PF hSW (by omega) hspanP hj1 hjM (hwin j hjM) CF IF hF
  have hI1 := hsrcIncl_of_slotWords PF hSW (by omega) hspanP (le_refl 1) hl1 (hwin 1 hl1) CF IF hF
  have hmj : (M - j) * p + j * p = M * p := by rw [← Nat.add_mul]; congr 1; omega
  have hm1 : (M - 1) * p + 1 * p = M * p := by rw [← Nat.add_mul]; congr 1; omega
  have hKeq := kblock_eq_of_corner (w := w) (a := j * p) (b := 1 * p)
    (a' := Prof.span PF + 1 - (j * p + (w + 1))) (b' := Prof.span PF + 1 - (1 * p + (w + 1)))
    hF hF2 h0F h0F2 (by have := hwin j hjM; omega) (by have := hwin 1 hl1; omega)
    (hcuts j hjM (by omega)).1 (hcuts j hjM (by omega)).2.1 (hcuts 1 hl1 (by omega)).1 (hcuts 1 hl1 (by omega)).2.1 hc0 hc0'
    hI.1.1 hI.1.2 hI1.1.1 hI1.1.2 hI.2.2.2.1 hI.2.2.2.2 hI1.2.2.2.1 hI1.2.2.2.2
    ((hcorner j hj1 hjM (by omega)).trans (hcorner 1 le_rfl hl1 (by omega)).symm)
  have hBeq := blk_eq_of_kOp_eq hUc hUc' hKeq
  -- equal window selections
  have hPj := isPaddedInverse_blk hF (hwin j hjM) (hcuts j hjM (by omega)).1 (hcuts j hjM (by omega)).2.1
  have hP1 := isPaddedInverse_blk hF (hwin 1 hl1) (hcuts 1 hl1 (by omega)).1 (hcuts 1 hl1 (by omega)).2.1
  rw [hBeq] at hPj
  obtain ⟨hCe, hIe⟩ := padded_sel_unique hPj hP1
  have hjp : 0 < j * p := Nat.mul_pos (by omega) (by omega)
  have h1p : 0 < 1 * p := Nat.mul_pos (by omega) (by omega)
  have hltj : j * p + w < Prof.span PF := by
    have : j * p < M * p := Nat.mul_lt_mul_of_pos_right hjM (by omega)
    omega
  have hlt1 : 1 * p + w < Prof.span PF := by
    have : 1 * p < M * p := Nat.mul_lt_mul_of_pos_right hl1 (by omega)
    omega
  refine Prod.ext ?_ ?_
  · rw [← winSel_rows_map PF (hwin j hjM) hltj, ← winSel_rows_map PF (hwin 1 hl1) hlt1, ← hIF]
    exact congrArg _ hIe
  · rw [← winSel_cols_map PF (hwin j hjM) hjp, ← winSel_cols_map PF (hwin 1 hl1) h1p, ← hCF]
    exact congrArg _ hCe

/-- **The source corners at a head are the mate corners there** (no ribbon hypothesis): if the mate corners
of both reads vanish at the head `t`, so do the source corners. -/
theorem source_corners_zero_of_cuts (p : ℕ) {r r' : ℕ} (PF : Profile (r + 1)) (PH : Profile (r' + 1))
    (hS : PF.schur = PH.schur) (t : ℕ) (hm : Prof.span PH = Prof.span PF) {w : ℕ}
    (hcuts : WinCuts PF PH hm (t * p) (t * p + (w + 1)))
    (hcuts0 : WinCuts PF PH hm (0 * p) (w + 1)) (hw0 : 0 < w)
    (hw : t * p + (w + 1) ≤ Prof.span PF + 1)
    (hc : blk (hm ▸ Prof.properPaddedInverse PH) (t * p) (t * p) (w + 1) 0 (Fin.last w) = 0)
    (hd : blk (antiT (hm ▸ Prof.properPaddedInverse PH)) (t * p) (t * p) (w + 1) 0 (Fin.last w) = 0) :
    blk (Prof.properPaddedInverse PF) (t * p) (t * p) (w + 1) 0 (Fin.last w) = 0 ∧
      blk (antiT (Prof.properPaddedInverse PF)) (t * p) (t * p) (w + 1) 0 (Fin.last w) = 0 := by
  obtain ⟨hpair, -⟩ := source_mate_corner_data_win p PF PH hS t hm hcuts hcuts0 hw0 hw
  rcases hpair with ⟨e1, e2⟩ | ⟨e1, e2⟩
  · exact ⟨e1.trans hc, e2.trans hd⟩
  · exact ⟨e1.trans hd, e2.trans hc⟩

/-- **`hN` of `uniqueCaps_of_free` at `t = 1`.**  The starts of a color `s` at the windows `(M - 1) p` and
`p` of the source agree: the heads `1` and `M - 1` are one neutral choice (`source_heads_eq_loc`), so their
window selections agree (`head_sel_eq_loc`) and the starts shift (`startsColor_shift_y`). -/
theorem hN_of_free {F : Diagram} {χ : Chart} {p : ℕ} (hχ : IsProperLegalOfPitch χ p)
    (hF' : χ.IsChartOf F) {r : ℕ} (PF : Profile (r + 1)) (v : ℤ × ℤ)
    (hFeq : F = translate v PF.cells) (hw0 : 0 < χ.ω.width)
    (ht : 2 < span χ.D)
    (hcuts : ∀ i, i < span χ.D → (i = 0 ∨ i = 1 ∨ i = span χ.D - 1) →
      IsCut (Prof.properPaddedInverse PF) (i * p) ∧
      IsCut (Prof.properPaddedInverse PF) (i * p + (χ.ω.width + 1)) ∧
      IsCut (antiT (Prof.properPaddedInverse PF)) (i * p) ∧
      IsCut (antiT (Prof.properPaddedInverse PF)) (i * p + (χ.ω.width + 1)))
    (hcorner : ∀ t, 1 ≤ t → t < span χ.D → (t = 1 ∨ t = span χ.D - 1) →
      blk (Prof.properPaddedInverse PF) (t * p) (t * p) (χ.ω.width + 1) 0 (Fin.last χ.ω.width) = 0)
    {s : Lambda}
    (eF : (Finset.univ.image (Prof.properCol PF)) ≃ (Finset.univ.image (Prof.properRow PF)))
    (heF : ∀ c d : (Finset.univ.image (Prof.properCol PF)),
      ((c : Fin (Prof.span PF + 1)) : ℕ) < (d : Fin (Prof.span PF + 1)) →
        ((eF c : Fin (Prof.span PF + 1)) : ℕ) < ((eF d : Fin (Prof.span PF + 1)) : ℕ))
    (hwF : ∀ c : (Finset.univ.image (Prof.properCol PF)),
      ((c : Fin (Prof.span PF + 1)) : ℕ) ≤ ((eF c : Fin (Prof.span PF + 1)) : ℕ)) :
    ∀ y, y ≤ χ.ω.width →
      ((span χ.D - 1) * p + y ∈ startsColor eF s ↔ 1 * p + y ∈ startsColor eF s) := by
  intro y hy
  obtain ⟨hspanF, -, hM, hp, hwp⟩ := hχ.span_data hF'
  have hspanP : Prof.span PF = span χ.D * p + χ.ω.width := by
    rw [← hspanF, hFeq, SkewGluing.span_translate]
    unfold Prof.span
    exact (Prof.span_cells (P := PF)).symm
  have hF := Prof.isPaddedInverse_properPaddedInverse PF
  have hbd : ∀ i, i ≤ span χ.D → i * p ≤ span χ.D * p := fun i hi => Nat.mul_le_mul_right p hi
  have hneq := source_heads_eq_loc hχ hF' PF v hFeq hw0 (J := span χ.D - 1) hcuts hcorner
  have hneutral : ∀ i, 1 ≤ i → i < span χ.D →
      (i = span χ.D - 1 ∨ i = 1 ∨ i = span χ.D - (span χ.D - 1) ∨ i = span χ.D - 1) →
      headLists (wordX PF.cells) (wordY PF.cells) p χ.ω.width i =
        headLists (wordX PF.cells) (wordY PF.cells) p χ.ω.width 1 := by
    intro i hi1 hiM hiS
    by_cases h : i = span χ.D - 1
    · exact hneq i hi1 hiM h
    · have : i = 1 := by omega
      rw [this]
  have hwj : (span χ.D - 1) * p + (χ.ω.width + 1) ≤ Prof.span PF + 1 := by
    have := hbd (span χ.D - 1) (by omega); omega
  have hwt : 1 * p + (χ.ω.width + 1) ≤ Prof.span PF + 1 := by
    have := hbd 1 (by omega); omega
  obtain ⟨s1, s2, -, -⟩ := head_sel_eq_loc PF hspanP (by omega) (j := span χ.D - 1) (j' := 1)
    (by omega) (by omega) le_rfl (by omega) hneutral hwj hwt
  exact startsColor_shift_y heF hwF hF hwj hwt (hcuts _ (by omega) (by omega)).1
    (hcuts _ (by omega) (by omega)).2.1 (hcuts 1 (by omega) (by omega)).1
    (hcuts 1 (by omega) (by omega)).2.1 s1 s2 s hy

end SkewRestorationClock.Operators
