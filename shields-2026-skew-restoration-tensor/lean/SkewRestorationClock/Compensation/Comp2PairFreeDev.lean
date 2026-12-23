/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Compensation/Comp2PairFreeDev.lean (full module, restored from the slim version for the cell admission closure)
import SkewRestorationClock.Compensation.Comp2PairOne
import SkewRestorationClock.Cell.AdmissionWindows

/-!
# `lem:native-pair` at a free head of a chart source, in the form `FreeHeadDevFree` consumes

Formalizes `shields-2026-skew-restoration-clock.tex`, «The nonspanning reference on a free pair»
(`lem:native-pair`) with `lem:windows`.

* `words_eq_of_windowsAgree`: words of two connected diagrams with agreeing end windows agree on
  the first and on the last `w + 1` positions.
* `cap_initial_of_headLists`, `cap_terminal_of_headLists`: the cap table of the mate boards from the
  word lists `headLists` at the blocks `0` and `M` (the `hI`, `hT` of `FreeHeadDevFree`), in the
  `Fin (w + 1)` form of `native_pair_spanning`.
* `slotHead_one_one`: the neutral head `Z_1` is `(R, C)`.
* `freeHead_dev_of_chart`: `Cell.headDev = 0` at a doubly free head of a chart source: the cuts of the
  free square in both readings of the mate (the mirror window), the end windows of source and mate in
  agreement, the cap table as `headLists`.  The source cuts follow from the mate cuts by the
  Schur equality (`mate_cuts_of_source_cuts`), so no height of the outer is assumed.

Sorry-free.
-/

open scoped Matrix BigOperators

namespace SkewRestorationClock.Compensation

open Polynomial PowerSeries SkewRestorationClock.Operators SkewAreaInduction
  SkewRestorationClock.Ribbon SkewGluing SkewRestorationClock.Words SkewRestorationClock.Probes
  SkewRestorationClock.Windows

section Words

/-- **`hini`, `hterm` from `WindowsAgree`.** -/
theorem words_eq_of_windowsAgree {Y H : Diagram} (hY : IsConnectedSkew Y) (hH : IsConnectedSkew H)
    {p w : ℕ} (hw : w < p) (hpY : p ≤ span Y) (hpH : p ≤ span H) (h : WindowsAgree p Y H) :
    (∀ j ≤ w, wordX Y j = wordX H j ∧ wordY Y j = wordY H j) ∧
    (∀ j ≤ w, wordX Y (span Y - j) = wordX H (span H - j) ∧
      wordY Y (span Y - j) = wordY H (span H - j)) := by
  obtain ⟨h1, h2⟩ := Cell.words_of_windowsAgree hY hH (by omega) hpY hpH h
  refine ⟨fun j hj => ?_, fun j hj => ?_⟩
  · rcases Nat.eq_zero_or_pos j with rfl | hj0
    · rw [wordX_zero, wordX_zero, wordY_zero, wordY_zero]; exact ⟨rfl, rfl⟩
    · exact h1 j hj0 (by omega)
  · rcases Nat.eq_zero_or_pos j with rfl | hj0
    · rw [Nat.sub_zero, Nat.sub_zero, wordX_span hY, wordX_span hH, wordY_span hY, wordY_span hH]
      exact ⟨rfl, rfl⟩
    · exact h2 j hj0 (by omega)

theorem mem_winSel_zero {m w : ℕ} (hw : 0 + (w + 1) ≤ m + 1) (S : Finset (Fin (m + 1)))
    (k : Fin (w + 1)) : k ∈ winSel 0 w hw S ↔ (⟨k, by have := k.2; omega⟩ : Fin (m + 1)) ∈ S := by
  unfold winSel
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have : winEmb 0 w hw k = (⟨k, by have := k.2; omega⟩ : Fin (m + 1)) :=
    Fin.ext (by simp [winEmb])
  rw [this]

/-- **The initial cap in `Fin` form from the word lists at block `0`.** -/
theorem cap_initial_of_headLists {n : ℕ} (PH : Profile n) {p w : ℕ} (hw : w < Prof.span PH)
    {X : Finset ℕ × Finset ℕ}
    (hI : headLists (wordX PH.cells) (wordY PH.cells) p w 0 = X) :
    X = ((winSel 0 w (by omega : 0 + (w + 1) ≤ Prof.span PH + 1) (properBoardPair PH).I).image
        Fin.val,
      insert 0 ((winSel 0 w (by omega : 0 + (w + 1) ≤ Prof.span PH + 1)
        (properBoardPair PH).C).image Fin.val)) := by
  subst hI
  refine Prod.ext ?_ ?_
  · ext y
    simp only [headLists, Finset.mem_filter, Finset.mem_range, zero_mul, zero_add]
    rw [mem_image_winSel_zero]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨by omega, ?_⟩
      rw [properBoardPair_mem_I PH (by omega)]
      exact ⟨h2, by omega⟩
    · rintro ⟨h1, h2⟩
      rw [properBoardPair_mem_I PH (by omega)] at h2
      exact ⟨by omega, h2.1⟩
  · ext y
    simp only [headLists, Finset.mem_filter, Finset.mem_range, zero_mul, zero_add,
      Finset.mem_insert]
    rw [mem_image_winSel_zero]
    constructor
    · rintro ⟨h1, h2⟩
      by_cases hy : y = 0
      · exact Or.inl hy
      · right
        refine ⟨by omega, ?_⟩
        rw [properBoardPair_mem_C PH (by omega)]
        exact ⟨h2, hy⟩
    · rintro (rfl | ⟨h1, h2⟩)
      · exact ⟨by omega, by rw [wordY_zero]⟩
      · rw [properBoardPair_mem_C PH (by omega)] at h2
        exact ⟨by omega, h2.1⟩

/-- **The terminal cap, turned, in `Fin` form from the word lists at block `M`.** -/
theorem cap_terminal_of_headLists {n : ℕ} (PH : Profile n) {p w M : ℕ} (hw : w < Prof.span PH)
    (hM : M * p + w = Prof.span PH) {X : Finset ℕ × Finset ℕ}
    (hT : headLists (wordX PH.cells) (wordY PH.cells) p w M = X) :
    X = turnFlags w
      (((winSel 0 w (by omega : 0 + (w + 1) ≤ Prof.span PH + 1)
          (properBoardPair PH).turn.I).image Fin.val),
        insert 0 ((winSel 0 w (by omega : 0 + (w + 1) ≤ Prof.span PH + 1)
          (properBoardPair PH).turn.C).image Fin.val)) := by
  subst hT
  have hX1 : wordX PH.cells (M * p + w) = 1 := by
    have := wordX_span PH.isConnectedSkew_cells
    have e : SkewGluing.span PH.cells = M * p + w := (Prof.span_cells).trans hM.symm
    rwa [e] at this
  have memT : ∀ (S : Finset (Fin (Prof.span PH + 1))) (x : ℕ) (hx : x ≤ Prof.span PH),
      (⟨x, by omega⟩ : Fin (Prof.span PH + 1)) ∈ S.map Fin.revPerm.toEmbedding ↔
        (⟨Prof.span PH - x, by omega⟩ : Fin (Prof.span PH + 1)) ∈ S := by
    intro S x hx
    rw [Finset.mem_map_equiv, Fin.revPerm_symm, Fin.revPerm_apply]
    have : Fin.rev (⟨x, by omega⟩ : Fin (Prof.span PH + 1)) =
        ⟨Prof.span PH - x, by omega⟩ := Fin.ext (by simp [Fin.val_rev])
    rw [this]
  have hCm : ∀ a, a ∈ ((winSel 0 w (by omega : 0 + (w + 1) ≤ Prof.span PH + 1)
      (properBoardPair PH).turn.C).image Fin.val) ↔
      (a ≤ w ∧ wordX PH.cells (Prof.span PH - a) = 1 ∧ a ≠ 0) := by
    intro a
    rw [mem_image_winSel_zero]
    change (∃ h : a ≤ w, (⟨a, by omega⟩ : Fin (Prof.span PH + 1)) ∈
        (properBoardPair PH).I.map Fin.revPerm.toEmbedding) ↔ _
    constructor
    · rintro ⟨h, hy⟩
      rw [memT _ a (by omega), properBoardPair_mem_I PH (by omega)] at hy
      exact ⟨h, hy.1, by omega⟩
    · rintro ⟨h, h1, h2⟩
      refine ⟨h, ?_⟩
      rw [memT _ a (by omega), properBoardPair_mem_I PH (by omega)]
      exact ⟨h1, by omega⟩
  have hIm : ∀ a, a ∈ ((winSel 0 w (by omega : 0 + (w + 1) ≤ Prof.span PH + 1)
      (properBoardPair PH).turn.I).image Fin.val) ↔
      (a ≤ w ∧ wordY PH.cells (Prof.span PH - a) = 1) := by
    intro a
    rw [mem_image_winSel_zero]
    change (∃ h : a ≤ w, (⟨a, by omega⟩ : Fin (Prof.span PH + 1)) ∈
        (properBoardPair PH).C.map Fin.revPerm.toEmbedding) ↔ _
    constructor
    · rintro ⟨h, hy⟩
      rw [memT _ a (by omega), properBoardPair_mem_C PH (by omega)] at hy
      exact ⟨h, hy.1⟩
    · rintro ⟨h, h1⟩
      refine ⟨h, ?_⟩
      rw [memT _ a (by omega), properBoardPair_mem_C PH (by omega)]
      exact ⟨h1, by omega⟩
  unfold turnFlags
  refine Prod.ext ?_ ?_
  · ext r
    simp only [headLists, Finset.mem_filter, Finset.mem_range]
    rw [Finset.mem_image]
    simp only [Finset.mem_insert]
    constructor
    · rintro ⟨h1, h2⟩
      by_cases hr : r = w
      · exact ⟨0, Or.inl rfl, by omega⟩
      · exact ⟨w - r, Or.inr ((hCm (w - r)).2 ⟨by omega, by
          rw [show Prof.span PH - (w - r) = M * p + r by omega]; exact h2, by omega⟩), by omega⟩
    · rintro ⟨a, ha, rfl⟩
      refine ⟨by omega, ?_⟩
      rcases ha with rfl | ha
      · rw [show M * p + (w - 0) = M * p + w by omega]; exact hX1
      · obtain ⟨h1, h2, h3⟩ := (hCm a).1 ha
        rw [show M * p + (w - a) = Prof.span PH - a by omega]; exact h2
  · ext r
    simp only [headLists, Finset.mem_filter, Finset.mem_range]
    rw [Finset.mem_image]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨w - r, (hIm (w - r)).2 ⟨by omega, by
        rw [show Prof.span PH - (w - r) = M * p + r by omega]; exact h2⟩, by omega⟩
    · rintro ⟨a, ha, rfl⟩
      obtain ⟨h1, h2⟩ := (hIm a).1 ha
      refine ⟨by omega, ?_⟩
      rw [show M * p + (w - a) = Prof.span PH - a by omega]; exact h2

end Words

/-- The neutral head `Z_1` of a base is `(R, C)`. -/
theorem slotHead_one_one {cs : AttachCase} {s t : ℕ} {R C : Finset ℕ} (hb : IsBase cs s t R C) :
    slotHead cs s t R C 1 1 = (R, C) := by
  cases cs with
  | a => obtain ⟨hs, ht⟩ := hb; exact (capTable_HH (s := s) (t := t) hs ht).2.2.1
  | b => obtain ⟨ht, hs⟩ := hb; exact (capTable_VV (s := s) (t := t) ht hs).2.2.1
  | c => obtain ⟨hs, ht⟩ := hb; exact (capTable_HV (s := s) (t := t) (C := C) hs ht).2.2.1
  | d => obtain ⟨ht, hs⟩ := hb; exact (capTable_VH (s := s) (t := t) (R := R) ht hs).2.2.1

/-- **`hbal` from a padded inverse with the flags of the neutral choice `Z_1`.** -/
theorem hbal_of_neutral {w : ℕ} {cs : AttachCase} {s t : ℕ} {R C : Finset ℕ}
    (hb : IsBase cs s t R C)
    (hZ1 : ∃ (Z : Matrix (Fin (w + 1)) (Fin (w + 1)) PhysicalCoframeField)
      (CZ IZ : Finset (Fin (w + 1))), IsPaddedInverse (mulMat w jtSeries) Z CZ IZ ∧
        (IZ.image Fin.val, CZ.image Fin.val) = slotHead cs s t R C 1 1) :
    R.card = C.card := by
  obtain ⟨Z, CZ, IZ, hZ, hf⟩ := hZ1
  rw [slotHead_one_one hb] at hf
  have h1 := congrArg Prod.fst hf
  have h2 := congrArg Prod.snd hf
  simp only at h1 h2
  rw [← h1, ← h2, Finset.card_image_of_injective _ Fin.val_injective,
    Finset.card_image_of_injective _ Fin.val_injective]
  exact Domino.IsPaddedInverse.card_eq hZ

/-- **`lem:native-pair` at a doubly free head of a chart source, in the form `FreeHeadDevFree`
consumes.**  `F` is a chart source (profile `PF`, pitch `p`, width `w`, outer `D`), `PH` the profile of
a Schur mate whose end windows agree with those of `PF` (`lem:windows`).  The mate head at `a = t p`
is free in both readings (`cH`, `cH'`, `cHa`, `cHa'`: the free square and its mirror), the cap table
is given as the word lists `hI`, `hT` of the blocks `0` and `M`, the plain head has nonzero corner,
and padded inverses of the two neutral choices exist.  Then `Cell.headDev = 0`.  The cuts of the
source follow from the cuts of the mate by the Schur equality, the end cuts at `w + 1` from the chart
source, the four source inclusions are `chart_hsrcIncl`. -/
theorem freeHead_dev_of_chart {F : Diagram} {χ : Chart} {p : ℕ} (hχ : IsProperLegalOfPitch χ p)
    (hF : χ.IsChartOf F) {r : ℕ} (PF PH : Profile (r + 1)) (hS : PF.schur = PH.schur)
    (v : ℤ × ℤ) (hFeq : F = translate v PF.cells) (hwin : WindowsAgree p PF.cells PH.cells)
    {t w a : ℕ} (hwid : χ.ω.width = w) (hat : a = t * p) (ht1 : 1 ≤ t) (htM : t < span χ.D)
    (hw : 0 < w)
    {cs : SkewGluing.AttachCase} {s t' : ℕ} {R Cb : Finset ℕ} (hbase : IsBase cs s t' R Cb)
    (hI : headLists (wordX PH.cells) (wordY PH.cells) p w 0 = slotHead cs s t' R Cb 0 1)
    (hT : headLists (wordX PH.cells) (wordY PH.cells) p w (span χ.D) = slotHead cs s t' R Cb 1 0)
    (cH : IsCut (Prof.properPaddedInverse PH) a)
    (cH' : IsCut (Prof.properPaddedInverse PH) (a + (w + 1)))
    (cHa : IsCut (antiT (Prof.properPaddedInverse PH)) a)
    (cHa' : IsCut (antiT (Prof.properPaddedInverse PH)) (a + (w + 1)))
    (hcorner : blk (Prof.properPaddedInverse PH) a a (w + 1) 0 (Fin.last w) ≠ 0)
    (hprod : ∀ (α : markedCapLowerField w) (u₁ v₁ u₂ v₂ : PowerSeries (markedCapLowerField w)),
      PowerSeries.constantCoeff u₁ = 1 → PowerSeries.constantCoeff v₁ = 1 →
      PowerSeries.constantCoeff u₂ = 1 → PowerSeries.constantCoeff v₂ = 1 →
      HasClearedLiveMatrix (markedCapRawEval w) α
        (kHead w (unitU (Prof.span PH) (Prof.properPaddedInverse PH) jtSeries)
          (unitU (Prof.span PH) (antiT (Prof.properPaddedInverse PH)) jtSeries)
          (blk (Prof.properPaddedInverse PH) a a (w + 1))) (-coframeTensor w u₁ v₁) →
      HasClearedLiveMatrix (markedCapRawEval w) α
        (kHead w (unitU (Prof.span PH) (antiT (Prof.properPaddedInverse PH)) jtSeries)
          (unitU (Prof.span PH) (Prof.properPaddedInverse PH) jtSeries)
          (blk (antiT (Prof.properPaddedInverse PH)) a a (w + 1))) (-coframeTensor w u₂ v₂) →
      PowerSeries.trunc (w + 1) (u₁ * v₁) = PowerSeries.trunc (w + 1) (u₂ * v₂))
    (hZ0 : ∃ (Z : Matrix (Fin (w + 1)) (Fin (w + 1)) PhysicalCoframeField)
      (CZ IZ : Finset (Fin (w + 1))), IsPaddedInverse (mulMat w jtSeries) Z CZ IZ ∧
        (IZ.image Fin.val, CZ.image Fin.val) = slotHead cs s t' R Cb 0 0)
    (hZ1 : ∃ (Z : Matrix (Fin (w + 1)) (Fin (w + 1)) PhysicalCoframeField)
      (CZ IZ : Finset (Fin (w + 1))), IsPaddedInverse (mulMat w jtSeries) Z CZ IZ ∧
        (IZ.image Fin.val, CZ.image Fin.val) = slotHead cs s t' R Cb 1 1) :
    Cell.headDev (Prof.properPaddedInverse PH) p w t = 0 := by
  classical
  subst hwid hat
  obtain ⟨hspanF, -, hM, hp, hwp⟩ := IsProperLegalOfPitch.span_data hχ hF
  have hN : SkewGluing.span PF.cells = span χ.D * p + χ.ω.width := by
    rw [← SkewGluing.span_translate v, ← hFeq, hspanF]
  have hsp : Prof.span PF = span χ.D * p + χ.ω.width := (Prof.span_cells (P := PF)).symm.trans hN
  have hm : Prof.span PH = Prof.span PF := by
    have := span_eq_of_cellSchur_eq PF.isConnectedSkew_cells PH.isConnectedSkew_cells
      (by rw [cellSchur_cells, cellSchur_cells]; exact hS)
    rw [Prof.span_cells (P := PF), Prof.span_cells (P := PH)] at this
    exact this.symm
  have htp : t * p + p ≤ span χ.D * p := by
    have := Nat.mul_le_mul_right p (show t + 1 ≤ span χ.D by omega)
    rw [Nat.succ_mul] at this
    exact this
  have hw0 : 0 < Prof.span PF := by omega
  have hwin1 : t * p + (χ.ω.width + 1) ≤ Prof.span PF + 1 := by omega
  have hwinH : t * p + (χ.ω.width + 1) ≤ Prof.span PH + 1 := by omega
  have ha : t * p + (χ.ω.width + 1) + (Prof.span PF + 1 - (t * p + (χ.ω.width + 1))) =
      Prof.span PF + 1 := by omega
  have hch : χ.IsChartOf PF.cells := Cell.isChartOf_cells hF PF v hFeq
  obtain ⟨M', hM'⟩ : ∃ M', span χ.D = M' + 1 := ⟨span χ.D - 1, by omega⟩
  have hN' : SkewGluing.span PF.cells = (M' + 1) * p + χ.ω.width := by rw [hN, hM']
  obtain ⟨⟨c0, c0a⟩, -⟩ := Grid.chart_source_end_cuts_of_lt (P₁ := PF) (P₂ := PF) rfl hχ.1 hch
    hχ.2 rfl hp (by omega) hwp hN'
  obtain ⟨⟨c0H, c0Ha⟩, -⟩ := Grid.chart_source_end_cuts_of_lt (P₁ := PF) (P₂ := PH) hS hχ.1 hch
    hχ.2 rfl hp (by omega) hwp hN'
  obtain ⟨cF, cFa⟩ := mate_cuts_of_source_cuts PH PF hS.symm cH cHa
  obtain ⟨cF', cFa'⟩ := mate_cuts_of_source_cuts PH PF hS.symm cH' cHa'
  obtain ⟨hIp, hIp', hIm, hIm'⟩ := Domino.chart_hsrcIncl hχ hF PF v hFeq ht1 htM hsp hwin1
    (properBoardPair PF).C (properBoardPair PF).I (properBoardPair PF).hL
  have hpF : p ≤ SkewGluing.span PF.cells := by omega
  have hpH : p ≤ SkewGluing.span PH.cells := by
    have e1 : SkewGluing.span PH.cells = SkewGluing.span PF.cells :=
      (Prof.span_cells (P := PH)).trans (hm.trans (Prof.span_cells (P := PF)).symm)
    rw [e1]; exact hpF
  obtain ⟨hini, hterm⟩ := words_eq_of_windowsAgree PF.isConnectedSkew_cells
    PH.isConnectedSkew_cells hwp hpF hpH hwin
  rw [Prof.span_cells (P := PF), Prof.span_cells (P := PH)] at hterm
  obtain ⟨hF0, hF0t⟩ := first_window_blocks_eq_of_words PF PH hm (w := χ.ω.width) (by omega)
    c0 c0a c0H c0Ha hini hterm
  have hw0H : 0 + (χ.ω.width + 1) ≤ Prof.span PH + 1 := by omega
  have hwlt : χ.ω.width < Prof.span PH := by omega
  have hMp : span χ.D * p + χ.ω.width = Prof.span PH := by omega
  have hI' := cap_initial_of_headLists PH hwlt hI
  have hT' := cap_terminal_of_headLists PH hwlt hMp hT
  have hbal := hbal_of_neutral hbase hZ1
  obtain ⟨⟨e, he, hfl, -⟩, -⟩ := native_pair_both_free PF PH hm hS hw0 hw ha cF cF' c0 cFa cFa' c0a
    cH cH' c0H cHa cHa' c0Ha hIp hIp' hIm hIm' hcorner hprod hF0 hF0t
    (mem_winSel_zero hw0H _) (mem_winSel_zero hw0H _) (mem_winSel_zero hw0H _)
    (mem_winSel_zero hw0H _) hbase hbal hI' hT' hZ0 hZ1
  exact headDev_zero_of_native_window (properBoardPair PH) hw0H hwinH c0H cH cH' hbase
    (mem_winSel_zero hw0H _) (mem_winSel_zero hw0H _) hI' he hfl

end SkewRestorationClock.Compensation
