/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Cell/TiedNrChart.lean (dependency closure of the cell admission)
import SkewRestorationClock.Cell.TiedNrIncl
import SkewRestorationClock.Operators.TiedEndsFull
import SkewRestorationClock.Cell.FreeStopCapsLoc
import SkewRestorationClock.Cell.FreeStopNeutral
import SkewRestorationClock.Cell.TiedStrip

/-!
# The word-level facts of a nonribbon tied source from the free heads

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`lem:tied`): "The source neutral head has separate components `[0, d]`, `[w - d, w]`, so `2 d < w`.
[...] Thus the two cuts separating the middle `[d + 1, w - d - 1]` hold through both ends and transfer."

`tied_ends_full_loc` is `tied_ends_full` with the heights `H(p - 1) = H(M p - 1) = 1` of the private
positions of the first and last internal heads in place of those of all private positions.

`tiedWordsLoc_of_chart`: for a chart source whose heads `1` and `M - 1` are free (the heights `1` at the
ends of their windows) and which has the cuts after the leading component `[0, d]` of the first internal
head in both readings, `SourceTiedWordsLoc` and the fourteen heights `TiedHeights`.  The outer is not
assumed to be a ribbon.

Sorry-free.
-/

namespace SkewRestorationClock.Operators

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Ribbon Finset

/-- **`tied_ends` with the heights at both ends of the middle of the initial and terminal heads.** -/
theorem tied_ends_full_loc (X Y : ℕ → ℤ) {M p w d : ℕ} (cs : AttachCase) (s t : ℕ) (R C : Finset ℕ)
    (hmix : s ≠ t ∨ ¬ cs.IsMixed) (hp : 1 ≤ p) (hdw : d + 1 ≤ w) (hdw2 : 2 * d + 1 ≤ w) (hM : 2 ≤ M)
    (hbin : ∀ k, k ≤ M * p + w → (X k = 0 ∨ X k = 1) ∧ (Y k = 0 ∨ Y k = 1))
    (hpos : ∀ k, k < M * p + w → 0 < wordHeight X Y k)
    (hpre1 : wordHeight X Y (1 * p - 1) = 1) (hpreM : wordHeight X Y (M * p - 1) = 1)
    (h0 : headLists X Y p w 0 = slotHead cs s t R C 0 1)
    (hMh : headLists X Y p w M = slotHead cs s t R C 1 0)
    (h1 : headLists X Y p w 1 = slotHead cs s t R C 0 0 ∨ headLists X Y p w 1 = slotHead cs s t R C 1 1)
    (hlead : wordHeight X Y (p + d) = 1) (htrail : wordHeight X Y (p + (w - d - 1)) = 1) :
    wordHeight X Y d = 1 ∧ wordHeight X Y (M * p + w - (d + 1)) = 1 ∧
      wordHeight X Y (w - d - 1) = 1 ∧ wordHeight X Y (M * p + d) = 1 ∧
      (∀ i, d + 1 ≤ i →
        ((i ∈ (headLists X Y p w 0).1 ↔ i ∈ (headLists X Y p w 1).1) ∧
          (i ∈ (headLists X Y p w 0).2 ↔ i ∈ (headLists X Y p w 1).2))) ∧
      (∀ i, i ≤ w - d - 1 →
        ((i ∈ (headLists X Y p w M).1 ↔ i ∈ (headLists X Y p w 1).1) ∧
          (i ∈ (headLists X Y p w M).2 ↔ i ∈ (headLists X Y p w 1).2))) := by
  have hMp : p ≤ M * p := Nat.le_mul_of_pos_left p (by omega)
  have hbin1 : ∀ i, i ≤ w → (X (1 * p + i) = 0 ∨ X (1 * p + i) = 1) ∧
      (Y (1 * p + i) = 0 ∨ Y (1 * p + i) = 1) := fun i hi => hbin _ (by omega)
  have hbinM : ∀ i, i ≤ w → (X (M * p + i) = 0 ∨ X (M * p + i) = 1) ∧
      (Y (M * p + i) = 0 ∨ Y (M * p + i) = 1) := fun i hi => hbin _ (by omega)
  have hbin0 : ∀ i, i ≤ w → (X i = 0 ∨ X i = 1) ∧ (Y i = 0 ∨ Y i = 1) :=
    fun i hi => hbin _ (by omega)
  obtain ⟨b, hb, hb1⟩ : ∃ b : ℤ, (b = 0 ∨ b = 1) ∧ headLists X Y p w 1 = slotHead cs s t R C b b := by
    rcases h1 with h | h
    · exact ⟨0, Or.inl rfl, h⟩
    · exact ⟨1, Or.inr rfl, h⟩
  obtain ⟨a, -, ha, haL⟩ := slotL_init cs s t R C hmix hb
  obtain ⟨a', -, ha', ha'L⟩ := slotL_term cs s t R C hmix hb
  have e1 := height_block_lists X Y p w 1 (by simpa using hp) hpre1 hbin1 (r := d) (by omega)
  have e0 := height_block_zero X Y p w hbin0 (r := d) (by omega)
  have eM := height_block_lists X Y p w M (by nlinarith) hpreM hbinM (r := w - d - 1) (by omega)
  have e1' := height_block_lists X Y p w 1 (by simpa using hp) hpre1 hbin1 (r := w - d - 1) (by omega)
  rw [hb1] at e1 e1'
  rw [h0] at e0
  rw [hMh] at eM
  simp only [slotD] at ha ha'
  have hs1 : ∑ i ∈ range (d + 1), (indZ (slotHead cs s t R C b b).2 i -
      indZ (slotHead cs s t R C b b).1 i) = (∑ i ∈ range (d + 1), (indZ (slotHead cs s t R C 0 1).2 i -
      indZ (slotHead cs s t R C 0 1).1 i)) - (if a ≤ d then 1 else 0) := by
    rw [← sum_range_ite_eq d a, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => ha i
  have hs2 : ∑ i ∈ range (w - d - 1 + 1), (indZ (slotHead cs s t R C 1 0).2 i -
      indZ (slotHead cs s t R C 1 0).1 i) = (∑ i ∈ range (w - d - 1 + 1), (indZ (slotHead cs s t R C b b).2 i -
      indZ (slotHead cs s t R C b b).1 i)) - (if a' ≤ w - d - 1 then 1 else 0) := by
    rw [← sum_range_ite_eq (w - d - 1) a', ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => ha' i
  have hNd : M * p + w - (d + 1) = M * p + (w - d - 1) := by omega
  have pd := hpos d (by nlinarith)
  have pN := hpos (M * p + (w - d - 1)) (by omega)
  rw [one_mul, hlead] at e1
  rw [one_mul, htrail] at e1'
  rw [hNd]
  have e0' := height_block_zero X Y p w hbin0 (r := w - d - 1) (by omega)
  have eM' := height_block_lists X Y p w M (by nlinarith) hpreM hbinM (r := d) (by omega)
  have e1d := e1
  rw [h0] at e0'
  rw [hMh] at eM'
  have hs1' : ∑ i ∈ range (w - d - 1 + 1), (indZ (slotHead cs s t R C b b).2 i -
      indZ (slotHead cs s t R C b b).1 i) = (∑ i ∈ range (w - d - 1 + 1),
      (indZ (slotHead cs s t R C 0 1).2 i - indZ (slotHead cs s t R C 0 1).1 i)) -
        (if a ≤ w - d - 1 then 1 else 0) := by
    rw [← sum_range_ite_eq (w - d - 1) a, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => ha i
  have hs2' : ∑ i ∈ range (d + 1), (indZ (slotHead cs s t R C 1 0).2 i -
      indZ (slotHead cs s t R C 1 0).1 i) = (∑ i ∈ range (d + 1), (indZ (slotHead cs s t R C b b).2 i -
      indZ (slotHead cs s t R C b b).1 i)) - (if a' ≤ d then 1 else 0) := by
    rw [← sum_range_ite_eq d a', ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => ha' i
  have e1dd := height_block_lists X Y p w 1 (by simpa using hp) hpre1 hbin1 (r := d) (by omega)
  rw [hb1] at e1dd
  rw [one_mul, hlead] at e1dd
  have pw := hpos (w - d - 1) (by omega)
  have pMd := hpos (M * p + d) (by omega)
  have had : a ≤ d := by
    rw [hs1] at e1; split_ifs at e1 with h <;> omega
  have hnotM : ¬ a' ≤ w - d - 1 := by
    intro h
    have := eM
    rw [hs2, if_pos h] at this
    omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hs1] at e1
    split_ifs at e1 with h <;> omega
  · rw [hs2] at eM
    split_ifs at eM with h <;> omega
  · rw [hs1'] at e1'
    split_ifs at e1' with h <;> omega
  · rw [hs2'] at eM'
    split_ifs at eM' with h <;> omega
  · intro i hi1
    rw [h0, hb1]
    exact ⟨(haL i (by omega)).1.symm, (haL i (by omega)).2.symm⟩
  · intro i hi1
    rw [hMh, hb1]
    exact ha'L i (by omega)


end SkewRestorationClock.Operators

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Words
  SkewRestorationClock.Ribbon Matrix PowerSeries

/-- **The heights at the end of the trailing component and at the start of the leading component of the
first internal head, from the last internal head.**  If the heads `M - 1` and `1` have the same lists,
the heights `H(p - 1)`, `H(M p - p - 1)` of the private positions are `1`, and `H(p + d)`,
`H(M p + w - (p + d + 1))` are `1`, then `H(p + w - d - 1) = H(M p - p + d) = 1`: the cut before the
trailing component `[w - d, w]` of the first internal head. -/
theorem tied_trailing_heights {r : ℕ} (PF : Profile (r + 1)) {p M w d : ℕ} (hp : 1 ≤ p) (hM : 2 ≤ M)
    (hdw : d + 1 ≤ w) (hspan : Prof.span PF = M * p + w)
    (hc1 : heightB PF.cells (p - 1) = 1)
    (hc2 : heightB PF.cells (Prof.span PF - (p + w + 1)) = 1)
    (hcd : heightB PF.cells (p + d) = 1 ∧ heightB PF.cells (Prof.span PF - (p + d + 1)) = 1)
    (hlast : headLists (wordX PF.cells) (wordY PF.cells) p w (M - 1) =
      headLists (wordX PF.cells) (wordY PF.cells) p w 1) :
    heightB PF.cells (p + (w - d - 1)) = 1 ∧ heightB PF.cells (M * p - p + d) = 1 := by
  have hB := PF.isConnectedSkew_cells
  have hcwd := closedWord_wordX_wordY hB
  have hN' : SkewGluing.span PF.cells = M * p + w := by rw [Prof.span_cells]; exact hspan
  have hbin : ∀ k, k ≤ M * p + w →
      (wordX PF.cells k = 0 ∨ wordX PF.cells k = 1) ∧ (wordY PF.cells k = 0 ∨ wordY PF.cells k = 1) :=
    fun k hk => hcwd.binary_le (by rw [hN']; exact hk)
  have hM1p : (M - 1) * p = M * p - p := Nat.sub_mul M 1 p ▸ by simp
  have hMp : p ≤ M * p := Nat.le_mul_of_pos_left p (by omega)
  have hpre1 : wordHeight (wordX PF.cells) (wordY PF.cells) (1 * p - 1) = 1 := by
    rw [one_mul]; exact hc1
  have hMM1 : wordHeight (wordX PF.cells) (wordY PF.cells) (M * p - p - 1) = 1 := by
    have := hc2
    rwa [show Prof.span PF - (p + w + 1) = M * p - p - 1 by omega] at this
  have hcong : ∀ r', r' ≤ w →
      wordHeight (wordX PF.cells) (wordY PF.cells) ((M - 1) * p + r') =
        wordHeight (wordX PF.cells) (wordY PF.cells) (1 * p + r') := by
    intro r' hr'
    refine height_block_congr (wordX PF.cells) (wordY PF.cells) p w (M - 1) 1
      (Nat.mul_pos (by omega) hp) (by simpa using hp) ?_ (by rw [hM1p, hMM1, hpre1]) hlast hr'
    intro i hi
    have h2 := hbin ((M - 1) * p + i) (by
      have : (M - 1) * p ≤ M * p := Nat.mul_le_mul_right p (by omega)
      omega)
    have h3 := hbin (1 * p + i) (by
      have : 1 * p ≤ M * p := Nat.mul_le_mul_right p (by omega)
      omega)
    exact ⟨h2.1, h2.2, h3.1, h3.2⟩
  refine ⟨?_, ?_⟩
  · show wordHeight (wordX PF.cells) (wordY PF.cells) (p + (w - d - 1)) = 1
    have := hcong (w - d - 1) (by omega)
    rw [one_mul] at this
    rw [← this, show (M - 1) * p + (w - d - 1) = Prof.span PF - (p + d + 1) by omega]
    exact hcd.2
  · rw [← hM1p]
    show wordHeight (wordX PF.cells) (wordY PF.cells) ((M - 1) * p + d) = 1
    have := hcong d (by omega)
    rw [one_mul] at this
    rw [this]
    exact hcd.1

/-- **`SourceTiedWordsLoc` and the fourteen heights for a chart source with free heads `1` and
`M - 1`.**  The inputs are the cuts of the source board in both readings at the windows `p`,
`p + w + 1`, `w + 1` (the free heads, as heights of the source word) and at `p + d + 1` (the leading
component `[0, d]` of the first internal head), and the agreement of the head lists at `M - 1` and
`1`.  The outer is not assumed to be a ribbon. -/
theorem tiedWordsLoc_of_chart {F : Diagram} {χ : Chart} {p : ℕ}
    (hchart : IsProperLegalOfPitch χ p) (hF' : χ.IsChartOf F) {r : ℕ} (PF : Profile (r + 1))
    (v : ℤ × ℤ) (hFeq : F = translate v PF.cells) {d : ℕ} (hd0 : 0 < d)
    (hsep : 2 * d + 1 ≤ χ.ω.width)
    (hcp : heightB PF.cells (p - 1) = 1 ∧ heightB PF.cells (Prof.span PF - p) = 1)
    (hcpw : heightB PF.cells (p + χ.ω.width) = 1 ∧
      heightB PF.cells (Prof.span PF - (p + χ.ω.width + 1)) = 1)
    (hcw : heightB PF.cells χ.ω.width = 1 ∧ heightB PF.cells (Prof.span PF - (χ.ω.width + 1)) = 1)
    (hcd : heightB PF.cells (p + d) = 1 ∧ heightB PF.cells (Prof.span PF - (p + d + 1)) = 1)
    (hlast : headLists (wordX PF.cells) (wordY PF.cells) p χ.ω.width (span χ.D - 1) =
      headLists (wordX PF.cells) (wordY PF.cells) p χ.ω.width 1) :
    SourceTiedWordsLoc PF p (span χ.D) χ.ω.width d ∧
      TiedHeights PF p (span χ.D) χ.ω.width d := by
  obtain ⟨hspanF, -, hM, hp, hwp⟩ := hchart.span_data hF'
  have hFc : IsConnectedSkew F := by
    obtain ⟨t, rfl⟩ := hF'
    exact isConnectedSkew_translate t (hchart.1.2.2.2.isConnectedSkew_compose hchart.1.1)
  obtain ⟨-, -, -, -, hfacts⟩ := chart_facts hFc hchart.1 hF' hchart.2 rfl hp hM hwp hspanF
  have hspanP : Prof.span PF = span χ.D * p + χ.ω.width := by
    rw [← hspanF, hFeq, SkewGluing.span_translate]
    unfold Prof.span
    exact (Prof.span_cells (P := PF)).symm
  have hhF : ∀ k, k ≤ Prof.span PF → heightB PF.cells k = heightB F k := by
    intro k hk
    rw [hFeq, heightB_translate PF.isConnectedSkew_cells v (by
      unfold Prof.span at hk; rw [Prof.span_cells]; exact hk)]
  set M := span χ.D with hMdef
  set w := χ.ω.width with hwdef
  have hB := PF.isConnectedSkew_cells
  have hcwd := closedWord_wordX_wordY hB
  have hN' : SkewGluing.span PF.cells = M * p + w := by rw [Prof.span_cells]; exact hspanP
  have hbin : ∀ k, k ≤ M * p + w →
      (wordX PF.cells k = 0 ∨ wordX PF.cells k = 1) ∧ (wordY PF.cells k = 0 ∨ wordY PF.cells k = 1) :=
    fun k hk => hcwd.binary_le (by rw [hN']; exact hk)
  have hpos : ∀ k, k < M * p + w → 0 < wordHeight (wordX PF.cells) (wordY PF.cells) k :=
    fun k hk => hcwd.height_pos k (by rw [hN']; exact hk)
  have hdw : d + 1 ≤ w := by omega
  have hp1 : 1 ≤ p := by omega
  have hMp : p ≤ M * p := Nat.le_mul_of_pos_left p (by omega)
  have hM1p : (M - 1) * p = M * p - p := Nat.sub_mul M 1 p ▸ by simp
  -- the heights of the outer at `0` and `1`
  have hD01 : heightB χ.D (1 - 1) = heightB χ.D 1 := by
    obtain ⟨e0, -, -⟩ := hfacts 0 (by omega)
    obtain ⟨e1, -, -⟩ := hfacts 1 (by omega)
    have a := hhF w (by omega)
    have b := hhF (p + w) (by omega)
    rw [e1, show 1 - 1 = 0 by rfl, e0, zero_mul, zero_add, one_mul, ← a, ← b, hcw.1, hcpw.1]
  obtain ⟨cs, s, t', R₀, C₀, -, -, -, hmix, -, -, -, hh0, hhM, hhint⟩ :=
    chart_heads_loc hchart hF' PF v hFeq
  have h1 := hhint 1 le_rfl (by omega) hD01
  have hpre1 : wordHeight (wordX PF.cells) (wordY PF.cells) (1 * p - 1) = 1 := by
    rw [one_mul]; exact hcp.1
  have hpreM : wordHeight (wordX PF.cells) (wordY PF.cells) (M * p - 1) = 1 := by
    have := hcw.2
    rwa [show Prof.span PF - (w + 1) = M * p - 1 by omega] at this
  have hMM1 : wordHeight (wordX PF.cells) (wordY PF.cells) (M * p - p - 1) = 1 := by
    have := hcpw.2
    rwa [show Prof.span PF - (p + w + 1) = M * p - p - 1 by omega] at this
  -- the heights at the first internal head from those at the last
  obtain ⟨hpdL, hMpd⟩ := tied_trailing_heights PF hp1 hM hdw hspanP hcp.1 hcpw.2 hcd hlast
  obtain ⟨hI, hT, hI2, hT2, hL0, hLM⟩ := tied_ends_full_loc (wordX PF.cells) (wordY PF.cells)
    (M := M) (p := p) (w := w) (d := d) cs s t' R₀ C₀ hmix (by omega) hdw hsep hM hbin hpos
    hpre1 hpreM hh0 hhM h1 hcd.1 hpdL
  refine ⟨⟨?_, ⟨hlast, hLM, hL0⟩⟩, ?_⟩
  · have hV := varies_le_two_of_chartOf hchart hF' hB v hFeq
    exact slotWords_of_varies hB hp hM hwp hN' hV
  · refine ⟨hI, hI2, hT2, ?_, hcw.1, hpreM, hcp.1, ?_, hcd.1, ?_, hpdL, hMpd, hcpw.1, hMM1⟩
    · have := hT
      rwa [show M * p + w - (d + 1) = M * p + (w - d - 1) by omega] at this
    · have := hcp.2
      rwa [show Prof.span PF - p = M * p + w - p by omega] at this
    · have := hcd.2
      rwa [show Prof.span PF - (p + d + 1) = M * p + w - (p + d + 1) by omega] at this

end SkewRestorationClock.Cell
