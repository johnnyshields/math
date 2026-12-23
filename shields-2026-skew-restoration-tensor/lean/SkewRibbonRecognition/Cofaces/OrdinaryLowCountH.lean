-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/OrdinaryLowCountH.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/OrdinaryLowCountH.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/OrdinaryLowCountH.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.LowBlockMem
import SkewRibbonRecognition.Cofaces.OrdFlagsH
import SkewRibbonRecognition.Cofaces.OrdRowsH
import SkewRibbonRecognition.Cofaces.FixedSystemOrdH

/-!
# The ordinary fixed rows and columns have equally many entries at most `v`

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:ordinary-flags`, `ph:ordinary-zero`:
the unknown columns `(Y_J \ {n}) ∪ (r + C₋)` and the fixed rows `(X_J ∪ (r + B₋)) \ {r + s}` of
the ordinary fixed-word system have equally many entries at most `v`, for a normalizing column
`n ≤ v`.  The heights `h(v) = h(N - 1) = 1` give `#X_{≥v+1} = #Y_{≥v+1} + 1`, the removed row
`r + s` absorbs the one, and the private bands have equal size.

* `fixedA_low_countH`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing Comparison

section Actual

variable {μ : MarkedInner} (hl : μ.IsLegal) (hca : μ.case = .a) {s t : ℤ}
  (hph : μ.HasPhases s t)
include hl hca hph

theorem fixedA_low_countH {n : ℤ} (hn : n ∈ betaY μ.E) (hnv : n ≤ μ.width) :
    ((fixedRowsA μ s).filter (· ≤ (μ.width : ℤ))).card =
      ((fixedColsA μ n).filter (· ≤ (μ.width : ℤ))).card := by
  have hJ : IsConnectedSkew μ.E := hl.1.1
  obtain ⟨hs1, hsv, ht0, hts, hv1, hvr, hsp, -, -, -, -, -, -, -, -, hhv, hr, hhpos⟩ :=
    ordWordsH hl hca hph
  obtain ⟨hr1, hspan⟩ := period_span hl
  have hnar := hl.2.2.1
  unfold MarkedInner.IsNarrow at hnar
  set r := μ.period
  set v : ℤ := (μ.width : ℤ) with hvdef
  set N : ℤ := (span μ.E : ℤ)
  have hX : ∀ x, x ∈ betaX μ.E ↔ 1 ≤ x ∧ x ≤ N ∧ Xw μ.E x = 1 := mem_betaX_iff_Xw hJ
  have hY : ∀ y, y ∈ betaY μ.E ↔ 0 ≤ y ∧ y < N ∧ Yw μ.E y = 1 := mem_betaY_iff_Yw hJ
  obtain ⟨-, -, -, hWX, -⟩ := ordinary_flagsH hl hca hph
  have hrsX : r + s ∈ fixedRows μ := Finset.mem_union_left _ (hWX s (mem_ordMarkRows.2 (Or.inl rfl)))
  have hd1 : Disjoint (betaX μ.E) ((privX μ).image (r + ·)) := by
    rw [Finset.disjoint_left]; intro x hx hx'
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx'
    have := (hX _).mp hx; have := (Finset.mem_filter.mp hy).2; omega
  have hd2 : Disjoint ((betaY μ.E).erase n) ((privY μ).image (r + ·)) := by
    rw [Finset.disjoint_left]; intro x hx hx'
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx'
    have := (Finset.mem_filter.mp hy).2
    have := (hY _).mp (Finset.mem_of_mem_erase hx); omega
  obtain ⟨hcardAB, -⟩ := fixed_countsAH hl hca hph hn
  -- the private bands
  have hcardp : (privY μ).card = (privX μ).card := by
    have hmid := legal_mid_card hl
    have eX : (privX μ).card = ((Finset.Ioo v r).filter fun i => Xw μ.E i = 1).card := by
      congr 1; ext x
      simp only [privX, Finset.mem_filter, Finset.mem_Ioo, hX]
      constructor
      · rintro ⟨⟨-, -, h⟩, h1, h2⟩; exact ⟨⟨h1, h2⟩, h⟩
      · rintro ⟨⟨h1, h2⟩, h⟩; exact ⟨⟨by omega, by omega, h⟩, h1, h2⟩
    have eY : (privY μ).card = ((Finset.Ioo v r).filter fun i => Yw μ.E i = 1).card := by
      congr 1; ext x
      simp only [privY, Finset.mem_filter, Finset.mem_Ioo, hY]
      constructor
      · rintro ⟨⟨-, -, h⟩, h1, h2⟩; exact ⟨⟨h1, h2⟩, h⟩
      · rintro ⟨⟨h1, h2⟩, h⟩; exact ⟨⟨by omega, by omega, h⟩, h1, h2⟩
    rw [← eX, ← eY] at hmid; exact_mod_cast hmid
  have hpx : cnt (privX μ) (v + 1 - r) = (privX μ).card := by
    unfold cnt; congr 1; exact Finset.filter_true_of_mem fun x hx => by
      have := (Finset.mem_filter.mp hx).2; omega
  have hpy : cnt (privY μ) (v + 1 - r) = (privY μ).card := by
    unfold cnt; congr 1; exact Finset.filter_true_of_mem fun x hx => by
      have := (Finset.mem_filter.mp hx).2; omega
  -- the one extra row above `v`
  have hXv : cnt (betaX μ.E) (v + 1) = cnt ((betaY μ.E).erase n) (v + 1) + 1 := by
    have hk := tail_count hJ (r := N) (θ := v + 1) (by omega) (by omega) le_rfl
    have hN1 : hwd μ.E (N - 1) = 1 := by
      have := (mixed_heights hl).2.2; rwa [show μ.period + μ.width - 1 = N - 1 by omega] at this
    rw [hN1, show v + 1 - 1 = v by ring, hhv] at hk
    have e1 : (betaX μ.E).filter (fun x => v + 1 ≤ x) =
        insert N (((betaX μ.E).filter (· < N)).filter (fun x => v + 1 ≤ x)) := by
      ext x; simp only [Finset.mem_insert, Finset.mem_filter]
      constructor
      · rintro ⟨h1, h2⟩
        have := (hX x).mp h1
        rcases (show x = N ∨ x < N by omega) with h | h
        · exact Or.inl h
        · exact Or.inr ⟨⟨h1, h⟩, h2⟩
      · rintro (rfl | ⟨⟨h1, -⟩, h2⟩)
        · exact ⟨(hX N).mpr ⟨by omega, le_rfl, Xw_span (by omega)⟩, by omega⟩
        · exact ⟨h1, h2⟩
    have e2 : ((betaY μ.E).erase n).filter (fun x => v + 1 ≤ x) =
        ((betaY μ.E).filter (· < N)).filter (fun x => v + 1 ≤ x) := by
      ext x; simp only [Finset.mem_erase, Finset.mem_filter]
      constructor
      · rintro ⟨⟨-, h1⟩, h2⟩; exact ⟨⟨h1, ((hY x).mp h1).2.1⟩, h2⟩
      · rintro ⟨⟨h1, -⟩, h2⟩; exact ⟨⟨by omega, h1⟩, h2⟩
    have hNn : N ∉ ((betaX μ.E).filter (· < N)).filter (fun x => v + 1 ≤ x) := by
      simp only [Finset.mem_filter]; omega
    unfold cnt
    rw [e1, e2, Finset.card_insert_of_notMem hNn]
    omega
  -- rows and columns at the threshold `v + 1`
  have hrows : cnt (fixedRowsA μ s) (v + 1) + 1 = cnt (betaX μ.E) (v + 1) + cnt (privX μ) (v + 1 - r) := by
    have e1 : cnt (fixedRows μ) (v + 1) = cnt (betaX μ.E) (v + 1) + cnt (privX μ) (v + 1 - r) := by
      unfold fixedRows; rw [cnt_union hd1, cnt_shift]
    rw [← e1]
    unfold fixedRowsA cnt
    have h3 := Finset.card_erase_add_one (Finset.mem_filter.2 ⟨hrsX, (by omega : v + 1 ≤ r + s)⟩)
    rw [Finset.filter_erase]
    exact h3
  have hcols : cnt (fixedColsA μ n) (v + 1) = cnt ((betaY μ.E).erase n) (v + 1) +
      cnt (privY μ) (v + 1 - r) := by
    unfold fixedColsA; rw [cnt_union hd2, cnt_shift]
  have eR := Finset.card_filter_add_card_filter_not (s := fixedRowsA μ s) (fun x => x ≤ v)
  have eC := Finset.card_filter_add_card_filter_not (s := fixedColsA μ n) (fun x => x ≤ v)
  have fR : ((fixedRowsA μ s).filter fun x => ¬ x ≤ v) = (fixedRowsA μ s).filter (v + 1 ≤ ·) := by
    ext x; simp only [Finset.mem_filter]
    constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by omega⟩
  have fC : ((fixedColsA μ n).filter fun x => ¬ x ≤ v) = (fixedColsA μ n).filter (v + 1 ≤ ·) := by
    ext x; simp only [Finset.mem_filter]
    constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by omega⟩
  rw [fR] at eR
  rw [fC] at eC
  change _ + cnt (fixedRowsA μ s) (v + 1) = _ at eR
  change _ + cnt (fixedColsA μ n) (v + 1) = _ at eC
  rw [hpx] at hrows
  rw [hpy] at hcols
  omega

end Actual

end SkewRibbonRecognition
