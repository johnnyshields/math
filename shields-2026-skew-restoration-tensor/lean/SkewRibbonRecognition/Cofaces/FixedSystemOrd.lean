-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/FixedSystemOrd.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/FixedSystemOrd.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/FixedSystemOrd.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.FixedSystem
import SkewRibbonRecognition.Cofaces.RowRecordOrdinary

/-!
# The fixed-word system of an ordinary finer is square and interlaced

Formalizes `shields-2026-skew-ribbon-recognition.tex`, section "Finite comparisons on actual
composition charts" (`sec:comparison`, `ph:source-chart`, `ph:ordinary-flags`): the unknowns and
the equations of the fixed-word solve for the denominator of the ordinary chart below `2r`.

At an ordinary finer the returned coefficient `R_1` is a numerator coordinate at `r + s`, so that
row is free, and the denominator has no returned column.  The fixed rows are
`(X_J ∪ (r + B₋)) \ {r + s}` and the unknown columns, with the denominator normalized at a column
`n` of `J`, are `(Y_J \ {n}) ∪ (r + C₋)`.  `fixed_countsA`: the two sets have equal size and
`#{cols ≥ θ} ≤ #{rows ≥ θ}` for every `θ`, from the heights of `ordWords`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing Comparison

/-- The fixed rows of the ordinary chart below `2r`: `(X_J ∪ (r + B₋)) \ {r + s}`. -/
noncomputable def fixedRowsA (μ : MarkedInner) (s : ℤ) : Finset ℤ :=
  (fixedRows μ).erase (μ.period + s)

/-- The unknown denominator columns of the ordinary chart below `2r`, normalized at `n`:
`(Y_J \ {n}) ∪ (r + C₋)`. -/
noncomputable def fixedColsA (μ : MarkedInner) (n : ℤ) : Finset ℤ :=
  (betaY μ.E).erase n ∪ (privY μ).image (μ.period + ·)

section Actual

variable {μ : MarkedInner} (hl : μ.IsLegal) (hW : μ.W.Nonempty) (hca : μ.case = .a) {s t : ℤ}
  (hph : μ.IsPhases s t)
include hl hW hca hph

/-- **The ordinary fixed system is square and interlaced**, at any normalizing column `n` of `J`. -/
theorem fixed_countsA {n : ℤ} (hn : n ∈ betaY μ.E) :
    (fixedColsA μ n).card = (fixedRowsA μ s).card ∧
      ∀ θ, cnt (fixedColsA μ n) θ ≤ cnt (fixedRowsA μ s) θ := by
  have hJ : IsConnectedSkew μ.E := hl.1.1
  obtain ⟨hs1, hsv, ht0, hts, hv1, hvr, hsp, -, -, -, -, -, -, -, -, -, hr, hhpos⟩ :=
    ordWords hl hW hca hph
  obtain ⟨hr1, hspan⟩ := period_span hl
  have hpos : ∀ z : ℤ, 0 ≤ z → z < span μ.E → 1 ≤ hwd μ.E z := fun z h1 h2 =>
    hhpos z h1 (by omega)
  have hnar := hl.2.2.1
  unfold MarkedInner.IsNarrow at hnar
  set r := μ.period
  set v : ℤ := (μ.width : ℤ)
  set N : ℤ := (span μ.E : ℤ)
  have hX : ∀ x, x ∈ betaX μ.E ↔ 1 ≤ x ∧ x ≤ N ∧ Xw μ.E x = 1 := mem_betaX_iff_Xw hJ
  have hY : ∀ y, y ∈ betaY μ.E ↔ 0 ≤ y ∧ y < N ∧ Yw μ.E y = 1 := mem_betaY_iff_Yw hJ
  obtain ⟨-, -, -, -, hWX⟩ := ordinary_row_flag hl hW hca hph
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
  -- the private window
  have hpriv : ∀ θ, cnt (privY μ) θ ≤ cnt (privX μ) θ ∧
      (θ ≤ v + 1 → cnt (privY μ) θ = cnt (privX μ) θ) := by
    intro θ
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
    by_cases hθ : θ ≤ v + 1
    · have f1 : cnt (privX μ) θ = (privX μ).card := by
        unfold cnt; congr 1; exact Finset.filter_true_of_mem fun x hx => by
          have := (Finset.mem_filter.mp hx).2; omega
      have f2 : cnt (privY μ) θ = (privY μ).card := by
        unfold cnt; congr 1; exact Finset.filter_true_of_mem fun x hx => by
          have := (Finset.mem_filter.mp hx).2; omega
      have : (privY μ).card = (privX μ).card := by
        have := hmid; rw [← eX, ← eY] at this; exact_mod_cast this
      rw [f1, f2, this]; exact ⟨le_rfl, fun _ => rfl⟩
    · refine ⟨?_, fun h => absurd h hθ⟩
      by_cases hθr : r < θ
      · have : cnt (privY μ) θ = 0 := by
          unfold cnt; rw [Finset.card_eq_zero]
          exact Finset.filter_false_of_mem fun x hx => by
            have := (Finset.mem_filter.mp hx).2; omega
        omega
      have hk := tail_count hJ (r := r) (θ := θ) (by omega) (by omega) (by omega)
      have e1 : ((betaX μ.E).filter (· < r)).filter (fun x => θ ≤ x) =
          (privX μ).filter (fun x => θ ≤ x) := by
        ext x; simp only [privX, Finset.mem_filter]
        constructor
        · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨⟨h1, by omega, h2⟩, h3⟩
        · rintro ⟨⟨h1, -, h2⟩, h3⟩; exact ⟨⟨h1, h2⟩, h3⟩
      have e2 : ((betaY μ.E).filter (· < r)).filter (fun x => θ ≤ x) =
          (privY μ).filter (fun x => θ ≤ x) := by
        ext x; simp only [privY, Finset.mem_filter]
        constructor
        · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨⟨h1, by omega, h2⟩, h3⟩
        · rintro ⟨⟨h1, -, h2⟩, h3⟩; exact ⟨⟨h1, h2⟩, h3⟩
      rw [e1, e2, hr] at hk
      have := hpos (θ - 1) (by omega) (by omega)
      unfold cnt; omega
  -- the main window
  have hmain : ∀ θ, cnt ((betaY μ.E).erase 0) θ + (if θ ≤ r + s then 1 else 0) ≤
      cnt (betaX μ.E) θ ∧ (θ ≤ 0 → cnt ((betaY μ.E).erase 0) θ + 1 = cnt (betaX μ.E) θ) := by
    intro θ
    have h0Y : (0 : ℤ) ∈ betaY μ.E := (hY 0).mpr ⟨le_rfl, by omega, Yw_zero _⟩
    by_cases hθ0 : θ ≤ 0
    · have f1 : cnt (betaX μ.E) θ = (betaX μ.E).card := by
        unfold cnt; congr 1; exact Finset.filter_true_of_mem fun x hx => by
          have := (hX x).mp hx; omega
      have f2 : cnt ((betaY μ.E).erase 0) θ = (betaY μ.E).card - 1 := by
        unfold cnt
        rw [Finset.filter_true_of_mem fun x hx => by
          have := (hY x).mp (Finset.mem_of_mem_erase hx); omega]
        exact Finset.card_erase_of_mem h0Y
      have hcY : 0 < (betaY μ.E).card := Finset.card_pos.mpr ⟨0, h0Y⟩
      rw [f1, f2, ite_eq_left (by omega), card_betaX_eq_betaY]
      exact ⟨by omega, fun _ => by omega⟩
    refine ⟨?_, fun h => absurd h hθ0⟩
    by_cases hθN : N < θ
    · have : cnt ((betaY μ.E).erase 0) θ = 0 := by
        unfold cnt; rw [Finset.card_eq_zero]
        exact Finset.filter_false_of_mem fun x hx => by
          have := (hY x).mp (Finset.mem_of_mem_erase hx); omega
      rw [this, ite_eq_right (by omega)]; exact Nat.zero_le _
    have hk := tail_count hJ (r := N) (θ := θ) (by omega) (by omega) le_rfl
    have hN1 : hwd μ.E (N - 1) = 1 := by
      have := (mixed_heights hl).2.2; rwa [show μ.period + μ.width - 1 = N - 1 by omega] at this
    rw [hN1] at hk
    have e1 : (betaX μ.E).filter (fun x => θ ≤ x) =
        insert N (((betaX μ.E).filter (· < N)).filter (fun x => θ ≤ x)) := by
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
    have e2 : ((betaY μ.E).erase 0).filter (fun x => θ ≤ x) =
        ((betaY μ.E).filter (· < N)).filter (fun x => θ ≤ x) := by
      ext x; simp only [Finset.mem_erase, Finset.mem_filter]
      constructor
      · rintro ⟨⟨-, h1⟩, h2⟩; exact ⟨⟨h1, ((hY x).mp h1).2.1⟩, h2⟩
      · rintro ⟨⟨h1, -⟩, h2⟩; exact ⟨⟨by omega, h1⟩, h2⟩
    have hNn : N ∉ ((betaX μ.E).filter (· < N)).filter (fun x => θ ≤ x) := by
      simp only [Finset.mem_filter]; omega
    unfold cnt
    rw [e1, e2, Finset.card_insert_of_notMem hNn]
    have := hpos (θ - 1) (by omega) (by omega)
    split_ifs <;> omega
  have hrows : ∀ θ, cnt (fixedRowsA μ s) θ + (if θ ≤ r + s then 1 else 0) =
      cnt (betaX μ.E) θ + cnt (privX μ) (θ - r) := fun θ => by
    have e1 : cnt (fixedRows μ) θ = cnt (betaX μ.E) θ + cnt (privX μ) (θ - r) := by
      unfold fixedRows; rw [cnt_union hd1, cnt_shift]
    rw [← e1]
    unfold fixedRowsA cnt
    by_cases hθ : θ ≤ r + s
    · have h3 := Finset.card_erase_add_one (Finset.mem_filter.2 ⟨hrsX, hθ⟩)
      rw [if_pos hθ, Finset.filter_erase]
      exact h3
    · rw [if_neg hθ, Finset.filter_erase,
        Finset.erase_eq_of_notMem (fun h => hθ (Finset.mem_filter.1 h).2)]
      rfl
  -- the normalizing column `n` against the column `0`
  have hn0 : ∀ θ, cnt ((betaY μ.E).erase n) θ ≤ cnt ((betaY μ.E).erase 0) θ ∧
      (θ ≤ 0 → cnt ((betaY μ.E).erase n) θ = cnt ((betaY μ.E).erase 0) θ) := by
    intro θ
    have h0Y : (0 : ℤ) ∈ betaY μ.E := (hY 0).mpr ⟨le_rfl, by omega, Yw_zero _⟩
    have hn0' := ((hY n).mp hn).1
    have e1 := card_filter_erase (betaY μ.E) hn θ
    have e0 := card_filter_erase (betaY μ.E) h0Y θ
    unfold cnt
    constructor
    · split_ifs at e1 e0 <;> omega
    · intro hθ; rw [ite_eq_left (by omega)] at e1 e0; omega
  have hcols : ∀ θ, cnt (fixedColsA μ n) θ = cnt ((betaY μ.E).erase n) θ +
      cnt (privY μ) (θ - r) := fun θ => by
    unfold fixedColsA; rw [cnt_union hd2, cnt_shift]
  have hcard : ∀ S : Finset ℤ, (∀ x ∈ S, 0 ≤ x) → cnt S 0 = S.card := fun S hS => by
    unfold cnt; congr 1; exact Finset.filter_true_of_mem hS
  refine ⟨?_, fun θ => ?_⟩
  · have hR : ∀ x ∈ fixedRowsA μ s, 0 ≤ x := fun x hx => by
      have hx' := Finset.mem_of_mem_erase hx
      rcases Finset.mem_union.mp hx' with h | h
      · have := (hX x).mp h; omega
      · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp h
        have := (Finset.mem_filter.mp hy).2; omega
    have hC : ∀ x ∈ fixedColsA μ n, 0 ≤ x := fun x hx => by
      rcases Finset.mem_union.mp hx with h | h
      · have := (hY x).mp (Finset.mem_of_mem_erase h); omega
      · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp h
        have := (Finset.mem_filter.mp hy).2; omega
    rw [← hcard _ hR, ← hcard _ hC]
    have h1 := hrows 0
    have h2 := hcols 0
    rw [if_pos (by omega)] at h1
    have := (hmain 0).2 le_rfl
    have := (hn0 0).2 le_rfl
    have := (hpriv (0 - r)).2 (by omega)
    omega
  · have h1 := hrows θ
    have h2 := hcols θ
    have := (hmain θ).1
    have := (hn0 θ).1
    have := (hpriv (θ - r)).1
    omega


end Actual

end SkewRibbonRecognition
