-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/FixedSystem.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/FixedSystem.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/FixedSystem.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.NativeResponse

/-!
# The fixed-word system of the mixed chart below `2r`

Formalizes `shields-2026-skew-ribbon-recognition.tex`, section "Finite comparisons on actual
composition charts" (`sec:comparison`, `ph:source-chart`, the fixed-word solve), below the exponent
`2r` of a mixed case-(d) finer `J = μ.E` of period `r`, width `v`, phases `(s, t)`, `N = r + v`.

Below `2r` the actual mixed chart, normalized at a column `n` of `J` (the returned column `t`), has
its denominator unknowns at the columns `(Y_J \ {n}) ∪ {r + s} ∪ (r + C₋)` (`fixedCols`) and
its numerator vanishes at the rows `X_J ∪ (r + B₋)` (`fixedRows`), with `B₋ = X_J ∩ (v, r)`,
`C₋ = Y_J ∩ (v, r)`.

* `fixed_counts`: the two lists have equal size and are interlaced.  At `n = 0`, on `[θ, N]` the
  difference of the counts is `h_J(θ - 1) - [θ ≤ r + s] ≥ 0`, and on the shifted private window it
  is `h_J(θ - r - 1) - h_J(r - 1) ≥ 0`; erasing another column `n` instead of `0` only lowers the
  column counts above `0`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing Comparison

/-- The private rows `B₋ = X_J ∩ (v, r)`. -/
noncomputable def privX (μ : MarkedInner) : Finset ℤ :=
  (betaX μ.E).filter fun x => (μ.width : ℤ) < x ∧ x < μ.period

/-- The private columns `C₋ = Y_J ∩ (v, r)`. -/
noncomputable def privY (μ : MarkedInner) : Finset ℤ :=
  (betaY μ.E).filter fun x => (μ.width : ℤ) < x ∧ x < μ.period

/-- The fixed rows below `2r`: `X_J ∪ (r + B₋)`. -/
noncomputable def fixedRows (μ : MarkedInner) : Finset ℤ :=
  betaX μ.E ∪ (privX μ).image (μ.period + ·)

/-- The unknown denominator columns below `2r` when the denominator is normalized at the column
`n`: `(Y_J \ {n}) ∪ {r + s} ∪ (r + C₋)`. -/
noncomputable def fixedCols (μ : MarkedInner) (s n : ℤ) : Finset ℤ :=
  insert (μ.period + s) ((betaY μ.E).erase n) ∪ (privY μ).image (μ.period + ·)

/-- The count of a finset at or above `θ`. -/
noncomputable def cnt (S : Finset ℤ) (θ : ℤ) : ℕ := (S.filter fun x => θ ≤ x).card

theorem cnt_union {S T : Finset ℤ} (h : Disjoint S T) (θ : ℤ) :
    cnt (S ∪ T) θ = cnt S θ + cnt T θ := by
  unfold cnt
  rw [Finset.filter_union, Finset.card_union_of_disjoint (Finset.disjoint_filter_filter h)]

theorem cnt_shift (S : Finset ℤ) (r θ : ℤ) : cnt (S.image (r + ·)) θ = cnt S (θ - r) := by
  unfold cnt
  rw [Finset.filter_image, Finset.card_image_of_injective _ (add_right_injective r)]
  congr 1
  ext x; simp only [Finset.mem_filter]; constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by omega⟩

theorem cnt_insert {S : Finset ℤ} {a : ℤ} (ha : a ∉ S) (θ : ℤ) :
    cnt (insert a S) θ = cnt S θ + if θ ≤ a then 1 else 0 := by
  unfold cnt
  rw [Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem (fun hm => ha (Finset.mem_filter.mp hm).1)]
  · rfl

theorem card_betaX_eq_betaY (D : Diagram) : (betaX D).card = (betaY D).card := by
  rw [card_of_range (cellProfile D).2.xi_strictAnti.injective fun y => Endpoints.mem_betaX_iff,
    card_of_range (cellProfile D).2.zeta_strictAnti.injective fun y => Endpoints.mem_betaY_iff]

section Actual

variable {μ : MarkedInner} (hl : μ.IsLegal) (hc : μ.case = .d) {s t : ℤ} (hph : μ.HasPhases s t)
include hl hc hph

/-- **The fixed system is square and interlaced**, at any normalizing column `n` of `J`. -/
theorem fixed_counts {n : ℤ} (hn : n ∈ betaY μ.E) :
    (fixedCols μ s n).card = (fixedRows μ).card ∧
      ∀ θ, cnt (fixedCols μ s n) θ ≤ cnt (fixedRows μ) θ := by
  have hJ : IsConnectedSkew μ.E := hl.1.1
  obtain ⟨ht0, hts, hsv, hv1⟩ := mixed_phases hl hc hph
  obtain ⟨hr1, hspan⟩ := period_span hl
  obtain ⟨hpos, hr, -⟩ := native_heights hl hc hph
  obtain ⟨-, -, hYrs, -⟩ := mixed_slots hl hc hph
  have hnar := hl.2.2.1
  unfold MarkedInner.IsNarrow at hnar
  set r := μ.period
  set v : ℤ := (μ.width : ℤ)
  set N : ℤ := (span μ.E : ℤ)
  have hX : ∀ x, x ∈ betaX μ.E ↔ 1 ≤ x ∧ x ≤ N ∧ Xw μ.E x = 1 := mem_betaX_iff_Xw hJ
  have hY : ∀ y, y ∈ betaY μ.E ↔ 0 ≤ y ∧ y < N ∧ Yw μ.E y = 1 := mem_betaY_iff_Yw hJ
  have hrsY : r + s ∉ (betaY μ.E).erase n := fun h => by
    have := ((hY _).mp (Finset.mem_of_mem_erase h)).2.2; omega
  have hd1 : Disjoint (betaX μ.E) ((privX μ).image (r + ·)) := by
    rw [Finset.disjoint_left]; intro x hx hx'
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx'
    have := (hX _).mp hx; have := (Finset.mem_filter.mp hy).2; omega
  have hd2 : Disjoint (insert (r + s) ((betaY μ.E).erase n)) ((privY μ).image (r + ·)) := by
    rw [Finset.disjoint_left]; intro x hx hx'
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx'
    have := (Finset.mem_filter.mp hy).2
    rcases Finset.mem_insert.mp hx with h | h
    · omega
    · have := (hY _).mp (Finset.mem_of_mem_erase h); omega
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
  have hrows : ∀ θ, cnt (fixedRows μ) θ = cnt (betaX μ.E) θ + cnt (privX μ) (θ - r) := fun θ => by
    unfold fixedRows; rw [cnt_union hd1, cnt_shift]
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
  have hcols : ∀ θ, cnt (fixedCols μ s n) θ = cnt ((betaY μ.E).erase n) θ +
      (if θ ≤ r + s then 1 else 0) + cnt (privY μ) (θ - r) := fun θ => by
    unfold fixedCols; rw [cnt_union hd2, cnt_shift, cnt_insert hrsY]
  have hcard : ∀ S : Finset ℤ, (∀ x ∈ S, 0 ≤ x) → cnt S 0 = S.card := fun S hS => by
    unfold cnt; congr 1; exact Finset.filter_true_of_mem hS
  refine ⟨?_, fun θ => ?_⟩
  · have hR : ∀ x ∈ fixedRows μ, 0 ≤ x := fun x hx => by
      rcases Finset.mem_union.mp hx with h | h
      · have := (hX x).mp h; omega
      · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp h
        have := (Finset.mem_filter.mp hy).2; omega
    have hC : ∀ x ∈ fixedCols μ s n, 0 ≤ x := fun x hx => by
      rcases Finset.mem_union.mp hx with h | h
      · rcases Finset.mem_insert.mp h with h | h
        · omega
        · have := (hY x).mp (Finset.mem_of_mem_erase h); omega
      · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp h
        have := (Finset.mem_filter.mp hy).2; omega
    rw [← hcard _ hR, ← hcard _ hC, hrows, hcols, ite_eq_left (by omega)]
    have := (hmain 0).2 le_rfl
    have := (hn0 0).2 le_rfl
    have := (hpriv (0 - r)).2 (by omega)
    omega
  · rw [hrows, hcols]
    have := (hmain θ).1
    have := (hn0 θ).1
    have := (hpriv (θ - r)).1
    omega

end Actual

end SkewRibbonRecognition
