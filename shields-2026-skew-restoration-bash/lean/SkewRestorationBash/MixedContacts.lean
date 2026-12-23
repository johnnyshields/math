/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import Mathlib.Data.Finset.Basic
import SkewRibbonPeriod.BetaHeights

/-!
# Literal mixed cap operations and contact charge

Formalizes the finite flag step in `rs:one-mixed-tail` and `subsec:two-mixed-tails-e51` of
`shields-2026-skew-restoration-bash.tex`. The upper inverse comparison supplies two flag
inclusions, and the actual paired cut rank separates the two mixed cap operations. The contact
calculation then uses the original weight identity. Neither step asserts legal mark geometry.
-/

namespace SkewRestorationBash

/-- The actual flag information from the upper inverse comparison on one directed cut.
The head and cap are square, and the initial cap has no column at zero. -/
structure MixedCapInclusions (headRows headCols capRows capCols : Finset ℤ) : Prop where
  rows_subset : capRows ⊆ headRows
  cols_erase_subset : headCols.erase 0 ⊆ capCols
  zero_notMem : 0 ∉ capCols
  col_nonneg : ∀ u ∈ capCols, 0 ≤ u
  head_square : headRows.card = headCols.card
  cap_square : capRows.card = capCols.card

/-- The deficient cap deletes the true column at zero and exactly one actual row. -/
structure MixedCapDeletes (headRows headCols capRows capCols : Finset ℤ) : Prop where
  zero_mem : 0 ∈ headCols
  cols_eq : capCols = headCols.erase 0
  row_erased : ∃ t ∈ headRows, capRows = headRows.erase t

/-- The rank-preserving cap keeps the rows and either replaces column zero by one absent
positive column or agrees with the head when that head already has no column zero. -/
structure MixedCapKeepsRows (headRows headCols capRows capCols : Finset ℤ) : Prop where
  rows_eq : capRows = headRows
  cols_eq : (0 ∉ headCols ∧ capCols = headCols) ∨
    (0 ∈ headCols ∧ ∃ u ∈ capCols, 0 < u ∧ u ∉ headCols ∧
      capCols = insert u (headCols.erase 0))

/-- A square cap can lose at most one flag in each list. -/
theorem MixedCapInclusions.card_bounds {headRows headCols capRows capCols : Finset ℤ}
    (h : MixedCapInclusions headRows headCols capRows capCols) :
    headRows.card ≤ capRows.card + 1 ∧ capRows.card ≤ headRows.card := by
  have hrows := Finset.card_le_card h.rows_subset
  have hcols := Finset.card_le_card h.cols_erase_subset
  have hhead := h.head_square
  have hcap := h.cap_square
  refine ⟨?_, hrows⟩
  by_cases hz : 0 ∈ headCols
  · rw [Finset.card_erase_of_mem hz] at hcols
    omega
  · rw [Finset.erase_eq_of_notMem hz] at hcols
    omega

private theorem exists_erase_eq_of_card_add_one {S T : Finset ℤ} (hsub : S ⊆ T)
    (hcard : S.card + 1 = T.card) : ∃ x ∈ T, S = T.erase x := by
  have hdiff : (T \ S).card = 1 := by
    rw [Finset.card_sdiff_of_subset hsub]
    omega
  obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hdiff
  have hmem : x ∈ T \ S := by simp [hx]
  have hxT := (Finset.mem_sdiff.mp hmem).1
  have hxS := (Finset.mem_sdiff.mp hmem).2
  refine ⟨x, hxT, Finset.eq_of_subset_of_card_le (Finset.subset_erase.mpr ⟨hsub, hxS⟩) ?_⟩
  rw [Finset.card_erase_of_mem hxT]
  omega

/-- Rank loss one forces both literal removals, including column zero in the head. -/
theorem MixedCapInclusions.deletes_of_card_add_one {headRows headCols capRows capCols : Finset ℤ}
    (h : MixedCapInclusions headRows headCols capRows capCols)
    (hrank : capRows.card + 1 = headRows.card) :
    MixedCapDeletes headRows headCols capRows capCols := by
  have hcols := Finset.card_le_card h.cols_erase_subset
  have hhead := h.head_square
  have hcap := h.cap_square
  have hz : 0 ∈ headCols := by
    by_contra hzero
    rw [Finset.erase_eq_of_notMem hzero] at hcols
    omega
  refine ⟨hz, (Finset.eq_of_subset_of_card_le h.cols_erase_subset ?_).symm,
    exists_erase_eq_of_card_add_one h.rows_subset hrank⟩
  rw [Finset.card_erase_of_mem hz]
  omega

/-- Equal cut ranks force the literal col-zero replacement or the exact identity. -/
theorem MixedCapInclusions.keeps_rows_of_card_eq {headRows headCols capRows capCols : Finset ℤ}
    (h : MixedCapInclusions headRows headCols capRows capCols)
    (hrank : capRows.card = headRows.card) :
    MixedCapKeepsRows headRows headCols capRows capCols := by
  have hcols := h.cols_erase_subset
  have hhead := h.head_square
  have hcap := h.cap_square
  refine ⟨Finset.eq_of_subset_of_card_le h.rows_subset hrank.ge, ?_⟩
  by_cases hz : 0 ∈ headCols
  · have hcard : (headCols.erase 0).card + 1 = capCols.card := by
      have hpos := Finset.card_pos.mpr ⟨0, hz⟩
      rw [Finset.card_erase_of_mem hz]
      omega
    obtain ⟨u, hu, hrest⟩ := exists_erase_eq_of_card_add_one hcols hcard
    have hu0 : u ≠ 0 := fun hu0 => h.zero_notMem (hu0 ▸ hu)
    have huhead : u ∉ headCols := by
      intro humem
      have huErase : u ∈ headCols.erase 0 := Finset.mem_erase.mpr ⟨hu0, humem⟩
      rw [hrest] at huErase
      exact (Finset.mem_erase.mp huErase).1 rfl
    refine Or.inr ⟨hz, u, hu, lt_of_le_of_ne (h.col_nonneg u hu) (Ne.symm hu0), huhead, ?_⟩
    rw [hrest, Finset.insert_erase hu]
  · rw [Finset.erase_eq_of_notMem hz] at hcols
    exact Or.inl ⟨hz, (Finset.eq_of_subset_of_card_le hcols (by omega)).symm⟩

/-- The paired cut rank distinguishes the deficient read from the rank-preserving read
(`rs:one-mixed-tail`, `subsec:two-mixed-tails-e51`). The rank budget is an integer identity,
so a pair of empty heads cannot satisfy it via truncated natural subtraction. -/
theorem mixed_cap_rank_split
    {X₁ Y₁ I₁ C₁ X₂ Y₂ I₂ C₂ : Finset ℤ} {r : ℕ}
    (h₁ : MixedCapInclusions X₁ Y₁ I₁ C₁) (h₂ : MixedCapInclusions X₂ Y₂ I₂ C₂)
    (hr₁ : X₁.card = r) (hr₂ : X₂.card = r)
    (htotal : (I₁.card : ℤ) + I₂.card = 2 * (r : ℤ) - 1) :
    (I₁.card + 1 = r ∧ I₂.card = r ∧ MixedCapDeletes X₁ Y₁ I₁ C₁ ∧
      MixedCapKeepsRows X₂ Y₂ I₂ C₂) ∨
    (I₂.card + 1 = r ∧ I₁.card = r ∧ MixedCapDeletes X₂ Y₂ I₂ C₂ ∧
      MixedCapKeepsRows X₁ Y₁ I₁ C₁) := by
  obtain ⟨hl₁, hu₁⟩ := h₁.card_bounds
  obtain ⟨hl₂, hu₂⟩ := h₂.card_bounds
  by_cases hfull : I₁.card = r
  · have hdef : I₂.card + 1 = r := by omega
    exact Or.inr ⟨hdef, hfull, h₂.deletes_of_card_add_one (hdef.trans hr₂.symm),
      h₁.keeps_rows_of_card_eq (hfull.trans hr₁.symm)⟩
  · have hdef : I₁.card + 1 = r := by omega
    have hfull₂ : I₂.card = r := by omega
    exact Or.inl ⟨hdef, hfull₂, h₁.deletes_of_card_add_one (hdef.trans hr₁.symm),
      h₂.keeps_rows_of_card_eq (hfull₂.trans hr₂.symm)⟩

/-- Reflecting the other cap's columns reads the actual terminal row move in the deficient
frame. In the identity case the terminal row is absent and the restoring slot is `w`. -/
theorem mixed_terminal_contact {X oppRows oppCols oppCapRows oppCapCols : Finset ℤ} {w : ℤ}
    (hw : 0 ≤ w) (hcap : MixedCapKeepsRows oppRows oppCols oppCapRows oppCapCols)
    (hreflect : ∀ i, i ∈ X ↔ w - i ∈ oppCols)
    (hbound : ∀ u ∈ oppCapCols, u ≤ w) :
    ∃ s, 0 ≤ s ∧ s ≤ w ∧ s ∉ X ∧
      ((s = w ∧ w ∉ X ∧ ∀ i, i ∈ X ↔ w - i ∈ oppCapCols) ∨
       (s < w ∧ w ∈ X ∧ ∀ i, i ∈ insert s (X.erase w) ↔ w - i ∈ oppCapCols)) := by
  rcases hcap.cols_eq with ⟨hz, heq⟩ | ⟨hz, u, hu, huPos, huAbsent, heq⟩
  · have hwAbsent : w ∉ X := fun h => hz (by simpa using (hreflect w).mp h)
    refine ⟨w, hw, le_rfl, hwAbsent, Or.inl ⟨rfl, hwAbsent, fun i => ?_⟩⟩
    rw [heq]
    exact hreflect i
  · have hwMem : w ∈ X := (hreflect w).mpr (by simpa using hz)
    have huAbsent' : w - u ∉ X := fun h => huAbsent (by simpa using (hreflect (w - u)).mp h)
    refine ⟨w - u, sub_nonneg.mpr (hbound u hu), by omega, huAbsent',
      Or.inr ⟨by omega, hwMem, fun i => ?_⟩⟩
    simp only [heq, Finset.mem_insert, Finset.mem_erase]
    have hinsert : i = w - u ↔ w - i = u := by omega
    have herase : i ≠ w ↔ w - i ≠ 0 := by omega
    rw [hinsert, herase, hreflect i]

/-- Erasing one actual row and inserting an absent row to its right raises the diagonal
charge by exactly one on the half-open interval between the two flags. -/
theorem height_insert_erase_row {X Y : Finset ℤ} {t s : ℤ}
    (ht : t ∈ X) (hs : s ∉ X) (hts : t < s) (k : ℤ) :
    SkewRibbonPeriod.height (insert s (X.erase t)) Y k =
      SkewRibbonPeriod.height X Y k + (if t ≤ k ∧ k < s then 1 else 0) := by
  unfold SkewRibbonPeriod.height
  rw [Finset.filter_insert, Finset.filter_erase]
  have hsAbsent : s ∉ (X.filter (· ≤ k)).erase t := by
    intro hm
    exact hs (Finset.mem_filter.mp (Finset.mem_of_mem_erase hm)).1
  by_cases hsk : s ≤ k
  · have htk := hts.le.trans hsk
    have hm : t ∈ X.filter (· ≤ k) := Finset.mem_filter.mpr ⟨ht, htk⟩
    rw [ite_eq_left hsk, Finset.card_insert_of_notMem hsAbsent, Finset.card_erase_of_mem hm,
      ite_eq_right (fun h => (not_lt_of_ge hsk) h.2)]
    have hpos := Finset.card_pos.mpr ⟨t, hm⟩
    omega
  · by_cases htk : t ≤ k
    · have hm : t ∈ X.filter (· ≤ k) := Finset.mem_filter.mpr ⟨ht, htk⟩
      rw [ite_eq_right hsk, Finset.card_erase_of_mem hm, ite_eq_left ⟨htk, lt_of_not_ge hsk⟩]
      have hpos := Finset.card_pos.mpr ⟨t, hm⟩
      omega
    · have hm : t ∉ X.filter (· ≤ k) := fun h => htk (Finset.mem_filter.mp h).2
      rw [ite_eq_right hsk, Finset.erase_eq_of_notMem hm, ite_eq_right (fun h => htk h.1), add_zero]

/-- The source weight identity orders the actual mixed contact slots. The restored row
flags remain square with the unchanged columns and have the stated charge increase. -/
theorem mixed_contact_charge {X Y : Finset ℤ} {w t s t' s' : ℤ}
    (hsquare : X.card = Y.card) (ht' : t' ∈ X) (hs' : s' ∉ X)
    (hrow : ∀ i ∈ X, 0 ≤ i ∧ i ≤ w) (hterminal : s' ≤ w) (hsource : t < s)
    (hweight : t' + w - s' = t + w - s) :
    0 ≤ t' ∧ t' < s' ∧ s' ≤ w ∧ (insert s' (X.erase t')).card = Y.card ∧
      ∀ k, SkewRibbonPeriod.height (insert s' (X.erase t')) Y k =
        SkewRibbonPeriod.height X Y k + (if t' ≤ k ∧ k < s' then 1 else 0) := by
  have horder : t' < s' := by omega
  refine ⟨(hrow t' ht').1, horder, hterminal, ?_, height_insert_erase_row ht' hs' horder⟩
  rw [Finset.card_insert_of_notMem (fun h => hs' (Finset.mem_of_mem_erase h)),
    Finset.card_erase_of_mem ht']
  have hpos := Finset.card_pos.mpr ⟨t', ht'⟩
  omega

end SkewRestorationBash
