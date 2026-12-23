-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/ActivationProofs9Flags.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/ActivationProofs9Flags.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/ActivationProofs9Flags.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.ActivationProofs9Vals
import SkewRibbonRecognition.Comparison.TwoCopyWords

/-!
# The row and column values of the mixed source are its flags

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:mixed-compound` (`app:physical`).  The
row values `mxRho` and the column values `mxColV` of the block matrix of the actual mixed source
`J = μ.E` are injective (`mxRho_inj`, `mxColV_inj`) and take exactly the values of the row and
column flags of `J` (`mxRho_range`, `mxColV_range`), so the block matrix is the Jacobi--Trudi matrix
of `J` after a reindexing of its rows and columns.

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open SkewGluing

variable {μ : MarkedInner} {s t : ℤ}

section Flags

variable (hl : μ.IsLegal) (hc : μ.case = .d) (hph : μ.HasPhases s t)
include hl hc hph

theorem mxRho_inj : Function.Injective (mxRho μ) := by
  obtain ⟨ht0, hts, hsv, hv1, hvr, hsp, -⟩ := mixedWords hl hc hph
  have sH := decList_strictAnti (mxHr μ) (rfl : (mxHr μ).card = _)
  have sB := decList_strictAnti (privRows μ) (rfl : (privRows μ).card = _)
  have sR := decList_strictAnti (markRows μ) (rfl : (markRows μ).card = _)
  have bH : ∀ i, (0 ≤ decList (mxHr μ) (mxHr μ).card i ∧ decList (mxHr μ) (mxHr μ).card i ≤ μ.width) ∧
      decList (mxHr μ) (mxHr μ).card i ≠ μ.width := fun i => by
    have := mxHr_subset hl hc hph (decList_mem _ rfl i)
    exact ⟨((mem_markRows hl hc hph).mp this.1).1, this.2⟩
  have bB : ∀ i, (μ.width : ℤ) < decList (privRows μ) (privRows μ).card i ∧
      decList (privRows μ) (privRows μ).card i < μ.period := fun i =>
    ((mem_privRows hl hc hph).mp (decList_mem _ rfl i)).1
  have bR : ∀ i, 0 ≤ decList (markRows μ) (markRows μ).card i ∧
      decList (markRows μ) (markRows μ).card i ≤ μ.width := fun i =>
    ((mem_markRows hl hc hph).mp (decList_mem _ rfl i)).1
  rintro (((i | m) | b) | ⟨⟩) (((i' | m') | b') | ⟨⟩) h
  all_goals simp only [mxRho, Sum.elim_inl, Sum.elim_inr] at h
  · rw [sH.injective (by omega : decList (mxHr μ) _ i = decList (mxHr μ) _ i')]
  · have := bH i; have := bB m'; omega
  · have := bH i; have := bR b'; omega
  · have := bH i; omega
  · have := bH i'; have := bB m; omega
  · rw [sB.injective h]
  · have := bB m; have := bR b'; omega
  · have := bB m; omega
  · have := bH i'; have := bR b; omega
  · have := bB m'; have := bR b; omega
  · rw [sR.injective h]
  · have := bR b; omega
  · have := bH i'; omega
  · have := bB m'; omega
  · have := bR b'; omega
  · rfl

theorem mxColV_inj : Function.Injective (mxColV μ s t) := by
  obtain ⟨ht0, hts, hsv, hv1, hvr, hsp, -⟩ := mixedWords hl hc hph
  have hCm := card_mxHc hl hc hph
  have hMc : (markCols μ t).card = (markRows μ).card := markCols_card hl hc hph
  have sH := decList_strictAnti (mxHc μ s t) hCm
  have sB := decList_strictAnti (privCols μ) (privCols_card hl)
  have sR := decList_strictAnti (markCols μ t) hMc
  have bH : ∀ i, (0 ≤ decList (mxHc μ s t) (mxHr μ).card i ∧
      decList (mxHc μ s t) (mxHr μ).card i ≤ μ.width) := fun i => by
    have := (mxHc_mem hl hc hph).mp (decList_mem _ hCm i)
    exact ((mem_mxYw hl hc hph).mp this.2.2).1
  have bB : ∀ i, (μ.width : ℤ) < decList (privCols μ) (privRows μ).card i ∧
      decList (privCols μ) (privRows μ).card i < μ.period := fun i =>
    ((mem_privCols hl hc hph).mp (decList_mem _ (privCols_card hl) i)).1
  have bR : ∀ i, (0 ≤ decList (markCols μ t) (markRows μ).card i ∧
      decList (markCols μ t) (markRows μ).card i ≤ μ.width) ∧
      decList (markCols μ t) (markRows μ).card i ≠ t := fun i => by
    have := (markCols_mem hl hc hph).mp (decList_mem _ hMc i)
    exact ⟨((mem_mxYw hl hc hph).mp this.2).1, this.1⟩
  rintro (((i | m) | b) | ⟨⟩) (((i' | m') | b') | ⟨⟩) h
  all_goals simp only [mxColV, Sum.elim_inl, Sum.elim_inr] at h
  · rw [sH.injective (by omega : decList (mxHc μ s t) _ i = decList (mxHc μ s t) _ i')]
  · have := bH i; have := bB m'; omega
  · have := bH i; have := bR b'; omega
  · have := bH i; omega
  · have := bH i'; have := bB m; omega
  · rw [sB.injective h]
  · have := bB m; have := bR b'; omega
  · have := bB m; omega
  · have := bH i'; have := bR b; omega
  · have := bB m'; have := bR b; omega
  · rw [sR.injective h]
  · have := bR b; omega
  · have := bH i'; omega
  · have := bB m'; omega
  · have := bR b'; omega
  · rfl

/-- The row values of the block matrix are the row flags of `J`. -/
theorem mxRho_range (k : ℤ) : (∃ x, mxRho μ x = k) ↔ k ∈ betaX μ.E := by
  obtain ⟨ht0, hts, hsv, hv1, hvr, hsp, -⟩ := mixedWords hl hc hph
  have hE := hl.1.1
  rw [mem_betaX_iff_Xw hE, hsp]
  constructor
  · rintro ⟨(((i | m) | b) | ⟨⟩), rfl⟩
    · have h := mxHr_subset hl hc hph (decList_mem (mxHr μ) (rfl : (mxHr μ).card = _) i)
      obtain ⟨⟨hb, hv'⟩, hx⟩ := ((mem_markRows hl hc hph).mp h.1)
      have hne := h.2
      simp only [mxRho, Sum.elim_inl]
      have := mixed_Xw_high hl hc hph (x := decList (mxHr μ) _ i) hb hv'
      have h0 : decList (mxHr μ) (mxHr μ).card i ≠ 0 := fun h0 => by
        rw [h0, Xw_zero] at hx; omega
      refine ⟨by omega, by omega, ?_⟩
      rw [this]; exact hx
    · have h := (mem_privRows hl hc hph).mp (decList_mem (privRows μ) (rfl : (privRows μ).card = _) m)
      simp only [mxRho, Sum.elim_inl, Sum.elim_inr]
      exact ⟨by omega, by omega, h.2⟩
    · have h := (mem_markRows hl hc hph).mp (decList_mem (markRows μ) (rfl : (markRows μ).card = _) b)
      simp only [mxRho, Sum.elim_inl, Sum.elim_inr]
      have h0 : decList (markRows μ) (markRows μ).card b ≠ 0 := fun h0 => by
        have := h.2; rw [h0, Xw_zero] at this; omega
      exact ⟨by omega, by omega, h.2⟩
    · simp only [mxRho, Sum.elim_inr]
      have := mixed_Xw_high hl hc hph (x := μ.width) (by omega) le_rfl
      rw [show μ.period + (μ.width : ℤ) = (span μ.E : ℤ) by omega,
        Xw_span (span_pos hE)] at this
      refine ⟨by omega, by omega, ?_⟩
      rw [show μ.period + (μ.width : ℤ) = (span μ.E : ℤ) by omega, Xw_span (span_pos hE)]
  · rintro ⟨h1, h2, h3⟩
    by_cases hk1 : k ≤ μ.width
    · have hm : k ∈ markRows μ := (mem_markRows hl hc hph).mpr ⟨⟨by omega, hk1⟩, h3⟩
      obtain ⟨b, hb⟩ := exists_decList (markRows μ) (rfl : (markRows μ).card = _) hm
      exact ⟨Sum.inl (Sum.inr b), by simpa [mxRho] using hb⟩
    by_cases hk2 : k < μ.period
    · have hm : k ∈ privRows μ := (mem_privRows hl hc hph).mpr ⟨⟨by omega, hk2⟩, h3⟩
      obtain ⟨m, hm'⟩ := exists_decList (privRows μ) (rfl : (privRows μ).card = _) hm
      exact ⟨Sum.inl (Sum.inl (Sum.inr m)), by simpa [mxRho] using hm'⟩
    · have hx := mixed_Xw_high hl hc hph (x := k - μ.period) (by omega) (by omega)
      rw [show μ.period + (k - μ.period) = k by ring] at hx
      have hm : k - μ.period ∈ markRows μ :=
        (mem_markRows hl hc hph).mpr ⟨⟨by omega, by omega⟩, by rw [← hx]; exact h3⟩
      by_cases hv : k - μ.period = μ.width
      · exact ⟨Sum.inr (), by simp only [mxRho, Sum.elim_inr]; omega⟩
      · obtain ⟨i, hi⟩ := exists_decList (mxHr μ) (rfl : (mxHr μ).card = _)
          (show k - μ.period ∈ mxHr μ from Finset.mem_erase.mpr ⟨hv, hm⟩)
        exact ⟨Sum.inl (Sum.inl (Sum.inl i)), by simp only [mxRho, Sum.elim_inl]; omega⟩

/-- The column values of the block matrix are the column flags of `J`. -/
theorem mxColV_range (k : ℤ) : (∃ x, mxColV μ s t x = k) ↔ k ∈ betaY μ.E := by
  obtain ⟨ht0, hts, hsv, hv1, hvr, hsp, -⟩ := mixedWords hl hc hph
  have hE := hl.1.1
  have hCm := card_mxHc hl hc hph
  have hMc : (markCols μ t).card = (markRows μ).card := markCols_card hl hc hph
  obtain ⟨hY1, hY2, hY3, hY4⟩ := mixed_slots hl hc hph
  rw [mem_betaY_iff_Yw hE, hsp]
  constructor
  · rintro ⟨(((i | m) | b) | ⟨⟩), rfl⟩
    · have h := (mxHc_mem hl hc hph).mp (decList_mem (mxHc μ s t) hCm i)
      obtain ⟨⟨hb, hx⟩, hy⟩ := (mem_mxYw hl hc hph).mp h.2.2
      simp only [mxColV, Sum.elim_inl]
      have := mixed_Yw_high hl hc hph (x := decList (mxHc μ s t) _ i) hb hx
      rw [if_neg (by tauto)] at this
      have hlt : decList (mxHc μ s t) (mxHr μ).card i < μ.width := by
        rcases hx.lt_or_eq with h' | h'
        · exact h'
        · exfalso
          rw [h', show μ.period + (μ.width : ℤ) = (span μ.E : ℤ) by omega,
            Yw_span (span_pos hE)] at this
          rw [h'] at hy
          omega
      refine ⟨by omega, by omega, ?_⟩
      rw [this]; exact hy
    · have h := (mem_privCols hl hc hph).mp (decList_mem (privCols μ) (privCols_card hl) m)
      simp only [mxColV, Sum.elim_inl, Sum.elim_inr]
      exact ⟨by omega, by omega, h.2⟩
    · have h := (markCols_mem hl hc hph).mp (decList_mem (markCols μ t) hMc b)
      obtain ⟨⟨hb, hx⟩, hy⟩ := (mem_mxYw hl hc hph).mp h.2
      simp only [mxColV, Sum.elim_inl, Sum.elim_inr]
      exact ⟨by omega, by omega, hy⟩
    · simp only [mxColV, Sum.elim_inr]
      exact ⟨by omega, by omega, hY2⟩
  · rintro ⟨h1, h2, h3⟩
    by_cases hk1 : k ≤ μ.width
    · by_cases hkt : k = t
      · exact ⟨Sum.inr (), by simp only [mxColV, Sum.elim_inr]; omega⟩
      · have hm : k ∈ markCols μ t :=
          (markCols_mem hl hc hph).mpr ⟨hkt, (mem_mxYw hl hc hph).mpr ⟨⟨h1, hk1⟩, h3⟩⟩
        obtain ⟨b, hb⟩ := exists_decList (markCols μ t) hMc hm
        exact ⟨Sum.inl (Sum.inr b), by simpa [mxColV] using hb⟩
    by_cases hk2 : k < μ.period
    · have hm : k ∈ privCols μ := (mem_privCols hl hc hph).mpr ⟨⟨by omega, hk2⟩, h3⟩
      obtain ⟨m, hm'⟩ := exists_decList (privCols μ) (privCols_card hl) hm
      exact ⟨Sum.inl (Sum.inl (Sum.inr m)), by simpa [mxColV] using hm'⟩
    · have hx := mixed_Yw_high hl hc hph (x := k - μ.period) (by omega) (by omega)
      rw [show μ.period + (k - μ.period) = k by ring] at hx
      have hne : ¬ (k - μ.period = s ∨ k - μ.period = t) := fun h' => by
        rw [if_pos h'] at hx; omega
      rw [if_neg hne] at hx
      have hm : k - μ.period ∈ mxHc μ s t := (mxHc_mem hl hc hph).mpr
        ⟨fun h' => hne (Or.inl h'), fun h' => hne (Or.inr h'),
          (mem_mxYw hl hc hph).mpr ⟨⟨by omega, by omega⟩, by rw [← hx]; exact h3⟩⟩
      obtain ⟨i, hi⟩ := exists_decList (mxHc μ s t) hCm hm
      exact ⟨Sum.inl (Sum.inl (Sum.inl i)), by simp only [mxColV, Sum.elim_inl]; omega⟩

end Flags

end SkewRibbonRecognition.Comparison
