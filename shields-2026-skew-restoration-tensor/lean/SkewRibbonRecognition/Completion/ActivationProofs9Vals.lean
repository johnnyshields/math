-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/ActivationProofs9Vals.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/ActivationProofs9Vals.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/ActivationProofs9Vals.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.ActivationProofs9Counts
import SkewRibbonRecognition.Completion.ActivationProofs6Vals
import SkewRibbonRecognition.Cofaces.TwoCopyActual

/-!
# The value data of the actual mixed source

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:mixed-compound` (`app:physical`).  For a
legal mixed (d) mark `μ` of period `r`, width `v` and phases `(t, s)`, the source `J = μ.E` has the
rows `X_W ∪ B ∪ (r + X_W)` and the columns `Y_W ∪ C ∪ (r + (Y_W \ {s, t}))`.  The index types of
`MxVals` are the decreasing enumerations of

* `γ`: the high mark block, rows `r + (X_W \ {v})`, columns `r + (Y_W \ {s, t})`;
* `κ`: the private block, rows `B = X_J ∩ (v, r)`, columns `C = Y_J ∩ (v, r)`;
* `β`: the low mark block, rows `X_W`, columns `Y_W \ {t}`,

with the port row `r + v` and the port column `t`.  `mxRho` and `mxColV` are the row and column
values, `mxVals_exists` produces the equivalences `up` and `cm` and the four value conditions of
`MxVals`, and `mxBlocks_ne_zero` collects the nonvanishing of the three diagonal blocks.

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open SkewGluing

variable {μ : MarkedInner} {s t : ℤ}

/-- The index type of the high mark block. -/
abbrev mxG (μ : MarkedInner) : Type := Fin (mxHr μ).card

/-- The index type of the private block. -/
abbrev mxK (μ : MarkedInner) : Type := Fin (privRows μ).card

/-- The index type of the low mark block. -/
abbrev mxB (μ : MarkedInner) : Type := Fin (markRows μ).card

/-- The row values of the source matrix, in the block order `((γ, κ), β), port`. -/
noncomputable def mxRho (μ : MarkedInner) : MxI (mxG μ) (mxK μ) (mxB μ) → ℤ :=
  Sum.elim
    (Sum.elim
      (Sum.elim (fun i => μ.period + decList (mxHr μ) (mxHr μ).card i)
        fun m => decList (privRows μ) (privRows μ).card m)
      fun b => decList (markRows μ) (markRows μ).card b)
    fun _ => μ.period + μ.width

/-- The column values of the source matrix. -/
noncomputable def mxColV (μ : MarkedInner) (s t : ℤ) : MxI (mxG μ) (mxK μ) (mxB μ) → ℤ :=
  Sum.elim
    (Sum.elim
      (Sum.elim (fun i => μ.period + decList (mxHc μ s t) (mxHr μ).card i)
        fun m => decList (privCols μ) (privRows μ).card m)
      fun b => decList (markCols μ t) (markRows μ).card b)
    fun _ => t

section Vals

variable (hl : μ.IsLegal) (hc : μ.case = .d) (hph : μ.HasPhases s t)
include hl hc hph

theorem mxHr_subset {x : ℤ} (hx : x ∈ mxHr μ) : x ∈ markRows μ ∧ x ≠ μ.width := by
  simp only [mxHr, Finset.mem_erase] at hx
  exact ⟨hx.2, hx.1⟩

theorem mxHc_mem {y : ℤ} :
    y ∈ mxHc μ s t ↔ y ≠ s ∧ y ≠ t ∧ y ∈ mxYw μ := by
  simp only [mxHc, Finset.mem_erase]

theorem markCols_mem {y : ℤ} : y ∈ markCols μ t ↔ y ≠ t ∧ y ∈ mxYw μ := by
  rw [markCols_eq, Finset.mem_erase]

/-- **The value conditions of `MxVals` on the actual source.** -/
theorem mxVals_exists {F : Type*} [Field F] (hh : ℤ → F) (hneg : ∀ n, n < 0 → hh n = 0) :
    ∃ (up : mxB μ ≃ mxG μ ⊕ Unit) (cm : mxG μ ⊕ Unit ≃ mxB μ),
      MxVals hh up cm μ.period (mxRho μ) (mxColV μ s t) := by
  classical
  obtain ⟨ht0, hts, hsv, hv1, hvr, hsp, -⟩ := mixedWords hl hc hph
  have hCm := card_mxHc hl hc hph
  have hMc : (markCols μ t).card = (markRows μ).card := markCols_card hl hc hph
  have hHr := card_mxHr hl hc hph
  have sH := decList_strictAnti (mxHr μ) (rfl : (mxHr μ).card = _)
  have sHc := decList_strictAnti (mxHc μ s t) hCm
  have sR := decList_strictAnti (markRows μ) (rfl : (markRows μ).card = _)
  have sMc := decList_strictAnti (markCols μ t) hMc
  have sB := decList_strictAnti (privRows μ) (rfl : (privRows μ).card = _)
  have sC := decList_strictAnti (privCols μ) (privCols_card hl)
  -- the equivalence `up`
  obtain ⟨e1, he1⟩ := exists_equiv_of_values
    (ι := mxG μ ⊕ Unit) (M := (markRows μ).card)
    (Sum.elim (decList (mxHr μ) (mxHr μ).card) fun _ => (μ.width : ℤ))
    (decList (markRows μ) (markRows μ).card)
    (Function.Injective.sumElim sH.injective (fun a b _ => Subsingleton.elim a b) (by
      intro i _ h
      have := decList_mem (mxHr μ) (rfl : (mxHr μ).card = _) i
      exact (mxHr_subset hl hc hph this).2 h))
    sR.injective (by
      intro x
      constructor
      · rintro ⟨y, rfl⟩
        rcases y with i | ⟨⟩
        · exact exists_decList _ rfl ((mxHr_subset hl hc hph (decList_mem _ rfl i)).1)
        · exact exists_decList _ rfl (v_mem hl hc hph)
      · rintro ⟨i, rfl⟩
        have hm := decList_mem (markRows μ) (rfl : (markRows μ).card = _) i
        by_cases hx : decList (markRows μ) (markRows μ).card i = μ.width
        · exact ⟨Sum.inr (), by simp [hx]⟩
        · obtain ⟨j, hj⟩ := exists_decList (mxHr μ) (rfl : (mxHr μ).card = _)
            (show decList (markRows μ) (markRows μ).card i ∈ mxHr μ from
              Finset.mem_erase.mpr ⟨hx, hm⟩)
          exact ⟨Sum.inl j, by simpa using hj⟩)
  -- the equivalence `cm`
  obtain ⟨e2, he2⟩ := exists_equiv_of_values
    (ι := mxG μ ⊕ Unit) (M := (markRows μ).card)
    (Sum.elim (decList (mxHc μ s t) (mxHr μ).card) fun _ => s)
    (decList (markCols μ t) (markRows μ).card)
    (Function.Injective.sumElim sHc.injective (fun a b _ => Subsingleton.elim a b) (by
      intro i _ h
      have := decList_mem (mxHc μ s t) hCm i
      exact ((mxHc_mem hl hc hph).mp this).1 h))
    sMc.injective (by
      intro x
      constructor
      · rintro ⟨y, rfl⟩
        rcases y with i | ⟨⟩
        · have := (mxHc_mem hl hc hph).mp (decList_mem _ hCm i)
          exact exists_decList _ hMc ((markCols_mem hl hc hph).mpr ⟨this.2.1, this.2.2⟩)
        · exact exists_decList _ hMc ((markCols_mem hl hc hph).mpr
            ⟨show s ≠ t by omega, s_mem hl hc hph⟩)
      · rintro ⟨i, rfl⟩
        have hm := (markCols_mem hl hc hph).mp (decList_mem (markCols μ t) hMc i)
        by_cases hx : decList (markCols μ t) (markRows μ).card i = s
        · exact ⟨Sum.inr (), by simp [hx]⟩
        · obtain ⟨j, hj⟩ := exists_decList (mxHc μ s t) hCm
            ((mxHc_mem hl hc hph).mpr ⟨hx, hm.1, hm.2⟩)
          exact ⟨Sum.inl j, by simpa using hj⟩)
  refine ⟨e1.symm, e2, ?_⟩
  refine ⟨hneg, fun b => ?_, fun g => ?_, fun m g => ?_, fun b y => ?_⟩
  · -- row_up
    have h1 : decList (markRows μ) (markRows μ).card b =
        Sum.elim (decList (mxHr μ) (mxHr μ).card) (fun _ => (μ.width : ℤ)) (e1.symm b) := by
      have := he1 (e1.symm b)
      rwa [Equiv.apply_symm_apply] at this
    obtain ⟨y, hy⟩ : ∃ y, e1.symm b = y := ⟨_, rfl⟩
    simp only [mxRow]
    rw [hy] at h1 ⊢
    rcases y with i | ⟨⟩
    · simp only [mxRow, mxRho, Sum.elim_inl, Sum.elim_inr] at h1 ⊢
      rw [h1]
    · simp only [mxRow, mxRho, Sum.elim_inl, Sum.elim_inr] at h1 ⊢
      rw [h1]
  · -- col_cm
    have h1 := he2 (Sum.inl g)
    simp only [mxColV, Sum.elim_inl, Sum.elim_inr] at h1 ⊢
    rw [h1]
  · -- kg_lt
    simp only [mxRho, mxColV, Sum.elim_inl, Sum.elim_inr]
    have := (mem_privRows hl hc hph).mp (decList_mem (privRows μ) (rfl : (privRows μ).card = _) m)
    have h2 := (mxHc_mem hl hc hph).mp (decList_mem (mxHc μ s t) hCm g)
    have := (mem_mxYw hl hc hph).mp h2.2.2
    omega
  · -- bl_lt
    have hb := (mem_markRows hl hc hph).mp (decList_mem (markRows μ) (rfl : (markRows μ).card = _) b)
    rcases y with i | m
    · simp only [mxRho, mxColV, Sum.elim_inl, Sum.elim_inr]
      have h2 := (mxHc_mem hl hc hph).mp (decList_mem (mxHc μ s t) hCm i)
      have := (mem_mxYw hl hc hph).mp h2.2.2
      omega
    · simp only [mxRho, mxColV, Sum.elim_inl, Sum.elim_inr]
      have := (mem_privCols hl hc hph).mp
        (decList_mem (privCols μ) (privCols_card hl) m)
      omega

open Matrix SkewCoframeRigidity.Coframe Endpoints in
/-- **The three diagonal blocks are invertible.**  The mark block `H`, the private block `N` and
the low block `G_t` of the actual source over the fraction field of `Λ`. -/
theorem mxBlocks_ne_zero :
    (mxHp (mxValMat (letterOf fracLetters) (mxRho μ) (mxColV μ s t))).det ≠ 0 ∧
      (mxNn (mxValMat (letterOf fracLetters) (mxRho μ) (mxColV μ s t))).det ≠ 0 ∧
      (mxGt (mxValMat (letterOf fracLetters) (mxRho μ) (mxColV μ s t))).det ≠ 0 := by
  have hCm := card_mxHc hl hc hph
  have hMc : (markCols μ t).card = (markRows μ).card := markCols_card hl hc hph
  have hPc := privCols_card hl
  refine ⟨?_, ?_, ?_⟩
  · have e : mxHp (mxValMat (letterOf fracLetters) (mxRho μ) (mxColV μ s t)) =
        Matrix.of fun i j => letterOf fracLetters
          (decList (mxHr μ) (mxHr μ).card i - decList (mxHc μ s t) (mxHr μ).card j) := by
      ext i j
      simp only [mxHp, mxValMat, mxRho, mxColV, Matrix.of_apply, Sum.elim_inl]
      congr 1; ring
    rw [e]
    refine det_letterMatrix_ne_zero (decList_strictAnti _ rfl) (decList_strictAnti _ hCm) fun i => ?_
    rw [decList_eq _ rfl, decList_eq _ hCm]
    exact decEnum_le_of_count rfl hCm (count_mxHc_le hl hc hph) i
  · have e : mxNn (mxValMat (letterOf fracLetters) (mxRho μ) (mxColV μ s t)) =
        Matrix.of fun i j => letterOf fracLetters
          (decList (privRows μ) (privRows μ).card i - decList (privCols μ) (privRows μ).card j) := by
      ext i j
      simp only [mxNn, mxValMat, mxRho, mxColV, Matrix.of_apply, Sum.elim_inl, Sum.elim_inr]
    rw [e]
    refine det_letterMatrix_ne_zero (decList_strictAnti _ rfl) (decList_strictAnti _ hPc) fun i => ?_
    rw [decList_eq _ rfl, decList_eq _ hPc]
    exact decEnum_le_of_count rfl hPc (count_privCols_le hl hc hph) i
  · have e : mxGt (mxValMat (letterOf fracLetters) (mxRho μ) (mxColV μ s t)) =
        Matrix.of fun i j => letterOf fracLetters
          (decList (markRows μ) (markRows μ).card i - decList (markCols μ t) (markRows μ).card j) := by
      ext i j
      simp only [mxGt, mxValMat, mxRho, mxColV, Matrix.of_apply, Sum.elim_inl, Sum.elim_inr]
    rw [e]
    refine det_letterMatrix_ne_zero (decList_strictAnti _ rfl) (decList_strictAnti _ hMc) fun i => ?_
    rw [decList_eq _ rfl, decList_eq _ hMc]
    exact decEnum_le_of_count rfl hMc (count_markCols_le hl hc hph) i

end Vals

end SkewRibbonRecognition.Comparison
