-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/RowRecordOrdinary.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/RowRecordOrdinary.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/RowRecordOrdinary.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.RowRecordFlags
import SkewRibbonRecognition.Cofaces.TwoCopyActual

/-!
# The flag facts of an ordinary finer

Formalizes `shields-2026-skew-ribbon-recognition.tex`, section "Finite comparisons on actual
composition charts" (`sec:comparison`, `ph:ordinary-flags`): for a legal ordinary case-(a) finer of
period `r`, width `v` and phases `(s, t)`, the row flag `X = betaX μ.E` and column flag
`Y = betaY μ.E` of `J = μ.E` satisfy the flag hypotheses of `leftRecord_private_of_flags` with the
mark row set `W = (X ∩ (0, v]) ∪ {s}`:

* `ordinary_row_flag`: `X` is positive, misses `r` and `s`, every row above `r` is `r + w` with
  `w ∈ W`, and `r + w ∈ X` for `w ∈ W`.
* `ordinary_col_flag`: a column `y ≠ t` of `Y` in `[0, v]` shifts to the column `r + y`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewRibbonRecognition.Comparison

variable {μ : MarkedInner} {s t : ℤ}

/-- The mark row set `W = (X ∩ (0, v]) ∪ {s}` of an ordinary finer. -/
noncomputable def ordMarkRows (μ : MarkedInner) (s : ℤ) : Finset ℤ :=
  insert s ((betaX μ.E).filter fun x => x ≤ (μ.width : ℤ))

theorem mem_ordMarkRows {w : ℤ} :
    w ∈ ordMarkRows μ s ↔ w = s ∨ (w ∈ betaX μ.E ∧ w ≤ (μ.width : ℤ)) := by
  simp [ordMarkRows, Finset.mem_insert, Finset.mem_filter]

section Flags

variable (hμ : μ.IsLegal) (hW : μ.W.Nonempty) (hca : μ.case = .a) (hph : μ.IsPhases s t)
include hμ hW hca hph

theorem ordinary_row_flag :
    (∀ x ∈ betaX μ.E, 0 < x) ∧ ((μ.period : ℤ) ∉ betaX μ.E) ∧ s ∉ betaX μ.E ∧
      (∀ x ∈ betaX μ.E, μ.period < x → ∃ w ∈ ordMarkRows μ s, x = μ.period + w) ∧
      (∀ w ∈ ordMarkRows μ s, μ.period + w ∈ betaX μ.E) := by
  have hJ := (show μ.IsLegalNonempty from ⟨hμ, hW⟩).isConnectedSkew_E
  obtain ⟨hs1, hsv, ht0, htv, hv1, hvr, hsp, hXr, hcopy, hXs, hXN, -⟩ := ordWords hμ hW hca hph
  have hXw := ordXw_width hμ hW hca hph
  have mem : ∀ x : ℤ, x ∈ betaX μ.E ↔ 1 ≤ x ∧ x ≤ μ.period + μ.width ∧ Xw μ.E x = 1 := fun x => by
    rw [mem_betaX_iff_Xw hJ, show ((span μ.E : ℕ) : ℤ) = μ.period + μ.width from hsp]
  refine ⟨fun x hx => betaX_pos hx, fun h => ?_, fun h => ?_, ?_, ?_⟩
  · have := ((mem _).1 h).2.2; omega
  · have := ((mem _).1 h).2.2; omega
  · intro x hx hrx
    obtain ⟨-, hxN, hx1⟩ := (mem x).1 hx
    by_cases hxv : x = μ.period + μ.width
    · refine ⟨μ.width, ?_, by omega⟩
      rw [mem_ordMarkRows]
      by_cases hsv' : s < μ.width
      · right
        exact ⟨(mem _).2 ⟨hv1, by omega, by rw [hXw, ite_eq_left hsv']⟩, le_rfl⟩
      · left; omega
    · have hb : x - μ.period < μ.width := by omega
      refine ⟨x - μ.period, ?_, by ring⟩
      rw [mem_ordMarkRows]
      have := hcopy (x - μ.period) (by omega) hb
      rw [show (μ.period + (x - μ.period)) = x by ring] at this
      by_cases hbs : x - μ.period = s
      · left; exact hbs
      · right
        refine ⟨(mem _).2 ⟨by omega, by omega, ?_⟩, by omega⟩
        rw [ite_eq_right hbs] at this; omega
  · intro w hw
    rw [mem]
    rcases mem_ordMarkRows.1 hw with rfl | ⟨hwX, hwv⟩
    · refine ⟨by omega, by omega, ?_⟩
      rcases eq_or_lt_of_le hsv with h | h
      · rw [h]; exact hXN
      · have := hcopy w hs1 h
        rw [ite_eq_left rfl, hXs] at this; omega
    · obtain ⟨hw1, hwN, hw1'⟩ := (mem w).1 hwX
      refine ⟨by omega, by omega, ?_⟩
      rcases eq_or_lt_of_le hwv with h | h
      · rw [h]; exact hXN
      · have := hcopy w hw1 h
        have hws : w ≠ s := fun h' => by
          have hh : s ∈ betaX μ.E := h' ▸ hwX
          have := ((mem _).1 hh).2.2; omega
        rw [ite_eq_right hws] at this; omega

theorem ordinary_col_flag :
    ∀ y ∈ betaY μ.E, 0 ≤ y → y < μ.period → y ≤ μ.width → y ≠ t → μ.period + y ∈ betaY μ.E := by
  have hJ := (show μ.IsLegalNonempty from ⟨hμ, hW⟩).isConnectedSkew_E
  obtain ⟨hs1, hsv, ht0, htv, hv1, hvr, hsp, hXr, hcopy, hXs, hXN, hYr, hcopyY, hYt, hYv, -⟩ :=
    ordWords hμ hW hca hph
  have mem : ∀ y : ℤ, y ∈ betaY μ.E ↔ 0 ≤ y ∧ y < μ.period + μ.width ∧ Yw μ.E y = 1 := fun y => by
    rw [mem_betaY_iff_Yw hJ, show ((span μ.E : ℕ) : ℤ) = μ.period + μ.width from hsp]
  intro y hy hy0 hyr hyv hyt
  obtain ⟨-, -, hy1⟩ := (mem y).1 hy
  have hyv' : y < μ.width := by
    rcases eq_or_lt_of_le hyv with h | h
    · rw [h, hYv] at hy1; omega
    · exact h
  rw [mem]
  refine ⟨by omega, by omega, ?_⟩
  rcases eq_or_lt_of_le hy0 with h0 | h0
  · subst h0
    have ht' : 0 < t := lt_of_le_of_ne ht0 hyt
    rw [add_zero, hYr, ite_eq_left ht']
  · have := hcopyY y h0 hyv'
    rw [ite_eq_right hyt] at this; omega

/-- The private rows and private columns of an ordinary finer are equinumerous. -/
theorem ordinary_private_count :
    ((betaX μ.E).filter fun x => (μ.width : ℤ) < x ∧ x < μ.period).card =
      ((betaY μ.E).filter fun y => (μ.width : ℤ) < y ∧ y < μ.period).card := by
  have hJ := (show μ.IsLegalNonempty from ⟨hμ, hW⟩).isConnectedSkew_E
  obtain ⟨hs1, hsv, ht0, htv, hv1, hvr, hsp, hXr, hcopy, hXs, hXN, hYr, hcopyY, hYt, hYv, hh1,
    hh2, -⟩ := ordWords hμ hW hca hph
  have hspan : ((span μ.E : ℕ) : ℤ) = μ.period + μ.width := hsp
  have hsub := hwd_sub μ.E (k₁ := μ.width) (k₂ := μ.period - 1) (by omega) (by omega)
  rw [hh1, hh2, sub_self, Finset.sum_sub_distrib] at hsub
  have hXb : ∀ i ∈ Finset.Icc ((μ.width : ℤ) + 1) (μ.period - 1),
      Xw μ.E i = if i ∈ betaX μ.E then 1 else 0 := fun i hi => by
    rw [Finset.mem_Icc] at hi
    have hmem := mem_betaX_iff_Xw hJ i
    rw [hspan] at hmem
    rcases Xw_bit hJ (k := i) (by omega) (by rw [hspan]; omega) with h | h
    · rw [h]; exact (if_neg fun hh => by have := (hmem.1 hh).2.2; omega).symm
    · rw [h]; exact (if_pos (hmem.2 ⟨by omega, by omega, h⟩)).symm
  have hYb : ∀ i ∈ Finset.Icc ((μ.width : ℤ) + 1) (μ.period - 1),
      Yw μ.E i = if i ∈ betaY μ.E then 1 else 0 := fun i hi => by
    rw [Finset.mem_Icc] at hi
    have hmem := mem_betaY_iff_Yw hJ i
    rw [hspan] at hmem
    rcases Yw_bit hJ (k := i) (by omega) (by rw [hspan]; omega) with h | h
    · rw [h]; exact (if_neg fun hh => by have := (hmem.1 hh).2.2; omega).symm
    · rw [h]; exact (if_pos (hmem.2 ⟨by omega, by omega, h⟩)).symm
  rw [Finset.sum_congr rfl hXb, Finset.sum_congr rfl hYb, Finset.sum_boole, Finset.sum_boole] at hsub
  have e1 : (Finset.Icc ((μ.width : ℤ) + 1) (μ.period - 1)).filter (· ∈ betaX μ.E) =
      (betaX μ.E).filter fun x => (μ.width : ℤ) < x ∧ x < μ.period := by
    ext x; simp only [Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨a, b⟩, c⟩; exact ⟨c, by omega, by omega⟩
    · rintro ⟨c, a, b⟩; exact ⟨⟨by omega, by omega⟩, c⟩
  have e2 : (Finset.Icc ((μ.width : ℤ) + 1) (μ.period - 1)).filter (· ∈ betaY μ.E) =
      (betaY μ.E).filter fun x => (μ.width : ℤ) < x ∧ x < μ.period := by
    ext x; simp only [Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨a, b⟩, c⟩; exact ⟨c, by omega, by omega⟩
    · rintro ⟨c, a, b⟩; exact ⟨⟨by omega, by omega⟩, c⟩
  rw [e1, e2] at hsub
  exact_mod_cast (sub_eq_zero.mp hsub.symm).symm

end Flags

end SkewRibbonRecognition

namespace SkewRibbonRecognition.Comparison

/-- The increasing listing of a finite set of integers is injective. -/
theorem listOf_injective (S : Finset ℤ) {k : ℕ} (h : S.card = k) :
    Function.Injective (listOf S k) := by
  unfold listOf
  rw [dif_pos h]
  exact (S.orderEmbOfFin h).injective

/-- The values of the increasing listing of `S` are exactly the members of `S`. -/
theorem mem_image_listOf (S : Finset ℤ) {k : ℕ} (h : S.card = k) (x : ℤ) :
    x ∈ Finset.univ.image (listOf S k) ↔ x ∈ S := by
  unfold listOf
  rw [dif_pos h]
  constructor
  · intro hx
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
    exact Finset.orderEmbOfFin_mem _ _ _
  · intro hx
    have : x ∈ Set.range (S.orderEmbOfFin h) := by
      rw [Finset.range_orderEmbOfFin]; exact hx
    obtain ⟨i, rfl⟩ := this
    exact Finset.mem_image.2 ⟨i, Finset.mem_univ _, rfl⟩

end SkewRibbonRecognition.Comparison
