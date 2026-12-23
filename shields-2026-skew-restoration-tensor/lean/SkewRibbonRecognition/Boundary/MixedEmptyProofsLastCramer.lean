-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Boundary/MixedEmptyProofsLastCramer.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Boundary/MixedEmptyProofsLastCramer.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Boundary/MixedEmptyProofsLastCramer.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Boundary.MixedEmptyProofsStepConst
import SkewRibbonRecognition.Boundary.MixedEmptyProofsLastPivot

/-!
# The Cramer pivot at the phase zero

Formalizes `shields-2026-skew-ribbon-recognition.tex`, appendix "An empty upper over a mixed
inner" (`app:mixed-empty`, `rt:mixed-empty`), the paragraph "A cyclic translation with delay at
most two": its constant pivot has prefix height `H_J(a) - 1 ≥ 0` and is a nonzero weak
determinant.

* `cramer_pivot_ne_zero`: over the fraction field of `Λ` at the letters `h = hh`, for `t > 0`
  the square matrix with rows `B` (the fixed rows and the carrier row) and columns
  `(Y_J ∩ [0, r)) ∖ {0}` (the fixed columns with the phase zero replaced by `t_0`, and `s_0`)
  has nonzero determinant.

Sorry-free.
-/

namespace SkewRibbonRecognition

open PowerSeries Matrix Finset SkewGluing Comparison

section Cramer

variable {μ : MarkedInner} (hl : μ.IsLegal) (hc : μ.case = .d) {s t : ℤ}
  (hph : μ.HasPhases s t)
include hl hc hph

theorem zero_mem_nativeCols (ht : 0 < t) : (0 : ℤ) ∈ nativeCols μ t := by
  have hJ : IsConnectedSkew μ.E := hl.1.1
  obtain ⟨ht0, hts, hsv, hv1⟩ := mixed_phases hl hc hph
  obtain ⟨hr1, hspan⟩ := period_span hl
  have hnar := hl.2.2.1
  unfold MarkedInner.IsNarrow at hnar
  unfold nativeCols
  rw [Finset.mem_erase, Finset.mem_filter, mem_betaY_iff_Yw hJ]
  exact ⟨by omega, ⟨le_rfl, by omega, Yw_zero _⟩, by omega⟩

theorem cramer_pivot_ne_zero {q : ℕ} (bph cph : Fin q → ℤ) (hbi : Function.Injective bph)
    (hci : Function.Injective cph)
    (hbph : ∀ x, (∃ i, bph i = x) ↔ ((x ∈ markRows μ ∧ x ≠ μ.width) ∨ x ∈ privRows μ))
    (hcph : ∀ x, (∃ i, cph i = x) ↔ ((x ∈ markCols μ t ∧ x ≠ s) ∨ x ∈ privCols μ))
    (ht : 0 < t) (j0 : Fin q) (hj0 : cph j0 = 0) :
    (Matrix.of fun (i k : Fin q ⊕ Unit) => algebraMap Lambda (FractionRing Lambda)
      (hh (Sum.elim bph (fun _ => (μ.width : ℤ)) i -
        Sum.elim (fun j => if j = j0 then t else cph j) (fun _ => s) k))).det ≠ 0 := by
  classical
  have hJ : IsConnectedSkew μ.E := hl.1.1
  obtain ⟨ht0, hts, hsv, hv1⟩ := mixed_phases hl hc hph
  obtain ⟨hr1, hspan⟩ := period_span hl
  have hnar := hl.2.2.1
  unfold MarkedInner.IsNarrow at hnar
  have hv := width_mem_markRows hl hc hph
  have hsC : s ∈ markCols μ t := by
    have := (mixed_slots hl hc hph).1
    simp only [markCols, Finset.mem_erase, Finset.mem_filter, Finset.mem_Icc]
    exact ⟨by omega, ⟨by omega, hsv⟩, this⟩
  have htC : t ∉ markCols μ t := by simp [markCols]
  have hvnot : ∀ i, bph i ≠ μ.width := fun i h => by
    have := (hbph (bph i)).mp ⟨i, rfl⟩
    rcases this with ⟨-, h2⟩ | h2
    · exact h2 h
    · have := (privRows_bounds (μ := μ) _ h2).1; omega
  have hsnot : ∀ i, cph i ≠ s := fun i h => by
    have := (hcph (cph i)).mp ⟨i, rfl⟩
    rcases this with ⟨-, h2⟩ | h2
    · exact h2 h
    · have := (privCols_bounds (μ := μ) _ h2).1; omega
  have htnot : ∀ i, cph i ≠ t := fun i h => by
    have := (hcph (cph i)).mp ⟨i, rfl⟩
    rcases this with ⟨h2, -⟩ | h2
    · exact htC (h ▸ h2)
    · have := (privCols_bounds (μ := μ) _ h2).1; omega
  obtain ⟨hcardC, hcountN⟩ := native_counts hl hc hph
  have hRfull : ∀ y, y ∈ nativeRows μ ↔ (∃ i, bph i = y) ∨ y = μ.width := by
    intro y
    rw [nativeRows_iff hl hc hph, hbph]
    constructor
    · rintro (h | h)
      · by_cases hy : y = μ.width
        · exact Or.inr hy
        · exact Or.inl (Or.inl ⟨h, hy⟩)
      · exact Or.inl (Or.inr h)
    · rintro ((⟨h, -⟩ | h) | rfl)
      · exact Or.inl h
      · exact Or.inr h
      · exact Or.inl hv
  have hCG : ∀ y, y ∈ nativeCols μ t ↔ (∃ i, cph i = y) ∨ y = s := by
    intro y
    rw [nativeCols_iff hl hc hph, hcph]
    constructor
    · rintro (h | h)
      · by_cases hy : y = s
        · exact Or.inr hy
        · exact Or.inl (Or.inl ⟨h, hy⟩)
      · exact Or.inl (Or.inr h)
    · rintro ((⟨h, -⟩ | h) | rfl)
      · exact Or.inl h
      · exact Or.inr h
      · exact Or.inl hsC
  set Cset : Finset ℤ := ((betaY μ.E).filter (· < μ.period)).erase 0 with hCset
  have hts' : t ∈ (betaY μ.E).filter (· < μ.period) := by
    rw [Finset.mem_filter, mem_betaY_iff_Yw hJ]
    exact ⟨⟨ht0, by omega, (mixed_slots hl hc hph).2.1⟩, by omega⟩
  have hCmem : ∀ y, y ∈ Cset ↔ y = t ∨ (y ≠ 0 ∧ y ∈ nativeCols μ t) := by
    intro y
    simp only [hCset, nativeCols, Finset.mem_erase]
    constructor
    · rintro ⟨h0, h1⟩
      by_cases hy : y = t
      · exact Or.inl hy
      · exact Or.inr ⟨h0, hy, h1⟩
    · rintro (rfl | ⟨h0, -, h1⟩)
      · exact ⟨by omega, hts'⟩
      · exact ⟨h0, h1⟩
  refine det_labeled_ne_zero (Sum.elim bph (fun _ => (μ.width : ℤ)))
    (Sum.elim (fun j => if j = j0 then t else cph j) (fun _ => s)) ?_ ?_ (nativeRows μ) Cset ?_
    ?_ ?_
  · rintro (i | i) (j | j) hij
    · exact congrArg Sum.inl (hbi hij)
    · exact absurd hij (hvnot i)
    · exact absurd hij.symm (hvnot j)
    · rfl
  · have hne : ∀ j, j ≠ j0 → cph j ≠ 0 := fun j hj h => hj (hci (h.trans hj0.symm))
    rintro (i | i) (j | j) hij
    · simp only [Sum.elim_inl] at hij
      by_cases h1 : i = j0 <;> by_cases h2 : j = j0
      · rw [h1, h2]
      · rw [if_pos h1, if_neg h2] at hij; exact absurd hij.symm (htnot j)
      · rw [if_neg h1, if_pos h2] at hij; exact absurd hij (htnot i)
      · rw [if_neg h1, if_neg h2] at hij; exact congrArg Sum.inl (hci hij)
    · simp only [Sum.elim_inl, Sum.elim_inr] at hij
      by_cases h1 : i = j0
      · rw [if_pos h1] at hij; omega
      · rw [if_neg h1] at hij; exact absurd hij (hsnot i)
    · simp only [Sum.elim_inl, Sum.elim_inr] at hij
      by_cases h1 : j = j0
      · rw [if_pos h1] at hij; omega
      · rw [if_neg h1] at hij; exact absurd hij.symm (hsnot j)
    · rfl
  · intro y
    rw [hRfull]
    constructor
    · rintro (⟨i, hi⟩ | rfl)
      · exact ⟨Sum.inl i, hi⟩
      · exact ⟨Sum.inr (), rfl⟩
    · rintro ⟨(i | i), hi⟩
      · exact Or.inl ⟨i, hi⟩
      · exact Or.inr hi.symm
  · intro y
    rw [hCmem, hCG]
    constructor
    · rintro (rfl | ⟨h0, (⟨i, hi⟩ | rfl)⟩)
      · exact ⟨Sum.inl j0, by simp⟩
      · have : i ≠ j0 := fun h => h0 (by rw [← hi, h, hj0])
        exact ⟨Sum.inl i, by simp [this, hi]⟩
      · exact ⟨Sum.inr (), rfl⟩
    · rintro ⟨(i | i), hi⟩
      · by_cases h1 : i = j0
        · left; simp [h1] at hi; exact hi.symm
        · right
          simp only [Sum.elim_inl, if_neg h1] at hi
          refine ⟨?_, Or.inl ⟨i, hi⟩⟩
          rw [← hi]; exact fun h => h1 (hci (h.trans hj0.symm))
      · right
        simp only [Sum.elim_inr] at hi
        refine ⟨?_, Or.inr hi.symm⟩
        omega
  · intro θ
    by_cases hθ : θ ≤ 0
    · have f1 : Cset.filter (fun x => θ ≤ x) = Cset :=
        Finset.filter_true_of_mem fun x hx => by
          have := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hx)).1
          rw [mem_betaY_iff_Yw hJ] at this; omega
      have f2 : (nativeRows μ).filter (fun x => θ ≤ x) = nativeRows μ :=
        Finset.filter_true_of_mem fun x hx => by
          unfold nativeRows at hx
          have := (Finset.mem_filter.mp hx).1
          rw [mem_betaX_iff_Xw hJ] at this; omega
      rw [f1, f2]
      have h0 : (0 : ℤ) ∈ (betaY μ.E).filter (· < μ.period) := by
        have := zero_mem_nativeCols hl hc hph ht
        exact Finset.mem_of_mem_erase this
      have hcC : Cset.card + 1 = ((betaY μ.E).filter (· < μ.period)).card :=
        Finset.card_erase_add_one h0
      have hcN : (nativeCols μ t).card + 1 = ((betaY μ.E).filter (· < μ.period)).card :=
        Finset.card_erase_add_one hts'
      omega
    · have hfe : Cset.filter (fun x => θ ≤ x) =
          ((betaY μ.E).filter (· < μ.period)).filter (fun x => θ ≤ x) := by
        ext x
        simp only [hCset, Finset.mem_filter, Finset.mem_erase]
        constructor
        · rintro ⟨⟨-, h1⟩, h2⟩; exact ⟨h1, h2⟩
        · rintro ⟨h1, h2⟩; exact ⟨⟨by omega, h1⟩, h2⟩
      rw [hfe]
      by_cases hθr : θ ≤ μ.period
      · have hk := tail_count hJ (r := μ.period) (θ := θ) (by omega) hθr (by omega)
        obtain ⟨hpos, hr, -⟩ := native_heights hl hc hph
        have := hpos (θ - 1) (by omega) (by omega)
        change (((nativeRows μ).filter (fun x => θ ≤ x)).card : ℤ) -
          ((((betaY μ.E).filter (· < μ.period)).filter (fun x => θ ≤ x)).card : ℤ) = _ at hk
        rw [hr] at hk
        omega
      · have e : ((betaY μ.E).filter (· < μ.period)).filter (fun x => θ ≤ x) = ∅ :=
          Finset.filter_eq_empty_iff.mpr fun x hx => by
            have := (Finset.mem_filter.mp hx).2; omega
        rw [e]; simp

end Cramer

end SkewRibbonRecognition
