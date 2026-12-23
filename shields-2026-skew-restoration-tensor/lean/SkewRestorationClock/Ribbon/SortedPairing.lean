/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Ribbon/SortedPairing.lean (incident-end signal or its nonvanishing support)
import SkewRestorationClock.Ribbon.CutTransfer

/-!
# The increasing pairing of the selected columns and rows

Formalizes `shields-2026-skew-restoration-clock.tex`, «The two readings of the Jacobi--Trudi
determinant» (`sec:clock`): the selected rows and columns of a square are paired in increasing
order.

* `padded_card_eq`: a padded inverse selects as many columns as rows (`tr (L M) = tr (M L)`).
* `exists_sorted_pairing`: then the columns and rows are paired by an increasing bijection.
* `cutTransfer_jt`: `CutTransfer` for proper boards of `M_H`, `H = jtSeries`, with no hypothesis
  on the mate beyond its being a padded inverse omitting column zero and the last row.

Sorry-free.
-/

namespace SkewRestorationClock.Ribbon

open PowerSeries Matrix SkewRestorationClock.Operators

section Card

variable {K : Type*} [Field K] [CharZero K] {n : Type*} [Fintype n] [DecidableEq n]
  {M L : Matrix n n K} {C I : Finset n}

/-- A padded inverse selects as many columns as rows. -/
theorem padded_card_eq (hL : IsPaddedInverse M L C I) : C.card = I.card := by
  have h1 : Matrix.trace (L * M) = (C.card : K) := by
    unfold Matrix.trace
    simp only [Matrix.diag_apply, hL.mul_apply_left]
    rw [← Finset.sum_subset (Finset.subset_univ C)]
    · rw [Finset.sum_congr rfl fun c hc => by simpa using hL.left c hc c hc]
      simp
    · intro c _ hc
      simp [hL.row_eq_zero c hc]
  have h2 : Matrix.trace (M * L) = (I.card : K) := by
    unfold Matrix.trace
    simp only [Matrix.diag_apply, Matrix.mul_apply]
    rw [← Finset.sum_subset (Finset.subset_univ I)]
    · have hin : ∀ i ∈ I, ∑ j, M i j * L j i = 1 := fun i hi => by
        rw [← Finset.sum_subset (Finset.subset_univ C) (f := fun j => M i j * L j i)
          (fun j _ hj => by simp [hL.row_eq_zero j hj])]
        simpa using hL.right i hi i hi
      rw [Finset.sum_congr rfl hin]
      simp
    · intro i _ hi
      simp [hL.col_eq_zero _ i hi]
  have := Matrix.trace_mul_comm L M
  rw [h1, h2] at this
  exact_mod_cast this

end Card

/-- The increasing pairing of two finite sets of positions of equal size. -/
theorem exists_sorted_pairing {m : ℕ} {C I : Finset (Fin (m + 1))} (h : C.card = I.card) :
    ∃ e : C ≃ I, ∀ c d : C, ((c : Fin (m + 1)) : ℕ) < (d : Fin (m + 1)) →
      ((e c : Fin (m + 1)) : ℕ) < ((e d : Fin (m + 1)) : ℕ) := by
  let φC : Fin C.card ≃o C := C.orderIsoOfFin rfl
  let φI : Fin C.card ≃o I := I.orderIsoOfFin h.symm
  refine ⟨φC.symm.toEquiv.trans φI.toEquiv, fun c d hcd => ?_⟩
  have h1 : φC.symm c < φC.symm d := φC.symm.strictMono (Fin.lt_def.mpr hcd)
  have h2 : φI (φC.symm c) < φI (φC.symm d) := φI.strictMono h1
  exact Fin.lt_def.mp h2

/-- **`CutTransfer` for proper boards of `M_H`, `H = jtSeries`** (`lem:paired`: "A cut present in
both source readings transfers to both mate readings").  The source `F` and the mate `H` are padded
inverses omitting column zero and the last row, with the same terminal Schur complement. -/
theorem cutTransfer_jt {m : ℕ} {LF LH : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
    {CF IF CH IH : Finset (Fin (m + 1))}
    (hF : IsPaddedInverse (mulMat m jtSeries) LF CF IF)
    (hH : IsPaddedInverse (mulMat m jtSeries) LH CH IH)
    (h0F : 0 ∉ CF) (h0H : 0 ∉ CH) (hlastF : Fin.last m ∉ IF) (hlastH : Fin.last m ∉ IH)
    (hχ : coeff m (valueV m LF jtSeries) = coeff m (valueV m LH jtSeries)) (i : ℕ) :
    CutTransfer jtSeries LF LH i := by
  obtain ⟨hH', -, -⟩ := board_antiT hH h0H hlastH
  obtain ⟨eH, heH⟩ := exists_sorted_pairing (padded_card_eq hH)
  obtain ⟨eH', heH'⟩ := exists_sorted_pairing (padded_card_eq hH')
  exact cutTransfer_of_sorted hF hH h0F h0H hlastF hlastH hχ eH heH eH' heH' i

end SkewRestorationClock.Ribbon
