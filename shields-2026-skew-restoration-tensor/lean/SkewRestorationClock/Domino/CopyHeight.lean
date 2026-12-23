/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Domino/CopyHeight.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Domino.LastHeadAlg
import SkewRestorationClock.Domino.OddFeas

/-!
# The weak height of a padded inverse is nonnegative

Formalizes `shields-2026-skew-restoration-clock.tex`, «The two readings of the Jacobi--Trudi
determinant» (`sec:clock`): "A balanced interval of the proper lists gives a weak square if the
cumulative column count minus row count is nonnegative and ends at zero."

For a padded inverse `L` of a lower triangular square `M[I, C]`:

* `IsPaddedInverse.card_eq`: `|C| = |I|`;
* `cnt_le_of_paddedInverse`: `cnt I t ≤ cnt C t` for every `t`: the rows `i ≤ t` are linearly
  independent and supported on the columns `c ≤ t`.

Sorry-free.
-/

namespace SkewRestorationClock.Domino

open SkewRestorationClock.Operators Matrix Finset

section Card

variable {K : Type*} [Field K] {n : Type} [Fintype n] [DecidableEq n] {M L : Matrix n n K}
  {C I : Finset n}

/-- A padded inverse pairs the selected columns with the selected rows. -/
theorem _root_.SkewRestorationClock.Operators.IsPaddedInverse.card_eq
    (hL : IsPaddedInverse M L C I) : C.card = I.card := by
  classical
  let A : Matrix I C K := Matrix.of fun i c => M i c
  let B : Matrix C I K := Matrix.of fun c i => L c i
  have hAB : A * B = 1 := by
    ext i i'
    rw [Matrix.mul_apply, Matrix.one_apply]
    have := hL.right i i.2 i' i'.2
    rw [← Finset.sum_coe_sort C] at this
    simp only [A, B, Matrix.of_apply]
    rw [this]
    have e : ((i : n) = i') ↔ i = i' := Subtype.ext_iff.symm
    simp only [e]
  have hBA : B * A = 1 := by
    ext c c'
    rw [Matrix.mul_apply, Matrix.one_apply]
    have := hL.left c c.2 c' c'.2
    rw [← Finset.sum_coe_sort I] at this
    simp only [A, B, Matrix.of_apply]
    rw [this]
    have e : ((c : n) = c') ↔ c = c' := Subtype.ext_iff.symm
    simp only [e]
  have h1 : Fintype.card I ≤ Fintype.card C := by
    have := Matrix.rank_mul_le_left A B
    rw [hAB, Matrix.rank_one] at this
    exact this.trans (Matrix.rank_le_card_width A)
  have h2 : Fintype.card C ≤ Fintype.card I := by
    have := Matrix.rank_mul_le_left B A
    rw [hBA, Matrix.rank_one] at this
    exact this.trans (Matrix.rank_le_card_width B)
  rw [Fintype.card_coe, Fintype.card_coe] at h1 h2
  omega

end Card

variable {p : ℕ}

/-- **The weak height is nonnegative**: `cnt I t ≤ cnt C t`. -/
theorem cnt_le_of_paddedInverse {K : Type*} [Field K] {M L : Matrix (Fin p) (Fin p) K}
    {C I : Finset (Fin p)} (hL : IsPaddedInverse M L C I)
    (hlow : ∀ i c : Fin p, i < c → M i c = 0) (t : ℕ) : cnt I t ≤ cnt C t := by
  classical
  set It := I.filter fun i : Fin p => (i : ℕ) ≤ t with hIt
  set Ct := C.filter fun c : Fin p => (c : ℕ) ≤ t with hCt
  let v : It → (Ct → K) := fun i c => M i c
  have hli : LinearIndependent K v := by
    rw [Fintype.linearIndependent_iff]
    intro lam hlam i0
    have hc : ∀ c ∈ C, ∑ i : It, lam i * M i c = 0 := by
      intro c hc
      by_cases hct : (c : ℕ) ≤ t
      · have := congrFun hlam ⟨c, Finset.mem_filter.mpr ⟨hc, hct⟩⟩
        simpa [v, Finset.sum_apply] using this
      · refine Finset.sum_eq_zero fun i _ => ?_
        have hi := (Finset.mem_filter.mp i.2).2
        rw [hlow i c (by simp only [Fin.lt_def]; omega), mul_zero]
    have hi0 := i0.2
    have hI0 : (i0 : Fin p) ∈ I := (Finset.mem_filter.mp hi0).1
    have key : lam i0 = ∑ c ∈ C, (∑ i : It, lam i * M i c) * L c i0 := by
      have h1 : ∀ i : It, ∑ c ∈ C, M i c * L c i0 = if (i : Fin p) = i0 then 1 else 0 := fun i =>
        hL.right i (Finset.mem_filter.mp i.2).1 i0 hI0
      calc lam i0 = ∑ i : It, lam i * (if (i : Fin p) = i0 then 1 else 0) := by
            rw [Finset.sum_eq_single i0]
            · simp
            · intro i _ hi
              have : (i : Fin p) ≠ i0 := fun e => hi (Subtype.ext e)
              simp [this]
            · intro h; exact absurd (Finset.mem_univ _) h
        _ = ∑ i : It, lam i * ∑ c ∈ C, M i c * L c i0 := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [h1 i]
        _ = ∑ c ∈ C, (∑ i : It, lam i * M i c) * L c i0 := by
            simp only [Finset.mul_sum, Finset.sum_mul]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun i _ => by ring
    rw [key]
    exact Finset.sum_eq_zero fun c hc' => by rw [hc c hc', zero_mul]
  have := hli.fintype_card_le_finrank
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe, Fintype.card_coe] at this
  exact this

end SkewRestorationClock.Domino
