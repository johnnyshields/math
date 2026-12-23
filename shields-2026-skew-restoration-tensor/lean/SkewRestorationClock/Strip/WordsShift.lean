/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Strip/WordsShift.lean (closure of lem_windows_chart_source for the nonribbon chain)
import SkewRestorationClock.Domino.PeriodMotion
import SkewRestorationClock.Operators.Diagram
import SkewRestorationClock.Operators.HeadBlocks

/-!
# Translation of the one-sided projection above a cut

Formalizes `shields-2026-skew-restoration-clock.tex`, «Inputs of a marked strip» (`lem:strip`): "The
private squares repeat on the strip with the same exterior gauges."

The translation law of `padded_shift_vec` needs the selections to be closed under the shift on the
whole board.  Here it is stated for vectors supported at positions `≥ q` on a board with a cut at
`q`, so the closure is needed only from `q` on:

* `padded_shift_vec_q`: `L T w = T L w` for `w` vanishing below `q`, if `IsCut L q`, the selected
  columns `c ≥ q` are closed under `c ↦ c + s` and the selected rows `k ≥ q + s` under `k ↦ k - s`;
* `projOpOf_shift_comm_q`, `projOpOf_entry_shift_q`: `P(i, j + s) = P(i - s, j)` for `j ≥ q` (zero
  for `i < s`).

Sorry-free.
-/

namespace SkewRestorationClock.Strip

open SkewGluing PowerSeries Matrix SkewRestorationClock.Operators SkewRestorationClock.Domino

section Shift

variable {K : Type*} [Field K] {m : ℕ} {H u : K⟦X⟧}
  {L : Matrix (Fin (m + 1)) (Fin (m + 1)) K} {C I : Finset (Fin (m + 1))}

/-- The shift `M_{z^s}` acts on coefficient vectors by moving the entry at `k - s` to `k`. -/
theorem shiftMat_mulVec (s : ℕ) (w : Fin (m + 1) → K) (k : Fin (m + 1)) :
    (mulMat m ((X : K⟦X⟧) ^ s) *ᵥ w) k =
      if h : s ≤ (k : ℕ) then w ⟨(k : ℕ) - s, by omega⟩ else 0 := by
  have hw : w = coeffVec m (ofVec m w) := (coeffVec_ofVec w).symm
  rw [hw, mulMat_mulVec]
  simp only [coeffVec_apply, coeffVec_ofVec]
  rw [PowerSeries.coeff_X_pow_mul']
  by_cases h : s ≤ (k : ℕ)
  · simp only [h, if_true, dif_pos]
  · simp [h]

/-- Multiplication matrices commute with the shift on vectors. -/
theorem mulMat_shift_comm (g : K⟦X⟧) (s : ℕ) (v : Fin (m + 1) → K) :
    mulMat m g *ᵥ (mulMat m ((X : K⟦X⟧) ^ s) *ᵥ v) =
      mulMat m ((X : K⟦X⟧) ^ s) *ᵥ (mulMat m g *ᵥ v) := by
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, mulMat_comm]

/-- On the prohibited outputs the composite `M L` acts as the identity. -/
theorem mulMat_mulVec_solve_of_mem (hL : IsPaddedInverse (mulMat m H) L C I) {k : Fin (m + 1)}
    (hk : k ∈ I) (w : Fin (m + 1) → K) : (mulMat m H *ᵥ (L *ᵥ w)) k = w k := by
  rw [Matrix.mulVec_mulVec]
  simp only [Matrix.mulVec, dotProduct]
  rw [Finset.sum_eq_single k]
  · rw [hL.mul_apply_right, hL.right k hk k hk]
    simp
  · intro i' _ hne
    by_cases hi' : i' ∈ I
    · rw [hL.mul_apply_right, hL.right k hk i' hi']
      simp [Ne.symm hne]
    · rw [hL.mul_apply_right, Finset.sum_eq_zero, zero_mul]
      intro c _; rw [hL.col_eq_zero c i' hi', mul_zero]
  · intro h; exact absurd (Finset.mem_univ k) h

/-- The shift moves a unit vector `e_j` to `e_k` when `k = j + s`. -/
theorem shiftMat_single (s : ℕ) (j k : Fin (m + 1)) (hk : (k : ℕ) = j + s) :
    mulMat m ((X : K⟦X⟧) ^ s) *ᵥ (Pi.single j 1 : Fin (m + 1) → K) = Pi.single k 1 := by
  funext r
  rw [shiftMat_mulVec]
  by_cases h : s ≤ (r : ℕ)
  · rw [dif_pos h, Pi.single_apply, Pi.single_apply]
    have : (⟨(r : ℕ) - s, by omega⟩ : Fin (m + 1)) = j ↔ r = k := by
      constructor
      · intro e; apply Fin.ext; have := congrArg Fin.val e; simp at this; omega
      · intro e; apply Fin.ext; have := congrArg Fin.val e; simp; omega
    simp only [this]
  · rw [dif_neg h, Pi.single_apply]
    have : r ≠ k := fun e => h (by rw [e]; omega)
    simp [this]

theorem mulVec_single_apply' (A : Matrix (Fin (m + 1)) (Fin (m + 1)) K) (a b : Fin (m + 1)) :
    (A *ᵥ (Pi.single b 1 : Fin (m + 1) → K)) a = A a b := by
  simp [Matrix.mulVec, dotProduct, Pi.single_apply]

/-- A lower triangular Toeplitz product of a vector vanishing below `q` vanishes below `q`. -/
theorem mulMat_mulVec_low (g : K⟦X⟧) (q : ℕ) (x : Fin (m + 1) → K)
    (hx : ∀ c : Fin (m + 1), (c : ℕ) < q → x c = 0) (k : Fin (m + 1)) (hk : (k : ℕ) < q) :
    (mulMat m g *ᵥ x) k = 0 := by
  simp only [Matrix.mulVec, dotProduct]
  refine Finset.sum_eq_zero fun j _ => ?_
  by_cases hjk : (j : ℕ) ≤ (k : ℕ)
  · rw [hx j (by omega), mul_zero]
  · rw [mulMat_apply, if_neg hjk, zero_mul]

theorem mulMat_mulVec_low' (g : K⟦X⟧) (q : ℕ) (x : Fin (m + 1) → K)
    (hx : ∀ c : Fin (m + 1), (c : ℕ) < q → x c = 0) :
    ∀ k : Fin (m + 1), (k : ℕ) < q → (mulMat m g *ᵥ x) k = 0 :=
  mulMat_mulVec_low g q x hx

/-- **The solve commutes with the shift on vectors vanishing below `q`.** -/
theorem padded_shift_vec_q (hL : IsPaddedInverse (mulMat m H) L C I) (s q : ℕ)
    (hcut : IsCut L q)
    (hC : ∀ c ∈ C, q ≤ (c : ℕ) → ∀ k : Fin (m + 1), (k : ℕ) = c + s → k ∈ C)
    (hI : ∀ k ∈ I, q + s ≤ (k : ℕ) → ∀ k' : Fin (m + 1), (k' : ℕ) + s = k → k' ∈ I)
    (w : Fin (m + 1) → K) (hw : ∀ i : Fin (m + 1), (i : ℕ) < q → w i = 0) :
    L *ᵥ (mulMat m ((X : K⟦X⟧) ^ s) *ᵥ w) = mulMat m ((X : K⟦X⟧) ^ s) *ᵥ (L *ᵥ w) := by
  set M := mulMat m H with hM
  set T := mulMat m ((X : K⟦X⟧) ^ s) with hT
  set x := L *ᵥ w with hx
  set x' := T *ᵥ x with hx'
  have hxs : ∀ c ∉ C, x c = 0 := fun c hc => by
    simp only [hx, Matrix.mulVec, dotProduct, hL.row_eq_zero c hc, zero_mul, Finset.sum_const_zero]
  have hxq : ∀ c : Fin (m + 1), (c : ℕ) < q → x c = 0 := by
    intro c hc
    simp only [hx, Matrix.mulVec, dotProduct]
    refine Finset.sum_eq_zero fun r _ => ?_
    by_cases hr : (r : ℕ) < q
    · rw [hw r hr, mul_zero]
    · have := hcut c r hc (by omega)
      rw [Operators.ext_fin] at this
      rw [this, zero_mul]
  have hx's : ∀ c ∉ C, x' c = 0 := by
    intro c hc
    simp only [hx', hT, shiftMat_mulVec]
    split_ifs with h
    · by_cases hmem : (⟨(c : ℕ) - s, by omega⟩ : Fin (m + 1)) ∈ C
      · by_cases hq' : q ≤ (c : ℕ) - s
        · exact absurd (hC _ hmem hq' c (by simp; omega)) hc
        · exact hxq _ (by simp only; omega)
      · exact hxs _ hmem
    · rfl
  have hMT : M * T = T * M := mulMat_comm _ _
  have hcomm : M *ᵥ x' = T *ᵥ (M *ᵥ x) := by
    calc M *ᵥ x' = (M * T) *ᵥ x := Matrix.mulVec_mulVec x M T
      _ = (T * M) *ᵥ x := by rw [hMT]
      _ = T *ᵥ (M *ᵥ x) := (Matrix.mulVec_mulVec x T M).symm
  have hdiff : ∀ k ∈ I, (M *ᵥ x') k = (T *ᵥ w) k := by
    intro k hk
    rw [hcomm]
    simp only [hT, shiftMat_mulVec]
    split_ifs with h
    · by_cases hq' : q ≤ k - s
      · exact mulMat_mulVec_solve_of_mem hL (hI k hk (by omega) _ (by simp; omega)) w
      · rw [mulMat_mulVec_low H q x hxq _ (by simp only; omega), hw _ (by simp only; omega)]
    · rfl
  have hvan : L *ᵥ (T *ᵥ w - M *ᵥ x') = 0 :=
    mulVec_eq_zero_of_vanish hL.col_eq_zero (fun k hk => by simp [Pi.sub_apply, hdiff k hk])
  calc L *ᵥ (T *ᵥ w) = L *ᵥ (M *ᵥ x') + L *ᵥ (T *ᵥ w - M *ᵥ x') := by
        rw [← Matrix.mulVec_add]; congr 1; abel
    _ = x' := by rw [hvan, add_zero]; exact mulVec_eq_of_supp hL hx's

/-- **`P` commutes with the shift on vectors vanishing below `q`.** -/
theorem projOpOf_shift_comm_q (hL : IsPaddedInverse (mulMat m H) L C I)
    (hs : IsStripSignal m C I H u) (s q : ℕ) (hcut : IsCut L q)
    (hC : ∀ c ∈ C, q ≤ (c : ℕ) → ∀ k : Fin (m + 1), (k : ℕ) = c + s → k ∈ C)
    (hI : ∀ k ∈ I, q + s ≤ (k : ℕ) → ∀ k' : Fin (m + 1), (k' : ℕ) + s = k → k' ∈ I)
    (w : Fin (m + 1) → K) (hw : ∀ i : Fin (m + 1), (i : ℕ) < q → w i = 0) :
    projOpOf L H u *ᵥ (mulMat m ((X : K⟦X⟧) ^ s) *ᵥ w) =
      mulMat m ((X : K⟦X⟧) ^ s) *ᵥ (projOpOf L H u *ᵥ w) := by
  have e1 := mulMat_shift_comm (m := m) (H * u) s w
  have hy : ∀ i : Fin (m + 1), (i : ℕ) < q → (mulMat m (H * u) *ᵥ w) i = 0 :=
    mulMat_mulVec_low (H * u) q w hw
  have e2 := fun z => mulMat_shift_comm (m := m) u⁻¹ s z
  simp only [projOpOf, ← Matrix.mulVec_mulVec]
  rw [e1, padded_shift_vec_q hL s q hcut hC hI _ hy, e2]

/-- **Entries of `P` across a period shift above a cut:** for `j ≥ q`, `P(i, j + s) = P(i - s, j)`,
and the entry is zero for `i < s`. -/
theorem projOpOf_entry_shift_q (hL : IsPaddedInverse (mulMat m H) L C I)
    (hs : IsStripSignal m C I H u) (s q : ℕ) (hcut : IsCut L q)
    (hC : ∀ c ∈ C, q ≤ (c : ℕ) → ∀ k : Fin (m + 1), (k : ℕ) = c + s → k ∈ C)
    (hI : ∀ k ∈ I, q + s ≤ (k : ℕ) → ∀ k' : Fin (m + 1), (k' : ℕ) + s = k → k' ∈ I)
    (j k : Fin (m + 1)) (hj : q ≤ (j : ℕ)) (hk : (k : ℕ) = j + s) (i : Fin (m + 1)) :
    projOpOf L H u i k =
      if h : s ≤ (i : ℕ) then projOpOf L H u ⟨(i : ℕ) - s, by omega⟩ j else 0 := by
  have hj0 : ∀ r : Fin (m + 1), (r : ℕ) < q → (Pi.single j 1 : Fin (m + 1) → K) r = 0 := by
    intro r hr
    have : r ≠ j := fun e => by rw [e] at hr; omega
    simp [Pi.single_apply, this]
  have := congrFun (projOpOf_shift_comm_q hL hs s q hcut hC hI _ hj0) i
  rw [shiftMat_single s j k hk, mulVec_single_apply', shiftMat_mulVec] at this
  rw [this]
  split_ifs with h
  · rw [mulVec_single_apply']
  · rfl

end Shift

end SkewRestorationClock.Strip
