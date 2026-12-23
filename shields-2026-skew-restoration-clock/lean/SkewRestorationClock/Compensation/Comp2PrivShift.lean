/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Domino.PeriodMotion
import SkewRestorationClock.Operators.Diagram

/-!
# Translation of the one-sided projection by a period of the selections

Formalizes the matrix step behind `prop:private-period`, item (3) implies (2), when the reading itself
has the period `s`: the selected columns `C` are closed under `c ↦ c + s` and the prohibited outputs `I`
under `k ↦ k - s` (away from `0`).  For a padded inverse `L` of `M_H` on `(C, I)` and a strip signal `u`
(`u` supported on `C ∪ {0}`, `H u` vanishing on `I`), with `P = M_{1/u} L M_{H u}` and the shift
`T = M_{z^s}`:

* `padded_shift_vec`: `L T w = T L w` for every vector with `w 0 = 0`;
* `projOpOf_apply_zero`: `P e_0 = 0` (the restored seat is on the input);
* `projOpOf_shift_zero`: `P T e_0 = T e_0` when `s` is selected as an input and prohibited as an
  output (the cut), and `P T e_0 = 0` when `s` is not prohibited;
* `projOpOf_entry_shift`, `projOpOf_entry_shift_zero`: the entrywise forms
  `P(i, j + s) = P(i - s, j)` for `j > 0` (zero for `i < s`), and `P(i, s)`.

Sorry-free.
-/

namespace SkewRestorationClock.Compensation

open SkewGluing PowerSeries Matrix SkewRestorationClock.Operators SkewRestorationClock.Domino

section Shift

variable {K : Type*} [Field K] {m : ℕ}

/-- The shift `M_{z^s}` acts on coefficient vectors by moving the entry at `k - s` to `k`. -/
theorem shiftMat_mulVec (s : ℕ) (w : Fin (m + 1) → K) (k : Fin (m + 1)) :
    (mulMat m ((X : K⟦X⟧) ^ s) *ᵥ w) k = if h : s ≤ (k : ℕ) then w ⟨(k : ℕ) - s, by omega⟩ else 0 := by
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

end Shift

section Key

variable {K : Type*} [Field K] {m : ℕ} {H u : K⟦X⟧}
  {L : Matrix (Fin (m + 1)) (Fin (m + 1)) K} {C I : Finset (Fin (m + 1))}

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

/-- The first entry of `M_H y` is `H_0 y_0`. -/
theorem mulMat_mulVec_zero (y : Fin (m + 1) → K) :
    (mulMat m H *ᵥ y) 0 = coeff 0 H * y 0 := by
  simp only [Matrix.mulVec, dotProduct]
  rw [Finset.sum_eq_single 0]
  · simp
  · intro j _ hj
    have : ¬ (j : ℕ) ≤ ((0 : Fin (m + 1)) : ℕ) := by
      have : (j : ℕ) ≠ 0 := fun h => hj (Fin.ext (by simpa using h))
      simp only [Fin.val_zero]; omega
    rw [mulMat_apply, if_neg this, zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- **The solve commutes with the shift on vectors with zero constant entry.** -/
theorem padded_shift_vec (hL : IsPaddedInverse (mulMat m H) L C I) (s : ℕ)
    (h0 : (0 : Fin (m + 1)) ∉ C)
    (hC : ∀ c ∈ C, ∀ k : Fin (m + 1), (k : ℕ) = c + s → k ∈ C)
    (hI : ∀ k ∈ I, ∀ k' : Fin (m + 1), (k' : ℕ) + s = k → k' ≠ 0 → k' ∈ I)
    (w : Fin (m + 1) → K) (hw0 : w 0 = 0) :
    L *ᵥ (mulMat m ((X : K⟦X⟧) ^ s) *ᵥ w) = mulMat m ((X : K⟦X⟧) ^ s) *ᵥ (L *ᵥ w) := by
  set M := mulMat m H with hM
  set T := mulMat m ((X : K⟦X⟧) ^ s) with hT
  set x := L *ᵥ w with hx
  set x' := T *ᵥ x with hx'
  have hxs : ∀ c ∉ C, x c = 0 := fun c hc => by
    simp only [hx, Matrix.mulVec, dotProduct, hL.row_eq_zero c hc, zero_mul, Finset.sum_const_zero]
  have hx's : ∀ c ∉ C, x' c = 0 := by
    intro c hc
    simp only [hx', hT, shiftMat_mulVec]
    split_ifs with h
    · by_cases hmem : (⟨(c : ℕ) - s, by omega⟩ : Fin (m + 1)) ∈ C
      · exact absurd (hC _ hmem c (by simp; omega)) hc
      · exact hxs _ hmem
    · rfl
  have hMx0 : (M *ᵥ x) 0 = 0 := by
    rw [hM, mulMat_mulVec_zero, hxs 0 h0, mul_zero]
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
    · by_cases hz : (⟨(k : ℕ) - s, by omega⟩ : Fin (m + 1)) = 0
      · rw [hz, hMx0, hw0]
      · exact mulMat_mulVec_solve_of_mem hL (hI k hk _ (by simp; omega) hz) w
    · rfl
  have hvan : L *ᵥ (T *ᵥ w - M *ᵥ x') = 0 :=
    mulVec_eq_zero_of_vanish hL.col_eq_zero (fun k hk => by simp [Pi.sub_apply, hdiff k hk])
  calc L *ᵥ (T *ᵥ w) = L *ᵥ (M *ᵥ x') + L *ᵥ (T *ᵥ w - M *ᵥ x') := by
        rw [← Matrix.mulVec_add]; congr 1; abel
    _ = x' := by rw [hvan, add_zero]; exact mulVec_eq_of_supp hL hx's

theorem coeffVec_one_eq : coeffVec m (1 : K⟦X⟧) = Pi.single 0 1 := by
  funext i
  simp only [coeffVec_apply, coeff_one, Pi.single_apply]
  by_cases h : i = 0
  · simp [h]
  · have : (i : ℕ) ≠ 0 := fun h' => h (Fin.ext (by simpa using h'))
    simp [h, this]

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

/-- **`P` commutes with the shift on vectors with zero constant entry.** -/
theorem projOpOf_shift_comm (hL : IsPaddedInverse (mulMat m H) L C I)
    (hs : IsStripSignal m C I H u) (s : ℕ)
    (hC : ∀ c ∈ C, ∀ k : Fin (m + 1), (k : ℕ) = c + s → k ∈ C)
    (hI : ∀ k ∈ I, ∀ k' : Fin (m + 1), (k' : ℕ) + s = k → k' ≠ 0 → k' ∈ I)
    (w : Fin (m + 1) → K) (hw0 : w 0 = 0) :
    projOpOf L H u *ᵥ (mulMat m ((X : K⟦X⟧) ^ s) *ᵥ w) =
      mulMat m ((X : K⟦X⟧) ^ s) *ᵥ (projOpOf L H u *ᵥ w) := by
  have e1 := mulMat_shift_comm (m := m) (H * u) s w
  have hy0 : (mulMat m (H * u) *ᵥ w) 0 = 0 := by
    rw [mulMat_mulVec_zero, hw0, mul_zero]
  have e2 := fun z => mulMat_shift_comm (m := m) u⁻¹ s z
  simp only [projOpOf, ← Matrix.mulVec_mulVec]
  rw [e1, padded_shift_vec hL s hs.zero_notMem hC hI _ hy0, e2]

/-- **`P e_0 = 0`.** -/
theorem projOpOf_mulVec_zero (hL : IsPaddedInverse (mulMat m H) L C I)
    (hs : IsStripSignal m C I H u) :
    projOpOf L H u *ᵥ (Pi.single 0 1 : Fin (m + 1) → K) = 0 := by
  rw [← coeffVec_one_eq]
  simp only [projOpOf, ← Matrix.mulVec_mulVec]
  rw [mulMat_mulVec, mul_one,
    mulVec_eq_zero_of_vanish (L := L) (I := I) hL.col_eq_zero, Matrix.mulVec_zero]
  intro i hi
  simpa using hs.vanish i hi

/-- **`P T e_0 = T e_0`** when the shift position is both a selected input and a prohibited output. -/
theorem projOpOf_shift_zero_of_mem (hL : IsPaddedInverse (mulMat m H) L C I)
    (hs : IsStripSignal m C I H u) (s : ℕ)
    (hC : ∀ c ∈ C, ∀ k : Fin (m + 1), (k : ℕ) = c + s → k ∈ C)
    (hsC : ∀ k : Fin (m + 1), (k : ℕ) = s → k ∈ C) :
    projOpOf L H u *ᵥ (mulMat m ((X : K⟦X⟧) ^ s) *ᵥ (Pi.single 0 1 : Fin (m + 1) → K)) =
      mulMat m ((X : K⟦X⟧) ^ s) *ᵥ (Pi.single 0 1 : Fin (m + 1) → K) := by
  have hzs : ∀ c ∉ C, (mulMat m ((X : K⟦X⟧) ^ s) *ᵥ coeffVec m u) c = 0 := by
    intro c hc
    simp only [shiftMat_mulVec, coeffVec_apply]
    split_ifs with h
    · by_cases hc0 : (⟨(c : ℕ) - s, by omega⟩ : Fin (m + 1)) = 0
      · have : (c : ℕ) = s := by
          have := congrArg Fin.val hc0; simp at this; omega
        exact absurd (hsC c this) hc
      · by_cases hmem : (⟨(c : ℕ) - s, by omega⟩ : Fin (m + 1)) ∈ C
        · exact absurd (hC _ hmem c (by simp; omega)) hc
        · exact hs.supp _ hc0 hmem
    · rfl
  have e0 : (Pi.single 0 1 : Fin (m + 1) → K) = coeffVec m 1 := coeffVec_one_eq.symm
  have hv1 : mulMat m (H * u) *ᵥ (Pi.single 0 1 : Fin (m + 1) → K) = coeffVec m (H * u) := by
    rw [e0, mulMat_mulVec, mul_one]
  have eB : mulMat m (H * u) *ᵥ (mulMat m ((X : K⟦X⟧) ^ s) *ᵥ (Pi.single 0 1 : Fin (m + 1) → K)) =
      mulMat m H *ᵥ (mulMat m ((X : K⟦X⟧) ^ s) *ᵥ coeffVec m u) := by
    rw [mulMat_shift_comm (m := m) (H * u) s _, hv1, mulMat_shift_comm (m := m) H s _,
      mulMat_mulVec H u]
  have eA : mulMat m u⁻¹ *ᵥ (mulMat m ((X : K⟦X⟧) ^ s) *ᵥ coeffVec m u) =
      mulMat m ((X : K⟦X⟧) ^ s) *ᵥ (Pi.single 0 1 : Fin (m + 1) → K) := by
    rw [mulMat_shift_comm (m := m) u⁻¹ s _, mulMat_mulVec u⁻¹ u,
      PowerSeries.inv_mul_cancel u hs.const_ne, e0]
  simp only [projOpOf, ← Matrix.mulVec_mulVec]
  rw [eB, mulVec_eq_of_supp hL hzs, eA]

/-- **`P T e_0 = 0`** when the shift position is not a prohibited output. -/
theorem projOpOf_shift_zero_of_not_mem (hL : IsPaddedInverse (mulMat m H) L C I)
    (hs : IsStripSignal m C I H u) (s : ℕ)
    (hI : ∀ k ∈ I, ∀ k' : Fin (m + 1), (k' : ℕ) + s = k → k' ≠ 0 → k' ∈ I)
    (hsI : ∀ k : Fin (m + 1), (k : ℕ) = s → k ∉ I) :
    projOpOf L H u *ᵥ (mulMat m ((X : K⟦X⟧) ^ s) *ᵥ (Pi.single 0 1 : Fin (m + 1) → K)) = 0 := by
  have e0 : (Pi.single 0 1 : Fin (m + 1) → K) = coeffVec m 1 := coeffVec_one_eq.symm
  have hv1 : mulMat m (H * u) *ᵥ (Pi.single 0 1 : Fin (m + 1) → K) = coeffVec m (H * u) := by
    rw [e0, mulMat_mulVec, mul_one]
  have hvan : ∀ k ∈ I, (mulMat m ((X : K⟦X⟧) ^ s) *ᵥ coeffVec m (H * u)) k = 0 := by
    intro k hk
    simp only [shiftMat_mulVec, coeffVec_apply]
    split_ifs with h
    · by_cases hc0 : (⟨(k : ℕ) - s, by omega⟩ : Fin (m + 1)) = 0
      · have : (k : ℕ) = s := by
          have := congrArg Fin.val hc0; simp at this; omega
        exact absurd hk (hsI k this)
      · exact hs.vanish ⟨(k : ℕ) - s, by omega⟩
          (hI k hk ⟨(k : ℕ) - s, by omega⟩ (by simp; omega) hc0)
    · rfl
  simp only [projOpOf, ← Matrix.mulVec_mulVec]
  rw [mulMat_shift_comm (m := m) (H * u) s _, hv1,
    mulVec_eq_zero_of_vanish (L := L) (I := I) hL.col_eq_zero hvan, Matrix.mulVec_zero]

end Key

section Entries

variable {K : Type*} [Field K] {m : ℕ} {H u : K⟦X⟧}
  {L : Matrix (Fin (m + 1)) (Fin (m + 1)) K} {C I : Finset (Fin (m + 1))}

theorem mulVec_single_apply_blk (A : Matrix (Fin (m + 1)) (Fin (m + 1)) K) (a b : Fin (m + 1)) :
    (A *ᵥ (Pi.single b 1 : Fin (m + 1) → K)) a = A a b := by
  simp [Matrix.mulVec, dotProduct, Pi.single_apply]

/-- **Entries of `P` across a period shift:** for `j > 0`, `P(i, j + s) = P(i - s, j)`, and the entry
is zero for `i < s`. -/
theorem projOpOf_entry_shift (hL : IsPaddedInverse (mulMat m H) L C I)
    (hs : IsStripSignal m C I H u) (s : ℕ)
    (hC : ∀ c ∈ C, ∀ k : Fin (m + 1), (k : ℕ) = c + s → k ∈ C)
    (hI : ∀ k ∈ I, ∀ k' : Fin (m + 1), (k' : ℕ) + s = k → k' ≠ 0 → k' ∈ I)
    (j k : Fin (m + 1)) (hj : 0 < (j : ℕ)) (hk : (k : ℕ) = j + s) (i : Fin (m + 1)) :
    projOpOf L H u i k =
      if h : s ≤ (i : ℕ) then projOpOf L H u ⟨(i : ℕ) - s, by omega⟩ j else 0 := by
  have hj0 : (Pi.single j 1 : Fin (m + 1) → K) 0 = 0 := by
    have : (0 : Fin (m + 1)) ≠ j := fun e => by
      have := congrArg Fin.val e; simp at this; omega
    simp [Pi.single_apply, this]
  have := congrFun (projOpOf_shift_comm hL hs s hC hI _ hj0) i
  rw [shiftMat_single s j k hk, mulVec_single_apply_blk, shiftMat_mulVec] at this
  rw [this]
  split_ifs with h
  · rw [mulVec_single_apply_blk]
  · rfl

/-- `P(i, 0) = 0`. -/
theorem projOpOf_entry_zero (hL : IsPaddedInverse (mulMat m H) L C I)
    (hs : IsStripSignal m C I H u) (i : Fin (m + 1)) : projOpOf L H u i 0 = 0 := by
  have := congrFun (projOpOf_mulVec_zero hL hs) i
  rwa [mulVec_single_apply_blk] at this

/-- `P(i, s) = [i = s]` when the shift position is a selected input and a prohibited output. -/
theorem projOpOf_entry_shift_zero_of_mem (hL : IsPaddedInverse (mulMat m H) L C I)
    (hs : IsStripSignal m C I H u) (s : ℕ)
    (hC : ∀ c ∈ C, ∀ k : Fin (m + 1), (k : ℕ) = c + s → k ∈ C)
    (hsC : ∀ k : Fin (m + 1), (k : ℕ) = s → k ∈ C) (k : Fin (m + 1)) (hk : (k : ℕ) = s)
    (i : Fin (m + 1)) : projOpOf L H u i k = if i = k then 1 else 0 := by
  have := congrFun (projOpOf_shift_zero_of_mem hL hs s hC hsC) i
  rw [shiftMat_single s 0 k (by simpa using hk), mulVec_single_apply_blk] at this
  rw [this, Pi.single_apply]

/-- `P(i, s) = 0` when the shift position is not a prohibited output. -/
theorem projOpOf_entry_shift_zero_of_not_mem (hL : IsPaddedInverse (mulMat m H) L C I)
    (hs : IsStripSignal m C I H u) (s : ℕ)
    (hI : ∀ k ∈ I, ∀ k' : Fin (m + 1), (k' : ℕ) + s = k → k' ≠ 0 → k' ∈ I)
    (hsI : ∀ k : Fin (m + 1), (k : ℕ) = s → k ∉ I) (k : Fin (m + 1)) (hk : (k : ℕ) = s)
    (i : Fin (m + 1)) : projOpOf L H u i k = 0 := by
  have := congrFun (projOpOf_shift_zero_of_not_mem hL hs s hI hsI) i
  rw [shiftMat_single s 0 k (by simpa using hk), mulVec_single_apply_blk] at this
  rw [this]; rfl

end Entries


end SkewRestorationClock.Compensation
