/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.CentralUpperReturn

/-!
# Literal central return from the square energies of the combined tangent

The energy of the two-cap tangent `T_v - ρ_v T_w` with `v < w` is the sum of squares of the diagonal
of `T_v D`: at the greatest surviving upper offset `v` the increments `D` vanish at offsets `≥ w`,
so `T_w D` is strictly lower triangular and does not contribute.  The squares live in the
formally real field `CohField`, so each diagonal entry vanishes and the offset is eliminated.
-/

open scoped BigOperators Matrix

namespace SkewRestorationBash

open SkewCoframeRigidity.Coframe (CohField)

/-- TODO-COPIED from `CentralUpperReturn` (private there). -/
theorem combined_shift_entry {d : ℕ} (X : Matrix (Fin d) (Fin d) CohField)
    (q : ℕ) (i j : Fin d) :
    (ordinaryStrideShift CohField d q * X) i j =
      if h : q ≤ i.val then X ⟨i.val - q, (Nat.sub_le _ _).trans_lt i.isLt⟩ j else 0 := by
  rw [Matrix.mul_apply]
  by_cases h : q ≤ i.val
  · rw [dite_eq_left h]
    let k : Fin d := ⟨i.val - q, (Nat.sub_le _ _).trans_lt i.isLt⟩
    rw [Finset.sum_eq_single_of_mem k (Finset.mem_univ k)]
    · change (if i.val = k.val + q then (1 : CohField) else 0) * X k j = X k j
      rw [ite_eq_left (Nat.sub_add_cancel h).symm, one_mul]
    · intro k' _ hne
      have hv : i.val ≠ k'.val + q := by
        intro he
        apply hne
        apply Fin.ext
        change k'.val = i.val - q
        omega
      change (if i.val = k'.val + q then (1 : CohField) else 0) * X k' j = 0
      rw [ite_eq_right hv, zero_mul]
  · rw [dite_eq_right h]
    refine Finset.sum_eq_zero fun k _ => ?_
    have he : i.val ≠ k.val + q := by omega
    change (if i.val = k.val + q then (1 : CohField) else 0) * X k j = 0
    rw [ite_eq_right he, zero_mul]


theorem central_upper_stationary_of_combined_energies {d L : ℕ}
    (A : ℕ → Matrix (Fin d) (Fin d) CohField) (ρ : ℕ → CohField) (wd : ℕ)
    (hbound : ∀ k < L, ∀ i j : Fin d, i.val + wd ≤ j.val → A (k + 1) i j = A k i j)
    (hEnergy : ∀ q < d, q < wd →
      let T := ordinaryStrideShift CohField d q - ρ q • ordinaryStrideShift CohField d wd
      (∑ k ∈ Finset.range L, tracePair T T (A (k + 1) - A k) (A (k + 1) - A k)) = 0) :
    ∀ k ≤ L, ∀ i j : Fin d, i ≤ j → A k i j = A 0 i j := by
  classical
  let D (k : ℕ) := A (k + 1) - A k
  let offsets := (Finset.range d).filter fun q =>
    ∃ k < L, ∃ i j : Fin d, j.val = i.val + q ∧ D k i j ≠ 0
  have hstep (k : ℕ) (hk : k < L) (i j : Fin d) (hij : i ≤ j) : D k i j = 0 := by
    change i.val ≤ j.val at hij
    by_contra hne
    have hm : j.val - i.val ∈ offsets := Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr ((Nat.sub_le _ _).trans_lt j.isLt), k, hk, i, j, by omega, hne⟩
    let v := offsets.max' ⟨_, hm⟩
    have hv : v ∈ offsets := Finset.max'_mem offsets ⟨_, hm⟩
    obtain ⟨hv, k₀, hk₀, i₀, j₀, hseat, hnonzero⟩ := Finset.mem_filter.mp hv
    have hvd := Finset.mem_range.mp hv
    have hvw : v < wd := by
      by_contra hge
      apply hnonzero
      exact sub_eq_zero.mpr (hbound k₀ hk₀ i₀ j₀ (by omega))
    have hClear (k : ℕ) (hk : k < L) (i j : Fin d) (h : i.val + v < j.val) :
        D k i j = 0 := by
      by_contra hz
      have he : j.val - i.val ∈ offsets := Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr ((Nat.sub_le _ _).trans_lt j.isLt), k, hk, i, j, by omega, hz⟩
      have hmax : j.val - i.val ≤ v := Finset.le_max' offsets _ he
      omega
    let Tv := ordinaryStrideShift CohField d v
    let Tw := ordinaryStrideShift CohField d wd
    let T := Tv - ρ v • Tw
    have hTvlow (k : ℕ) (hk : k < L) (i j : Fin d) (hij : i < j) : (Tv * D k) i j = 0 := by
      change i.val < j.val at hij
      change (ordinaryStrideShift CohField d v * D k) i j = 0
      rw [combined_shift_entry]
      by_cases hi : v ≤ i.val
      · rw [dite_eq_left hi]
        apply hClear k hk _ j
        change i.val - v + v < j.val
        omega
      · exact dite_eq_right hi
    have hTwlow (k : ℕ) (hk : k < L) (i j : Fin d) (hij : i ≤ j) : (Tw * D k) i j = 0 := by
      change i.val ≤ j.val at hij
      change (ordinaryStrideShift CohField d wd * D k) i j = 0
      rw [combined_shift_entry]
      by_cases hi : wd ≤ i.val
      · rw [dite_eq_left hi]
        apply hClear k hk _ j
        change i.val - wd + v < j.val
        omega
      · exact dite_eq_right hi
    have hlower (k : ℕ) (hk : k < L) (i j : Fin d) (hij : i < j) : (T * D k) i j = 0 := by
      simp [T, Matrix.sub_mul, Matrix.smul_mul, hTvlow k hk i j hij, hTwlow k hk i j hij.le]
    let x (z : Fin L × Fin d) := (Tv * D z.1.val) z.2 z.2
    have hs : ∑ z, (x z) ^ 2 = 0 := by
      rw [Fintype.sum_prod_type]
      change (∑ k : Fin L, ∑ j : Fin d, ((Tv * D k.val) j j) ^ 2) = 0
      rw [Fin.sum_univ_eq_sum_range (fun k : ℕ => ∑ j : Fin d, ((Tv * D k) j j) ^ 2)]
      refine (Finset.sum_congr rfl fun k hk => ?_).trans (hEnergy v hvd hvw)
      rw [tracePair_self_eq_sum_squares T (D k) (hlower k (Finset.mem_range.mp hk))]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp [T, Matrix.sub_mul, Matrix.smul_mul, hTwlow k (Finset.mem_range.mp hk) j j le_rfl]
    have hz := empty_eq_zero_of_sum_squares x hs (⟨k₀, hk₀⟩, j₀)
    change (ordinaryStrideShift CohField d v * D k₀) j₀ j₀ = 0 at hz
    rw [combined_shift_entry, dite_eq_left (show v ≤ j₀.val by omega)] at hz
    have hi : (⟨j₀.val - v, (Nat.sub_le _ _).trans_lt j₀.isLt⟩ : Fin d) = i₀ :=
      Fin.ext (by change j₀.val - v = i₀.val; omega)
    exact hnonzero (hi ▸ hz)
  intro k
  induction k with
  | zero => intro _ _ _ _; rfl
  | succ k ih =>
      intro hk i j hij
      have he := hstep k (Nat.lt_of_succ_le hk) i j hij
      change A (k + 1) i j - A k i j = 0 at he
      exact (sub_eq_zero.mp he).trans (ih (Nat.le_of_succ_le hk) i j hij)

/-- In size `w + 1` the only entry at offset `≥ w` is the corner `(0, w)`, so the support condition
of `central_upper_stationary_of_combined_energies` is the vanishing of the corner increment. -/
theorem offset_bound_of_zero_corner {w L : ℕ} (A : ℕ → Matrix (Fin (w + 1)) (Fin (w + 1)) CohField)
    (h : ∀ k < L, A (k + 1) 0 (Fin.last w) = A k 0 (Fin.last w)) :
    ∀ k < L, ∀ i j : Fin (w + 1), i.val + w ≤ j.val → A (k + 1) i j = A k i j := by
  intro k hk i j hij
  have hi : i = 0 := by
    apply Fin.ext
    have := j.isLt
    simp only [Fin.val_zero]; omega
  have hj : j = Fin.last w := by
    apply Fin.ext
    have := j.isLt
    have hi0 : i.val = 0 := by rw [hi]; rfl
    simp only [Fin.val_last]; omega
  rw [hi, hj]
  exact h k hk

end SkewRestorationBash
