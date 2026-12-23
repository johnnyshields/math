/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.CentralSelfTrace
import SkewRestorationBash.EmptyRibbonEnergy

/-!
# Literal central return from the original square energies

At the greatest surviving upper offset, the physical shift makes every
increment lower triangular. The energy is then a sum of squares in the
original rational field. No corner is excluded from the test.
-/

open scoped BigOperators Matrix

namespace SkewRestorationBash

open SkewCoframeRigidity.Coframe (CohField)

private theorem central_shift_entry {d : ℕ} (X : Matrix (Fin d) (Fin d) CohField)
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

/-- Equation `eq:central-laurent-R5` at every physical shift gives equality
of the complete northeast triangle along the actual directed path. -/
theorem central_upper_stationary_of_square_energies {d L : ℕ}
    (A : ℕ → Matrix (Fin d) (Fin d) CohField)
    (hEnergy : ∀ q < d,
      let T := ordinaryStrideShift CohField d q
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
    have hClear (k : ℕ) (hk : k < L) (i j : Fin d) (h : i.val + v < j.val) :
        D k i j = 0 := by
      by_contra hz
      have he : j.val - i.val ∈ offsets := Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr ((Nat.sub_le _ _).trans_lt j.isLt), k, hk, i, j, by omega, hz⟩
      have hmax : j.val - i.val ≤ v := Finset.le_max' offsets _ he
      omega
    let T := ordinaryStrideShift CohField d v
    have hlower (k : ℕ) (hk : k < L) (i j : Fin d) (hij : i < j) : (T * D k) i j = 0 := by
      change i.val < j.val at hij
      change (ordinaryStrideShift CohField d v * D k) i j = 0
      rw [central_shift_entry]
      by_cases hi : v ≤ i.val
      · rw [dite_eq_left hi]
        apply hClear k hk _ j
        change i.val - v + v < j.val
        omega
      · exact dite_eq_right hi
    let x (z : Fin L × Fin d) := (T * D z.1.val) z.2 z.2
    have hs : ∑ z, (x z) ^ 2 = 0 := by
      rw [Fintype.sum_prod_type]
      change (∑ k : Fin L, ∑ j : Fin d, ((T * D k.val) j j) ^ 2) = 0
      rw [Fin.sum_univ_eq_sum_range (fun k : ℕ => ∑ j : Fin d, ((T * D k) j j) ^ 2)]
      refine (Finset.sum_congr rfl fun k hk => ?_).trans (hEnergy v hvd)
      exact (tracePair_self_eq_sum_squares T (D k) (hlower k (Finset.mem_range.mp hk))).symm
    have hz := empty_eq_zero_of_sum_squares x hs (⟨k₀, hk₀⟩, j₀)
    change (ordinaryStrideShift CohField d v * D k₀) j₀ j₀ = 0 at hz
    rw [central_shift_entry, dite_eq_left (show v ≤ j₀.val by omega)] at hz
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

/-- Once the original directed central boards are represented in their same
own gauge, the square energies return both complete literal flag lists at
every index, including all units. -/
theorem central_literal_return_of_square_energies {w L : ℕ}
    (B : ℕ → OrdinaryGapBoard (physicalRawMatrix (w + 1))) (g : (PowerSeries CohField)ˣ) :
    let A := fun k => normalizedInverse (capSeriesGauge w g) (B k).physicalInverse
    (∀ q < w + 1,
      let T := ordinaryStrideShift CohField (w + 1) q
      (∑ k ∈ Finset.range L, tracePair T T (A (k + 1) - A k) (A (k + 1) - A k)) = 0) →
    ∀ k ≤ L, (B k).rows = (B 0).rows ∧ (B k).cols = (B 0).cols ∧
      (B k).physicalInverse = (B 0).physicalInverse := by
  intro A hEnergy k hk
  have hup := central_upper_stationary_of_square_energies A hEnergy k hk
  exact ordinary_balanced_literal_return_of_upper (B k) (B 0) g hup

end SkewRestorationBash
