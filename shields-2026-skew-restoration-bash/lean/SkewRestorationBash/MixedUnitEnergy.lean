/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.BalancedPrivateExclusion

/-!
# The offset-zero energy of the private windows and the scalar-unit count excess

At greatest changing offset `0` the adjacent differences of the private windows are lower
triangular, and the square trace of `BalancedPrivateTraces` at shift zero reads the sum of squares
of the diagonal entries.  Adding the stride-one and stride-`(M - 1)` equations, with
`c 1 0 + c (M - 1) 0 = 2 μ` for the integer `μ` (the unit coordinate of the cap log-gradient), gives
the sum of the squares of all adjacent diagonal increments and of the extreme increment as
`2 μ` times the difference of the first and last traces.  When the diagonal increments are those
of scalar-unit occupancy bits, the traces are the unit counts, a drifting seat forces
`μ (n_first - n_last) > 0`, and with the paired count `n_first + n_last = 2 n` of the source the
larger window has strictly more units than the native count `n`.

* `mixed_unit_energy_identity`: the integer identity.
* `mixed_unit_count_excess`: the strict excess of the first window when `0 < μ`, of the last when
  `μ < 0`.

Sorry-free.
-/

open scoped Matrix BigOperators

namespace SkewRestorationBash

open SkewCoframeRigidity.Coframe (CohField)

section UnitEnergy

variable {d : ℕ}
local notation "Priv" => Matrix (Fin d) (Fin d) CohField

private theorem unit_stride_shift_zero : ordinaryStrideShift CohField d 0 = (1 : Priv) := by
  ext i j
  simp [ordinaryStrideShift, Matrix.one_apply, Fin.ext_iff]

/-- The occupancy indicator of a scalar unit at a seat of a private window. -/
def unitBit (has : ℕ → Fin d → Bool) (j : ℕ) (i : Fin d) : ℤ := if has j i then 1 else 0

private theorem unit_increment_eq (has : ℕ → Fin d → Bool) (j : ℕ) (i : Fin d) :
    privateSelectedIncrement has j i = unitBit has j i - unitBit has (j + 1) i := rfl

private theorem unit_count_eq (has : ℕ → Fin d → Bool) (j : ℕ) :
    (privateSelectedCount has j : ℤ) = ∑ i : Fin d, unitBit has j i := by
  unfold privateSelectedCount unitBit
  push_cast
  rfl

/-- **The adjacent and extreme energies at offset zero.**  When every adjacent difference of the
private windows is lower triangular and the diagonal of each is the increment of the scalar-unit
bits, the sum of squares of all the adjacent increments and of the extreme increments is twice the
integer `μ` times the first unit count minus the last. -/
theorem mixed_unit_energy_identity {M w : ℕ} (hM : 2 ≤ M) (hd : 0 < d)
    (A : ℕ → Priv) (c : ℕ → ℕ → CohField) (obs : BalancedPrivateTraces A c M w) (μ : ℤ)
    (hBias0 : c 1 0 + c (M - 1) 0 = 2 * (μ : CohField))
    (hUpper : ∀ j, j + 1 < M → BalancedPrivateUpperCut 0 (A (j + 1) - A j))
    (has : ℕ → Fin d → Bool)
    (hDiag : ∀ j, j + 1 < M → ∀ i : Fin d,
      (A (j + 1) - A j) i i = ((privateSelectedIncrement has j i : ℤ) : CohField)) :
    (∑ j : Fin (M - 1), ∑ i : Fin d, privateSelectedIncrement has j.val i ^ 2) +
        (∑ i : Fin d, (unitBit has 0 i - unitBit has (M - 1) i) ^ 2) =
      2 * μ * ((privateSelectedCount has 0 : ℤ) - (privateSelectedCount has (M - 1) : ℤ)) := by
  classical
  let grad : ℕ → CohField := fun q => (c 1 q + c (M - 1) q) / 2
  have hBias : ∀ q, c 1 q + c (M - 1) q = 2 * grad q := fun q => by
    simp only [grad]; ring
  have hg0 : grad 0 = (μ : CohField) := by
    have h2 : (2 : CohField) * grad 0 = 2 * (μ : CohField) := (hBias 0).symm.trans hBias0
    exact mul_left_cancel₀ (two_ne_zero) h2
  have he := ordinary_balanced_two_stride_energy hM A c grad obs hBias 0 hd hUpper
  rw [unit_stride_shift_zero] at he
  simp only [Matrix.one_mul] at he
  -- the extreme increment
  have hX (i : Fin d) : (A (M - 1) - A 0) i i =
      (((unitBit has 0 i - unitBit has (M - 1) i : ℤ)) : CohField) := by
    have h1 : (A (M - 1) - A 0) i i =
        ∑ j ∈ Finset.range (M - 1), (A (j + 1) - A j) i i := by
      simp only [Matrix.sub_apply]
      exact (Finset.sum_range_sub (fun j => A j i i) (M - 1)).symm
    rw [h1]
    have h2 : ∑ j ∈ Finset.range (M - 1), (A (j + 1) - A j) i i =
        ∑ j ∈ Finset.range (M - 1),
          (((unitBit has j i - unitBit has (j + 1) i : ℤ)) : CohField) := by
      refine Finset.sum_congr rfl fun j hj => ?_
      have := hDiag j (by have := Finset.mem_range.mp hj; omega) i
      rw [this, unit_increment_eq]
    rw [h2, ← Int.cast_sum, Finset.sum_range_sub' (fun j => unitBit has j i) (M - 1)]
  have hsum : ∀ i : Fin d, ((A (M - 1) - A 0) i i) =
      (((unitBit has 0 i - unitBit has (M - 1) i : ℤ)) : CohField) := hX
  have htrace : Matrix.trace (A (M - 1) - A 0) =
      (((privateSelectedCount has 0 : ℤ) - (privateSelectedCount has (M - 1) : ℤ) : ℤ) :
        CohField) := by
    unfold Matrix.trace
    simp only [Matrix.diag_apply, hsum]
    rw [← Int.cast_sum, unit_count_eq, unit_count_eq, ← Finset.sum_sub_distrib]
  rw [htrace, hg0] at he
  have hlhs : (∑ j : Fin (M - 1), ∑ i : Fin d, ((A (j.val + 1) - A j.val) i i) ^ 2) =
      (((∑ j : Fin (M - 1), ∑ i : Fin d, privateSelectedIncrement has j.val i ^ 2 : ℤ)) :
        CohField) := by
    push_cast
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    rw [hDiag j.val (by have := j.isLt; omega) i]
  have hlhs2 : (∑ i : Fin d, ((A (M - 1) - A 0) i i) ^ 2) =
      (((∑ i : Fin d, (unitBit has 0 i - unitBit has (M - 1) i) ^ 2 : ℤ)) : CohField) := by
    push_cast
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hsum i]
    push_cast
    rfl
  rw [hlhs, hlhs2] at he
  apply Int.cast_injective (α := CohField)
  push_cast at he ⊢
  exact he

/-- **A drifting scalar unit forces a strict count excess.**  If some seat changes its unit
occupancy between adjacent private windows, then `μ` times the first count minus the last is
positive.  With the paired count `n₀ + n_last = 2 n` of the source, the window whose count is the
larger one has strictly more scalar units than the source's native count `n`: the first window
when `0 < μ`, the last when `μ < 0`. -/
theorem mixed_unit_count_excess {M w : ℕ} (hM : 2 ≤ M) (hd : 0 < d)
    (A : ℕ → Priv) (c : ℕ → ℕ → CohField) (obs : BalancedPrivateTraces A c M w) (μ : ℤ)
    (hBias0 : c 1 0 + c (M - 1) 0 = 2 * (μ : CohField))
    (hUpper : ∀ j, j + 1 < M → BalancedPrivateUpperCut 0 (A (j + 1) - A j))
    (has : ℕ → Fin d → Bool)
    (hDiag : ∀ j, j + 1 < M → ∀ i : Fin d,
      (A (j + 1) - A j) i i = ((privateSelectedIncrement has j i : ℤ) : CohField))
    (hChange : ∃ (j : Fin (M - 1)) (i : Fin d), has j.val i ≠ has (j.val + 1) i)
    (n : ℕ) (hPair : privateSelectedCount has 0 + privateSelectedCount has (M - 1) = 2 * n) :
    0 < μ * ((privateSelectedCount has 0 : ℤ) - (privateSelectedCount has (M - 1) : ℤ)) ∧
      ((0 < μ → n < privateSelectedCount has 0 ∧
          privateSelectedCount has (M - 1) < privateSelectedCount has 0) ∧
        (μ < 0 → n < privateSelectedCount has (M - 1) ∧
          privateSelectedCount has 0 < privateSelectedCount has (M - 1))) := by
  have he := mixed_unit_energy_identity hM hd A c obs μ hBias0 hUpper has hDiag
  obtain ⟨j, i, hi⟩ := hChange
  have hne : privateSelectedIncrement has j.val i ≠ 0 := by
    unfold privateSelectedIncrement
    cases h₀ : has j.val i <;> cases h₁ : has (j.val + 1) i <;> simp_all
  have hn : 0 < privateSelectedIncrement has j.val i ^ 2 :=
    lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero _ hne))
  have hi' : 0 < ∑ i : Fin d, privateSelectedIncrement has j.val i ^ 2 := by
    apply Finset.sum_pos' (fun k _ => sq_nonneg _)
    exact ⟨i, Finset.mem_univ _, hn⟩
  have hj' : 0 < ∑ j : Fin (M - 1), ∑ i : Fin d, privateSelectedIncrement has j.val i ^ 2 := by
    apply Finset.sum_pos' (fun k _ => Finset.sum_nonneg fun i _ => sq_nonneg _)
    exact ⟨j, Finset.mem_univ _, hi'⟩
  have hext : 0 ≤ ∑ i : Fin d, (unitBit has 0 i - unitBit has (M - 1) i) ^ 2 :=
    Finset.sum_nonneg fun i _ => sq_nonneg _
  have hpos : 0 < μ *
      ((privateSelectedCount has 0 : ℤ) - (privateSelectedCount has (M - 1) : ℤ)) := by
    have : 0 < 2 * μ *
        ((privateSelectedCount has 0 : ℤ) - (privateSelectedCount has (M - 1) : ℤ)) :=
      he ▸ (by omega)
    linarith
  refine ⟨hpos, fun hμ => ?_, fun hμ => ?_⟩
  · have h1 : (0 : ℤ) < (privateSelectedCount has 0 : ℤ) - (privateSelectedCount has (M - 1) : ℤ) :=
      pos_of_mul_pos_right hpos hμ.le
    omega
  · have h1 : (privateSelectedCount has 0 : ℤ) - (privateSelectedCount has (M - 1) : ℤ) < 0 := by
      by_contra h
      push Not at h
      have := mul_nonpos_of_nonpos_of_nonneg hμ.le h
      linarith
    omega

end UnitEnergy

/-- **The hypotheses of the count excess are satisfiable by a drifting seat.**  Three private
windows of width one with scalar-unit occupancies `1, 1, 0`: the traces hold with
`c 1 0 = c 2 0 = 1`, the bias is `2 μ` with `μ = 1`, every adjacent difference is lower triangular,
the diagonal increments are the occupancy increments, and a seat changes.  The conclusion
`0 < μ (n₀ - n_last)` holds (`1 · (1 - 0)`); the paired count `n₀ + n_last = 2 n` is the hypothesis
that no integer `n` satisfies here, which is what excludes the drift. -/
theorem mixed_unit_count_excess_witness :
    ∃ (A : ℕ → Matrix (Fin 1) (Fin 1) CohField) (c : ℕ → ℕ → CohField) (μ : ℤ)
      (has : ℕ → Fin 1 → Bool),
      BalancedPrivateTraces A c 3 0 ∧ c 1 0 + c (3 - 1) 0 = 2 * (μ : CohField) ∧
        (∀ j, j + 1 < 3 → BalancedPrivateUpperCut 0 (A (j + 1) - A j)) ∧
        (∀ j, j + 1 < 3 → ∀ i : Fin 1,
          (A (j + 1) - A j) i i = ((privateSelectedIncrement has j i : ℤ) : CohField)) ∧
        (∃ (j : Fin (3 - 1)) (i : Fin 1), has j.val i ≠ has (j.val + 1) i) ∧
        privateSelectedCount has 0 = 1 ∧ privateSelectedCount has (3 - 1) = 0 := by
  classical
  refine ⟨fun j => Matrix.of fun _ _ => -(if j < 2 then (1 : CohField) else 0),
    fun s q => if q = 0 ∧ (s = 1 ∨ s = 2) then 1 else 0, 1, fun j _ => decide (j < 2), ?_, ?_, ?_,
    ?_, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_⟩
    · intro j s q hs hjs hq _
      have hq0 : q = 0 := by omega
      subst hq0
      have hT : ordinaryStrideShift CohField 1 0 = (1 : Matrix (Fin 1) (Fin 1) CohField) := by
        ext a b
        simp [ordinaryStrideShift, Matrix.one_apply, Fin.ext_iff]
      rw [hT]
      simp only [Matrix.one_mul, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
        Matrix.trace, Matrix.diag_apply, Matrix.sub_apply, Matrix.of_apply]
      have : (j = 0 ∧ s = 1) ∨ (j = 0 ∧ s = 2) ∨ (j = 1 ∧ s = 1) := by omega
      rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> norm_num
    · intro j s v q hs hjs hv hvq hqw _
      omega
  · norm_num
  · intro j hj i k hik
    omega
  · intro j hj i
    simp only [Matrix.sub_apply, Matrix.of_apply, privateSelectedIncrement]
    have : j = 0 ∨ j = 1 := by omega
    rcases this with rfl | rfl <;> norm_num
  · exact ⟨⟨1, by omega⟩, 0, by simp⟩
  · simp [privateSelectedCount]
  · simp [privateSelectedCount]

end SkewRestorationBash
