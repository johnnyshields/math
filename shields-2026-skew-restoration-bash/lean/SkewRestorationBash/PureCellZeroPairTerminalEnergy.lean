/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.LiveCapAssembly
import SkewRestorationBash.PathEnergy
import SkewRestorationBash.EmptyRibbonEnergy

/-!
# Terminal block dipole in the original AU energy

The restriction to the common actual terminal interval precedes clearing.
At its genuine connected pole, the proper inverse does not contribute to
the cleared residue. The last-to-first physical shift leaves precisely
one double-pole path between the two first disputed coframe coefficients.
-/

open scoped Matrix BigOperators

namespace SkewRestorationBash

open Polynomial

section DoublePole

variable {L K : Type*} [Field L] [Field K] {w : ℕ}
local notation "Seat" => Fin (w + 1)
local notation "Mat" R => Matrix Seat Seat R

/-- Specialize the double-pole coefficient of an original matrix energy.
Every individual denominator is regular at the same actual pole. -/
theorem terminal_au_energy_specialize (e : L[X] →+* K) (he : Function.Injective e)
    (α : L) (X : ℕ → Mat K) (V : ℕ → Mat L) (T : Mat L) (N : ℕ)
    (hX : ∀ j ≤ N, HasClearedLiveMatrix e α (X j) (V j))
    (hEnergy : (∑ j ∈ Finset.range N, X (j + 1) * T.map (e.comp C) * (X (j + 1) - X j)) = 0) :
    (∑ j ∈ Finset.range N, V (j + 1) * T * (V (j + 1) - V j)) = 0 := by
  classical
  let ρ : L[X] →+* L := evalRingHom α
  let δ := e (Polynomial.X - Polynomial.C α)
  let T₀ : Mat L[X] := T.map C
  have hT : T₀.map e = T.map (e.comp C) := rfl
  have hTρ : T₀.map ρ = T := by
    ext i j
    exact Polynomial.eval_C
  have hstep (j : ℕ) (hj : j < N) : HasClearedLiveMatrix e α
      (δ • (X (j + 1) * T.map (e.comp C) * (X (j + 1) - X j)))
      (V (j + 1) * T * (V (j + 1) - V j)) := by
    obtain ⟨A, a, ha, heA, hrA⟩ := hX (j + 1) (Nat.succ_le_of_lt hj)
    obtain ⟨B, b, hb, heB, hrB⟩ := hX j hj.le
    refine ⟨A * T₀ * (b • A - a • B), a * (a * b), ?_, ?_, ?_⟩
    · simp only [eval_mul]; exact mul_ne_zero ha (mul_ne_zero ha hb)
    · have hD : (b • A - a • B).map e =
          (e a * e b * δ) • (X (j + 1) - X j) := by
        rw [Matrix.map_sub e (map_sub e), Matrix.map_smul' e b A (map_mul e),
          Matrix.map_smul' e a B (map_mul e), heA, heB]
        simp only [smul_smul, smul_sub, mul_assoc, δ]
        rw [mul_left_comm (e b) (e a)]
      rw [Matrix.map_mul, Matrix.map_mul, hD, heA, hT]
      simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, map_mul, δ]
      congr 1
      ring
    · have hD : (b • A - a • B).map ρ =
          (a.eval α * b.eval α) • (V (j + 1) - V j) := by
        rw [Matrix.map_sub ρ (map_sub ρ), Matrix.map_smul' ρ b A (map_mul ρ),
          Matrix.map_smul' ρ a B (map_mul ρ), hrA, hrB]
        change b.eval α • (a.eval α • V (j + 1)) - a.eval α • (b.eval α • V j) = _
        simp only [smul_smul, smul_sub, mul_comm (b.eval α) (a.eval α)]
      rw [Matrix.map_mul, Matrix.map_mul, hD, hrA, hTρ]
      simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, eval_mul, mul_assoc]
      rw [mul_comm (b.eval α) (a.eval α)]
  have hsum (s : Finset ℕ) (hs : ∀ j ∈ s, j < N) : HasClearedLiveMatrix e α
      (∑ j ∈ s, δ • (X (j + 1) * T.map (e.comp C) * (X (j + 1) - X j)))
      (∑ j ∈ s, V (j + 1) * T * (V (j + 1) - V j)) := by
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      exact hasClearedLiveMatrix_of_exact e α 0 (by simp) (by simp)
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      exact cleared_live_matrix_add e α (hstep a (hs a (Finset.mem_insert_self _ _)))
        (ih fun j hj => hs j (Finset.mem_insert_of_mem hj))
  have h := hsum (Finset.range N) (fun _ hj => Finset.mem_range.mp hj)
  rw [← Finset.smul_sum, hEnergy, smul_zero] at h
  have hzero : HasClearedLiveMatrix e α (0 : Mat K) 0 :=
    hasClearedLiveMatrix_of_exact e α 0 (by simp) (by simp)
  exact cleared_live_matrix_unique e he α h hzero

end DoublePole

section Dipole

variable {w : ℕ}
local notation "Seat" => Fin (w + 1)
private def terminalAUShift {K : Type*} [Semiring K] : Matrix Seat Seat K :=
  Matrix.vecMulVec (Pi.single (Fin.last w) 1) (Pi.single (0 : Seat) 1)

/-- At the first disputed coframe degree, the terminal shift has one
physical path. Opposite coframe deviations and zero exterior values then
force the exact sum of squares of the consecutive defects. -/
theorem terminal_au_dipole_of_residue_energy {K : Type*} [Field K]
    (inc : K →+* SkewCoframeRigidity.Coframe.CohField) (hinj : Function.Injective inc)
    (V : ℕ → Matrix Seat Seat K) (x : ℕ → K) (k l : Seat) (N : ℕ)
    (hFirst : x 0 = 0) (hLast : x N = 0)
    (hColumn : ∀ j ≤ N, V j k (Fin.last w) = -x j)
    (hRow : ∀ j ≤ N, V j 0 l = x j)
    (hEnergy : (∑ j ∈ Finset.range N,
      V (j + 1) * (terminalAUShift : Matrix Seat Seat K) * (V (j + 1) - V j)) = 0) :
    ∀ j ≤ N, x j = 0 := by
  have h := congrArg (fun A : Matrix Seat Seat K => A k l) hEnergy
  have hEntry (j : ℕ) (hj : j < N) :
      (V (j + 1) * (terminalAUShift : Matrix Seat Seat K) * (V (j + 1) - V j)) k l =
        -(x (j + 1) * (x (j + 1) - x j)) := by
    rw [terminalAUShift, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, Matrix.vecMulVec_apply,
      Matrix.mulVec_single_one, Matrix.single_one_vecMul]
    simp only [Matrix.col_apply, Matrix.row_apply, Matrix.sub_apply]
    rw [hColumn _ (Nat.succ_le_of_lt hj), hRow _ (Nat.succ_le_of_lt hj), hRow _ hj.le, neg_mul]
  have hsum : (∑ j ∈ Finset.range N, x (j + 1) * (x (j + 1) - x j)) = 0 := by
    simp only [Matrix.sum_apply, Matrix.zero_apply] at h
    rw [Finset.sum_congr rfl (fun j hj => hEntry j (Finset.mem_range.mp hj)),
      Finset.sum_neg_distrib, neg_eq_zero] at h
    exact h
  have hs := Finset.sum_congr (s₁ := Finset.range N) rfl fun j _ =>
    (show 2 * (x (j + 1) * (x (j + 1) - x j)) =
      (x (j + 1) ^ 2 - x j ^ 2) + (x (j + 1) - x j) ^ 2 by ring)
  rw [← Finset.mul_sum, hsum, mul_zero, Finset.sum_add_distrib,
    Finset.sum_range_sub (fun i => x i ^ 2) N,
    hFirst, hLast, sub_self, zero_add] at hs
  have hs0 : (∑ i : Fin N, (x (i.val + 1) - x i.val) ^ 2) = 0 := by
    rw [Fin.sum_univ_eq_sum_range (fun i => (x (i + 1) - x i) ^ 2) N]
    exact hs.symm
  have hs1 : (∑ i : Fin N, (inc (x (i.val + 1) - x i.val)) ^ 2) = 0 := by
    simpa only [map_sum, map_pow, map_zero] using congrArg inc hs0
  have hz (j : ℕ) (hj : j < N) : x (j + 1) - x j = 0 := by
    apply hinj
    simpa only [map_zero] using
      empty_eq_zero_of_sum_squares (fun i : Fin N => inc (x (i.val + 1) - x i.val)) hs1 ⟨j, hj⟩
  intro j
  induction j with
  | zero => intro _; exact hFirst
  | succ j ih => intro hj; exact (sub_eq_zero.mp (hz j (by omega))).trans (ih (by omega))

end Dipole

end SkewRestorationBash
