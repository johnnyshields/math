/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Domino/Phases.lean (neutral strip)
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Data.Matrix.Mul
import Mathlib.Algebra.BigOperators.Fin

/-!
# The cyclic ring `𝒜 = K⟦t⟧[z] / (z^p - t)` in phases

Formalizes `shields-2026-skew-restoration-clock.tex`, «Two-copy comparisons and prime pitch»
(`sec:domino`, "Work in `𝒜`" and the phase of an ordinary series).

`𝒜` is `K⟦X⟧` with `t = X^p`.  The phase `i` of `u ∈ K⟦X⟧` is `Σ_{j ≥ 0} u_{j p + i} t^j`
(`phase`), a series in `t`.  Multiplication by `g` is the `K⟦t⟧`-linear map with matrix `phaseMat g`
on the `p` phases: the coefficient of `z^i · g` at phase `j` has the series
`Σ_n g_{n p + j - i} t^n` (`phaseMat`), with `g_d = 0` for `d < 0`.  `phase_mul` states
`phase (g u) = phaseMat g · phase u`: the representation is multiplicative on the nose, so all
operators built from `phaseMat` are `K⟦t⟧`-linear.

Sorry-free.
-/

namespace SkewRestorationClock.Domino

open PowerSeries

variable {K : Type*} [Field K] {p : ℕ}

/-- The phase `i` of `u`: the series `Σ_j u_{j p + i} t^j` in the variable `t = X^p`. -/
noncomputable def phase (p : ℕ) (u : K⟦X⟧) (i : ℕ) : K⟦X⟧ :=
  PowerSeries.mk fun j => coeff (j * p + i) u

/-- The matrix over `K⟦t⟧` of multiplication by `g` on the phases: entry `(j, i)` is
`Σ_n g_{n p + j - i} t^n` (zero terms for negative degree). -/
noncomputable def phaseMat (p : ℕ) (g : K⟦X⟧) : Matrix (Fin p) (Fin p) K⟦X⟧ :=
  Matrix.of fun j i =>
    PowerSeries.mk fun n => if (i : ℕ) ≤ n * p + j then coeff (n * p + j - i) g else 0

theorem coeff_phase (u : K⟦X⟧) (i j : ℕ) : coeff j (phase p u i) = coeff (j * p + i) u := by
  simp [phase]

theorem coeff_phaseMat (g : K⟦X⟧) (j i : Fin p) (n : ℕ) :
    coeff n (phaseMat p g j i) =
      if (i : ℕ) ≤ n * p + j then coeff (n * p + j - i) g else 0 := by
  simp [phaseMat]

/-- A sum over `[0, (n+1) p)` is the double sum over blocks and offsets. -/
theorem sum_range_block {M : Type*} [AddCommMonoid M] (F : ℕ → M) (p n : ℕ) :
    ∑ b ∈ Finset.range ((n + 1) * p), F b =
      ∑ l ∈ Finset.range (n + 1), ∑ i ∈ Finset.range p, F (l * p + i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show (n + 1 + 1) * p = (n + 1) * p + p by ring, Finset.sum_range_add, ih,
      Finset.sum_range_succ _ (n + 1)]

/-- **`phase_mul`.**  The phases of a product are the matrix of the multiplier applied to the
phases: `phase (g u) = phaseMat g · phase u`. -/
theorem phase_mul (g u : K⟦X⟧) (j : Fin p) :
    phase p (g * u) j = ∑ i : Fin p, phaseMat p g j i * phase p u i := by
  ext n
  rw [coeff_phase, map_sum]
  have hj := j.2
  -- left side as a sum over `b ≤ n p + j`
  have hL : coeff (n * p + j) (g * u) =
      ∑ b ∈ Finset.range ((n + 1) * p),
        coeff b u * (if b ≤ n * p + j then coeff (n * p + j - b) g else 0) := by
    rw [mul_comm g u, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    have hsub : Finset.range (n * p + j).succ ⊆ Finset.range ((n + 1) * p) := by
      intro x hx
      simp only [Finset.mem_range, Nat.succ_eq_add_one, Nat.add_mul] at hx ⊢
      omega
    rw [← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun b hb => ?_
      have : b ≤ n * p + j := by simp only [Finset.mem_range] at hb; omega
      simp [this]
    · intro b _ hb
      have : ¬ b ≤ n * p + j := by simp only [Finset.mem_range] at hb; omega
      simp [this]
  rw [hL, sum_range_block]
  -- right side
  have hR : ∀ i : Fin p, coeff n (phaseMat p g j i * phase p u i) =
      ∑ l ∈ Finset.range (n + 1), coeff (l * p + i) u *
        (if l * p + (i : ℕ) ≤ n * p + j then coeff (n * p + j - (l * p + i)) g else 0) := by
    intro i
    rw [mul_comm, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    refine Finset.sum_congr rfl fun l hl => ?_
    have hl' : l ≤ n := by simp only [Finset.mem_range] at hl; omega
    simp only [coeff_phase, coeff_phaseMat]
    have e1 : (n - l) * p = n * p - l * p := Nat.sub_mul n l p
    have e2 : l * p ≤ n * p := Nat.mul_le_mul_right p hl'
    have hc : ((i : ℕ) ≤ (n - l) * p + j) ↔ (l * p + (i : ℕ) ≤ n * p + j) := by omega
    have hidx : (n - l) * p + j - i = n * p + j - (l * p + i) := by omega
    by_cases h : l * p + (i : ℕ) ≤ n * p + j
    · simp only [hc.mpr h, h, ↓reduceIte, hidx]
    · simp only [mt hc.mp h, h, ↓reduceIte]
  rw [Finset.sum_congr rfl fun i _ => hR i]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  exact (Fin.sum_univ_eq_sum_range (fun i => coeff (l * p + i) u *
    (if l * p + i ≤ n * p + j then coeff (n * p + j - (l * p + i)) g else 0)) p).symm

/-- The phases of the monomial `z^i`, `i < p`, are the standard basis vector. -/
theorem phase_X_pow (i j : Fin p) :
    phase p (X ^ (i : ℕ) : K⟦X⟧) j = if j = i then 1 else 0 := by
  ext n
  rw [coeff_phase, coeff_X_pow]
  have hi := i.2
  have hj := j.2
  by_cases h : j = i
  · subst h
    by_cases hn : n = 0
    · subst hn; simp
    · have : n * p + (j : ℕ) ≠ j := by
        have : 0 < n * p := Nat.mul_pos (Nat.pos_of_ne_zero hn) (by omega)
        omega
      have hp0 : p ≠ 0 := by omega
      simp [coeff_one, hn, hp0]
  · have : n * p + (j : ℕ) ≠ i := by
      intro e
      have hn : n = 0 := by
        by_contra hn
        have : p ≤ n * p := Nat.le_mul_of_pos_left p (Nat.pos_of_ne_zero hn)
        omega
      subst hn
      exact h (Fin.ext (by simpa using e))
    simp [this, h]

/-- **Multiplicativity.**  `g ↦ phaseMat g` is a ring homomorphism `𝒜 → M_p(K⟦t⟧)`. -/
theorem phaseMat_mul (g h : K⟦X⟧) : phaseMat p (g * h) = phaseMat p g * phaseMat p h := by
  ext j i : 2
  have h1 := phase_mul (g * h) (X ^ (i : ℕ)) j
  have h2 := phase_mul g (h * X ^ (i : ℕ)) j
  simp only [phase_X_pow, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true] at h1
  simp only [phase_mul h (X ^ (i : ℕ)), phase_X_pow, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h2
  rw [Matrix.mul_apply]
  rw [mul_assoc] at h1
  rw [← h1, h2]

theorem phaseMat_one : phaseMat p (1 : K⟦X⟧) = 1 := by
  refine Matrix.ext fun j i => PowerSeries.ext fun n => ?_
  rw [coeff_phaseMat, Matrix.one_apply]
  have hi := i.2
  have hj := j.2
  by_cases h : j = i
  · subst h
    by_cases hn : n = 0
    · subst hn; simp
    · have : 0 < n * p := Nat.mul_pos (Nat.pos_of_ne_zero hn) (by omega)
      have h1 : ¬ (n * p + (j : ℕ) - j = 0) := by omega
      have hp0 : p ≠ 0 := by omega
      simp [coeff_one, hn, hp0]
  · have h1 : ¬ (n * p + (j : ℕ) - i = 0) ∨ ¬ ((i : ℕ) ≤ n * p + j) := by
      by_cases hle : (i : ℕ) ≤ n * p + j
      · left
        intro e
        have hn : n = 0 := by
          by_contra hn
          have : p ≤ n * p := Nat.le_mul_of_pos_left p (Nat.pos_of_ne_zero hn)
          omega
        subst hn
        exact h (Fin.ext (by omega))
      · right; exact hle
    rcases h1 with h1 | h1
    · by_cases hle : (i : ℕ) ≤ n * p + j <;> simp [coeff_one, h1, h, hle]
    · simp [h1, h]

/-- Multiplication by `1/u` inverts multiplication by `u`, for `u(0) ≠ 0`. -/
theorem phaseMat_inv_mul {u : K⟦X⟧} (hu : constantCoeff u ≠ 0) :
    phaseMat p u⁻¹ * phaseMat p u = 1 := by
  rw [← phaseMat_mul, PowerSeries.inv_mul_cancel _ hu, phaseMat_one]

end SkewRestorationClock.Domino
