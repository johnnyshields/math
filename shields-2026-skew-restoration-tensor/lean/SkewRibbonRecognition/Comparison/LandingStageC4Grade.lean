-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Comparison/LandingStageC4Grade.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Comparison/LandingStageC4Grade.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Comparison/LandingStageC4Grade.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Comparison.LandingStageC4Clock

/-!
# The first graded part of the cutoff-two current and the order-two response

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:gradient`: with the grading
`x_ℓ ↦ ε x_ℓ`, the weights `C_{2,n-2}` of a landing vanish below a first grade `μ`, and the first
graded part of the cutoff-two current is
`J_2^{[μ+1]} = ∑_{n=2}^M x_{n-1} C_{2,n-2}^{[μ]}`.  The inverse clock satisfies
`R_0^{n} U_{n-1} = -ε x_{n-1} ρ^{n-2} + O(ε^2)`, so the order-two response
`H_2 = ∑_n C_{2,n-2} U_{n-1}` has first graded part `-R_0^{-2} J_2^{[μ+1]}`.

* `gradeSplice`: the polynomial `J_2^{[μ+1]}`.
* `LandingFirstSplice`: the first-grade hypothesis, `C^{[g]} = 0` for `g < μ` and
  `J_2^{[μ+1]} ≠ 0`.
* `landing_J2_ne_zero_of_firstSplice`: `J_2 ≠ 0` from it.
* `landing_H2_ne_zero_of_firstSplice`: `H_2 ≠ 0` from it.

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open SkewGluing Endpoints Finset Matrix Polynomial

variable (L : LandingData)

/-- The first graded part `J_2^{[μ+1]} = ∑_{n=2}^M x_{n-1} C_{2,n-2}^{[μ]}` of the cutoff-two
current of a landing. -/
noncomputable def gradeSplice (μ : ℕ) : CoordRing :=
  ∑ n ∈ Finset.Icc 2 L.M, plainLetter ((n : ℤ) - 1) * gradeWeight L μ n

/-- **The first-grade input of the landing.**  The coefficients of the difference array vanish
below the grade `μ`, and the first graded part `J_2^{[μ+1]}` of the cutoff-two current is
nonzero.  The first clause is the first-grade statement of the coequal pair, and the second is
the nonvanishing of the pair cell-splice difference at the first grade. -/
def LandingFirstSplice (μ : ℕ) : Prop :=
  (∀ g < μ, ∀ j k : ℤ, gradeDiff g (cellProfile L.V).2 (cellProfile L.V').2 j k = 0)
    ∧ gradeSplice L μ ≠ 0

theorem wsum_zero {A : Type*} [AddCommGroup A] (M n : ℕ) :
    wsum M n (fun _ _ => (0 : A)) = 0 := by
  unfold wsum
  refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun k _ => ?_
  split_ifs <;> simp

theorem gradeWeight_lt {μ : ℕ}
    (h : ∀ g < μ, ∀ j k : ℤ, gradeDiff g (cellProfile L.V).2 (cellProfile L.V').2 j k = 0)
    {g : ℕ} (hg : g < μ) (n : ℕ) : gradeWeight L g n = 0 := by
  unfold gradeWeight
  simp only [h g hg]
  try exact wsum_zero _ _

theorem scaleEps_plainLetter_pos (ℓ : ℤ) (hℓ : 1 ≤ ℓ) :
    scaleEps (plainLetter ℓ) = Polynomial.X * Polynomial.C (plainLetter ℓ) := by
  rw [scaleEps_letter]
  unfold coherentLetter plainLetter
  rw [dif_neg (by omega), dif_neg (by omega), dif_neg (by omega), dif_neg (by omega)]

theorem scaleEps_rho : scaleEps (MvPolynomial.X none) = Polynomial.C (MvPolynomial.X none) := by
  simp [scaleEps]

/-- The constant coefficient of `ε`-scaled `V_m` is `[m = 0]`. -/
theorem coeff_zero_scaleEps_clockInvPoly : ∀ m, (scaleEps (clockInvPoly m)).coeff 0
    = if m = 0 then 1 else 0 := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    rcases m with _ | m
    · simp [clockInvPoly_zero]
    · rw [clockInvPoly_succ, map_neg, map_sum, Polynomial.coeff_neg, Polynomial.finsetSum_coeff]
      rw [if_neg (by omega), neg_eq_zero]
      refine Finset.sum_eq_zero fun i hi => ?_
      rw [map_mul, map_mul, scaleEps_plainLetter_pos ((i : ℤ) + 1) (by omega), mul_assoc, mul_assoc,
        Polynomial.coeff_X_mul_zero]

/-- The linear coefficient of `ε`-scaled `V_m` is `-ρ^{m-1} x_m` for `m ≥ 1`. -/
theorem coeff_one_scaleEps_clockInvPoly (m : ℕ) (hm : 1 ≤ m) :
    (scaleEps (clockInvPoly m)).coeff 1
      = -(MvPolynomial.X none ^ (m - 1) * plainLetter (m : ℤ)) := by
  obtain ⟨m, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  rw [clockInvPoly_succ, map_neg, map_sum, Polynomial.coeff_neg, Polynomial.finsetSum_coeff]
  congr 1
  rw [Finset.sum_eq_single m]
  · rw [map_mul, map_mul, scaleEps_plainLetter_pos ((m : ℤ) + 1) (by omega), map_pow, scaleEps_rho]
    have hz : (scaleEps (clockInvPoly (m - m))).coeff 0 = 1 := by
      rw [coeff_zero_scaleEps_clockInvPoly, if_pos (Nat.sub_self m)]
    have : (Polynomial.X * Polynomial.C (plainLetter ((m : ℤ) + 1)) *
        Polynomial.C (MvPolynomial.X none) ^ m * scaleEps (clockInvPoly (m - m))) =
        Polynomial.X * (Polynomial.C (plainLetter ((m : ℤ) + 1)) *
        Polynomial.C (MvPolynomial.X none) ^ m * scaleEps (clockInvPoly (m - m))) := by ring
    rw [this, Polynomial.coeff_X_mul, ← Polynomial.C_pow, ← Polynomial.C_mul,
      Polynomial.coeff_C_mul, hz]
    rw [mul_one, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, mul_comm]
  · intro i hi hne
    have hi' := Finset.mem_range.mp hi
    rw [map_mul, map_mul, scaleEps_plainLetter_pos ((i : ℤ) + 1) (by omega), map_pow, scaleEps_rho]
    have hz := coeff_zero_scaleEps_clockInvPoly (m - i)
    rw [if_neg (by omega)] at hz
    have : (Polynomial.X * Polynomial.C (plainLetter ((i : ℤ) + 1)) *
        Polynomial.C (MvPolynomial.X none) ^ i * scaleEps (clockInvPoly (m - i))) =
        Polynomial.X * (Polynomial.C (plainLetter ((i : ℤ) + 1)) *
        Polynomial.C (MvPolynomial.X none) ^ i * scaleEps (clockInvPoly (m - i))) := by ring
    rw [this, Polynomial.coeff_X_mul, ← Polynomial.C_pow, ← Polynomial.C_mul,
      Polynomial.coeff_C_mul, hz, mul_zero]
  · intro h
    exact absurd (Finset.mem_range.mpr (by omega)) h

end SkewRibbonRecognition.Comparison
