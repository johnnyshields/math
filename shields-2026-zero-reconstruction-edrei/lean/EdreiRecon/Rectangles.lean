import EdreiRecon.Core
import EdreiRecon.TSystem
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Rectangle tests and completeness through largest hook length four

Formalizes `shields-2026-zero-reconstruction-edrei.tex`, Appendix A
(`app:spectral-tests`): the rectangle tests `eq:app-Rrk`, their closed forms
`eq:app-hook4-rectangles`, and Proposition `prop:first-boundary-levels`, that
nonnegativity of the rectangles of largest hook length at most four forces
nonnegativity of every straight-Schur determinant in that range.

Everything is a determinant in the reconstructed coefficients of `eq:dhat-mu`.  The
paper works in

    a = dhat₂,  b = dhat₃,  c = dhat₄,

with `dhat₀ = dhat₁ = 1` and `dhatⱼ = 0` for `j < 0`, so each test is a polynomial in
`a, b, c` and the whole of `prop:first-boundary-levels` is finite algebra over `ℚ`.

The tests here are **computed from the determinant**, not transcribed: `R_two_one`
through `R_three_two` derive `eq:app-hook4-rectangles` from `eq:app-Rrk`, and the five
non-rectangular shapes are Jacobi--Trudi minors of the same sequence.  What is taken
from the paper rather than proved here is that this sequence is the reconstructed
coefficient sequence of a measure, and that these determinants are the Schur
determinants `𝒮_λ` — the Jacobi--Trudi parametrization itself is not formalized.

Sorry-free.
-/

namespace EdreiRecon

variable (a b c : ℚ)

/-- The reconstructed coefficient sequence of `eq:dhat-mu` in the paper's low-order
variables, padded with `dhatⱼ = 0` for `j < 0` and normalized by `dhat₀ = dhat₁ = 1`. -/
def dh : ℤ → ℚ
  | 0 => 1
  | 1 => 1
  | 2 => a
  | 3 => b
  | 4 => c
  | _ => 0

/-- The rectangle test `R_{r,k} = 𝒮_{(k^r)} = det[dhat_{k+j-i}]` of `eq:app-Rrk`. -/
def R (r : ℕ) (k : ℤ) : ℚ := toeplitzMinor (dh a b c) r k

/-! ### `prop:app-T-system`

`eq:app-T-system` is the Desnanot--Jacobi condensation of the Toeplitz minors, so it is
an identity of an arbitrary sequence.  `TSystem` proves it for every rank over an
arbitrary commutative ring; the two statements here are its `r = 2` instances, kept
because the hook-4 argument below cites them at that rank. -/

/-- `eq:app-T-system` at `r = 2`:
`R_{2,k}² = R_{2,k-1}R_{2,k+1} + R_{1,k}R_{3,k}`, for every sequence and every `k`. -/
theorem t_system_two (d : ℤ → ℚ) (k : ℤ) :
    toeplitzMinor d 2 k ^ 2
      = toeplitzMinor d 2 (k - 1) * toeplitzMinor d 2 (k + 1)
        + toeplitzMinor d 1 k * toeplitzMinor d 3 k :=
  t_system d 1 k

/-- `eq:app-zero-propagation` at `r = 2`: with every rectangle nonnegative, a vanishing
`R_{2,k}` forces both companion products to vanish, so a rectangular zero cannot occur
in isolation. -/
theorem zero_propagation_two (d : ℤ → ℚ) (k : ℤ)
    (hkm : 0 ≤ toeplitzMinor d 2 (k - 1)) (hkp : 0 ≤ toeplitzMinor d 2 (k + 1))
    (h1 : 0 ≤ toeplitzMinor d 1 k) (h3 : 0 ≤ toeplitzMinor d 3 k)
    (hz : toeplitzMinor d 2 k = 0) :
    toeplitzMinor d 2 (k - 1) * toeplitzMinor d 2 (k + 1) = 0 ∧
      toeplitzMinor d 1 k * toeplitzMinor d 3 k = 0 :=
  zero_propagation d 1 k hkm hkp h1 h3 hz

/-! ### The closed forms of `eq:app-hook4-rectangles`, derived from `eq:app-Rrk`. -/

theorem R_one_two : R a b c 1 2 = a := by simp [R, toeplitzMinor, dh]

theorem R_two_one : R a b c 2 1 = 1 - a := by simp [R, toeplitzMinor, Matrix.det_fin_two, dh]

theorem R_one_three : R a b c 1 3 = b := by simp [R, toeplitzMinor, dh]

theorem R_two_two : R a b c 2 2 = a ^ 2 - b := by
  simp [R, toeplitzMinor, Matrix.det_fin_two, dh]; ring

theorem R_three_one : R a b c 3 1 = 1 - 2 * a + b := by
  simp [R, toeplitzMinor, Matrix.det_fin_three, dh]; ring

theorem R_one_four : R a b c 1 4 = c := by simp [R, toeplitzMinor, dh]

theorem R_two_three : R a b c 2 3 = b ^ 2 - a * c := by
  simp [R, toeplitzMinor, Matrix.det_fin_two, dh]; ring

theorem R_three_two : R a b c 3 2 = a ^ 3 - 2 * a * b - a * c + b ^ 2 + c := by
  simp [R, toeplitzMinor, Matrix.det_fin_three, dh]; ring

/-! ### The five non-rectangular shapes with `h₁₁ ≤ 4`, as Jacobi--Trudi minors
`𝒮_λ = det[dhat_{λᵢ - i + j}]` of the same sequence. -/

/-- `𝒮₍₂,₁₎ = a - b`. -/
def S21 : ℚ := Matrix.det !![dh a b c 2, dh a b c 3; dh a b c 0, dh a b c 1]

/-- `𝒮₍₃,₁₎ = b - c`. -/
def S31 : ℚ := Matrix.det !![dh a b c 3, dh a b c 4; dh a b c 0, dh a b c 1]

/-- `𝒮₍₃,₂₎ = ab - c`. -/
def S32 : ℚ := Matrix.det !![dh a b c 3, dh a b c 4; dh a b c 1, dh a b c 2]

/-- `𝒮₍₂,₁,₁₎ = -a² + a - b + c`. -/
def S211 : ℚ :=
  Matrix.det !![dh a b c 2, dh a b c 3, dh a b c 4;
                dh a b c 0, dh a b c 1, dh a b c 2;
                dh a b c (-1), dh a b c 0, dh a b c 1]

/-- `𝒮₍₂,₂,₁₎ = a² - ab - b + c`. -/
def S221 : ℚ :=
  Matrix.det !![dh a b c 2, dh a b c 3, dh a b c 4;
                dh a b c 1, dh a b c 2, dh a b c 3;
                dh a b c (-1), dh a b c 0, dh a b c 1]

theorem S21_eq : S21 a b c = a - b := by simp [S21, Matrix.det_fin_two, dh]

theorem S31_eq : S31 a b c = b - c := by simp [S31, Matrix.det_fin_two, dh]

theorem S32_eq : S32 a b c = a * b - c := by
  simp [S32, Matrix.det_fin_two, dh]; ring

theorem S211_eq : S211 a b c = -a ^ 2 + a - b + c := by
  simp [S211, Matrix.det_fin_three, dh]; ring

theorem S221_eq : S221 a b c = a ^ 2 - a * b - b + c := by
  simp [S221, Matrix.det_fin_three, dh]; ring

/-! ### `prop:first-boundary-levels` -/

/-- `eq:app-ab-region`: the rectangles force `b ≤ a² ≤ a` when `0 < a < 1`. -/
theorem ab_region (ha : 0 < a) (ha1 : a < 1) (h22 : 0 ≤ R a b c 2 2) :
    b ≤ a ^ 2 ∧ a ^ 2 ≤ a := by
  rw [R_two_two] at h22
  constructor
  · linarith
  · nlinarith

/-- The interior case of `prop:first-boundary-levels`.  On `0 < a < 1`, nonnegativity of
the rectangles of `eq:app-hook4-rectangles` forces nonnegativity of all five
non-rectangular straight shapes with largest hook length at most four.

The chain is the paper's: `eq:app-ab-region` and `eq:app-c-upper` give the first three,
and `eq:app-c-lower` with the factorizations `eq:app-factor-211` and
`eq:app-factor-221` give the last two. -/
theorem first_boundary_levels_interior
    (ha : 0 < a) (ha1 : a < 1) (hb : 0 ≤ b)
    (h22 : 0 ≤ R a b c 2 2) (h31 : 0 ≤ R a b c 3 1)
    (h23 : 0 ≤ R a b c 2 3) (h32 : 0 ≤ R a b c 3 2) :
    0 ≤ S21 a b c ∧ 0 ≤ S31 a b c ∧ 0 ≤ S32 a b c ∧
      0 ≤ S211 a b c ∧ 0 ≤ S221 a b c := by
  rw [R_two_two] at h22
  rw [R_three_one] at h31
  rw [R_two_three] at h23
  rw [R_three_two] at h32
  have hba : b ≤ a := by nlinarith
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [S21_eq]; linarith
  · rw [S31_eq]; nlinarith [sq_nonneg b, sq_nonneg (a - b)]
  · rw [S32_eq]; nlinarith [sq_nonneg b]
  · rw [S211_eq]
    nlinarith [mul_nonneg (by linarith : (0:ℚ) ≤ a - b) (by linarith : (0:ℚ) ≤ 1 + b - 2 * a)]
  · rw [S221_eq]
    nlinarith [mul_nonneg (by linarith : (0:ℚ) ≤ a ^ 2 - b) (by linarith : (0:ℚ) ≤ 1 + b - 2 * a)]

/-- The endpoint `a = 0` of `prop:first-boundary-levels`.  The paper reads `a = m₁ = 0`
as forcing the measure to be `δ₀`, whence `b = c = 0` by
`prop:app-Lagrange-coefficients`; that implication is measure-theoretic and is an input
here, not a Lean statement.  Given it, all five determinants vanish. -/
theorem first_boundary_levels_zero :
    S21 0 0 0 = 0 ∧ S31 0 0 0 = 0 ∧ S32 0 0 0 = 0 ∧ S211 0 0 0 = 0 ∧ S221 0 0 0 = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [S21_eq, S31_eq, S32_eq, S211_eq, S221_eq]

/-- The endpoint `a = 1`, where the paper's measure is `δ₁` and `b = c = 1`.  Same
proviso as `first_boundary_levels_zero`: the implication from `a = 1` is the paper's,
not Lean's.  All five determinants are then nonnegative. -/
theorem first_boundary_levels_one :
    0 ≤ S21 1 1 1 ∧ 0 ≤ S31 1 1 1 ∧ 0 ≤ S32 1 1 1 ∧ 0 ≤ S211 1 1 1 ∧ 0 ≤ S221 1 1 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [S21_eq, S31_eq, S32_eq, S211_eq, S221_eq]

end EdreiRecon
