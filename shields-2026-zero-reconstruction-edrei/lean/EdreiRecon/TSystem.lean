import EdreiRecon.Core
import EdreiRecon.Condensation
import Mathlib.Algebra.Order.Ring.Defs
import Mathlib.Tactic.LinearCombination

/-!
# The rectangle T-system

Formalizes `shields-2026-zero-reconstruction-edrei.tex`, App. A
(`app:spectral-tests`, `prop:app-T-system`).

The rectangle tests of `eq:app-Rrk` are the Toeplitz minors
`R_{r,k} = 𝒮_{(k^r)} = det[d̂_{k+j-i}]_{i,j=0}^{r-1}` of `Core`, with `R_{0,k} = 1`.
`eq:app-T-system` asserts, for `r, k ≥ 1`,
\[
  R_{r,k}^2 = R_{r,k-1}R_{r,k+1} + R_{r-1,k}R_{r+1,k},
\]
and `eq:app-zero-propagation` its positivity consequence: if every rectangle is
nonnegative and `R_{r,k} = 0`, then both products on the right vanish.

Both are proved here for an arbitrary sequence `d : ℤ → R` over an arbitrary
commutative ring — `t_system` uses no hypothesis on `d` at all, and
`zero_propagation` only the order.  The T-system is the Desnanot--Jacobi
condensation of the `(r+2) × (r+2)` Toeplitz matrix at shift `k`: its five
relevant minors are again Toeplitz, because the entry `d_{k+j-i}` depends on the
index pair only through `j - i`.  Deleting the first row and column, or the last
row and column, leaves the same minor `R_{r+1,k}` — the paper's "Toeplitz
translation identifies the two equal central minors" — while the two
anti-diagonal deletions shift `k` by one in either direction and the interior
deletion drops the size by two.

Sorry-free.
-/

namespace EdreiRecon

open Matrix

variable {R : Type*}

/-- The Toeplitz matrix `[d_{k+j-i}]_{i,j=0}^{n-1}`, whose determinant is the
rectangle test `toeplitzMinor d n k` of `eq:app-Rrk`. -/
def toeplitzMatrix (d : ℤ → R) (n : ℕ) (k : ℤ) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j => d (k + (j : ℕ) - (i : ℕ))

/-! ### The five minors of the Toeplitz matrix that condensation consumes

`Fin.succ` omits the index `0`, `Fin.castSucc` omits the last index, and their
composite `fun i => i.castSucc.succ` omits both. -/

/-- Deleting the first row and the first column leaves the Toeplitz matrix one
size down at the same shift: both indices drop by one, and the entry depends only
on their difference. -/
theorem toeplitzMatrix_submatrix_succ_succ (d : ℤ → R) (n : ℕ) (k : ℤ) :
    (toeplitzMatrix d (n+1) k).submatrix Fin.succ Fin.succ = toeplitzMatrix d n k := by
  ext i j
  simp only [toeplitzMatrix, Matrix.submatrix_apply, Matrix.of_apply]
  congr 1
  simp only [Fin.val_succ]
  push_cast
  ring

/-- Deleting the last row and the last column leaves the same matrix as deleting
the first row and the first column.  This is the step the paper records as
"Toeplitz translation identifies the two equal central minors". -/
theorem toeplitzMatrix_submatrix_castSucc_castSucc (d : ℤ → R) (n : ℕ) (k : ℤ) :
    (toeplitzMatrix d (n+1) k).submatrix Fin.castSucc Fin.castSucc = toeplitzMatrix d n k := by
  ext i j
  simp only [toeplitzMatrix, Matrix.submatrix_apply, Matrix.of_apply]
  congr 1

/-- Deleting the first row and the last column shifts `k` down by one: the row
index gains one while the column index does not. -/
theorem toeplitzMatrix_submatrix_succ_castSucc (d : ℤ → R) (n : ℕ) (k : ℤ) :
    (toeplitzMatrix d (n+1) k).submatrix Fin.succ Fin.castSucc = toeplitzMatrix d n (k-1) := by
  ext i j
  simp only [toeplitzMatrix, Matrix.submatrix_apply, Matrix.of_apply]
  congr 1
  simp only [Fin.val_succ, Fin.val_castSucc]
  push_cast
  ring

/-- Deleting the last row and the first column shifts `k` up by one: the column
index gains one while the row index does not. -/
theorem toeplitzMatrix_submatrix_castSucc_succ (d : ℤ → R) (n : ℕ) (k : ℤ) :
    (toeplitzMatrix d (n+1) k).submatrix Fin.castSucc Fin.succ = toeplitzMatrix d n (k+1) := by
  ext i j
  simp only [toeplitzMatrix, Matrix.submatrix_apply, Matrix.of_apply]
  congr 1
  simp only [Fin.val_succ, Fin.val_castSucc]
  push_cast
  ring

/-- Deleting the first and last rows and the first and last columns leaves the
Toeplitz matrix two sizes down at the same shift. -/
theorem toeplitzMatrix_submatrix_interior (d : ℤ → R) (n : ℕ) (k : ℤ) :
    (toeplitzMatrix d (n+2) k).submatrix (fun i : Fin n => i.castSucc.succ)
        (fun j : Fin n => j.castSucc.succ)
      = toeplitzMatrix d n k := by
  ext i j
  simp only [toeplitzMatrix, Matrix.submatrix_apply, Matrix.of_apply]
  congr 1
  simp only [Fin.val_succ, Fin.val_castSucc]
  push_cast
  ring

/-! ### `prop:app-T-system` -/

variable [CommRing R]

theorem toeplitzMinor_eq_det (d : ℤ → R) (n : ℕ) (k : ℤ) :
    toeplitzMinor d n k = (toeplitzMatrix d n k).det := rfl

/-- **`eq:app-T-system`.**  For every sequence `d : ℤ → R` over a commutative
ring, every `r : ℕ` and every `k : ℤ`,
\[
  R_{r+1,k}^2 = R_{r+1,k-1}R_{r+1,k+1} + R_{r,k}R_{r+2,k}.
\]
The rank is written `r+1` rather than `r ≥ 1` so that the two neighboring ranks
are `r` and `r+2` without truncated subtraction; `t_system_of_one_le` restates it
in the paper's indices.

This is Desnanot--Jacobi condensation of the `(r+2) × (r+2)` Toeplitz matrix at
shift `k`, whose four corner minors are `R_{r+1,k}` twice, `R_{r+1,k-1}` and
`R_{r+1,k+1}`, and whose interior minor is `R_{r,k}`. -/
theorem t_system (d : ℤ → R) (r : ℕ) (k : ℤ) :
    toeplitzMinor d (r+1) k ^ 2
      = toeplitzMinor d (r+1) (k-1) * toeplitzMinor d (r+1) (k+1)
        + toeplitzMinor d r k * toeplitzMinor d (r+2) k := by
  have h := desnanot_jacobi (toeplitzMatrix d (r+2) k)
  rw [toeplitzMatrix_submatrix_interior, toeplitzMatrix_submatrix_succ_succ,
    toeplitzMatrix_submatrix_castSucc_castSucc, toeplitzMatrix_submatrix_succ_castSucc,
    toeplitzMatrix_submatrix_castSucc_succ] at h
  simp only [← toeplitzMinor_eq_det] at h
  linear_combination -h

/-- **`eq:app-T-system` in the paper's indices.**  For `r ≥ 1` and every `k`,
`R_{r,k}² = R_{r,k-1}R_{r,k+1} + R_{r-1,k}R_{r+1,k}`. -/
theorem t_system_of_one_le (d : ℤ → R) {r : ℕ} (hr : 1 ≤ r) (k : ℤ) :
    toeplitzMinor d r k ^ 2
      = toeplitzMinor d r (k-1) * toeplitzMinor d r (k+1)
        + toeplitzMinor d (r-1) k * toeplitzMinor d (r+1) k := by
  obtain ⟨s, rfl⟩ : ∃ s, r = s + 1 := ⟨r - 1, by omega⟩
  exact t_system d s k

/-- **`eq:app-zero-propagation`.**  With every rectangle in sight nonnegative, a
vanishing `R_{r+1,k}` forces both companion products to vanish: a rectangular zero
cannot occur in isolation. -/
theorem zero_propagation {R : Type*} [CommRing R] [PartialOrder R] [IsOrderedRing R]
    (d : ℤ → R) (r : ℕ) (k : ℤ)
    (hkm : 0 ≤ toeplitzMinor d (r + 1) (k - 1)) (hkp : 0 ≤ toeplitzMinor d (r + 1) (k + 1))
    (hlow : 0 ≤ toeplitzMinor d r k) (hhigh : 0 ≤ toeplitzMinor d (r + 2) k)
    (hz : toeplitzMinor d (r + 1) k = 0) :
    toeplitzMinor d (r+1) (k-1) * toeplitzMinor d (r+1) (k+1) = 0 ∧
      toeplitzMinor d r k * toeplitzMinor d (r+2) k = 0 := by
  have h := t_system d r k
  rw [pow_two, hz, mul_zero] at h
  exact (add_eq_zero_iff_of_nonneg (mul_nonneg hkm hkp) (mul_nonneg hlow hhigh)).mp h.symm

/-- `eq:app-zero-propagation` in the paper's indices. -/
theorem zero_propagation_of_one_le {R : Type*} [CommRing R] [PartialOrder R] [IsOrderedRing R]
    (d : ℤ → R) {r : ℕ} (hr : 1 ≤ r) (k : ℤ)
    (hkm : 0 ≤ toeplitzMinor d r (k - 1)) (hkp : 0 ≤ toeplitzMinor d r (k + 1))
    (hlow : 0 ≤ toeplitzMinor d (r - 1) k) (hhigh : 0 ≤ toeplitzMinor d (r + 1) k)
    (hz : toeplitzMinor d r k = 0) :
    toeplitzMinor d r (k-1) * toeplitzMinor d r (k+1) = 0 ∧
      toeplitzMinor d (r-1) k * toeplitzMinor d (r+1) k = 0 := by
  obtain ⟨s, rfl⟩ : ∃ s, r = s + 1 := ⟨r - 1, by omega⟩
  exact zero_propagation d s k hkm hkp hlow hhigh hz

/-! ### Axiom-footprint guards

Regression tests rather than documentation: a `sorry` anywhere in either proof
makes `#print axioms` report `sorryAx`, `#guard_msgs` then errors, and
`lake build` fails. -/

/-- info: 'Shields.desnanot_jacobi' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Shields.desnanot_jacobi

/-- info: 'EdreiRecon.t_system' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms t_system

/-- info: 'EdreiRecon.zero_propagation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms zero_propagation

end EdreiRecon
