/-
# Desnanot–Jacobi condensation

Formalizes the determinant identity behind
`shields-2026-edrei-spectral-classification.tex`, §5 `eq:Toda-new`:
\[
  D_{n,k}^2 = D_{n+1,k}D_{n-1,k} + D_{n,k-1}D_{n,k+1},
\]
which the paper obtains by applying Desnanot–Jacobi condensation to the
`(n+1)×(n+1)` staircase matrix.

For a square `M`, condensation reads
\[
  \det M \cdot \det M^{1,n}_{1,n}
    = \det M^1_1 \cdot \det M^n_n - \det M^1_n \cdot \det M^n_1,
\]
the superscripts and subscripts deleting rows and columns.

**What is proved here is the `3×3` case**, `det_condensation_three`, where the
two deleted-row-and-column minors are `2×2` and the doubly-deleted minor is the
single central entry.  That is the smallest instance with content, and it is the
one the staircase recursion of `eq:Toda-new` bottoms out on.

**The general case holds too**, over any commutative ring and with no condition on
`det A`.  It is proved in `Shields.LinearAlgebra.Matrix.DesnanotJacobi`, and the
adjugate-and-`cornerCleared` form the staircase argument consumes is re-exported
here: `desnanot_jacobi_adjugate`, and `desnanot_jacobi_adjugate_mul_det` with the
extra `det A` still in place.
-/
import Mathlib
import EdreiClass.Base.Staircase
import Shields.LinearAlgebra.Matrix.DesnanotJacobi

namespace EdreiClass

export Shields (adjugate_corner_last_last adjugate_corner_offdiag_mul adjugate_corner_zero_zero
  auxN auxN_eq_one_add auxU auxV cornerCleared cornerCleared_interior cornerCleared_last_col
  det_auxN det_cornerCleared_step det_mul_auxN det_mul_auxN_eq_interior det_of_basis_column
  desnanot_jacobi_adjugate desnanot_jacobi_adjugate_mul_det mul_auxN_apply)

variable {R : Type*} [CommRing R]

/-
[COPIED] from exterior-sinc-hierarchies/lean/ExtSinc/Condensation.lean, apart from
the namespace and import renaming.  Building block reused here; not new mathematics
of this paper.

Not identical to the source: every declaration and every statement agrees, and the
docstrings name this paper's own labels for the two equations involved.  The proof of
`corner_minor_three` goes through `rw` and `simp` rather than the source's term-mode
`Matrix.det_fin_two _`.
-/

/-- **Desnanot–Jacobi condensation at `3×3`.**  Paper §5 `eq:Toda-new`, base case.

With rows and columns indexed `0,1,2`, deleting the first or last of each leaves
four `2×2` corner minors, and deleting both leaves the central entry `M 1 1`:
\[
  \det M \cdot M_{11}
    = \det M^0_0 \cdot \det M^2_2 - \det M^0_2 \cdot \det M^2_0.
\]
Written out on the entries, so it is checked as a polynomial identity rather than
through the adjugate. -/
theorem det_condensation_three (M : Matrix (Fin 3) (Fin 3) R) :
    M.det * M 1 1 =
      (M 1 1 * M 2 2 - M 1 2 * M 2 1) * (M 0 0 * M 1 1 - M 0 1 * M 1 0)
        - (M 1 0 * M 2 1 - M 1 1 * M 2 0) * (M 0 1 * M 1 2 - M 0 2 * M 1 1) := by
  rw [Matrix.det_fin_three]
  ring

/-- The four `2×2` blocks of `det_condensation_three` are the corner minors of `M`
obtained by deleting one outer row and one outer column: this states the
top-left one as an actual submatrix determinant, so the identity above is
recognizable as condensation and not merely a polynomial coincidence. -/
theorem corner_minor_three (M : Matrix (Fin 3) (Fin 3) R) :
    (M.submatrix ![0, 1] ![0, 1]).det = M 0 0 * M 1 1 - M 0 1 * M 1 0 := by
  rw [Matrix.det_fin_two]
  simp

/-! ### The rank-two staircase minor, and `eq:Toda-new` at `k = 1`

Condensation is applied in the paper to the staircase matrix.  At rank two the
minor is a `2×2` determinant that evaluates in closed form, and `eq:Toda-new` at
`k = 1` then follows by ring arithmetic from `D_{n,0} = 1` and `D_{n,1} = B_n`. -/

/-- **Paper §1 `eq:intro-staircase` at `k = 2`.**  The rank-two staircase minor is
`D_{n,2}(p) = B_n² − B_{n+1}B_{n−1}` for `n ≥ 1`. -/
theorem staircaseMinor_two (p : ℝ) (d : ℕ → ℝ) (n : ℕ) (hn : 1 ≤ n) :
    staircaseMinor p d 2 n
      = PowerSeries.coeff n (pencilInv p d) ^ 2
        - PowerSeries.coeff (n + 1) (pencilInv p d)
          * PowerSeries.coeff (n - 1) (pencilInv p d) := by
  have h10 : n + 0 - 1 = n - 1 := by omega
  have h11 : n + 1 - 1 = n := by omega
  rw [staircaseMinor, Matrix.det_fin_two]
  simp only [Matrix.of_apply, staircaseEntry, Fin.val_zero, Fin.val_one,
    Nat.add_zero, Nat.sub_zero, ite_eq_right (by omega : ¬ n < 0),
    ite_eq_right (by omega : ¬ n + 1 < 0), ite_eq_right (by omega : ¬ n < 1),
    ite_eq_right (by omega : ¬ n + 1 < 1), h11]
  ring

/-- **Paper §5 `eq:Toda-new` at `k = 1`.**  `D_{n,1}² = D_{n+1,1}D_{n−1,1} +
D_{n,0}D_{n,2}`, with the paper's conventions `D_{n,0} = 1` and `D_{n,1} = B_n`.
This is the base rung of the condensation recursion, proved from the closed forms
rather than assumed. -/
theorem toda_rank_one (p : ℝ) (d : ℕ → ℝ) (n : ℕ) (hn : 1 ≤ n) :
    staircaseMinor p d 1 n ^ 2
      = staircaseMinor p d 1 (n + 1) * staircaseMinor p d 1 (n - 1)
        + 1 * staircaseMinor p d 2 n := by
  rw [staircaseMinor_one, staircaseMinor_one, staircaseMinor_one,
    staircaseMinor_two p d n hn]
  ring

/-- **Paper §1 `eq:intro-staircase` at `k = 3`.**  The rank-three staircase minor,
expanded on the entries `B_{n+j-i}`. -/
theorem staircaseMinor_three (p : ℝ) (d : ℕ → ℝ) (n : ℕ) (hn : 2 ≤ n) :
    staircaseMinor p d 3 n
      = PowerSeries.coeff n (pencilInv p d) *
          (PowerSeries.coeff n (pencilInv p d) * PowerSeries.coeff n (pencilInv p d)
            - PowerSeries.coeff (n + 1) (pencilInv p d)
              * PowerSeries.coeff (n - 1) (pencilInv p d))
        - PowerSeries.coeff (n + 1) (pencilInv p d) *
          (PowerSeries.coeff (n - 1) (pencilInv p d) * PowerSeries.coeff n (pencilInv p d)
            - PowerSeries.coeff (n + 1) (pencilInv p d)
              * PowerSeries.coeff (n - 2) (pencilInv p d))
        + PowerSeries.coeff (n + 2) (pencilInv p d) *
          (PowerSeries.coeff (n - 1) (pencilInv p d) * PowerSeries.coeff (n - 1) (pencilInv p d)
            - PowerSeries.coeff n (pencilInv p d)
              * PowerSeries.coeff (n - 2) (pencilInv p d)) := by
  rw [staircaseMinor, Matrix.det_fin_three]
  simp only [Matrix.of_apply, staircaseEntry, Fin.val_zero, Fin.val_one, Fin.val_two,
    Nat.add_zero, Nat.sub_zero,
    ite_eq_right (by omega : ¬ n < 0), ite_eq_right (by omega : ¬ n + 1 < 0),
    ite_eq_right (by omega : ¬ n + 2 < 0), ite_eq_right (by omega : ¬ n < 1),
    ite_eq_right (by omega : ¬ n + 1 < 1), ite_eq_right (by omega : ¬ n + 2 < 1),
    ite_eq_right (by omega : ¬ n < 2), ite_eq_right (by omega : ¬ n + 1 < 2),
    ite_eq_right (by omega : ¬ n + 2 < 2),
    show n + 1 - 1 = n from by omega, show n + 2 - 1 = n + 1 from by omega,
    show n + 1 - 2 = n - 1 from by omega, show n + 2 - 2 = n from by omega]
  ring

/-- **Paper §5 `eq:Toda-new` at `k = 2`.**  `D_{n,2}² = D_{n+1,2}D_{n−1,2} + D_{n,1}D_{n,3}`.

This is Desnanot–Jacobi condensation applied to the `3×3` staircase matrix, which
is exactly how the paper derives `eq:Toda-new`: the four corner minors of that matrix
are `D_{n,2}` twice, `D_{n−1,2}` and `D_{n+1,2}`, and its central entry is
`D_{n,1} = B_n`. -/
theorem toda_rank_two (p : ℝ) (d : ℕ → ℝ) (n : ℕ) (hn : 2 ≤ n) :
    staircaseMinor p d 2 n ^ 2
      = staircaseMinor p d 2 (n + 1) * staircaseMinor p d 2 (n - 1)
        + staircaseMinor p d 1 n * staircaseMinor p d 3 n := by
  have h1 : (1 : ℕ) ≤ n := by omega
  have hm1 : (1 : ℕ) ≤ n - 1 := by omega
  rw [staircaseMinor_two p d n h1, staircaseMinor_one,
    staircaseMinor_two p d (n + 1) (by omega), staircaseMinor_two p d (n - 1) hm1,
    staircaseMinor_three p d n hn,
    show n + 1 + 1 = n + 2 from by omega, show n + 1 - 1 = n from by omega,
    show n - 1 + 1 = n from by omega, show n - 1 - 1 = n - 2 from by omega]
  ring

/-! ### The adjugate as a cofactor

Jacobi's minor identity — the route to general Desnanot--Jacobi — starts from the
fact that an adjugate entry is a signed deleted minor, and from the four corner
entries of the adjugate being the four corner minors.  Those, and the fact that
`cornerCleared` leaves the interior alone, are re-exported above. -/

/-! ### Jacobi's `2×2` minor identity

General Desnanot--Jacobi rests on Jacobi's identity for the `2×2` corner minor of
the adjugate, which `Shields.LinearAlgebra.Matrix.DesnanotJacobi` proves through an
auxiliary matrix whose columns `0` and `last` are the corresponding columns of
`adjugate A` and whose other columns are standard basis vectors.  `mul_auxN_apply`
is the identity that makes the construction work, `det_mul_auxN_eq_interior` clears
the two corner columns, and `det_auxN` needs no induction over the `m`
standard-basis columns: `auxN A` differs from the identity in exactly two columns,
so Weinstein--Aronszajn (`Matrix.det_one_add_mul_comm`) trades the `(m+2)×(m+2)`
determinant for a `2×2` one in a single move.

Canceling the surviving `det A` is the only step that could cost hypotheses, and
it does not: the cancellation is performed once in the generic matrix
`Matrix.mvPolynomialX`, whose entries are independent indeterminates over `ℤ`, so
the ring is an integral domain and the determinant is nonzero there.  Every `A` is
an evaluation of that matrix, and adjugate, determinant and `cornerCleared` all
commute with the evaluation homomorphism.

`desnanot_jacobi_adjugate` is the resulting identity in the adjugate-and-`cornerCleared`
form the staircase argument consumes, and `desnanot_jacobi_adjugate_mul_det` is the same
identity with the extra `det A` still in place.  Both are re-exported above. -/

end EdreiClass
