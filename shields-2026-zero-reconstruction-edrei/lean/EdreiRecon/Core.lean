import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Coefficient sequences, Toeplitz minors, and Jacobi--Trudi determinants

Formalizes `shields-2026-zero-reconstruction-edrei.tex`, Appendix A
(`app:spectral-tests`), the definitional layer: the two determinants every
recognition statement in the paper is phrased in.

A *coefficient sequence* is a function `ℤ → R` supported on `ℕ`, the paper's
`d̂_j` of `eq:dhat-mu` with the convention `d̂_j = 0` for `j < 0`.  Two families of
determinants are formed from one:

* the Toeplitz minor `det[d_{k+j-i}]_{i,j=0}^{r-1}`, which at a coefficient
  sequence is the rectangle test `R_{r,k} = 𝒮_{(k^r)}` of `eq:app-Rrk`;
* the Jacobi--Trudi determinant `det[d_{λ_i-i+j}]_{i,j=1}^{r}`, which is the
  straight-Schur test `𝒮_λ` of `eq:Schur-mu`.

Both are stated for an arbitrary commutative ring and an arbitrary sequence: every
determinant identity the paper uses (the T-system of `eq:app-T-system`, the
rectangle closed forms of `eq:app-hook4-rectangles`) is an identity of sequences,
independent of the reconstruction that produces the particular one.

The indexing convention throughout is the paper's: rows and columns run from `0`,
`i` decreases the index and `j` increases it, and a partition is presented as a
weakly decreasing `Fin r → ℤ` padded with zeros.

Sorry-free.
-/

namespace EdreiRecon

variable {R : Type*} [CommRing R]

/-- The Toeplitz minor `det[d_{k+j-i}]_{i,j=0}^{r-1}` of a coefficient sequence.

At `d = d̂(μ)` this is the rectangle test `R_{r,k}(μ) = 𝒮_{(k^r)}(μ)` of
`eq:app-Rrk`; at `d = d` it is the staircase block `Δ_{n,k}` of
`eq:pencil-matrix`.  Stated for an arbitrary sequence because the identities it
satisfies are identities of sequences. -/
def toeplitzMinor (d : ℤ → R) (r : ℕ) (k : ℤ) : R :=
  Matrix.det (Matrix.of fun i j : Fin r => d (k + (j : ℕ) - (i : ℕ)))

/-- The Jacobi--Trudi determinant `det[d_{λ_i-i+j}]_{i,j=1}^{r}` of a coefficient
sequence against a partition presented as `lam : Fin r → ℤ`.

At `d = d̂(μ)` this is the straight-Schur test `𝒮_λ(μ)` of `eq:Schur-mu`.  Rows and
columns are indexed from `0`, so the paper's `λ_i - i + j` with `i, j` from `1`
reads `lam i - i + j` here. -/
def jacobiTrudi (d : ℤ → R) {r : ℕ} (lam : Fin r → ℤ) : R :=
  Matrix.det (Matrix.of fun i j : Fin r => d (lam i - (i : ℕ) + (j : ℕ)))

/-- A rectangle is the Jacobi--Trudi determinant of the constant partition, so the
two families of `Core` agree where they overlap: `𝒮_{(k^r)} = R_{r,k}`. -/
theorem jacobiTrudi_const (d : ℤ → R) (r : ℕ) (k : ℤ) :
    jacobiTrudi d (fun _ : Fin r => k) = toeplitzMinor d r k := by
  unfold jacobiTrudi toeplitzMinor
  congr 1
  ext i j
  simp only [Matrix.of_apply]
  ring_nf

/-- `R_{0,k} = 1`: the empty determinant.  This is the paper's convention
`R_{0,k} = R_{r,0} = 1` at `r = 0` (`eq:app-Rrk`). -/
@[simp] theorem toeplitzMinor_zero (d : ℤ → R) (k : ℤ) : toeplitzMinor d 0 k = 1 := by
  simp [toeplitzMinor]

/-- `R_{1,k} = d_k`. -/
@[simp] theorem toeplitzMinor_one (d : ℤ → R) (k : ℤ) : toeplitzMinor d 1 k = d k := by
  simp [toeplitzMinor]

/-- The `2 × 2` Toeplitz minor in closed form. -/
theorem toeplitzMinor_two (d : ℤ → R) (k : ℤ) :
    toeplitzMinor d 2 k = d k * d k - d (k + 1) * d (k - 1) := by
  simp only [toeplitzMinor, Matrix.det_fin_two, Matrix.of_apply]
  norm_num

/-- A coefficient sequence normalized as in `eq:dhat-mu`: supported on `ℕ`, with
`d̂_0 = 1`.  The paper's `d̂_1 = 1` is the extra normalization of the
*reconstructed* sequence and is not part of this bundle, since the determinant
identities do not use it. -/
structure IsCoeffSeq (d : ℤ → R) : Prop where
  /-- `d̂_j = 0` for `j < 0`, the padding convention of `eq:Schur-mu`. -/
  neg : ∀ j : ℤ, j < 0 → d j = 0
  /-- `d̂_0 = 1`, the normalization `d_0 = 1` of `eq:SE-symbol`. -/
  zero : d 0 = 1

/-- The `r = 0` row of the paper's convention `R_{0,k} = R_{r,0} = 1`: at `k = 0`
the Toeplitz minor of a coefficient sequence is unitriangular, hence `1`. -/
theorem toeplitzMinor_shift_zero {d : ℤ → R} (hd : IsCoeffSeq d) (r : ℕ) :
    toeplitzMinor d r 0 = 1 := by
  unfold toeplitzMinor
  have htri : (Matrix.of fun i j : Fin r => d (0 + (j : ℕ) - (i : ℕ))).BlockTriangular id := by
    intro i j hij
    simp only [Matrix.of_apply]
    refine hd.neg _ ?_
    have hji : (j : ℕ) < (i : ℕ) := hij
    have : ((j : ℕ) : ℤ) < ((i : ℕ) : ℤ) := by exact_mod_cast hji
    omega
  rw [Matrix.det_of_isUpperTriangular htri]
  refine Finset.prod_eq_one fun i _ => ?_
  simpa using hd.zero

end EdreiRecon
