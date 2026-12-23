/-
# The `eq:candD` form of the staircase minor, and the degree bound on `P_{n,k}`

The staircase minor has a second presentation: the `n × n` Toeplitz determinant in the
deformed coefficients `c_0 = 1`, `c_m = p d_m`, rather than the `k × k` determinant in the
pencil coefficients `B_m(p)` that `Staircase.staircaseMinor` carries.  The two are equal
for a symbol normalized by `d_0 = 1` (`candMinor_eq_staircaseMinor`), and the `n × n` form
is where the degree bound comes from: its matrix is *linear* in the spectral parameter, so
`𝒟_{n,k}` has degree at most `n` and `P_{n,k} = 𝒟_{n,k}/X^k` degree at most `n - k`
(`natDegree_staircaseReduced_le`).  The `k × k` form gives only `k·n`, its entry
`B_{n-i+j}` already having degree `n - i + j`.

That bound is one half of the degree statement `deg P_{n,k} = n - k` which `Parity` needs
to instantiate a Sturm family; the matching lower bound comes from the pencil spectrum.

Sorry-free and axiom-clean.
-/
import ExtSinc.PencilSpectrum

namespace ExtSinc

open Finset PowerSeries

variable {R : Type*} [CommRing R]

/-
[COPIED] StaircaseLink.lean — the `eq:candD` definitions and the two results below are
taken verbatim from `edrei-spectral-classification/lean/EdreiClass/StaircaseLink.lean`,
apart from the namespace.  Only the declarations the degree bound needs are carried over;
that file's `pencilDual` section, which reaches the same divisibility through the reversed
dual matrix, is not.
-/

/-! ### `eq:candD` as a definition -/

/-- Paper `eq:candD` — the deformed coefficients `c_0(p) = 1` and `c_m(p) = p d_m` for
`m ≥ 1`. -/
def candCoeff (p : R) (d : ℕ → R) (m : ℕ) : R :=
  if m = 0 then 1 else p * d m

@[simp] theorem candCoeff_zero (p : R) (d : ℕ → R) : candCoeff p d 0 = 1 := rfl

theorem candCoeff_of_pos (p : R) (d : ℕ → R) {m : ℕ} (hm : 1 ≤ m) :
    candCoeff p d m = p * d m := ite_eq_right (by omega)

/-- Paper `eq:candD` — the `n × n` Toeplitz matrix `[c_{k+j-i}(p)]_{i,j=0}^{n-1}`.  The
paper's extension `d_m = 0` for `m < 0` becomes the guard `k + j < i`, `ℕ` subtraction
being truncated. -/
def candMatrix (p : R) (d : ℕ → R) (k n : ℕ) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j =>
    if k + (j : ℕ) < (i : ℕ) then 0 else candCoeff p d (k + (j : ℕ) - (i : ℕ))

/-- Paper `eq:candD` — `𝒟_{n,k}(p) = det[c_{k+j-i}(p)]_{i,j=0}^{n-1}`. -/
noncomputable def candMinor (p : R) (d : ℕ → R) (k n : ℕ) : R := (candMatrix p d k n).det

/-- The `eq:candD` matrix is the transpose of the linear pencil `p T_{n,k} + (1-p) S_n^k`.
On `j = i + k` the entry `c_0 = 1` absorbs both terms, `p d_0 + (1 - p) = 1`; elsewhere
exactly one term survives. -/
theorem candMatrix_eq_transpose (p : R) (d : ℕ → R) {k n : ℕ} (hd0 : d 0 = 1) :
    candMatrix p d k n = Matrix.transpose (pencilWindow p d k n) := by
  ext i j
  simp only [candMatrix, pencilWindow, symbolWindow, shiftPow, Matrix.of_apply,
    Matrix.transpose_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  by_cases h : k + (j : ℕ) < (i : ℕ)
  · rw [ite_eq_left h, ite_eq_left h, ite_eq_right (by omega : ¬ (i : ℕ) = (j : ℕ) + k)]
    ring
  · rw [ite_eq_right h, ite_eq_right h]
    by_cases h0 : k + (j : ℕ) - (i : ℕ) = 0
    · rw [ite_eq_left (by omega : (i : ℕ) = (j : ℕ) + k), h0, candCoeff_zero, hd0]
      ring
    · rw [ite_eq_right (by omega : ¬ (i : ℕ) = (j : ℕ) + k),
        candCoeff_of_pos p d (by omega : 1 ≤ k + (j : ℕ) - (i : ℕ))]
      ring

/-- **`eq:candD` equals `eq:dualJT-main`.**  For a symbol normalized by `d_0 = 1` the
`n × n` Toeplitz determinant in the deformed coefficients and the `k × k` determinant in
the pencil coefficients are the same element, with no sign.

Both halves are already available: `staircaseMinor_eq_det_pencilWindow` identifies the
`k × k` form with the determinant of the linear pencil, and `candMatrix_eq_transpose`
identifies the `n × n` form with the transpose of that pencil. -/
theorem candMinor_eq_staircaseMinor (p : R) (d : ℕ → R) {k n : ℕ} (hd0 : d 0 = 1) :
    candMinor p d k n = staircaseMinor p d k n := by
  rw [candMinor, candMatrix_eq_transpose p d hd0, Matrix.det_transpose,
    staircaseMinor_eq_det_pencilWindow p d hd0]

/-
[COPIED] StaircaseLink.lean — the polynomial form and the degree bound, verbatim apart
from the namespace.
-/

/-! ### `eq:Pnk` as a polynomial identity, and the degree of `P_{n,k}` -/

section Poly

variable {S : Type*} [CommRing S]

/-- Paper `eq:candD` with the spectral parameter as the indeterminate of `S[X]`. -/
noncomputable def candPoly (d : ℕ → S) (k n : ℕ) : Polynomial S :=
  candMinor (Polynomial.X : Polynomial S) (fun j => Polynomial.C (d j)) k n

theorem candPoly_eq_staircasePoly (d : ℕ → S) (k n : ℕ) (hd0 : d 0 = 1) :
    candPoly d k n = staircasePoly d k n :=
  candMinor_eq_staircaseMinor _ _ (by rw [hd0, map_one])

/-- **Paper `eq:Pnk`.**  `𝒟_{n,k} = X^k P_{n,k}` as polynomials, with `𝒟_{n,k}` written in
its `eq:candD` form. -/
theorem candPoly_eq (d : ℕ → S) (k n : ℕ) (hd0 : d 0 = 1) (hkn : k ≤ n) :
    candPoly d k n = Polynomial.X ^ k * staircaseReduced d k n := by
  rw [candPoly_eq_staircasePoly d k n hd0, staircasePoly_eq d k n hkn]

/-- The `eq:candD` matrix is linear in the spectral parameter: `X • A + B` with `A` and
`B` over `S`.  The `B` term is the transposed shift `S_n^k`, carrying the single entry
`c_0 = 1` on `i = j + k`. -/
theorem candMatrix_X_eq (d : ℕ → S) (k n : ℕ) :
    candMatrix (Polynomial.X : Polynomial S) (fun j => Polynomial.C (d j)) k n
      = (Polynomial.X : Polynomial S) •
            (Matrix.of fun i j : Fin n =>
              if (i : ℕ) ≤ k + (j : ℕ) ∧ (i : ℕ) ≠ (j : ℕ) + k
                then d (k + (j : ℕ) - (i : ℕ)) else 0).map Polynomial.C
          + (Matrix.of fun i j : Fin n =>
              if (i : ℕ) = (j : ℕ) + k then (1 : S) else 0).map Polynomial.C := by
  ext i j
  simp only [candMatrix, Matrix.of_apply, Matrix.add_apply, Matrix.smul_apply,
    Matrix.map_apply, smul_eq_mul]
  by_cases h : k + (j : ℕ) < (i : ℕ)
  · rw [ite_eq_left h, ite_eq_right (by omega : ¬ ((i : ℕ) ≤ k + (j : ℕ) ∧ (i : ℕ) ≠ (j : ℕ) + k)),
      ite_eq_right (by omega : ¬ (i : ℕ) = (j : ℕ) + k)]
    simp
  · rw [ite_eq_right h]
    by_cases h0 : (i : ℕ) = (j : ℕ) + k
    · rw [ite_eq_left h0,
        ite_eq_right (by omega : ¬ ((i : ℕ) ≤ k + (j : ℕ) ∧ (i : ℕ) ≠ (j : ℕ) + k)),
        show k + (j : ℕ) - (i : ℕ) = 0 by omega, candCoeff_zero]
      simp
    · rw [ite_eq_right h0, ite_eq_left (by omega : (i : ℕ) ≤ k + (j : ℕ) ∧ (i : ℕ) ≠ (j : ℕ) + k),
        candCoeff_of_pos _ _ (by omega : 1 ≤ k + (j : ℕ) - (i : ℕ))]
      simp

/-- `𝒟_{n,k}` has degree at most `n` in the spectral parameter: it is the determinant of
an `n × n` matrix each of whose entries is of degree at most one. -/
theorem natDegree_candPoly_le (d : ℕ → S) (k n : ℕ) : (candPoly d k n).natDegree ≤ n := by
  rw [candPoly, candMinor, candMatrix_X_eq]
  simpa using Polynomial.natDegree_det_X_add_C_le
    (Matrix.of fun i j : Fin n =>
      if (i : ℕ) ≤ k + (j : ℕ) ∧ (i : ℕ) ≠ (j : ℕ) + k
        then d (k + (j : ℕ) - (i : ℕ)) else 0)
    (Matrix.of fun i j : Fin n => if (i : ℕ) = (j : ℕ) + k then (1 : S) else 0)

/-- **Paper `subsec:setup-pencils`.**  `P_{n,k}` has degree at most `n - k`.  The bound
comes from the `eq:candD` side, where the matrix is linear in `p`; the `eq:dualJT-main`
side has entry `B_{n-i+j}` of degree `n - i + j`, so its Leibniz expansion bounds the
determinant only by `k * n`. -/
theorem natDegree_staircaseReduced_le (d : ℕ → S) (k n : ℕ) (hd0 : d 0 = 1) (hkn : k ≤ n) :
    (staircaseReduced d k n).natDegree ≤ n - k := by
  rcases eq_or_ne (staircaseReduced d k n) 0 with h | h
  · simp [h]
  · have hnt : Nontrivial S := by
      by_contra hs
      rw [not_nontrivial_iff_subsingleton] at hs
      exact h (Polynomial.ext fun _ => Subsingleton.elim _ _)
    have hdeg := natDegree_candPoly_le d k n
    rw [candPoly_eq d k n hd0 hkn,
      Polynomial.natDegree_mul' (by
        rw [Polynomial.leadingCoeff_X_pow, one_mul]
        exact Polynomial.leadingCoeff_ne_zero.mpr h),
      Polynomial.natDegree_X_pow] at hdeg
    omega

end Poly

end ExtSinc
