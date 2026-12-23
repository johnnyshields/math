import EdreiClass.Base
import EdreiClass.Pencil
import Mathlib.LinearAlgebra.Matrix.Polynomial

/-!
# The two forms of the staircase minor, and the exactness of the division by `p^k`

Formalizes `shields-2026-edrei-spectral-classification.tex`, §2 «Schoenberg--Edrei
symbols, pencils, and principal results» (`sec:setup-main`, `subsec:setup-pencils`).

The paper writes `𝒟_{n,k}(p)` twice: as the `n × n` Toeplitz determinant `eq:candD` in
the deformed symbol coefficients `c_0 = 1`, `c_m = p d_m`, and as the `k × k`
determinant `eq:dualJT-main` in the pencil coefficients `B_m(p)`.  This module carries
`eq:candD` as a definition, identifies it with the `k × k` form, and transports the
exactness clause of `eq:Pnk` across.

Proved here:

* `candMinor_eq_staircaseMinor` — `eq:candD` equals `eq:dualJT-main`, for a symbol
  normalized by `d_0 = 1`.
* `det_pencilDual_eq` — `pencilDual` is the `eq:dualJT-main` matrix with its rows
  reversed, so the two determinants differ by the factor `(-1)^(k(k-1)/2)`.  That
  factor is not `1`: it is `-1` already at `k = 2`.
* `pow_dvd_candMinor` and `candPoly_eq` — `eq:Pnk` on the `eq:candD` side, where the
  `n × n` matrix is linear in `p` and carries no visible factor `p^k`.
* `pow_dvd_candMinor_of_pencil` — the same divisibility obtained instead through
  `pencilDual_det_dvd_of_pencil`, whose `constantCoeff f = 1` hypothesis is discharged
  by `constantCoeff_one_sub_hSeries` rather than assumed.
* `natDegree_staircaseReduced_le` — `P_{n,k}` has degree at most `n - k`, read off the
  linearity of the `eq:candD` matrix in `p`.

Sorry-free.
-/

open Finset PowerSeries

namespace EdreiClass

variable {R : Type*} [CommRing R]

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

/-! ### `pencilDual` is the `eq:dualJT-main` matrix with reversed rows -/

/-- The matrix of `eq:dualJT-main` with zero-based indices: entry `(i, j)` is
`B_{n-i+j}`.  The paper's `i, j = 1, …, k` shifts both indices by one, which leaves
`n - i + j` unchanged. -/
noncomputable def dualJTMatrix (p : R) (d : ℕ → R) (k n : ℕ) : Matrix (Fin k) (Fin k) R :=
  Matrix.of fun i j => staircaseEntry p d n i j

theorem det_dualJTMatrix (p : R) (d : ℕ → R) (k n : ℕ) :
    (dualJTMatrix p d k n).det = staircaseMinor p d k n := rfl

/-
[COPIED] from exterior-sinc-hierarchies/lean/ExtSinc/ContourAndreief.lean.
-/

/-- The sign of the reversal permutation of `Fin k`.  Reversal inverts every pair, so a
Vandermonde determinant in the reversed points picks up `(-1)` once per pair. -/
theorem sign_finRevPerm (k : ℕ) :
    ((Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin k)) : ℤ)) = (-1) ^ (k * (k - 1) / 2) := by
  set v : Fin k → ℤ := fun i => (i.val : ℤ) with hv
  have hinj : Function.Injective v := by
    intro i j h
    exact Fin.val_injective (Nat.cast_injective h)
  have hne : (Matrix.vandermonde v).det ≠ 0 := Matrix.det_vandermonde_ne_zero_iff.mpr hinj
  have hcard : (∑ i : Fin k, (Finset.Ioi i).card) = k * (k - 1) / 2 := by
    have h1 : ∀ i : Fin k, (Finset.Ioi i).card = k - 1 - i.val := fun i => Fin.card_Ioi i
    rw [Finset.sum_congr rfl fun i (_ : i ∈ Finset.univ) => h1 i]
    rw [Fin.sum_univ_eq_sum_range fun m => k - 1 - m]
    rw [Finset.sum_range_reflect (fun m => m) k]
    exact Finset.sum_range_id k
  have hstep : ∀ i j : Fin k, v (Fin.rev j) - v (Fin.rev i) = -(v j - v i) := by
    intro i j
    have hi : (Fin.rev i).val = k - 1 - i.val := by
      rw [Fin.val_rev]; omega
    have hj : (Fin.rev j).val = k - 1 - j.val := by
      rw [Fin.val_rev]; omega
    have hik : i.val < k := i.isLt
    have hjk : j.val < k := j.isLt
    simp only [hv, hi, hj]
    have ci : ((k - 1 - i.val : ℕ) : ℤ) = (k : ℤ) - 1 - i.val := by omega
    have cj : ((k - 1 - j.val : ℕ) : ℤ) = (k : ℤ) - 1 - j.val := by omega
    rw [ci, cj]; ring
  have hleft : (Matrix.vandermonde (v ∘ Fin.rev)).det
      = ((Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin k)) : ℤ))
        * (Matrix.vandermonde v).det := by
    rw [show Matrix.vandermonde (v ∘ Fin.rev)
          = (Matrix.vandermonde v).submatrix (Fin.revPerm : Equiv.Perm (Fin k)) id from
        Matrix.ext fun _ _ => rfl, Matrix.det_permute]
    simp
  have hright : (Matrix.vandermonde (v ∘ Fin.rev)).det
      = (-1) ^ (k * (k - 1) / 2) * (Matrix.vandermonde v).det := by
    rw [Matrix.det_vandermonde, Matrix.det_vandermonde, ← hcard]
    rw [show (∏ i : Fin k, ∏ j ∈ Finset.Ioi i, ((v ∘ Fin.rev) j - (v ∘ Fin.rev) i))
        = ∏ i : Fin k, ∏ j ∈ Finset.Ioi i, (-1 : ℤ) * (v j - v i) from
      Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => by
        simpa using hstep i j]
    rw [show (∏ i : Fin k, ∏ j ∈ Finset.Ioi i, (-1 : ℤ) * (v j - v i))
        = ∏ i : Fin k, ((-1 : ℤ) ^ (Finset.Ioi i).card * ∏ j ∈ Finset.Ioi i, (v j - v i)) from
      Finset.prod_congr rfl fun i _ => by
        rw [Finset.prod_mul_distrib, Finset.prod_const]]
    rw [Finset.prod_mul_distrib, ← Finset.prod_pow_eq_pow_sum]
  exact mul_right_cancel₀ hne (hleft.symm.trans hright)

/-- `pencilDual` is the `eq:dualJT-main` matrix with its rows reversed.  With `i' = k-1-i`
the paper's `B_{n-i+j}` at `i, j = 1, …, k` reads `B_{(n-k+1)+i'+(j-1)}`, which is the
entry of `pencilDual`.  Hypothesis `k ≤ n` is needed on both sides: it removes the guard
`n + j < i` of `staircaseEntry`, and it makes the `n - k` of `pencilDual` an honest
subtraction. -/
theorem pencilDual_eq_submatrix_rev (p : R) (d : ℕ → R) {k n : ℕ} (hkn : k ≤ n) :
    pencilDual (fun m => coeff m (pencilInv p d)) n k
      = (dualJTMatrix p d k n).submatrix Fin.rev id := by
  ext i j
  have hi : (i : ℕ) < k := i.isLt
  have hrev : ((Fin.rev i : Fin k) : ℕ) = k - ((i : ℕ) + 1) := Fin.val_rev i
  have hlt : ¬ n + (j : ℕ) < ((Fin.rev i : Fin k) : ℕ) := by rw [hrev]; omega
  have hidx : n + (j : ℕ) - ((Fin.rev i : Fin k) : ℕ) = n - k + 1 + (i : ℕ) + (j : ℕ) := by
    rw [hrev]; omega
  simp only [pencilDual, dualJTMatrix, Matrix.submatrix_apply, Matrix.of_apply, id_eq,
    staircaseEntry]
  rw [ite_eq_right hlt, hidx]

/-- **The `eq:dualJT-main` determinant and `det (pencilDual B n k)` differ by the sign of
the reversal.**  Row reversal is a permutation of `Fin k` with `k(k-1)/2` inversions, so
the factor is `(-1)^(k(k-1)/2)` — equal to `-1` at `k = 2` and `k = 3`, and to `1` at
`k = 1`, `k = 4` and `k = 5`. -/
theorem det_pencilDual_eq (p : R) (d : ℕ → R) {k n : ℕ} (hkn : k ≤ n) :
    (pencilDual (fun m => coeff m (pencilInv p d)) n k).det
      = (-1 : R) ^ (k * (k - 1) / 2) * staircaseMinor p d k n := by
  have hsign : ((Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin k)) : ℤ) : R)
      = (-1 : R) ^ (k * (k - 1) / 2) := by
    rw [sign_finRevPerm k]
    push_cast
    ring
  rw [pencilDual_eq_submatrix_rev p d hkn,
    show (dualJTMatrix p d k n).submatrix Fin.rev id
        = (dualJTMatrix p d k n).submatrix (Fin.revPerm : Equiv.Perm (Fin k)) id from rfl,
    Matrix.det_permute, det_dualJTMatrix]
  exact congrArg (· * staircaseMinor p d k n) hsign

/-! ### The exactness of `eq:Pnk` -/

/-- The exactness clause of `eq:Pnk` on the `eq:dualJT-main` side: every entry of the
`k × k` matrix has index at least `n - k + 1 ≥ 1`, hence a factor `p`. -/
theorem pow_dvd_staircaseMinor (p : R) (d : ℕ → R) {k n : ℕ} (hkn : k ≤ n) :
    p ^ k ∣ staircaseMinor p d k n :=
  ⟨staircaseQuot p d k n, staircaseMinor_eq_pow_mul p d k n hkn⟩

/-- **The exactness clause of `eq:Pnk` on the `eq:candD` side.**  Nothing in the `n × n`
matrix `[c_{k+j-i}(p)]` exhibits a factor `p^k`: its entries are linear in `p` and it is
`n × n`, not `k × k`.  The divisibility is a property the bridge transports. -/
theorem pow_dvd_candMinor (p : R) (d : ℕ → R) {k n : ℕ} (hd0 : d 0 = 1) (hkn : k ≤ n) :
    p ^ k ∣ candMinor p d k n := by
  rw [candMinor_eq_staircaseMinor p d hd0]
  exact pow_dvd_staircaseMinor p d hkn

/-! ### The paper's own pencil hypotheses

`Pencil.lean` states the exactness of `eq:Pnk` for an abstract `F` satisfying
`F (1 - p(1-f)) = 1` with `constantCoeff f = 1`.  Instantiating `f = 1 - h` recovers
`pencilInv`, and the normalization hypothesis becomes a theorem. -/

/-- The paper's `f = 1 - h`.  Its constant coefficient is `1`, so `f(0) = 1` is not an
extra hypothesis in this parametrization. -/
@[simp] theorem constantCoeff_one_sub_hSeries (d : ℕ → R) :
    constantCoeff ((1 : PowerSeries R) - hSeries d) = 1 := by
  rw [map_sub, map_one, constantCoeff_hSeries, sub_zero]

/-- `1 - p(1 - f)` is the pencil denominator when `f = 1 - h`. -/
theorem one_sub_C_mul_eq_pencilDenom (p : R) (d : ℕ → R) :
    (1 : PowerSeries R) - PowerSeries.C p * (1 - (1 - hSeries d)) = pencilDenom p d := by
  rw [sub_sub_cancel, pencilDenom]

/-- Inverses are unique, so any `F` inverting the pencil denominator is `pencilInv`. -/
theorem eq_pencilInv (p : R) (d : ℕ → R) {F : PowerSeries R}
    (hF : F * pencilDenom p d = 1) : F = pencilInv p d :=
  calc F = F * (pencilDenom p d * pencilInv p d) := by
        rw [pencilDenom_mul_pencilInv, mul_one]
    _ = F * pencilDenom p d * pencilInv p d := (mul_assoc _ _ _).symm
    _ = pencilInv p d := by rw [hF, one_mul]

/-- **The two descriptions of `𝒟_{n,k}` used by the exactness argument, in one identity.**
`pencilDual_det_dvd_of_pencil` divides `det (pencilDual B n k)` by `p^k`; the left side
here is that determinant, the right side is `eq:candD`. -/
theorem det_pencilDual_eq_candMinor (p : R) (d : ℕ → R) {F : PowerSeries R}
    (hF : F * (1 - PowerSeries.C p * (1 - (1 - hSeries d))) = 1)
    {k n : ℕ} (hd0 : d 0 = 1) (hkn : k ≤ n) :
    (pencilDual (fun m => coeff m F) n k).det
      = (-1 : R) ^ (k * (k - 1) / 2) * candMinor p d k n := by
  rw [one_sub_C_mul_eq_pencilDenom] at hF
  rw [eq_pencilInv p d hF, det_pencilDual_eq p d hkn, candMinor_eq_staircaseMinor p d hd0]

/-- `eq:Pnk` on the `eq:candD` side, reached through `pencilDual_det_dvd_of_pencil`
instead of through the factorization of `staircaseMinor`.  The sign of the reversal is a
unit, so it does not obstruct the divisibility. -/
theorem pow_dvd_candMinor_of_pencil (p : R) (d : ℕ → R) {F : PowerSeries R}
    (hF : F * (1 - PowerSeries.C p * (1 - (1 - hSeries d))) = 1)
    {k n : ℕ} (hd0 : d 0 = 1) (hkn : k ≤ n) :
    p ^ k ∣ candMinor p d k n := by
  obtain ⟨q, hq⟩ :=
    pencilDual_det_dvd_of_pencil (constantCoeff_one_sub_hSeries d) hF n k hkn
  rw [det_pencilDual_eq_candMinor p d hF hd0 hkn] at hq
  have hsq : ((-1 : R) ^ (k * (k - 1) / 2)) * ((-1 : R) ^ (k * (k - 1) / 2)) = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]; simp
  refine ⟨(-1 : R) ^ (k * (k - 1) / 2) * q, ?_⟩
  calc candMinor p d k n
      = (((-1 : R) ^ (k * (k - 1) / 2)) * ((-1 : R) ^ (k * (k - 1) / 2)))
          * candMinor p d k n := by rw [hsq, one_mul]
    _ = ((-1 : R) ^ (k * (k - 1) / 2))
          * (((-1 : R) ^ (k * (k - 1) / 2)) * candMinor p d k n) := mul_assoc _ _ _
    _ = p ^ k * ((-1 : R) ^ (k * (k - 1) / 2) * q) := by rw [hq]; ring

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

end EdreiClass

