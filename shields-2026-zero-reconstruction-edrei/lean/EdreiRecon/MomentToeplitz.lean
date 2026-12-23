import EdreiRecon.Core
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.MeasureTheory.Measure.Map
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

/-!
# The moment--Toeplitz pencil, the logistic map, and the fugacity coordinate

Formalizes `shields-2026-zero-reconstruction-edrei.tex`, §5 «The scalar-to-exterior
spectral transform» (`sec:scalar-exterior`): `thm:moment-Toeplitz`,
`prop:functor-logistic`, `cor:fugacity-reconstruction`, `prop:terminal-Xi`.

Four blocks, all algebraic:

* the projective pencil `eq:Pi-mu`.  Its determinant is divisible by `p ^ k` because
  the last `k` columns of `S_n^k` vanish, so the pencil quotient `Π^μ_{n,k}` is an
  honest polynomial; and a dilation `d̂_m ↦ c^m d̂_m` of the coefficient variable
  multiplies both the determinant and the quotient by `c^{kn}`, a constant
  independent of `p`.  That is the content of `thm:moment-Toeplitz`: the zero
  multiset is a dilation invariant.  The entries used are `d̂_0,…,d̂_{n+k-1}`, which
  by `prop:app-Lagrange-coefficients` reach only the moment `m_{n+k-2}`.
* the logistic map `L = K(Id+K)^{-1}` of `eq:L-mu`.  The pencil factors as
  `(x·Id - L)(Id + K) = x·Id + (x-1)K`, and over an algebraically closed field the
  resulting characteristic polynomial is `∏_j ((1+λ_j)X - λ_j)`, so the spectrum of
  `L` is the image of the spectrum of `K` under `λ ↦ λ/(1+λ)` with multiplicity —
  `eq:logistic-spectrum`.
* the fugacity coordinate `s(p) = -(1-p)/p` of `eq:fugacity-map`, a strictly
  increasing bijection of `(0,1]` onto `(-∞,0]`; the zeros of
  `𝒵(z) = det(Id + zK)` are the `-1/λ_j` of `eq:reconstructed-fugacity-zeros`; and a
  pushforward along an injective map with measurable left inverse determines its
  source, which is why `ν_f` recovers `μ_f`.
* the balanced terminal stratum of `prop:terminal-Xi`.  The branch equation
  `(1-w)C(t) - A(t) = 0` has constant term `-w` and leading coefficient
  `(1-w)B_* - (-1)^R A_*`; for `R` odd Vieta gives the root product
  `w/((A_*+B_*) - B_* w)`, whence `𝔛_R(w)/a_R = w/(1-p_* w) = Ξ_{δ_{p_*}}(w)`.

The `s(0) = -∞` endpoint of `eq:fugacity-map` is not compactified here: the bijection
is stated on `(0,1]` and the endpoint is a separate remark.

Sorry-free.
-/

namespace EdreiRecon

open Matrix Polynomial

/-! ## The projective pencil -/

section Pencil

variable {R : Type*} [CommRing R]

/-- The `k`-th power of the nilpotent lower shift: `(S_n^k)_{i,j} = 1` exactly when
`i = j + k`.  This is the `S_n^k` of `eq:pencil-matrix`. -/
def shiftPow (n k : ℕ) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j => if (i : ℕ) = (j : ℕ) + k then (1 : R) else 0

@[simp] theorem shiftPow_apply (n k : ℕ) (i j : Fin n) :
    (shiftPow n k : Matrix (Fin n) (Fin n) R) i j = if (i : ℕ) = (j : ℕ) + k then 1 else 0 :=
  rfl

/-- The last `k` columns of `S_n^k` vanish: if `n ≤ j + k` there is no row index
`i < n` with `i = j + k`.  This is the structural reason the pencil determinant is
divisible by `p ^ k`. -/
theorem shiftPow_apply_of_le {n k : ℕ} {i j : Fin n} (h : n ≤ (j : ℕ) + k) :
    (shiftPow n k : Matrix (Fin n) (Fin n) R) i j = 0 := by
  simp only [shiftPow_apply, ite_eq_right_iff]
  intro hij
  exact absurd (hij ▸ i.isLt) (by omega)

/-- The moment--Toeplitz block `T^μ_{n,k} = [d̂_{k+j-i}]_{i,j=0}^{n-1}` of `eq:T-mu`,
which at `d = d` is the block `T_{n,k}` of `eq:pencil-matrix`. -/
def momentToeplitz (d : ℤ → R) (n k : ℕ) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j => d ((k : ℤ) + (j : ℕ) - (i : ℕ))

omit [CommRing R] in
@[simp] theorem momentToeplitz_apply (d : ℤ → R) (n k : ℕ) (i j : Fin n) :
    momentToeplitz d n k i j = d ((k : ℤ) + (j : ℕ) - (i : ℕ)) :=
  rfl

/-- The block's determinant is the Toeplitz minor of `Core`. -/
theorem det_momentToeplitz (d : ℤ → R) (n k : ℕ) :
    (momentToeplitz d n k).det = toeplitzMinor d n (k : ℤ) :=
  rfl

/-- The matrix pencil `p T^μ_{n,k} + (1-p) S_n^k` whose determinant `eq:Pi-mu`
divides by `p ^ k`. -/
def pencil (d : ℤ → R) (n k : ℕ) (p : R) : Matrix (Fin n) (Fin n) R :=
  p • momentToeplitz d n k + (1 - p) • shiftPow n k

@[simp] theorem pencil_apply (d : ℤ → R) (n k : ℕ) (p : R) (i j : Fin n) :
    pencil d n k p i j
      = p * d ((k : ℤ) + (j : ℕ) - (i : ℕ))
        + (1 - p) * (if (i : ℕ) = (j : ℕ) + k then 1 else 0) :=
  rfl

/-- On the last `k` columns the pencil is `p` times the Toeplitz block, the shift
contributing nothing there. -/
theorem pencil_apply_of_le {n k : ℕ} (d : ℤ → R) (p : R) {i j : Fin n}
    (h : n ≤ (j : ℕ) + k) : pencil d n k p i j = p * momentToeplitz d n k i j := by
  simp only [pencil, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    shiftPow_apply_of_le h, mul_zero, add_zero]

/-- The pencil with its last `k` columns divided by `p`: the columns `j` with
`j + k < n` are the pencil's own, and the remaining `k` are the Toeplitz block's.
Its determinant is the pencil quotient. -/
def pencilReduced (d : ℤ → R) (n k : ℕ) (p : R) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j =>
    if (j : ℕ) + k < n then pencil d n k p i j else momentToeplitz d n k i j

@[simp] theorem pencilReduced_apply (d : ℤ → R) (n k : ℕ) (p : R) (i j : Fin n) :
    pencilReduced d n k p i j
      = if (j : ℕ) + k < n then pencil d n k p i j else momentToeplitz d n k i j :=
  rfl

/-- The pencil quotient `Π^μ_{n,k}(p) = p^{-k}\det(p T^μ_{n,k} + (1-p)S_n^k)` of
`eq:Pi-mu`, defined by the cleared form rather than by a division: it is the
determinant of `pencilReduced`, and `det_pencil` shows it is the intended quotient. -/
def pencilQuotient (d : ℤ → R) (n k : ℕ) (p : R) : R :=
  (pencilReduced d n k p).det

/-- The pencil is `pencilReduced` with its last `k` columns scaled by `p`. -/
theorem pencil_eq_pencilReduced_mul (d : ℤ → R) (n k : ℕ) (p : R) :
    pencil d n k p
      = pencilReduced d n k p *
          Matrix.diagonal (fun j : Fin n => if (j : ℕ) + k < n then (1 : R) else p) := by
  ext i j
  rw [Matrix.mul_diagonal, pencilReduced_apply]
  by_cases h : (j : ℕ) + k < n
  · simp [h]
  · rw [ite_eq_right h, ite_eq_right h, pencil_apply_of_le d p (by omega), mul_comm]

/-- **`p ^ k` divides the pencil determinant** (`eq:Pi-mu`), unconditionally in any
commutative ring and for any coefficient sequence.  The exponent is exactly the
number of columns of `S_n^k` that vanish. -/
theorem det_pencil (d : ℤ → R) {n k : ℕ} (hk : k ≤ n) (p : R) :
    (pencil d n k p).det = p ^ k * pencilQuotient d n k p := by
  rw [pencil_eq_pencilReduced_mul, Matrix.det_mul, Matrix.det_diagonal]
  have hprod : (∏ j : Fin n, if (j : ℕ) + k < n then (1 : R) else p) = p ^ k := by
    rw [Fin.prod_univ_eq_prod_range (fun j => if j + k < n then (1 : R) else p) n,
      ← Finset.prod_range_mul_prod_Ico _ (Nat.sub_le n k)]
    have h1 : (∏ i ∈ Finset.range (n - k), if i + k < n then (1 : R) else p) = 1 :=
      Finset.prod_eq_one fun i hi => by
        rw [Finset.mem_range] at hi; rw [ite_eq_left (by omega)]
    have hIco : ∀ i ∈ Finset.Ico (n - k) n, (if i + k < n then (1 : R) else p) = p := by
      intro i hi
      rw [Finset.mem_Ico] at hi
      exact ite_eq_right (by omega)
    have h2 : (∏ i ∈ Finset.Ico (n - k) n, if i + k < n then (1 : R) else p) = p ^ k := by
      rw [Finset.prod_congr rfl hIco, Finset.prod_const, Nat.card_Ico]
      congr 1
      omega
    rw [h1, h2, one_mul]
  rw [hprod, mul_comm]
  rfl

/-- The pencil quotient is a polynomial in `p` of degree at most `n - k`: its
`pencilReduced` has `k` columns free of `p` and `n - k` columns affine in it.  Stated
as the divisibility `p ^ k ∣ det`, which is what `eq:Pi-mu` asserts. -/
theorem pow_dvd_det_pencil (d : ℤ → R) {n k : ℕ} (hk : k ≤ n) (p : R) :
    p ^ k ∣ (pencil d n k p).det :=
  ⟨pencilQuotient d n k p, det_pencil d hk p⟩

end Pencil

/-! ## Dilation invariance: `thm:moment-Toeplitz` -/

section Dilation

variable {R : Type*} [CommRing R]

/-- Dilation of the coefficient variable, `d̂_m ↦ c^m d̂_m`.  Taking `c` a unit lets
the exponent range over all of `ℤ`, matching the sequence's index type. -/
def dilate (c : Rˣ) (d : ℤ → R) : ℤ → R := fun m => ((c ^ m : Rˣ) : R) * d m

@[simp] theorem dilate_apply (c : Rˣ) (d : ℤ → R) (m : ℤ) :
    dilate c d m = ((c ^ m : Rˣ) : R) * d m := rfl

/-- The conjugation `M ↦ c^k · diag(c^{-i}) M diag(c^{j})`, which multiplies the
`(i,j)` entry by `c^{k+j-i}`. -/
def dilConj (c : Rˣ) (k : ℕ) {n : ℕ} (M : Matrix (Fin n) (Fin n) R) :
    Matrix (Fin n) (Fin n) R :=
  ((c ^ (k : ℤ) : Rˣ) : R) •
    (Matrix.diagonal (fun i : Fin n => ((c ^ (-(i : ℕ) : ℤ) : Rˣ) : R)) * M *
      Matrix.diagonal (fun j : Fin n => ((c ^ ((j : ℕ) : ℤ) : Rˣ) : R)))

theorem dilConj_apply (c : Rˣ) (k : ℕ) {n : ℕ} (M : Matrix (Fin n) (Fin n) R)
    (i j : Fin n) :
    dilConj c k M i j = ((c ^ ((k : ℤ) + (j : ℕ) - (i : ℕ)) : Rˣ) : R) * M i j := by
  have hu : ((c ^ ((k : ℤ) + (j : ℕ) - (i : ℕ)) : Rˣ) : R)
      = ((c ^ (k : ℤ) : Rˣ) : R) * ((c ^ (-(i : ℕ) : ℤ) : Rˣ) : R) *
        ((c ^ ((j : ℕ) : ℤ) : Rˣ) : R) := by
    rw [← Units.val_mul, ← Units.val_mul, ← zpow_add, ← zpow_add]
    congr 2
    ring
  rw [dilConj]
  simp only [Matrix.smul_apply, Matrix.diagonal_mul, Matrix.mul_diagonal, smul_eq_mul]
  rw [hu]
  ring

/-- Conjugation is linear, so it passes through the pencil's two terms. -/
theorem dilConj_add (c : Rˣ) (k : ℕ) {n : ℕ} (M N : Matrix (Fin n) (Fin n) R) :
    dilConj c k (M + N) = dilConj c k M + dilConj c k N := by
  ext i j; simp only [dilConj_apply, Matrix.add_apply, mul_add]

theorem dilConj_smul (c : Rˣ) (k : ℕ) {n : ℕ} (a : R) (M : Matrix (Fin n) (Fin n) R) :
    dilConj c k (a • M) = a • dilConj c k M := by
  ext i j; simp only [dilConj_apply, Matrix.smul_apply, smul_eq_mul]; ring

/-- **The dilation exponent is `k n`.**  The two diagonal conjugators have reciprocal
determinants, so only the scalar `c^k` on an `n × n` matrix survives. -/
theorem det_dilConj (c : Rˣ) (k : ℕ) {n : ℕ} (M : Matrix (Fin n) (Fin n) R) :
    (dilConj c k M).det = ((c : R)) ^ (k * n) * M.det := by
  rw [dilConj, Matrix.det_smul, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal,
    Matrix.det_diagonal]
  have hcancel :
      (∏ i : Fin n, ((c ^ (-(i : ℕ) : ℤ) : Rˣ) : R)) *
        (∏ j : Fin n, ((c ^ ((j : ℕ) : ℤ) : Rˣ) : R)) = 1 := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one fun i _ => ?_
    rw [← Units.val_mul, ← zpow_add, neg_add_cancel, zpow_zero, Units.val_one]
  have hc : (((c ^ (k : ℤ) : Rˣ) : R)) ^ Fintype.card (Fin n) = (c : R) ^ (k * n) := by
    rw [Fintype.card_fin, zpow_natCast, Units.val_pow_eq_pow_val, ← pow_mul]
  calc
    (((c ^ (k : ℤ) : Rˣ) : R)) ^ Fintype.card (Fin n) *
        ((∏ i : Fin n, ((c ^ (-(i : ℕ) : ℤ) : Rˣ) : R)) * M.det *
          ∏ j : Fin n, ((c ^ ((j : ℕ) : ℤ) : Rˣ) : R))
        = (((c ^ (k : ℤ) : Rˣ) : R)) ^ Fintype.card (Fin n) *
            (((∏ i : Fin n, ((c ^ (-(i : ℕ) : ℤ) : Rˣ) : R)) *
              ∏ j : Fin n, ((c ^ ((j : ℕ) : ℤ) : Rˣ) : R)) * M.det) := by ring
    _ = (c : R) ^ (k * n) * M.det := by rw [hcancel, one_mul, hc]

/-- The dilated Toeplitz block is the conjugate of the original. -/
theorem momentToeplitz_dilate (c : Rˣ) (d : ℤ → R) (n k : ℕ) :
    momentToeplitz (dilate c d) n k = dilConj c k (momentToeplitz d n k) := by
  ext i j; rw [dilConj_apply]; rfl

/-- The shift is fixed by the conjugation: on its support `i = j + k` the factor
`c^{k+j-i}` is `c^0`. -/
theorem shiftPow_dilConj (c : Rˣ) (n k : ℕ) :
    (shiftPow n k : Matrix (Fin n) (Fin n) R) = dilConj c k (shiftPow n k) := by
  ext i j
  rw [dilConj_apply]
  by_cases h : (i : ℕ) = (j : ℕ) + k
  · have : (k : ℤ) + (j : ℕ) - (i : ℕ) = 0 := by rw [h]; push_cast; ring
    rw [this, zpow_zero, Units.val_one, one_mul]
  · simp [shiftPow_apply, h]

/-- Dilation conjugates the whole pencil. -/
theorem pencil_dilate (c : Rˣ) (d : ℤ → R) (n k : ℕ) (p : R) :
    pencil (dilate c d) n k p = dilConj c k (pencil d n k p) := by
  rw [pencil, pencil, dilConj_add, dilConj_smul, dilConj_smul, ← momentToeplitz_dilate,
    ← shiftPow_dilConj]

/-- Dilation conjugates the cleared pencil too, column by column. -/
theorem pencilReduced_dilate (c : Rˣ) (d : ℤ → R) (n k : ℕ) (p : R) :
    pencilReduced (dilate c d) n k p = dilConj c k (pencilReduced d n k p) := by
  ext i j
  rw [dilConj_apply, pencilReduced_apply, pencilReduced_apply]
  by_cases h : (j : ℕ) + k < n
  · rw [ite_eq_left h, ite_eq_left h, pencil_dilate, dilConj_apply]
  · rw [ite_eq_right h, ite_eq_right h, momentToeplitz_dilate, dilConj_apply]

/-- **`thm:moment-Toeplitz`, the dilation-invariance core.**  Replacing `d̂_m` by
`c^m d̂_m` multiplies the pencil determinant by `c^{kn}`, a nonzero constant
independent of `p`. -/
theorem det_pencil_dilate (c : Rˣ) (d : ℤ → R) (n k : ℕ) (p : R) :
    (pencil (dilate c d) n k p).det = (c : R) ^ (k * n) * (pencil d n k p).det := by
  rw [pencil_dilate, det_dilConj]

/-- The same constant multiplies the pencil quotient `Π^μ_{n,k}`, so the zero multiset
of `eq:Pi-mu` is a dilation invariant — this is `eq:finite-mu-transform`. -/
theorem pencilQuotient_dilate (c : Rˣ) (d : ℤ → R) (n k : ℕ) (p : R) :
    pencilQuotient (dilate c d) n k p = (c : R) ^ (k * n) * pencilQuotient d n k p := by
  rw [pencilQuotient, pencilQuotient, pencilReduced_dilate, det_dilConj]

/-- The dilation factor is a unit, so it kills no zero and creates none: `p` is a root
of the dilated quotient exactly when it is a root of the original. -/
theorem pencilQuotient_dilate_eq_zero_iff (c : Rˣ) (d : ℤ → R) (n k : ℕ) (p : R) :
    pencilQuotient (dilate c d) n k p = 0 ↔ pencilQuotient d n k p = 0 := by
  rw [pencilQuotient_dilate]
  refine ⟨fun h => ?_, fun h => by rw [h, mul_zero]⟩
  have h2 : (((c ^ (k * n))⁻¹ : Rˣ) : R) * ((c : R) ^ (k * n) * pencilQuotient d n k p) = 0 := by
    rw [h, mul_zero]
  rwa [← mul_assoc, ← Units.val_pow_eq_pow_val, ← Units.val_mul, inv_mul_cancel,
    Units.val_one, one_mul] at h2

end Dilation

/-! ## Moment count: the pencil sees only `d̂_0, …, d̂_{n+k-1}` -/

section MomentCount

variable {R : Type*} [CommRing R]

/-- Every index occurring in `T^μ_{n,k}` is at most `n + k - 1`, the maximum being
attained at `i = 0`, `j = n - 1`. -/
theorem momentToeplitz_index_le {n k : ℕ} (i j : Fin n) :
    (k : ℤ) + (j : ℕ) - (i : ℕ) ≤ (n : ℤ) + k - 1 := by
  have hj : ((j : ℕ) : ℤ) < (n : ℤ) := by exact_mod_cast j.isLt
  have hi : (0 : ℤ) ≤ ((i : ℕ) : ℤ) := Int.natCast_nonneg _
  omega

/-- **`thm:moment-Toeplitz`, the coefficient count.**  The pencil at `(n,k)` uses the
coefficient sequence only at indices `≤ n + k - 1`. -/
theorem pencil_congr_of_le {n k : ℕ} (d d' : ℤ → R) (p : R)
    (h : ∀ m : ℤ, m ≤ (n : ℤ) + k - 1 → d m = d' m) :
    pencil d n k p = pencil d' n k p := by
  ext i j
  rw [pencil_apply, pencil_apply, h _ (momentToeplitz_index_le i j)]

theorem pencilQuotient_congr_of_le {n k : ℕ} (d d' : ℤ → R) (p : R)
    (h : ∀ m : ℤ, m ≤ (n : ℤ) + k - 1 → d m = d' m) :
    pencilQuotient d n k p = pencilQuotient d' n k p := by
  unfold pencilQuotient
  congr 1
  ext i j
  rw [pencilReduced_apply, pencilReduced_apply, pencil_congr_of_le d d' p h,
    momentToeplitz_apply, momentToeplitz_apply, h _ (momentToeplitz_index_le i j)]

/-- **`thm:moment-Toeplitz`, the moment count**, conditional on the dependence
statement of `prop:app-Lagrange-coefficients` supplied as `hdhat`: if the
reconstruction `dhat` returns at index `r` a quantity depending only on the moments
`m_s` with `s ≤ r - 1`, then the pencil at `(n,k)` depends only on the moments `m_s`
with `s ≤ n + k - 2`.  The bookkeeping is exactly the paper's: the highest index used
is `n + k - 1`, reaching back to `m_{n+k-2}`. -/
theorem pencil_determined_by_moments {M : Type*} {n k : ℕ}
    (dhat : (ℕ → M) → ℤ → R)
    (hdhat : ∀ (m m' : ℕ → M) (r : ℤ), (∀ s : ℕ, (s : ℤ) ≤ r - 1 → m s = m' s) →
      dhat m r = dhat m' r)
    (m m' : ℕ → M) (p : R)
    (h : ∀ s : ℕ, (s : ℤ) ≤ (n : ℤ) + k - 2 → m s = m' s) :
    pencil (dhat m) n k p = pencil (dhat m') n k p :=
  pencil_congr_of_le _ _ p fun r hr =>
    hdhat m m' r fun s hs => h s (by omega)

end MomentCount

/-! ## The logistic map: `prop:functor-logistic` -/

section Logistic

variable {n : Type*} [Fintype n] [DecidableEq n]

section Ring

variable {R : Type*} [CommRing R]

/-- The pencil identity behind `eq:operator-det`: whenever `L(Id + K) = K`,
`(x·Id - L)(Id + K) = x·Id + (x-1)K`.  Stated for an arbitrary commutative ring and
without inverting anything. -/
theorem logistic_pencil (K L : Matrix n n R) (h : L * (1 + K) = K) (x : R) :
    (x • (1 : Matrix n n R) - L) * (1 + K) = x • (1 : Matrix n n R) + (x - 1) • K := by
  rw [sub_mul, Matrix.smul_mul, Matrix.one_mul, h, smul_add, sub_smul, one_smul]
  abel

/-- The determinantal form of `prop:functor-logistic`:
`det(x·Id - L) · det(Id + K) = det(x·Id + (x-1)K)`. -/
theorem det_logistic_pencil (K L : Matrix n n R) (h : L * (1 + K) = K) (x : R) :
    (x • (1 : Matrix n n R) - L).det * (1 + K).det
      = (x • (1 : Matrix n n R) + (x - 1) • K).det := by
  rw [← Matrix.det_mul, logistic_pencil K L h]

end Ring

section Field

variable {F : Type*} [Field F]

/-- `L = K(Id + K)^{-1}` of `eq:L-mu`. -/
noncomputable def logistic (K : Matrix n n F) : Matrix n n F := K * (1 + K)⁻¹

/-- `L(Id + K) = K`: the defining relation, from which everything else follows. -/
theorem logistic_mul (K : Matrix n n F) (hK : IsUnit (1 + K).det) :
    logistic K * (1 + K) = K := by
  rw [logistic, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hK, Matrix.mul_one]

/-- `L = Id - (Id + K)^{-1}`. -/
theorem logistic_eq_one_sub (K : Matrix n n F) (hK : IsUnit (1 + K).det) :
    logistic K = 1 - (1 + K)⁻¹ := by
  have h : (1 + K) * (1 + K)⁻¹ = 1 := Matrix.mul_nonsing_inv _ hK
  rw [logistic]
  calc K * (1 + K)⁻¹ = ((1 + K) - 1) * (1 + K)⁻¹ := by rw [add_sub_cancel_left]
    _ = 1 - (1 + K)⁻¹ := by rw [sub_mul, h, Matrix.one_mul]

/-- `L` and `K` commute. -/
theorem logistic_comm (K : Matrix n n F) (hK : IsUnit (1 + K).det) :
    logistic K * K = K * logistic K := by
  rw [logistic_eq_one_sub K hK]
  have hcomm : (1 + K)⁻¹ * K = K * (1 + K)⁻¹ := by
    have h1 : (1 + K) * (1 + K)⁻¹ = 1 := Matrix.mul_nonsing_inv _ hK
    have h2 : (1 + K)⁻¹ * (1 + K) = 1 := Matrix.nonsing_inv_mul _ hK
    have key : (1 + K) * K = K * (1 + K) := by
      rw [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one]
    calc (1 + K)⁻¹ * K
        = (1 + K)⁻¹ * K * ((1 + K) * (1 + K)⁻¹) := by rw [h1, Matrix.mul_one]
      _ = (1 + K)⁻¹ * (K * (1 + K) * (1 + K)⁻¹) := by simp only [Matrix.mul_assoc]
      _ = (1 + K)⁻¹ * ((1 + K) * K * (1 + K)⁻¹) := by rw [key]
      _ = (1 + K)⁻¹ * (1 + K) * (K * (1 + K)⁻¹) := by simp only [Matrix.mul_assoc]
      _ = K * (1 + K)⁻¹ := by rw [h2, Matrix.one_mul]
  rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hcomm]

end Field

section AlgClosed

variable {F : Type*} [Field F] [IsAlgClosed F]

theorem charpoly_roots_card (K : Matrix n n F) :
    K.charpoly.roots.card = Fintype.card n := by
  rw [← (IsAlgClosed.splits K.charpoly).natDegree_eq_card_roots, K.charpoly_natDegree_eq_dim]

/-- Over an algebraically closed field, `det(a·Id + b·K) = ∏_λ (a + bλ)`, the product over the
roots of `K.charpoly` with multiplicity. -/
theorem det_smul_one_add_smul (K : Matrix n n F) (a b : F) :
    (a • (1 : Matrix n n F) + b • K).det = (K.charpoly.roots.map fun l => a + b * l).prod := by
  have hcard := charpoly_roots_card K
  rcases eq_or_ne b 0 with hb | hb
  · subst hb
    rw [zero_smul, add_zero, Matrix.det_smul, Matrix.det_one, mul_one]
    simp [hcard]
  · have hmat : a • (1 : Matrix n n F) + b • K
        = (-b) • ((-a / b) • (1 : Matrix n n F) - K) := by
      have hab : (-b) * (-a / b) = a := by field_simp
      rw [smul_sub, smul_smul, hab, neg_smul, sub_neg_eq_add]
    have heval : ((-a / b) • (1 : Matrix n n F) - K).det = K.charpoly.eval (-a / b) := by
      rw [Matrix.eval_charpoly, Matrix.scalar_apply, ← Matrix.smul_one_eq_diagonal]
    rw [hmat, Matrix.det_smul, heval,
      (IsAlgClosed.splits K.charpoly).eval_eq_prod_roots, K.charpoly_monic.leadingCoeff, one_mul]
    have hfun : (fun l : F => a + b * l) = fun l : F => (-b) * (-a / b - l) := by
      funext l
      field_simp
      ring
    rw [hfun, Multiset.prod_map_mul, Multiset.map_const', Multiset.prod_replicate, hcard]

/-- The pencil identity of `prop:functor-logistic` as an identity of polynomials:
`χ_L · det(Id + K) = ∏_λ ((1+λ)X - λ)`. -/
theorem charpoly_logistic_mul (K L : Matrix n n F) (h : L * (1 + K) = K) :
    L.charpoly * C (1 + K).det
      = (K.charpoly.roots.map fun l => C (1 + l) * X - C l).prod := by
  refine Polynomial.funext fun x => ?_
  rw [eval_mul, eval_C, Matrix.eval_charpoly, Matrix.scalar_apply,
    ← Matrix.smul_one_eq_diagonal, det_logistic_pencil K L h x,
    det_smul_one_add_smul K x (x - 1), eval_multiset_prod, Multiset.map_map]
  refine congrArg Multiset.prod (Multiset.map_congr rfl fun l _ => ?_)
  simp only [Function.comp_apply, eval_sub, eval_mul, eval_C, eval_X]
  ring

/-- `det(Id + K) = ∏_λ (1 + λ)`. -/
theorem det_one_add_eq_prod (K : Matrix n n F) :
    (1 + K).det = (K.charpoly.roots.map fun l => 1 + l).prod := by
  simpa using det_smul_one_add_smul K 1 1

/-- **`eq:logistic-spectrum`.**  When `Id + K` is invertible, the characteristic polynomial of
`L = K(Id+K)⁻¹` factors as `∏_λ (X - λ/(1+λ))`, so the spectrum of `L` is the image of the
spectrum of `K` under `λ ↦ λ/(1+λ)`, with multiplicity. -/
theorem charpoly_logistic_eq_prod (K L : Matrix n n F) (h : L * (1 + K) = K)
    (hK : (1 + K).det ≠ 0) :
    L.charpoly = (K.charpoly.roots.map fun l => X - C (l / (1 + l))).prod := by
  have hne : ∀ l ∈ K.charpoly.roots, (1 : F) + l ≠ 0 := by
    intro l hl h0
    exact hK (by
      rw [det_one_add_eq_prod K]
      exact Multiset.prod_eq_zero (Multiset.mem_map.2 ⟨l, hl, h0⟩))
  have hstep : ∀ l ∈ K.charpoly.roots,
      (C (1 + l) * X - C l : F[X]) = C (1 + l) * (X - C (l / (1 + l))) := by
    intro l hl
    have h1 : (1 : F) + l ≠ 0 := hne l hl
    rw [mul_sub, ← C_mul]
    congr 2
    field_simp
  have hC : (K.charpoly.roots.map fun l => C ((1 : F) + l)).prod = C (1 + K).det := by
    have hmm : (K.charpoly.roots.map fun l => C ((1 : F) + l))
        = (K.charpoly.roots.map fun l => (1 : F) + l).map C := by
      rw [Multiset.map_map]; rfl
    rw [hmm, Multiset.prod_hom _ (C : F →+* F[X]), ← det_one_add_eq_prod K]
  have hpoly := charpoly_logistic_mul K L h
  rw [Multiset.map_congr rfl hstep, Multiset.prod_map_mul, hC] at hpoly
  refine mul_right_cancel₀ (b := C (1 + K).det) (fun hc => hK (by simpa using hc)) ?_
  rw [hpoly, mul_comm]

/-- The root multiset of `χ_L` is the image of that of `χ_K` under the logistic map. -/
theorem charpoly_roots_logistic (K L : Matrix n n F) (h : L * (1 + K) = K)
    (hK : (1 + K).det ≠ 0) :
    L.charpoly.roots = K.charpoly.roots.map fun l => l / (1 + l) := by
  rw [charpoly_logistic_eq_prod K L h hK]
  have hmm : (K.charpoly.roots.map fun l => X - C (l / (1 + l)))
      = (K.charpoly.roots.map fun l => l / (1 + l)).map (fun a => X - C a) := by
    rw [Multiset.map_map]; rfl
  rw [hmm, roots_multiset_prod_X_sub_C]

end AlgClosed

end Logistic

/-! ## The fugacity coordinate -/

section Fugacity

variable {n : Type*} [Fintype n] [DecidableEq n]

section Poly

variable {F : Type*} [Field F] [IsAlgClosed F]

/-- The fugacity partition function `𝒵(z) = det(Id + zK)`, as a polynomial in the fugacity. -/
noncomputable def fugacityPoly (K : Matrix n n F) : F[X] :=
  (K.charpoly.roots.map fun l => C l * X + 1).prod

/-- `𝒵` evaluates to the determinant it is named for. -/
theorem eval_fugacityPoly (K : Matrix n n F) (z : F) :
    (fugacityPoly K).eval z = (1 + z • K).det := by
  rw [fugacityPoly, eval_multiset_prod, Multiset.map_map]
  have := det_smul_one_add_smul K 1 z
  rw [one_smul] at this
  rw [this]
  refine congrArg Multiset.prod (Multiset.map_congr rfl fun l _ => ?_)
  simp only [Function.comp_apply, eval_add, eval_mul, eval_C, eval_X, eval_one]
  ring

/-- `𝒵(0) = 1`, so `𝒵` is never the zero polynomial. -/
theorem fugacityPoly_ne_zero (K : Matrix n n F) : fugacityPoly K ≠ 0 := by
  intro h
  have hz : (fugacityPoly K).eval 0 = 0 := by rw [h, eval_zero]
  rw [eval_fugacityPoly, zero_smul, add_zero, Matrix.det_one] at hz
  exact one_ne_zero hz

/-- **`eq:reconstructed-fugacity-zeros`**: for invertible `K`, the zeros of `𝒵` are exactly the
reciprocals `-1/λ_j` of the spectrum of `K`, with multiplicity. -/
theorem fugacityPoly_roots (K : Matrix n n F) (hK : K.det ≠ 0) :
    (fugacityPoly K).roots = K.charpoly.roots.map fun l => -1 / l := by
  have hne : ∀ l ∈ K.charpoly.roots, l ≠ 0 := by
    intro l hl h0
    exact hK (by rw [Matrix.det_eq_prod_roots_charpoly K]; exact Multiset.prod_eq_zero (h0 ▸ hl))
  have hstep : ∀ l ∈ K.charpoly.roots,
      (C l * X + 1 : F[X]) = C l * (X - C (-1 / l)) := by
    intro l hl
    have h1 : l ≠ 0 := hne l hl
    have hval : l * (-1 / l) = -1 := by field_simp
    rw [mul_sub, ← C_mul, hval, C_neg, C_1, sub_neg_eq_add]
  rw [fugacityPoly, Multiset.map_congr rfl hstep, Multiset.prod_map_mul]
  have hC : (K.charpoly.roots.map fun l => C l).prod = C K.det := by
    have hmm : (K.charpoly.roots.map fun l => (C l : F[X]))
        = K.charpoly.roots.map C := rfl
    rw [hmm, Multiset.prod_hom _ (C : F →+* F[X]), ← Matrix.det_eq_prod_roots_charpoly K]
  have hmm : (K.charpoly.roots.map fun l => X - C (-1 / l))
      = (K.charpoly.roots.map fun l => -1 / l).map (fun a => X - C a) := by
    rw [Multiset.map_map]; rfl
  rw [hC, hmm, roots_C_mul _ (by simpa using hK), roots_multiset_prod_X_sub_C]

end Poly

/-! ### The fugacity map `s(p) = -(1-p)/p` -/

/-- The fugacity coordinate `s(p) = -(1-p)/p` of `eq:fugacity-map`. -/
noncomputable def fugacity (p : ℝ) : ℝ := -(1 - p) / p

/-- The inverse coordinate `z ↦ 1/(1-z)`. -/
noncomputable def fugacityInv (z : ℝ) : ℝ := 1 / (1 - z)

theorem fugacity_eq (p : ℝ) (hp : p ≠ 0) : fugacity p = 1 - 1 / p := by
  rw [fugacity]
  field_simp
  ring

theorem fugacityInv_fugacity (p : ℝ) (hp : p ≠ 0) : fugacityInv (fugacity p) = p := by
  rw [fugacityInv, fugacity_eq p hp]
  field_simp
  ring

theorem fugacity_fugacityInv (z : ℝ) (hz : z ≠ 1) : fugacity (fugacityInv z) = z := by
  have h1 : (1 : ℝ) - z ≠ 0 := sub_ne_zero.2 (Ne.symm hz)
  have h2 : fugacityInv z ≠ 0 := by
    rw [fugacityInv]
    exact one_div_ne_zero h1
  rw [fugacity_eq _ h2, fugacityInv]
  field_simp
  ring

/-- `s` is strictly increasing wherever it is defined on the positive axis. -/
theorem strictMonoOn_fugacity : StrictMonoOn fugacity (Set.Ioi (0 : ℝ)) := by
  intro a ha b hb hab
  rw [fugacity_eq a (ne_of_gt ha), fugacity_eq b (ne_of_gt hb)]
  have : 1 / b < 1 / a := one_div_lt_one_div_of_lt ha hab
  linarith

/-- **`eq:fugacity-map`**: `s` is a bijection of `(0,1]` onto `(-∞,0]`. -/
theorem bijOn_fugacity : Set.BijOn fugacity (Set.Ioc (0 : ℝ) 1) (Set.Iic (0 : ℝ)) := by
  refine ⟨fun p hp => ?_, strictMonoOn_fugacity.injOn.mono fun p hp => hp.1, fun z hz => ?_⟩
  · have h1 : (1 : ℝ) ≤ 1 / p := by
      rw [le_div_iff₀ hp.1, one_mul]; exact hp.2
    rw [Set.mem_Iic, fugacity_eq p (ne_of_gt hp.1)]
    linarith
  · have hz0 : z ≤ 0 := hz
    have h1 : (0 : ℝ) < 1 - z := by linarith
    refine ⟨fugacityInv z, ⟨?_, ?_⟩, fugacity_fugacityInv z (by linarith)⟩
    · rw [fugacityInv]; positivity
    · rw [fugacityInv, div_le_one h1]; linarith

/-- `s(λ/(1+λ)) = -1/λ`: the fugacity coordinate of a logistic image. -/
theorem fugacity_logistic (l : ℝ) (hl : l ≠ 0) (hl1 : 1 + l ≠ 0) :
    fugacity (l / (1 + l)) = -1 / l := by
  have hp : l / (1 + l) ≠ 0 := div_ne_zero hl hl1
  rw [fugacity_eq _ hp]
  field_simp
  ring

/-! ### Pushforward determination -/

open MeasureTheory

/-- A pushforward along a map with a measurable left inverse determines the source measure. -/
theorem map_map_eq_self {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) {f : α → β} {g : β → α} (hf : Measurable f) (hg : Measurable g)
    (hgf : ∀ x, g (f x) = x) : (μ.map f).map g = μ := by
  rw [Measure.map_map hg hf, show g ∘ f = id from funext hgf, Measure.map_id]

/-- Consequently two measures with the same pushforward along such a map agree. -/
theorem eq_of_map_eq {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ ν : Measure α} {f : α → β} {g : β → α} (hf : Measurable f) (hg : Measurable g)
    (hgf : ∀ x, g (f x) = x) (h : μ.map f = ν.map f) : μ = ν := by
  rw [← map_map_eq_self μ hf hg hgf, ← map_map_eq_self ν hf hg hgf, h]

/-- `s` as a map of `(0,1]` into `(-∞,0]`. -/
noncomputable def fugacityOn (p : Set.Ioc (0 : ℝ) 1) : Set.Iic (0 : ℝ) :=
  ⟨fugacity p, bijOn_fugacity.mapsTo p.2⟩

/-- The inverse of `fugacityOn`. -/
noncomputable def fugacityInvOn (z : Set.Iic (0 : ℝ)) : Set.Ioc (0 : ℝ) 1 :=
  ⟨fugacityInv z, by
    have hz : (z : ℝ) ≤ 0 := z.2
    have h1 : (0 : ℝ) < 1 - z := by linarith
    exact ⟨by rw [fugacityInv]; positivity, by rw [fugacityInv, div_le_one h1]; linarith⟩⟩

theorem fugacityInvOn_fugacityOn (p : Set.Ioc (0 : ℝ) 1) : fugacityInvOn (fugacityOn p) = p :=
  Subtype.ext (fugacityInv_fugacity p (ne_of_gt p.2.1))

theorem measurable_fugacity : Measurable fugacity :=
  (measurable_const.sub measurable_id).neg.div measurable_id

theorem measurable_fugacityInv : Measurable fugacityInv :=
  measurable_const.div (measurable_const.sub measurable_id)

theorem measurable_fugacityOn : Measurable fugacityOn :=
  (measurable_fugacity.comp measurable_subtype_coe).subtype_mk

theorem measurable_fugacityInvOn : Measurable fugacityInvOn :=
  (measurable_fugacityInv.comp measurable_subtype_coe).subtype_mk

/-- **`cor:fugacity-reconstruction`**: a measure on `(0,1]` is determined by its pushforward
under the fugacity map. -/
theorem measure_eq_of_map_fugacity_eq {μ ν : Measure (Set.Ioc (0 : ℝ) 1)}
    (h : μ.map fugacityOn = ν.map fugacityOn) : μ = ν :=
  eq_of_map_eq measurable_fugacityOn measurable_fugacityInvOn fugacityInvOn_fugacityOn h

end Fugacity

/-! ### The terminal rational stratum

At the balanced terminal rational stratum `a = b = R` the exponential factor of the symbol is
absent, so the two factors are the polynomials `A(t) = ∏ᵢ (1 - αᵢ t)` and `C(t) = ∏ⱼ (1 + βⱼ t)`,
and the inverse branches are the roots of `(1-w)C(t) - A(t)`.  That polynomial has constant term
`-w` and degree-`R` coefficient `(1-w)B_* - (-1)^R A_*`.  The hypothesis that `R` is odd is what
turns the latter into `(1-w)B_* + A_*`; it is carried explicitly in every statement below that
uses that form, and at even `R` the coefficient is `(1-w)B_* - A_*` instead.
-/

section TerminalXi

variable {F : Type*} [Field F] {R : ℕ}

/-- `A(t) = ∏ᵢ (1 - αᵢ t)`, the numerator factor at the terminal stratum. -/
noncomputable def bigA (al : Fin R → F) : F[X] := ∏ i, (1 - C (al i) * X)

/-- `C(t) = ∏ⱼ (1 + βⱼ t)`, the denominator factor at the terminal stratum. -/
noncomputable def bigC (be : Fin R → F) : F[X] := ∏ j, (1 + C (be j) * X)

/-- `A_* = ∏ᵢ αᵢ`. -/
def aProd (al : Fin R → F) : F := ∏ i, al i

/-- `B_* = ∏ⱼ βⱼ`. -/
def bProd (be : Fin R → F) : F := ∏ j, be j

/-- The branch equation `(1-w)C(t) - A(t) = 0`, as a polynomial in `t`. -/
noncomputable def branchPoly (w : F) (al be : Fin R → F) : F[X] :=
  C (1 - w) * bigC be - bigA al

theorem natDegree_one_sub_C_mul_X_le (a : F) : (1 - C a * X : F[X]).natDegree ≤ 1 := by
  refine le_trans (natDegree_sub_le _ _) (max_le ?_ ?_)
  · simp
  · exact le_trans (natDegree_C_mul_le _ _) (le_of_eq natDegree_X)

theorem natDegree_one_add_C_mul_X_le (a : F) : (1 + C a * X : F[X]).natDegree ≤ 1 := by
  refine le_trans (natDegree_add_le _ _) (max_le ?_ ?_)
  · simp
  · exact le_trans (natDegree_C_mul_le _ _) (le_of_eq natDegree_X)

theorem natDegree_bigA_le (al : Fin R → F) : (bigA al).natDegree ≤ R := by
  refine le_trans (natDegree_prod_le ..) ?_
  calc ∑ i : Fin R, (1 - C (al i) * X : F[X]).natDegree ≤ ∑ _i : Fin R, 1 :=
        Finset.sum_le_sum fun i _ => natDegree_one_sub_C_mul_X_le (al i)
    _ = R := by simp

theorem natDegree_bigC_le (be : Fin R → F) : (bigC be).natDegree ≤ R := by
  refine le_trans (natDegree_prod_le ..) ?_
  calc ∑ j : Fin R, (1 + C (be j) * X : F[X]).natDegree ≤ ∑ _j : Fin R, 1 :=
        Finset.sum_le_sum fun j _ => natDegree_one_add_C_mul_X_le (be j)
    _ = R := by simp

theorem natDegree_branchPoly_le (w : F) (al be : Fin R → F) :
    (branchPoly w al be).natDegree ≤ R :=
  le_trans (natDegree_sub_le _ _)
    (max_le (le_trans (natDegree_C_mul_le _ _) (natDegree_bigC_le be)) (natDegree_bigA_le al))

@[simp] theorem bigA_coeff_zero (al : Fin R → F) : (bigA al).coeff 0 = 1 := by
  simp [bigA, coeff_zero_eq_eval_zero, eval_prod]

@[simp] theorem bigC_coeff_zero (be : Fin R → F) : (bigC be).coeff 0 = 1 := by
  simp [bigC, coeff_zero_eq_eval_zero, eval_prod]

/-- The constant term of the branch equation is `-w`. -/
theorem branchPoly_coeff_zero (w : F) (al be : Fin R → F) :
    (branchPoly w al be).coeff 0 = -w := by
  rw [branchPoly, coeff_sub, mul_coeff_zero, coeff_C_zero, bigA_coeff_zero, bigC_coeff_zero]
  ring

theorem bigA_coeff_top (al : Fin R → F) : (bigA al).coeff R = (-1) ^ R * aProd al := by
  have h := Polynomial.coeff_prod_of_natDegree_le (s := (Finset.univ : Finset (Fin R)))
    (fun i => (1 - C (al i) * X : F[X])) 1 fun i _ => natDegree_one_sub_C_mul_X_le (al i)
  simp only [Finset.card_univ, Fintype.card_fin, mul_one] at h
  rw [bigA, h]
  have hc : ∀ i : Fin R, (1 - C (al i) * X : F[X]).coeff 1 = (-1 : F) * al i := by
    intro i; simp [Polynomial.coeff_one]
  simp only [hc]
  rw [Finset.prod_mul_distrib, aProd]
  simp

theorem bigC_coeff_top (be : Fin R → F) : (bigC be).coeff R = bProd be := by
  have h := Polynomial.coeff_prod_of_natDegree_le (s := (Finset.univ : Finset (Fin R)))
    (fun j => (1 + C (be j) * X : F[X])) 1 fun j _ => natDegree_one_add_C_mul_X_le (be j)
  simp only [Finset.card_univ, Fintype.card_fin, mul_one] at h
  rw [bigC, h, bProd]
  refine Finset.prod_congr rfl fun j _ => ?_
  simp [Polynomial.coeff_one]

/-- The degree-`R` coefficient of the branch equation, at every parity of `R`. -/
theorem branchPoly_coeff_top (w : F) (al be : Fin R → F) :
    (branchPoly w al be).coeff R = (1 - w) * bProd be - (-1) ^ R * aProd al := by
  rw [branchPoly, coeff_sub, coeff_C_mul, bigC_coeff_top, bigA_coeff_top]

/-- For odd `R` the degree-`R` coefficient is `(1-w)B_* + A_*`. -/
theorem branchPoly_coeff_top_of_odd (hR : Odd R) (w : F) (al be : Fin R → F) :
    (branchPoly w al be).coeff R = (1 - w) * bProd be + aProd al := by
  rw [branchPoly_coeff_top, hR.neg_one_pow]; ring

/-- `𝔛_R(w) = w/((A_* + B_*) - B_* w)`, the product of the `R` inverse branches. -/
noncomputable def frakX (w : F) (al be : Fin R → F) : F :=
  w / (aProd al + bProd be - bProd be * w)

/-- `a_R = 1/(A_* + B_*)`. -/
noncomputable def aR (al be : Fin R → F) : F := (aProd al + bProd be)⁻¹

/-- `p_* = B_*/(A_* + B_*)`, the terminal point of the balanced stratum. -/
noncomputable def pStar (al be : Fin R → F) : F := bProd be / (aProd al + bProd be)

/-- `Ξ_{δ_c}(w) = w/(1 - cw)`, the `Ξ`-transform of a point mass at `c`. -/
noncomputable def xiDirac (c w : F) : F := w / (1 - c * w)

/-- Vieta on the branch equation: for odd `R`, and with the degree-`R` coefficient nonzero,
the product of the `R` roots is `𝔛_R(w)`. -/
theorem branchPoly_roots_prod [IsAlgClosed F] (hR : Odd R) (w : F) (al be : Fin R → F)
    (hlead : (1 - w) * bProd be + aProd al ≠ 0) :
    (branchPoly w al be).roots.prod = frakX w al be := by
  have htop : (branchPoly w al be).coeff R = (1 - w) * bProd be + aProd al :=
    branchPoly_coeff_top_of_odd hR w al be
  have hne : (branchPoly w al be).coeff R ≠ 0 := by rw [htop]; exact hlead
  have hdeg : (branchPoly w al be).natDegree = R :=
    natDegree_eq_of_le_of_coeff_ne_zero (natDegree_branchPoly_le w al be) hne
  have hlc : (branchPoly w al be).leadingCoeff = (1 - w) * bProd be + aProd al := by
    rw [Polynomial.leadingCoeff, hdeg, htop]
  have hvieta := (IsAlgClosed.splits (branchPoly w al be)).coeff_zero_eq_leadingCoeff_mul_prod_roots
  rw [branchPoly_coeff_zero, hdeg, hlc, hR.neg_one_pow] at hvieta
  -- `-w = -(((1-w)B_* + A_*) * roots.prod)`
  have hkey : ((1 - w) * bProd be + aProd al) * (branchPoly w al be).roots.prod = w := by
    linear_combination hvieta
  have hden : aProd al + bProd be - bProd be * w ≠ 0 := by
    intro h; exact hlead (by linear_combination h)
  rw [frakX, eq_div_iff hden]
  linear_combination hkey

/-- `𝔛_R(w)/a_R = Ξ_{δ_{p_*}}(w)`. -/
theorem frakX_div_aR (w : F) (al be : Fin R → F) (hAB : aProd al + bProd be ≠ 0) :
    frakX w al be / aR al be = xiDirac (pStar al be) w := by
  have h1 : (1 : F) - pStar al be * w
      = (aProd al + bProd be - bProd be * w) / (aProd al + bProd be) := by
    unfold pStar
    field_simp
  unfold frakX aR xiDirac
  rw [h1, div_inv_eq_mul, div_div_eq_mul_div, div_mul_eq_mul_div]

/-- `𝔛_R = a_R · Ξ_{δ_{p_*}}`: the terminal transform is the point mass at `p_*`, normalized. -/
theorem frakX_eq_aR_mul_xiDirac (w : F) (al be : Fin R → F) (hAB : aProd al + bProd be ≠ 0) :
    frakX w al be = aR al be * xiDirac (pStar al be) w := by
  have haR : aR al be ≠ 0 := by unfold aR; exact inv_ne_zero hAB
  have h := frakX_div_aR w al be hAB
  rw [div_eq_iff haR] at h
  rw [h, mul_comm]

end TerminalXi

end EdreiRecon
