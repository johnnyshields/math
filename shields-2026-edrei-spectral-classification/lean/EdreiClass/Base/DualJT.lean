/-
# Dual Jacobi–Trudi, and the staircase minor as a linear matrix pencil

`../shields-2026-exterior-sinc-hierarchies.tex`, §3 `lem:jt-toda`, `eq:dual-JT`:
\[
  \det[c_{k+j-i}(p)]_{i,j=0}^{n-1}=\det[B_{n-i+j}(p)]_{i,j=1}^{k},
\]
and §3 `eq:pencil-general`, `[c_{k+j-i}(p)] = pT_{n,k}+(1-p)S_n^k`.  Together they
turn the `k × k` staircase minor into the determinant of an `n × n` linear matrix
pencil in `p`, which is what puts its zeros in bijection with a spectrum.

The paper reads `eq:dual-JT` off the Jacobi–Trudi and Nägelsbach–Kostka identities
for the Schur function `s_{(n^k)}`.  The route here is the one that needs no
symmetric-function theory: the lower-triangular Toeplitz matrices of `1 - ph` and
of `F_p` are inverse to each other **exactly on the finite truncation**
(`ToeplitzMul.toeplitzLower_mul`), and `JacobiMinor.jacobi_minor` exchanges a
minor of an inverse for the complementary minor.  The two selections are the
`k` rows `{n,…,n+k-1}` against the `k` columns `{0,…,k-1}`, whose complements are
the `n` rows `{k,…,n+k-1}` and the `n` columns `{0,…,n-1}` — exactly the two sides
of `eq:dual-JT`.  The sign `(-1)^{kn}` that Jacobi contributes is canceled by the
alternating signs the denominator coefficients carry.

Everything here is transposed relative to the paper: `symbolWindow` is
`T_{n,k}^{\mathsf T}` and `shiftPow` is `(S_n^k)^{\mathsf T}`.  Determinants and
total nonnegativity are both transpose-invariant, so nothing depends on the
choice, and this orientation is the one the Toeplitz matrices come in.

Sorry-free and axiom-clean.
-/
import EdreiClass.Base.JacobiMinor
import EdreiClass.Base.ToeplitzMul
import EdreiClass.Base.StaircaseFactor

open Finset PowerSeries

namespace EdreiClass

variable {R : Type*} [CommRing R]

/-
[COPIED] from exterior-sinc-hierarchies/lean/ExtSinc/DualJT.lean, verbatim apart from
the namespace and import renaming.  Building block reused here; not new mathematics
of this paper.
-/

/-! ### The two selections -/

/-- The permutation of `Fin (k + n)` that sends the low block `{0,…,k-1}` to
`{n,…,n+k-1}` and the high block `{k,…,k+n-1}` to `{0,…,n-1}`, each increasingly.
Its low block is the row selection of the staircase minor. -/
def rotPerm (k n : ℕ) : Equiv.Perm (Fin (k + n)) where
  toFun i := if h : (i : ℕ) < k then ⟨n + i, by omega⟩ else ⟨(i : ℕ) - k, by omega⟩
  invFun x := if h : (x : ℕ) < n then ⟨k + x, by omega⟩ else ⟨(x : ℕ) - n, by omega⟩
  left_inv := by
    intro i
    have hi : (i : ℕ) < k + n := i.isLt
    dsimp only
    by_cases h : (i : ℕ) < k
    · rw [dite_eq_left h, dite_eq_right (show ¬ (n + (i : ℕ) < n) by omega)]
      exact Fin.ext (show n + (i : ℕ) - n = (i : ℕ) by omega)
    · rw [dite_eq_right h, dite_eq_left (show (i : ℕ) - k < n by omega)]
      exact Fin.ext (show k + ((i : ℕ) - k) = (i : ℕ) by omega)
  right_inv := by
    intro x
    have hx : (x : ℕ) < k + n := x.isLt
    dsimp only
    by_cases h : (x : ℕ) < n
    · rw [dite_eq_left h, dite_eq_right (show ¬ (k + (x : ℕ) < k) by omega)]
      exact Fin.ext (show k + (x : ℕ) - k = (x : ℕ) by omega)
    · rw [dite_eq_right h, dite_eq_left (show (x : ℕ) - n < k by omega)]
      exact Fin.ext (show n + ((x : ℕ) - n) = (x : ℕ) by omega)

theorem rotPerm_low (k n : ℕ) (a : Fin k) :
    rotPerm k n (lowIdx (rfl : k + n = k + n) a) = ⟨n + (a : ℕ), by omega⟩ := by
  change (if _ : ((lowIdx (rfl : k + n = k + n) a : Fin (k + n)) : ℕ) < k then _ else _) = _
  split_ifs with h
  · exact Fin.ext rfl
  · exact absurd a.isLt h

theorem rotPerm_high (k n : ℕ) (b : Fin n) :
    rotPerm k n (highIdx (rfl : k + n = k + n) b) = ⟨(b : ℕ), by omega⟩ := by
  change (if _ : ((highIdx (rfl : k + n = k + n) b : Fin (k + n)) : ℕ) < k then _ else _) = _
  split_ifs with h
  · exact absurd h (by simp)
  · exact Fin.ext (show k + (b : ℕ) - k = (b : ℕ) by omega)

theorem blockMono_rotPerm (k n : ℕ) : BlockMono k (rotPerm k n) := by
  constructor
  · intro i j hij hjk
    have hik : (i : ℕ) < k := by omega
    change (if h : (i : ℕ) < k then (⟨n + i, _⟩ : Fin (k + n)) else _)
        < (if h : (j : ℕ) < k then (⟨n + j, _⟩ : Fin (k + n)) else _)
    rw [dite_eq_left hik, dite_eq_left hjk]
    exact Fin.mk_lt_mk.mpr (by have : (i : ℕ) < (j : ℕ) := hij; omega)
  · intro i j hij hik
    have hjk : ¬ (j : ℕ) < k := by omega
    change (if h : (i : ℕ) < k then _ else (⟨(i : ℕ) - k, _⟩ : Fin (k + n)))
        < (if h : (j : ℕ) < k then _ else (⟨(j : ℕ) - k, _⟩ : Fin (k + n)))
    rw [dite_eq_right (not_lt.mpr hik), dite_eq_right hjk]
    exact Fin.mk_lt_mk.mpr (by have : (i : ℕ) < (j : ℕ) := hij; omega)

theorem blockMono_one (k N : ℕ) : BlockMono k (1 : Equiv.Perm (Fin N)) :=
  ⟨fun _ _ hij _ => hij, fun _ _ hij _ => hij⟩

/-! ### The two Toeplitz matrices are inverse on the truncation -/

/-- The Cauchy convolution of two coefficient sequences reads off the product
series. -/
theorem convCoeff_coeff (F G : PowerSeries R) (n : ℕ) :
    convCoeff (fun m => coeff m F) (fun m => coeff m G) n = coeff n (F * G) := by
  rw [PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => coeff a F * coeff b G) n,
    convCoeff, ← Finset.sum_range_reflect (fun i => coeff i F * coeff (n - i) G) (n + 1)]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [Finset.mem_range] at hm
  have h1 : n + 1 - 1 - m = n - m := by omega
  have h2 : n - (n - m) = m := by omega
  simp only [h1, h2]

/-- The lower-triangular Toeplitz matrix of the pencil denominator, truncated to
size `N`. -/
noncomputable def denomToeplitz (p : R) (d : ℕ → R) (N : ℕ) : Matrix (Fin N) (Fin N) R :=
  toeplitzLower (fun m => coeff m (pencilDenom p d)) N

/-- The lower-triangular Toeplitz matrix of the pencil, truncated to size `N`. -/
noncomputable def pencilToeplitz (p : R) (d : ℕ → R) (N : ℕ) : Matrix (Fin N) (Fin N) R :=
  toeplitzLower (fun m => coeff m (pencilInv p d)) N

/-- **The truncation is exact.**  `T(1-ph) T(F_p) = 1` on every finite window, the
convolution for each entry being supported inside it. -/
theorem denomToeplitz_mul_pencilToeplitz (p : R) (d : ℕ → R) (N : ℕ) :
    denomToeplitz p d N * pencilToeplitz p d N = 1 := by
  rw [denomToeplitz, pencilToeplitz, toeplitzLower_mul]
  have hconv : convCoeff (fun m => coeff m (pencilDenom p d))
      (fun m => coeff m (pencilInv p d)) = fun m => if m = 0 then (1 : R) else 0 := by
    funext m
    rw [convCoeff_coeff, pencilDenom_mul_pencilInv, PowerSeries.coeff_one]
  rw [hconv, toeplitzLower_one]

/-- The denominator Toeplitz matrix is lower unitriangular, so its determinant
is `1`. -/
theorem det_denomToeplitz (p : R) (d : ℕ → R) (N : ℕ) : (denomToeplitz p d N).det = 1 := by
  rw [denomToeplitz, Matrix.det_of_isLowerTriangular]
  · refine Finset.prod_eq_one fun i _ => ?_
    rw [toeplitzLower_apply, ite_eq_left le_rfl, Nat.sub_self,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, constantCoeff_pencilDenom]
  · intro i j hij
    rw [toeplitzLower_apply, ite_eq_right (by have : (i : ℕ) < (j : ℕ) := hij; omega)]

/-! ### Dual Jacobi–Trudi -/

/-- The `n × n` denominator window `[a_{k+i-j}]`, transposed relative to
`eq:Dnk-general`. -/
noncomputable def denomWindow (p : R) (d : ℕ → R) (k n : ℕ) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j =>
    if k + (i : ℕ) < (j : ℕ) then 0 else coeff (k + (i : ℕ) - (j : ℕ)) (pencilDenom p d)

/-- **Paper §3 `eq:dual-JT`.**  The `k × k` staircase minor of the pencil
coefficients equals, up to the sign the alternating denominator coefficients
carry, the `n × n` minor of the denominator coefficients. -/
theorem staircaseMinor_mul_sign (p : R) (d : ℕ → R) (k n : ℕ) :
    staircaseMinor p d k n * (-1) ^ (k * n) = (denomWindow p d k n).det := by
  have hkey := jacobi_minor (rfl : k + n = k + n)
    (denomToeplitz p d (k + n)) (pencilToeplitz p d (k + n))
    (denomToeplitz_mul_pencilToeplitz p d (k + n))
    (blockMono_rotPerm k n) (blockMono_one k (k + n))
  simp only [rotPerm_low, rotPerm_high, Equiv.Perm.coe_one, id_eq] at hkey
  rw [det_denomToeplitz, mul_one] at hkey
  -- the left-hand minor is the transpose of the staircase matrix
  have hleft : ((pencilToeplitz p d (k + n)).submatrix
        (fun a : Fin k => (⟨n + (a : ℕ), by omega⟩ : Fin (k + n)))
        (fun a : Fin k => lowIdx (rfl : k + n = k + n) a)).det
      = staircaseMinor p d k n := by
    rw [staircaseMinor, ← Matrix.det_transpose]
    congr 1
    ext i j
    by_cases h : (i : ℕ) ≤ n + (j : ℕ)
    · have h2 : ¬ (n + (j : ℕ) < (i : ℕ)) := by omega
      simp [Matrix.transpose_apply, pencilToeplitz, toeplitzLower_apply,
        staircaseEntry, lowIdx, h, h2]
    · have h2 : n + (j : ℕ) < (i : ℕ) := by omega
      simp [Matrix.transpose_apply, pencilToeplitz, toeplitzLower_apply,
        staircaseEntry, lowIdx, h, h2]
  -- the right-hand minor is the denominator window
  have hright : ((denomToeplitz p d (k + n)).submatrix
        (fun b : Fin n => highIdx (rfl : k + n = k + n) b)
        (fun b : Fin n => (⟨(b : ℕ), by omega⟩ : Fin (k + n)))).det
      = (denomWindow p d k n).det := by
    congr 1
    ext i j
    by_cases h : (j : ℕ) ≤ k + (i : ℕ)
    · have h2 : ¬ (k + (i : ℕ) < (j : ℕ)) := by omega
      simp [denomToeplitz, denomWindow, toeplitzLower_apply, highIdx, h, h2]
    · have h2 : k + (i : ℕ) < (j : ℕ) := by omega
      simp [denomToeplitz, denomWindow, toeplitzLower_apply, highIdx, h, h2]
  rw [hleft, hright] at hkey
  simp only [lowIdx_val] at hkey
  -- the exponent collapses to `k n` modulo two
  have hexp : (∑ a : Fin k, ((n + (a : ℕ)) + (a : ℕ)))
      = k * n + 2 * ∑ a : Fin k, (a : ℕ) := by
    have h1 : (∑ _a : Fin k, n) = k * n := by simp
    rw [← h1, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun a _ => by omega
  rw [hexp, pow_add, show ((-1 : R)) ^ (2 * ∑ a : Fin k, (a : ℕ)) = 1 from by
    rw [pow_mul]; simp, mul_one] at hkey
  exact hkey

/-! ### The staircase minor as a linear matrix pencil -/

/-- `T_{n,k}^{\mathsf T} = [d_{k+i-j}]`, the transposed Toeplitz window of
`lem:strict-pf`. -/
def symbolWindow (d : ℕ → R) (k n : ℕ) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j => if k + (i : ℕ) < (j : ℕ) then 0 else d (k + (i : ℕ) - (j : ℕ))

/-- `(S_n^k)^{\mathsf T}`, the `k`-fold upper shift. -/
def shiftPow (k n : ℕ) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j => if (j : ℕ) = (i : ℕ) + k then (1 : R) else 0

/-- **Paper §3 `eq:pencil-general`**, transposed: the linear matrix pencil
`p T_{n,k} + (1-p) S_n^k` whose determinant is `D_{n,k}(p)`. -/
def pencilWindow (p : R) (d : ℕ → R) (k n : ℕ) : Matrix (Fin n) (Fin n) R :=
  p • symbolWindow d k n + (1 - p) • shiftPow k n

/-- **The denominator window is a checkerboard rescaling of the pencil.**  The
alternating signs of the denominator coefficients are exactly `(-1)^{k+i-j}`, and
the two windows differ only on `j = i+k`, where the entry `c_0 = 1` replaces
`p d_0 = p` — which is the shift term `(1-p)S_n^k`. -/
theorem denomWindow_eq (p : R) (d : ℕ → R) {k n : ℕ} (hd0 : d 0 = 1) :
    denomWindow p d k n
      = Matrix.diagonal (fun i : Fin n => (-1 : R) ^ (k + (i : ℕ)))
          * (pencilWindow p d k n
            * Matrix.diagonal (fun j : Fin n => (-1 : R) ^ (j : ℕ))) := by
  ext i j
  rw [Matrix.diagonal_mul, Matrix.mul_diagonal]
  simp only [denomWindow, pencilWindow, symbolWindow, shiftPow, Matrix.of_apply,
    Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  by_cases h : k + (i : ℕ) < (j : ℕ)
  · rw [ite_eq_left h, ite_eq_left h, ite_eq_right (by omega : ¬ (j : ℕ) = (i : ℕ) + k)]
    ring
  · have hsign : (-1 : R) ^ (k + (i : ℕ)) * (-1) ^ (j : ℕ)
        = (-1) ^ (k + (i : ℕ) - (j : ℕ)) * ((-1) ^ (j : ℕ) * (-1) ^ (j : ℕ)) := by
      rw [← pow_add, ← pow_add, ← pow_add]
      congr 1
      omega
    have hsq : ((-1 : R) ^ (j : ℕ) * (-1) ^ (j : ℕ)) = 1 := by
      rw [← pow_add, ← two_mul, pow_mul]; simp
    rw [hsq, mul_one] at hsign
    rw [ite_eq_right h, ite_eq_right h]
    by_cases h0 : k + (i : ℕ) - (j : ℕ) = 0
    · rw [ite_eq_left (by omega : (j : ℕ) = (i : ℕ) + k), h0, hd0,
        PowerSeries.coeff_zero_eq_constantCoeff_apply, constantCoeff_pencilDenom]
      rw [h0, pow_zero] at hsign
      linear_combination -hsign
    · rw [coeff_pencilDenom p d _ (by omega),
        ite_eq_right (by omega : ¬ (j : ℕ) = (i : ℕ) + k)]
      linear_combination (-(p * d (k + (i : ℕ) - (j : ℕ)))) * hsign

/-- **Paper §3 `eq:pencil-general` with `eq:dual-JT`.**  For a symbol normalized by
`d_0 = 1`, the staircase minor is the determinant of the linear pencil
`p T_{n,k} + (1-p) S_n^k`.  No sign survives: Jacobi's `(-1)^{kn}` and the
checkerboard of the denominator coefficients cancel. -/
theorem staircaseMinor_eq_det_pencilWindow (p : R) (d : ℕ → R) {k n : ℕ} (hd0 : d 0 = 1) :
    staircaseMinor p d k n = (pencilWindow p d k n).det := by
  have h := staircaseMinor_mul_sign p d k n
  rw [denomWindow_eq p d hd0, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal,
    Matrix.det_diagonal] at h
  have hu : (∏ i : Fin n, (-1 : R) ^ (k + (i : ℕ)))
      = (-1) ^ (k * n) * ∏ i : Fin n, (-1 : R) ^ (i : ℕ) := by
    simp only [pow_add]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ← pow_mul]
  rw [hu] at h
  have hsq : (∏ i : Fin n, (-1 : R) ^ (i : ℕ)) * ∏ i : Fin n, (-1 : R) ^ (i : ℕ) = 1 := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one fun i _ => ?_
    rw [← pow_add, ← two_mul, pow_mul]
    simp
  have hsign : (-1 : R) ^ (k * n) * (-1) ^ (k * n) = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]; simp
  calc staircaseMinor p d k n
      = staircaseMinor p d k n * ((-1 : R) ^ (k * n) * (-1) ^ (k * n)) := by rw [hsign, mul_one]
    _ = (staircaseMinor p d k n * (-1) ^ (k * n)) * (-1) ^ (k * n) := by ring
    _ = ((-1 : R) ^ (k * n) * ∏ i : Fin n, (-1 : R) ^ (i : ℕ))
          * ((pencilWindow p d k n).det * ∏ i : Fin n, (-1 : R) ^ (i : ℕ))
          * (-1) ^ (k * n) := by rw [h]
    _ = ((-1 : R) ^ (k * n) * (-1) ^ (k * n))
          * ((∏ i : Fin n, (-1 : R) ^ (i : ℕ)) * ∏ i : Fin n, (-1 : R) ^ (i : ℕ))
          * (pencilWindow p d k n).det := by ring
    _ = (pencilWindow p d k n).det := by rw [hsign, hsq, one_mul, one_mul]

end EdreiClass
