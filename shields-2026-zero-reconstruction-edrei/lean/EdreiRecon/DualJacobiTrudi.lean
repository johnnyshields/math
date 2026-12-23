import EdreiRecon.Core
import Shields.LinearAlgebra.Matrix.BlockMono
import Shields.LinearAlgebra.Matrix.JacobiComplementaryMinor
import EdreiRecon.Reflection
import EdreiRecon.MomentToeplitz
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.LinearAlgebra.Matrix.Polynomial
import Mathlib.Order.Interval.Finset.Fin
import Shields.LinearAlgebra.Matrix.ToeplitzLower

/-!
[COPIED] from edrei-spectral-classification/lean/EdreiClass/StaircaseLink.lean

# Dual Jacobi--Trudi, and the exactness of the division by `p^k`

Formalizes `shields-2026-zero-reconstruction-edrei.tex`, §2, the second equality of
`eq:candD`:
\[
  \mathcal D_{n,k}(p)=\det[c_{k+j-i}(p)]_{i,j=0}^{n-1}=\det[B_{n-i+j}(p)]_{i,j=1}^{k},
\]
which the paper quotes to `\cite[Ch.~I, Eqs.~(3.4)--(3.5)]{Macdonald1995}`, together with
the pencil form of `eq:pencil-matrix`,
`[c_{k+j-i}(p)]_{i,j=0}^{n-1} = p T_{n,k} + (1-p) S_n^k`, and the exactness clause of
`eq:Pnk`.  Everything is proved; nothing here is quoted.

The route needs no symmetric-function theory.  The lower-triangular Toeplitz matrices of
`1 - p h` and of `F_p` are inverse to each other **exactly on the finite truncation**
(`toeplitzLower_mul`), and `jacobi_minor` exchanges a minor of an inverse for the
complementary minor.  The two selections are the `k` rows `{n,…,n+k-1}` against the `k`
columns `{0,…,k-1}`, whose complements are the `n` rows `{k,…,n+k-1}` and the `n` columns
`{0,…,n-1}` — the two sides of `eq:candD`.  The sign `(-1)^{kn}` that Jacobi contributes
is canceled by the alternating signs the denominator coefficients carry, so **no sign
survives**: `eq:candD` holds exactly as printed.

The Toeplitz matrices come in transposed relative to the paper, so `symbolWindow` is
`T_{n,k}^{\mathsf T}`, `shiftPowTr` is `(S_n^k)^{\mathsf T}` and `pencilWindowTr` is the
transposed pencil.  These are a working orientation, not a second definition of the objects:
`pencilWindowTr_eq_transpose` identifies `pencilWindowTr` with the transpose of the
projective pencil `MomentToeplitz.pencil` of `eq:Pi-mu`, which is the paper's own
orientation, and every statement leaving this file is phrased in that one.

Proved here:

* `candMinor_eq_staircaseMinor` — the second equality of `eq:candD`, for a symbol
  normalized by `d_0 = 1`.  This is the identity `Reflection` records as quoted.
  `candMinor_eq_staircaseMinor'` drops the normalization: neither form reads `d_0`.
* `candMatrix_eq_pencil` and `det_pencil_eq_staircaseMinor` — `eq:pencil-matrix`: the
  `n × n` matrix of `eq:candD` **is** the projective pencil `p T_{n,k} + (1-p) S_n^k` of
  `eq:Pi-mu` at the symbol's own coefficients, and its determinant is `det[B_{n-i+j}]`.
  That identification is what ties `§5`'s `Π^μ_{n,k}` to `§2`'s `P_{n,k}`.
* `staircaseMinor_eq_staircase` — the `k × k` form here is `Reflection.staircase`, so the
  `p^k` exactness of `eq:Pnk` is `Reflection.staircase_eq_normP` and is not reproved;
  `candMinor_eq_pow_mul_normP` and `pow_dvd_candMinor` transport it to the `n × n` form,
  where nothing exhibits a factor `p^k`.
* `toeplitzMinor_dualJT` — `eq:candD` in the vocabulary of `Core`: the `n × n` Toeplitz
  minor at shift `k` of the deformed coefficients equals the `k × k` Toeplitz minor at
  shift `n` of the pencil coefficients.  This is the sentence after `eq:pencil-matrix`,
  that the first index is the size of the block and the second its shift, so that `T_{k,n}`
  is the complementary block.
* `natDegree_candPoly_le` and `natDegree_staircaseReduced_le` — `𝒟_{n,k}` has degree at
  most `n` and `P_{n,k}` degree at most `n - k` in the spectral parameter, read off the
  linearity of the `eq:candD` matrix in `p`.

Not proved: that the two cleared forms of the quotient — `MomentToeplitz.pencilQuotient`,
which rescales the last `k` columns, and `Reflection.normP`, which rebuilds the `k × k`
determinant from `B_m/p` — agree over an arbitrary commutative ring.
`pencilQuotient_eq_normP` gets them equal by canceling `p^k`, so it assumes `p` is not a
zero divisor.

Sorry-free.
-/

open Finset PowerSeries

namespace EdreiRecon

export Shields (convCoeff toeplitzLower toeplitzLower_apply toeplitzLower_mul toeplitzLower_one)

variable {R : Type*} [CommRing R]

/-! ### The symbol series and the pencil denominator

`eq:fAC` sets `f(t) = D(-t)`, so `f(-t) = D(t) = ∑ d_n t^n` and `h = 1 - f` has
`[t^0] h = 0` and `[t^j] h = (-1)^{j+1} d_j` for `j ≥ 1`.  `Reflection` works with `h`
directly; the `n × n` form of `eq:candD` is stated in the `d_n`, so this section is the
translation between the two. -/

/-- `h = 1 - f` read off the symbol coefficients of `eq:SE-symbol`: `[t^0] h = 0` and
`[t^j] h = (-1)^{j+1} d_j` for `j ≥ 1`. -/
noncomputable def hSeries (d : ℕ → R) : PowerSeries R :=
  PowerSeries.mk fun j => if j = 0 then 0 else (-1) ^ (j + 1) * d j

@[simp]
theorem coeff_hSeries (d : ℕ → R) (j : ℕ) :
    coeff j (hSeries d) = if j = 0 then 0 else (-1) ^ (j + 1) * d j :=
  PowerSeries.coeff_mk j _

@[simp]
theorem constantCoeff_hSeries (d : ℕ → R) : constantCoeff (hSeries d) = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_hSeries, ite_eq_left rfl]

/-- The pencil denominator `1 - p + p f(t) = 1 - p h(t)` of `eq:intro-pencil`. -/
noncomputable def pencilDenom (p : R) (d : ℕ → R) : PowerSeries R :=
  1 - PowerSeries.C p * hSeries d

@[simp]
theorem constantCoeff_pencilDenom (p : R) (d : ℕ → R) :
    constantCoeff (pencilDenom p d) = 1 := by
  rw [pencilDenom, map_sub, map_one, map_mul, PowerSeries.constantCoeff_C,
    constantCoeff_hSeries, mul_zero, sub_zero]

/-- The denominator has coefficients `(-1)^n c_n(p)` with the `c_n` of `eq:candD`:
`c_0(p) = 1` and `c_n(p) = p d_n` for `n ≥ 1`.  The checkerboard is what cancels Jacobi's
sign in `staircaseMinor_eq_det_pencilWindow`. -/
theorem coeff_pencilDenom (p : R) (d : ℕ → R) (n : ℕ) (hn : 1 ≤ n) :
    coeff n (pencilDenom p d) = (-1) ^ n * (p * d n) := by
  rw [pencilDenom, map_sub, PowerSeries.coeff_one, ite_eq_right (by omega : ¬ n = 0),
    coeff_C_mul, coeff_hSeries, ite_eq_right (by omega : ¬ n = 0), pow_succ]
  ring

/-- The pencil `F_p` of `eq:intro-pencil` is `Reflection.pencil` at `h = hSeries d`. -/
theorem pencilDenom_mul_reciprocalPencil (p : R) (d : ℕ → R) :
    pencilDenom p d * reciprocalPencil (hSeries d) p = 1 := by
  rw [pencilDenom]
  exact pencil_spec (constantCoeff_hSeries d) p

/-- `f = 1 - h` has `f(0) = 1`, so the normalization the paper's exactness argument uses
is a theorem rather than a hypothesis in this parametrization. -/
@[simp] theorem constantCoeff_one_sub_hSeries (d : ℕ → R) :
    constantCoeff ((1 : PowerSeries R) - hSeries d) = 1 := by
  rw [map_sub, map_one, constantCoeff_hSeries, sub_zero]

/-- `1 - p(1 - f)` is the pencil denominator when `f = 1 - h`. -/
theorem one_sub_C_mul_eq_pencilDenom (p : R) (d : ℕ → R) :
    (1 : PowerSeries R) - PowerSeries.C p * (1 - (1 - hSeries d)) = pencilDenom p d := by
  rw [sub_sub_cancel, pencilDenom]

/-- Inverses are unique, so any `F` inverting the pencil denominator is the pencil. -/
theorem eq_reciprocalPencil (p : R) (d : ℕ → R) {F : PowerSeries R}
    (hF : F * pencilDenom p d = 1) : F = reciprocalPencil (hSeries d) p :=
  eq_unitInv (φ := pencilDenom p d) (constantCoeff_pencilDenom p d) (by rw [mul_comm]; exact hF)

/-! ### Coefficient sequences on `ℤ`

`Core` and `MomentToeplitz` index a coefficient sequence by `ℤ`, carrying the paper's
convention `d_m = 0` for `m < 0` (`eq:candD`) in the sequence rather than as a guard.
`extendZ` is the translation. -/

/-- A coefficient sequence on `ℕ` extended to `ℤ` by `eq:candD`'s convention that the
coefficients vanish in negative degree. -/
def extendZ (a : ℕ → R) : ℤ → R := fun m => if m < 0 then 0 else a m.toNat

theorem extendZ_of_neg (a : ℕ → R) {m : ℤ} (hm : m < 0) : extendZ a m = 0 := ite_eq_left hm

theorem extendZ_of_nonneg (a : ℕ → R) {m : ℤ} (hm : 0 ≤ m) : extendZ a m = a m.toNat :=
  ite_eq_right (not_lt.mpr hm)

@[simp] theorem extendZ_natCast (a : ℕ → R) (m : ℕ) : extendZ a (m : ℤ) = a m := by
  rw [extendZ_of_nonneg _ (Int.natCast_nonneg m), Int.toNat_natCast]

theorem isCoeffSeq_extendZ {a : ℕ → R} (h : a 0 = 1) : IsCoeffSeq (extendZ a) where
  neg _ hj := extendZ_of_neg a hj
  zero := by rw [show (0 : ℤ) = ((0 : ℕ) : ℤ) from rfl, extendZ_natCast, h]

/-! ### Block-monotone permutations, and Jacobi's complementary-minor identity

Both blocks are paper-independent and live in `Shields.LinearAlgebra.Matrix.BlockMono` and
`Shields.LinearAlgebra.Matrix.JacobiComplementaryMinor`, shared across the papers in this
repository.  Nothing was dropped in the move and no statement changed; the re-export is so
that every reference below resolves as before.

A `k`-element increasing selection `f : Fin k → Fin N`, together with the increasing
enumeration of the complement of its range, assembles into a permutation of `Fin N` that is
strictly increasing on `{0,…,k-1}` and on `{k,…,N-1}` separately (`exists_blockMono`).  Its
sign is `(-1)^{∑_{i<k}(ρ(i)-i)}`: the only inversions pair a selected position with an
unselected one, and position `i` contributes exactly `ρ(i) - i` of them.  That is the sign
bookkeeping `jacobi_minor` needs.

Jacobi's identity relates a minor of `A^{-1}` to the complementary minor of `A`.  It is
absent from Mathlib, searched by statement shape as well as by name: the
`det … submatrix … inv` hits are all `Matrix.det_submatrix_equiv_self`, which is reindexing
invariance, and there is no compound-matrix machinery.  The open `Desnanot-Jacobi identity`
PR is a near-homonym — Desnanot–Jacobi is Dodgson condensation, relating `det A` to its four
corner minors.

`Shields.sigMat` is **not** re-exported: `EdreiRecon.sigMat` of `EdreiRecon.Hessenberg` is the
same matrix over an arbitrary commutative ring, which `eq:operator-duality` needs, where the
shared one is stated over `ℝ` for the total-positivity results.  The three shared lemmas that
mention it — `sigMat_mul_self`, `sigmaConj_eq_conj`, `charpoly_sigmaConj` — are left behind
with it; nothing here consumes them. -/

export Shields (BlockMono BlockMono.card_filter_lt BlockMono.lt_of_apply_lt
  BlockMono.card_filter_lower BlockMono.card_filter_upper BlockMono.le_apply BlockMono.sign
  exists_blockMono lowIdx highIdx lowIdx_val highIdx_val strictMono_lowIdx le_highIdx
  strictMono_highIdx splitEquiv splitEquiv_inl splitEquiv_inr det_mul_det_inv_submatrix
  det_submatrix_perm jacobi_minor)

/-! ### Lower-triangular Toeplitz matrices

-- [COPIED] from edrei-spectral-classification/lean/EdreiClass/Base/ToeplitzMul.lean, whose
-- own marker names exterior-sinc-hierarchies/lean/ExtSinc/ToeplitzMul.lean as the original.

For lower-triangular Toeplitz matrices `T(a) T(b) = T(a ⋆ b)` holds **exactly on the finite
`n × n` truncation**, not merely in the bi-infinite limit: the convolution sum for entry
`(i,j)` runs over `j ≤ ℓ ≤ i`, which lies wholly inside the window. -/

/-! ### The `k × k` form of `eq:candD`

-- [COPIED] from edrei-spectral-classification/lean/EdreiClass/Base/Staircase.lean, whose
-- own marker names exterior-sinc-hierarchies/lean/ExtSinc/Staircase.lean as the original.

The paper's convention `B_m = 0` for `m < 0` is carried explicitly: the index `n - i + j`
is genuinely negative for `n < k`, and `ℕ` truncated subtraction would silently read `B_0`
there instead. -/

/-- The entry `B_{n-i+j}(p)` of the `k × k` matrix of `eq:candD`, with the convention
`B_m = 0` for `m < 0` made explicit.  Rows and columns are indexed from `0`, which leaves
`n - i + j` unchanged: the paper's `i, j = 1, …, k` shifts both by one. -/
noncomputable def staircaseEntry (p : R) (d : ℕ → R) (n i j : ℕ) : R :=
  if n + j < i then 0 else pencilCoeff (hSeries d) p (n + j - i)

/-- The `k × k` form of `eq:candD`, `det[B_{n-i+j}(p)]_{i,j=1}^{k}`. -/
noncomputable def staircaseMinor (p : R) (d : ℕ → R) (k n : ℕ) : R :=
  (Matrix.of fun i j : Fin k => staircaseEntry p d n i j).det

/-- **The `k × k` form of `eq:candD` is `Reflection.staircase`.**  On `k ≤ n` the guard
`n + j < i` never fires and `ℕ` subtraction is honest, so the two agree; off that range the
guard is what keeps `B_{-1}` from being read as `B_0`. -/
theorem staircaseMinor_eq_staircase (p : R) (d : ℕ → R) {k n : ℕ} (hkn : k ≤ n) :
    staircaseMinor p d k n = staircase (hSeries d) p n k := by
  rw [staircaseMinor, staircase]
  congr 1
  ext i j
  have hi : (i : ℕ) < k := i.isLt
  simp only [Matrix.of_apply, staircaseEntry, ite_eq_right (by omega : ¬ n + (j : ℕ) < (i : ℕ))]
  congr 1
  omega

/-- At rank one the staircase minor is the pencil coefficient itself, `𝒟_{n,1} = B_n` —
the identification `eq:Qn` normalizes. -/
theorem staircaseMinor_one (p : R) (d : ℕ → R) (n : ℕ) :
    staircaseMinor p d 1 n = pencilCoeff (hSeries d) p n := by
  rw [staircaseMinor, Matrix.det_unique]
  simp [staircaseEntry]

/-! ### Dual Jacobi--Trudi

-- [COPIED] from edrei-spectral-classification/lean/EdreiClass/Base/DualJT.lean, whose own
-- marker names exterior-sinc-hierarchies/lean/ExtSinc/DualJT.lean as the original. -/

/-- The permutation of `Fin (k + n)` that sends the low block `{0,…,k-1}` to `{n,…,n+k-1}`
and the high block `{k,…,k+n-1}` to `{0,…,n-1}`, each increasingly.  Its low block is the
row selection of the `k × k` form of `eq:candD`. -/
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

/-- The Cauchy convolution of two coefficient sequences reads off the product series. -/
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

/-- The lower-triangular Toeplitz matrix of the pencil denominator, truncated to size `N`. -/
noncomputable def denomToeplitz (p : R) (d : ℕ → R) (N : ℕ) : Matrix (Fin N) (Fin N) R :=
  toeplitzLower (fun m => coeff m (pencilDenom p d)) N

/-- The lower-triangular Toeplitz matrix of the pencil, truncated to size `N`. -/
noncomputable def pencilToeplitz (p : R) (d : ℕ → R) (N : ℕ) : Matrix (Fin N) (Fin N) R :=
  toeplitzLower (fun m => pencilCoeff (hSeries d) p m) N

/-- **The truncation is exact.**  `T(1-ph) T(F_p) = 1` on every finite window, the
convolution for each entry being supported inside it. -/
theorem denomToeplitz_mul_pencilToeplitz (p : R) (d : ℕ → R) (N : ℕ) :
    denomToeplitz p d N * pencilToeplitz p d N = 1 := by
  rw [denomToeplitz, pencilToeplitz, toeplitzLower_mul]
  have hconv : convCoeff (fun m => coeff m (pencilDenom p d))
      (fun m => pencilCoeff (hSeries d) p m) = fun m => if m = 0 then (1 : R) else 0 := by
    funext m
    rw [show (fun m => pencilCoeff (hSeries d) p m)
        = fun m => coeff m (reciprocalPencil (hSeries d) p) from rfl,
      convCoeff_coeff, pencilDenom_mul_reciprocalPencil, PowerSeries.coeff_one]
  rw [hconv, toeplitzLower_one]

/-- The denominator Toeplitz matrix is lower unitriangular, so its determinant is `1`. -/
theorem det_denomToeplitz (p : R) (d : ℕ → R) (N : ℕ) : (denomToeplitz p d N).det = 1 := by
  rw [denomToeplitz, Matrix.det_of_isLowerTriangular]
  · refine Finset.prod_eq_one fun i _ => ?_
    rw [toeplitzLower_apply, ite_eq_left le_rfl, Nat.sub_self,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, constantCoeff_pencilDenom]
  · intro i j hij
    rw [toeplitzLower_apply, ite_eq_right (by have : (i : ℕ) < (j : ℕ) := hij; omega)]

/-- The `n × n` denominator window `[a_{k+i-j}]`, transposed relative to the `n × n` form
of `eq:candD`. -/
noncomputable def denomWindow (p : R) (d : ℕ → R) (k n : ℕ) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j =>
    if k + (i : ℕ) < (j : ℕ) then 0 else coeff (k + (i : ℕ) - (j : ℕ)) (pencilDenom p d)

/-- **Dual Jacobi--Trudi, before the signs are matched.**  The `k × k` staircase minor of
the pencil coefficients equals, up to the sign the alternating denominator coefficients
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

/-! ### The linear matrix pencil of `eq:pencil-matrix` -/

/-- `T_{n,k}^{\mathsf T} = [d_{k+i-j}]`, the transposed Toeplitz block of
`eq:pencil-matrix`. -/
def symbolWindow (d : ℕ → R) (k n : ℕ) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j => if k + (i : ℕ) < (j : ℕ) then 0 else d (k + (i : ℕ) - (j : ℕ))

/-- `(S_n^k)^{\mathsf T}`, the `k`-fold upper shift.  `MomentToeplitz.shiftPow` is the
paper's own `S_n^k`; this is its transpose, and `shiftPowTr_eq_transpose` says so. -/
def shiftPowTr (k n : ℕ) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j => if (j : ℕ) = (i : ℕ) + k then (1 : R) else 0

/-- **`eq:pencil-matrix`**, transposed: the linear matrix pencil
`p T_{n,k} + (1-p) S_n^k`.  `pencilWindowTr_eq_transpose` identifies it with the transpose
of the projective pencil of `eq:Pi-mu`, so this is a working orientation rather than a
second definition of the object. -/
def pencilWindowTr (p : R) (d : ℕ → R) (k n : ℕ) : Matrix (Fin n) (Fin n) R :=
  p • symbolWindow d k n + (1 - p) • shiftPowTr k n

/-! #### The pencil of `eq:pencil-matrix` is the one `MomentToeplitz` already carries

`MomentToeplitz` states `eq:pencil-matrix` in the paper's orientation over a coefficient
sequence `ℤ → R`: `momentToeplitz` is `T_{n,k}`, `shiftPow` is `S_n^k`, and `pencil` is
`p T_{n,k} + (1-p) S_n^k`.  The Toeplitz matrices of the dual Jacobi--Trudi argument come
transposed, so this section carries the transpose in and out rather than duplicating the
objects. -/

theorem symbolWindow_eq_transpose (d : ℕ → R) (k n : ℕ) :
    symbolWindow d k n = Matrix.transpose (momentToeplitz (extendZ d) n k) := by
  ext i j
  rw [Matrix.transpose_apply, momentToeplitz_apply, symbolWindow]
  simp only [Matrix.of_apply]
  by_cases h : k + (i : ℕ) < (j : ℕ)
  · rw [ite_eq_left h, extendZ_of_neg _ (by omega)]
  · rw [ite_eq_right h, extendZ_of_nonneg _ (by omega)]
    congr 1
    omega

theorem shiftPowTr_eq_transpose (k n : ℕ) :
    (shiftPowTr k n : Matrix (Fin n) (Fin n) R) = Matrix.transpose (shiftPow n k) := by
  ext i j
  rw [Matrix.transpose_apply, shiftPow_apply, shiftPowTr, Matrix.of_apply]

theorem pencilWindowTr_eq_transpose (p : R) (d : ℕ → R) (k n : ℕ) :
    pencilWindowTr p d k n = Matrix.transpose (pencil (extendZ d) n k p) := by
  rw [pencilWindowTr, symbolWindow_eq_transpose, shiftPowTr_eq_transpose, pencil,
    Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_smul]

/-- **The denominator window is a checkerboard rescaling of the pencil.**  The alternating
signs of the denominator coefficients are exactly `(-1)^{k+i-j}`, and the two windows differ
only on `j = i+k`, where the entry `c_0 = 1` replaces `p d_0 = p` — which is the shift term
`(1-p)S_n^k`. -/
theorem denomWindow_eq (p : R) (d : ℕ → R) {k n : ℕ} (hd0 : d 0 = 1) :
    denomWindow p d k n
      = Matrix.diagonal (fun i : Fin n => (-1 : R) ^ (k + (i : ℕ)))
          * (pencilWindowTr p d k n
            * Matrix.diagonal (fun j : Fin n => (-1 : R) ^ (j : ℕ))) := by
  ext i j
  rw [Matrix.diagonal_mul, Matrix.mul_diagonal]
  simp only [denomWindow, pencilWindowTr, symbolWindow, shiftPowTr, Matrix.of_apply,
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

/-- **`eq:pencil-matrix` with `eq:candD`.**  For a symbol normalized by `d_0 = 1`, the
`k × k` staircase minor is the determinant of the linear pencil `p T_{n,k} + (1-p) S_n^k`.
No sign survives: Jacobi's `(-1)^{kn}` and the checkerboard of the denominator coefficients
cancel. -/
theorem staircaseMinor_eq_det_pencilWindow (p : R) (d : ℕ → R) {k n : ℕ} (hd0 : d 0 = 1) :
    staircaseMinor p d k n = (pencilWindowTr p d k n).det := by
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
      = staircaseMinor p d k n * ((-1 : R) ^ (k * n) * (-1) ^ (k * n)) := by
        rw [hsign, mul_one]
    _ = (staircaseMinor p d k n * (-1) ^ (k * n)) * (-1) ^ (k * n) := by ring
    _ = ((-1 : R) ^ (k * n) * ∏ i : Fin n, (-1 : R) ^ (i : ℕ))
          * ((pencilWindowTr p d k n).det * ∏ i : Fin n, (-1 : R) ^ (i : ℕ))
          * (-1) ^ (k * n) := by rw [h]
    _ = ((-1 : R) ^ (k * n) * (-1) ^ (k * n))
          * ((∏ i : Fin n, (-1 : R) ^ (i : ℕ)) * ∏ i : Fin n, (-1 : R) ^ (i : ℕ))
          * (pencilWindowTr p d k n).det := by ring
    _ = (pencilWindowTr p d k n).det := by rw [hsign, hsq, one_mul, one_mul]

/-! ### The `n × n` form of `eq:candD` -/

/-- The deformed coefficients `c_0(p) = 1` and `c_m(p) = p d_m` for `m ≥ 1` of
`eq:candD`. -/
def candCoeff (p : R) (d : ℕ → R) (m : ℕ) : R :=
  if m = 0 then 1 else p * d m

@[simp] theorem candCoeff_zero (p : R) (d : ℕ → R) : candCoeff p d 0 = 1 := rfl

theorem candCoeff_of_pos (p : R) (d : ℕ → R) {m : ℕ} (hm : 1 ≤ m) :
    candCoeff p d m = p * d m := ite_eq_right (by omega)

/-- The `n × n` Toeplitz matrix `[c_{k+j-i}(p)]_{i,j=0}^{n-1}` of `eq:candD`.  The paper's
extension `d_m = 0` for `m < 0` becomes the guard `k + j < i`, `ℕ` subtraction being
truncated. -/
def candMatrix (p : R) (d : ℕ → R) (k n : ℕ) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j =>
    if k + (j : ℕ) < (i : ℕ) then 0 else candCoeff p d (k + (j : ℕ) - (i : ℕ))

/-- The `n × n` form of `eq:candD`, `𝒟_{n,k}(p) = det[c_{k+j-i}(p)]_{i,j=0}^{n-1}`. -/
noncomputable def candMinor (p : R) (d : ℕ → R) (k n : ℕ) : R := (candMatrix p d k n).det

/-- **`eq:pencil-matrix`.**  The `n × n` matrix of `eq:candD` is the transpose of the linear
pencil `p T_{n,k} + (1-p) S_n^k`.  On `j = i + k` the entry `c_0 = 1` absorbs both terms,
`p d_0 + (1 - p) = 1`; elsewhere exactly one term survives. -/
theorem candMatrix_eq_transpose (p : R) (d : ℕ → R) {k n : ℕ} (hd0 : d 0 = 1) :
    candMatrix p d k n = Matrix.transpose (pencilWindowTr p d k n) := by
  ext i j
  simp only [candMatrix, pencilWindowTr, symbolWindow, shiftPowTr, Matrix.of_apply,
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

/-- **The second equality of `eq:candD`, dual Jacobi--Trudi.**  For a symbol normalized by
`d_0 = 1` the `n × n` Toeplitz determinant in the deformed coefficients and the `k × k`
determinant in the pencil coefficients are the same element, **with no sign**, exactly as
the paper prints it.

Both halves are already available: `staircaseMinor_eq_det_pencilWindow` identifies the
`k × k` form with the determinant of the linear pencil, and `candMatrix_eq_transpose`
identifies the `n × n` form with the transpose of that pencil. -/
theorem candMinor_eq_staircaseMinor (p : R) (d : ℕ → R) {k n : ℕ} (hd0 : d 0 = 1) :
    candMinor p d k n = staircaseMinor p d k n := by
  rw [candMinor, candMatrix_eq_transpose p d hd0, Matrix.det_transpose,
    staircaseMinor_eq_det_pencilWindow p d hd0]

/-! #### `d_0 = 1` is not needed for `eq:candD` itself

The normalization is load-bearing for the *pencil* form: `symbolWindow` carries `d_0` on
the diagonal `j = i + k`, where the identification asks for `p d_0 + (1 - p) = 1`.  But
neither *end* of `eq:candD` reads `d_0` — the `n × n` form puts the literal `c_0 = 1` there,
and `hSeries` puts `[t^0] h = 0` — so the identity between the two forms holds for an
arbitrary coefficient sequence, with the pencil used only as an intermediary at the
normalized sequence.  This matters downstream: a statement about a free coefficient
sequence need not carry `d_0 = 1` to use dual Jacobi--Trudi. -/

theorem candCoeff_update (p : R) (d : ℕ → R) (m : ℕ) :
    candCoeff p (Function.update d 0 1) m = candCoeff p d m := by
  rcases eq_or_ne m 0 with rfl | hm
  · rfl
  · rw [candCoeff_of_pos _ _ (by omega), candCoeff_of_pos _ _ (by omega),
      Function.update_apply, ite_eq_right hm]

theorem hSeries_update (d : ℕ → R) : hSeries (Function.update d 0 1) = hSeries d := by
  ext j
  rw [coeff_hSeries, coeff_hSeries]
  rcases eq_or_ne j 0 with rfl | hj
  · rw [ite_eq_left rfl, ite_eq_left rfl]
  · rw [ite_eq_right hj, ite_eq_right hj, Function.update_apply, ite_eq_right hj]

theorem candMinor_update (p : R) (d : ℕ → R) (k n : ℕ) :
    candMinor p (Function.update d 0 1) k n = candMinor p d k n := by
  rw [candMinor, candMinor, candMatrix, candMatrix]
  congr 1
  ext i j
  simp only [Matrix.of_apply, candCoeff_update]

theorem staircaseMinor_update (p : R) (d : ℕ → R) (k n : ℕ) :
    staircaseMinor p (Function.update d 0 1) k n = staircaseMinor p d k n := by
  rw [staircaseMinor, staircaseMinor]
  congr 1
  ext i j
  simp only [Matrix.of_apply, staircaseEntry, hSeries_update]

/-- **The second equality of `eq:candD` with no normalization hypothesis.**  Neither form
reads `d_0`, so `candMinor_eq_staircaseMinor` applied at `Function.update d 0 1` gives the
identity for an arbitrary coefficient sequence. -/
theorem candMinor_eq_staircaseMinor' (p : R) (d : ℕ → R) (k n : ℕ) :
    candMinor p d k n = staircaseMinor p d k n := by
  rw [← candMinor_update, ← staircaseMinor_update]
  exact candMinor_eq_staircaseMinor p _ (by rw [Function.update_apply, ite_eq_left rfl])

/-- At rank one the `n × n` form of `eq:candD` is the pencil coefficient `B_n` that `eq:Qn`
normalizes. -/
theorem candMinor_one (p : R) (d : ℕ → R) (n : ℕ) :
    candMinor p d 1 n = pencilCoeff (hSeries d) p n := by
  rw [candMinor_eq_staircaseMinor' p d, staircaseMinor_one]

/-! #### `eq:candD` for the projective pencil of `eq:Pi-mu`

`MomentToeplitz` builds `eq:pencil-matrix` from a free coefficient sequence and proves
`p^k ∣ det` there.  What dual Jacobi--Trudi adds is the *identification*: at the symbol's
own coefficients that determinant is the `k × k` staircase determinant `det[B_{n-i+j}]`,
which is what ties `§5`'s `Π^μ_{n,k}` to `§2`'s `P_{n,k}` and to the reflection law of
`eq:Pnk-reflection`. -/

/-- **`eq:pencil-matrix`.**  The `n × n` matrix of `eq:candD` *is* the projective pencil
`p T_{n,k} + (1-p) S_n^k` of `eq:Pi-mu`, at the symbol's own coefficient sequence. -/
theorem candMatrix_eq_pencil (p : R) (d : ℕ → R) {k n : ℕ} (hd0 : d 0 = 1) :
    candMatrix p d k n = pencil (extendZ d) n k p := by
  have h := congrArg Matrix.transpose (pencilWindowTr_eq_transpose p d k n)
  rw [Matrix.transpose_transpose] at h
  rw [candMatrix_eq_transpose p d hd0]
  exact h

/-- **`eq:candD` for the projective pencil.**
`det(p T_{n,k} + (1-p) S_n^k) = det[B_{n-i+j}]_{i,j=1}^{k}`. -/
theorem det_pencil_eq_staircaseMinor (p : R) (d : ℕ → R) {k n : ℕ} (hd0 : d 0 = 1) :
    (pencil (extendZ d) n k p).det = staircaseMinor p d k n := by
  rw [← candMatrix_eq_pencil p d hd0, ← candMinor, candMinor_eq_staircaseMinor' ]

/-- **`eq:candD` with both forms named as the rest of the development names them.**  The
`n × n` Toeplitz determinant in the deformed coefficients is `Reflection.staircase`, the
`k × k` determinant in the pencil coefficients.  This is the identity `Reflection` records
as quoted; it is proved here. -/
theorem candMinor_eq_staircase (p : R) (d : ℕ → R) {k n : ℕ} (hkn : k ≤ n) :
    candMinor p d k n = staircase (hSeries d) p n k := by
  rw [candMinor_eq_staircaseMinor' p d, staircaseMinor_eq_staircase p d hkn]

/-- The projective pencil determinant of `eq:Pi-mu` is `Reflection.staircase`. -/
theorem det_pencil_eq_staircase (p : R) (d : ℕ → R) {k n : ℕ} (hd0 : d 0 = 1)
    (hkn : k ≤ n) :
    (pencil (extendZ d) n k p).det = staircase (hSeries d) p n k := by
  rw [det_pencil_eq_staircaseMinor p d hd0, staircaseMinor_eq_staircase p d hkn]

/-! ### The exactness of `eq:Pnk`

`Reflection.staircase_eq_normP` already proves `𝒟_{n,k} = p^k P_{n,k}` for the `k × k`
form, `P_{n,k}` being the same determinant built from the reduced coefficients `B_m/p`.
Dual Jacobi--Trudi transports it to the `n × n` form, where nothing exhibits a factor
`p^k`: the entries of `[c_{k+j-i}(p)]` are linear in `p` and the matrix is `n × n`, not
`k × k`. -/

/-- **`eq:Pnk` on the `n × n` side.**  `𝒟_{n,k} = p^k P_{n,k}` with `𝒟_{n,k}` written in its
`eq:candD` `n × n` form and `P_{n,k}` the `normP` of `Reflection`.  No normalization of
`d_0` is needed: neither form of `eq:candD` reads it. -/
theorem candMinor_eq_pow_mul_normP (p : R) (d : ℕ → R) {k n : ℕ} (hkn : k ≤ n) :
    candMinor p d k n = p ^ k * normP (hSeries d) p n k := by
  rw [candMinor_eq_staircaseMinor' p d, staircaseMinor_eq_staircase p d hkn,
    staircase_eq_normP (constantCoeff_hSeries d) p hkn]

/-- **The exactness clause of `eq:Pnk` on the `n × n` side.**  Nothing in the `n × n` matrix
`[c_{k+j-i}(p)]` exhibits a factor `p^k`: its entries are linear in `p` and it is `n × n`,
not `k × k`.  The divisibility is a property dual Jacobi--Trudi transports. -/
theorem pow_dvd_candMinor (p : R) (d : ℕ → R) {k n : ℕ} (hkn : k ≤ n) :
    p ^ k ∣ candMinor p d k n :=
  ⟨normP (hSeries d) p n k, candMinor_eq_pow_mul_normP p d hkn⟩

/-- The same divisibility from the paper's own pencil hypotheses: `f(0) = 1` and
`F (1 - p(1 - f)) = 1`, with `f = 1 - h`.  Inverses in a commutative ring are unique, so
`F` is the pencil and no separate argument is needed; the normalization `f(0) = 1` is
`constantCoeff_one_sub_hSeries` rather than an assumption. -/
theorem pow_dvd_candMinor_of_pencil (p : R) (d : ℕ → R) {F : PowerSeries R}
    (hF : F * (1 - PowerSeries.C p * (1 - (1 - hSeries d))) = 1)
    {k n : ℕ} (hkn : k ≤ n) :
    p ^ k ∣ candMinor p d k n := by
  rw [one_sub_C_mul_eq_pencilDenom] at hF
  have _ : F = reciprocalPencil (hSeries d) p := eq_reciprocalPencil p d hF
  exact pow_dvd_candMinor p d hkn

/-! ### `eq:candD` in the vocabulary of `Core`

`Core.toeplitzMinor` is the paper's block `[d_{k+j-i}]_{i,j=0}^{r-1}` over a coefficient
sequence `ℤ → R`, "the first index the size of the block and the second its Toeplitz shift"
(`eq:pencil-matrix`).  Both sides of `eq:candD` are such a block, so dual Jacobi--Trudi is
the exchange `(n, k) ↦ (k, n)` of size and shift between the deformed coefficients and the
pencil coefficients. -/

/-- The deformed coefficients `c_m(p)` of `eq:candD` as a coefficient sequence on `ℤ`, with
the paper's convention `d_m = 0` for `m < 0`. -/
noncomputable def candCoeffZ (p : R) (d : ℕ → R) : ℤ → R := extendZ (candCoeff p d)

/-- The pencil coefficients `B_m(p)` of `eq:intro-pencil` as a coefficient sequence on `ℤ`,
with the paper's convention `B_m = 0` for `m < 0`. -/
noncomputable def pencilCoeffZ (p : R) (d : ℕ → R) : ℤ → R :=
  extendZ (pencilCoeff (hSeries d) p)

theorem isCoeffSeq_candCoeffZ (p : R) (d : ℕ → R) : IsCoeffSeq (candCoeffZ p d) :=
  isCoeffSeq_extendZ (candCoeff_zero p d)

/-- `B_0(p) = 1`, so the pencil coefficients are a coefficient sequence in the sense of
`eq:dhat-mu` too. -/
theorem pencilCoeff_zero (p : R) (d : ℕ → R) : pencilCoeff (hSeries d) p 0 = 1 := by
  rw [pencilCoeff, PowerSeries.coeff_zero_eq_constantCoeff_apply, reciprocalPencil]
  exact constantCoeff_unitInv _

theorem isCoeffSeq_pencilCoeffZ (p : R) (d : ℕ → R) : IsCoeffSeq (pencilCoeffZ p d) :=
  isCoeffSeq_extendZ (pencilCoeff_zero p d)

/-- The `n × n` form of `eq:candD` is the `Core` block of size `n` at shift `k`. -/
theorem toeplitzMinor_candCoeffZ (p : R) (d : ℕ → R) (k n : ℕ) :
    toeplitzMinor (candCoeffZ p d) n (k : ℤ) = candMinor p d k n := by
  rw [toeplitzMinor, candMinor, candMatrix]
  congr 1
  ext i j
  simp only [Matrix.of_apply, candCoeffZ, extendZ]
  by_cases h : k + (j : ℕ) < (i : ℕ)
  · rw [ite_eq_left h, ite_eq_left (by omega : (k : ℤ) + (j : ℕ) - (i : ℕ) < 0)]
  · rw [ite_eq_right h, ite_eq_right (by omega : ¬ ((k : ℤ) + (j : ℕ) - (i : ℕ) < 0))]
    congr 1
    omega

/-- The `k × k` form of `eq:candD` is the `Core` Jacobi--Trudi determinant of the rectangle
`(n^k)` against the pencil coefficients. -/
theorem jacobiTrudi_pencilCoeffZ (p : R) (d : ℕ → R) (k n : ℕ) :
    jacobiTrudi (pencilCoeffZ p d) (fun _ : Fin k => (n : ℤ)) = staircaseMinor p d k n := by
  rw [jacobiTrudi, staircaseMinor]
  congr 1
  ext i j
  simp only [Matrix.of_apply, pencilCoeffZ, extendZ, staircaseEntry]
  by_cases h : n + (j : ℕ) < (i : ℕ)
  · rw [ite_eq_left (by omega : (n : ℤ) - (i : ℕ) + (j : ℕ) < 0), ite_eq_left h]
  · rw [ite_eq_right (by omega : ¬ ((n : ℤ) - (i : ℕ) + (j : ℕ) < 0)), ite_eq_right h]
    congr 1
    omega

/-- The `k × k` form of `eq:candD` is the `Core` block of size `k` at shift `n`. -/
theorem toeplitzMinor_pencilCoeffZ (p : R) (d : ℕ → R) (k n : ℕ) :
    toeplitzMinor (pencilCoeffZ p d) k (n : ℤ) = staircaseMinor p d k n := by
  rw [← jacobiTrudi_const, jacobiTrudi_pencilCoeffZ]

/-- **`eq:candD` in the vocabulary of `Core`.**  The block of size `n` at shift `k` in the
deformed coefficients equals the block of size `k` at shift `n` in the pencil
coefficients — the exchange of size and shift that `eq:pencil-matrix` names when it says
`T_{k,n}` is the complementary block. -/
theorem toeplitzMinor_dualJT (p : R) (d : ℕ → R) (k n : ℕ) :
    toeplitzMinor (candCoeffZ p d) n (k : ℤ) = toeplitzMinor (pencilCoeffZ p d) k (n : ℤ) := by
  rw [toeplitzMinor_candCoeffZ, toeplitzMinor_pencilCoeffZ, candMinor_eq_staircaseMinor' p d]

/-- The determinant of the `eq:Pi-mu` pencil, in the `Core` vocabulary on both sides. -/
theorem det_pencil_eq_toeplitzMinor (p : R) (d : ℕ → R) {k n : ℕ} (hd0 : d 0 = 1) :
    (pencil (extendZ d) n k p).det = toeplitzMinor (pencilCoeffZ p d) k (n : ℤ) := by
  rw [det_pencil_eq_staircaseMinor p d hd0, toeplitzMinor_pencilCoeffZ]

/-- **`Π^μ_{n,k}` of `eq:Pi-mu` and `P_{n,k}` of `eq:Pnk` are the same element**, wherever
`p` is not a zero divisor.  Both are the same determinant divided by `p^k`, but the two
cleared forms — `MomentToeplitz.pencilReduced`, which rescales the last `k` columns, and
`Reflection.normP`, which rebuilds the `k × k` determinant from `B_m/p` — are not forced
equal by their factorizations alone over a general commutative ring; canceling `p^k` is
what the proof uses.  The unconditional identity is not proved here. -/
theorem pencilQuotient_eq_normP [NoZeroDivisors R] (p : R) (hp : p ≠ 0) (d : ℕ → R)
    {k n : ℕ} (hd0 : d 0 = 1) (hkn : k ≤ n) :
    pencilQuotient (extendZ d) n k p = normP (hSeries d) p n k := by
  refine mul_left_cancel₀ (pow_ne_zero k hp) ?_
  rw [← det_pencil (extendZ d) hkn p, det_pencil_eq_staircaseMinor p d hd0,
    staircaseMinor_eq_staircase p d hkn, staircase_eq_normP (constantCoeff_hSeries d) p hkn]

/-! ### `eq:Pnk` as a polynomial identity, and the degree of `P_{n,k}` -/

section Poly

variable {S : Type*} [CommRing S]

/-- The `n × n` form of `eq:candD` with the spectral parameter as the indeterminate of
`S[X]`. -/
noncomputable def candPoly (d : ℕ → S) (k n : ℕ) : Polynomial S :=
  candMinor (Polynomial.X : Polynomial S) (fun j => Polynomial.C (d j)) k n

/-- The `k × k` form of `eq:candD` with the spectral parameter as the indeterminate. -/
noncomputable def staircasePoly (d : ℕ → S) (k n : ℕ) : Polynomial S :=
  staircaseMinor (Polynomial.X : Polynomial S) (fun j => Polynomial.C (d j)) k n

/-- `P_{n,k}` of `eq:Pnk` as a polynomial in the spectral parameter: the same determinant
built from the reduced coefficients `B_m/p`, so the division is never performed. -/
noncomputable def staircaseReduced (d : ℕ → S) (k n : ℕ) : Polynomial S :=
  normP (hSeries fun j => Polynomial.C (d j)) (Polynomial.X : Polynomial S) n k

theorem candPoly_eq_staircasePoly (d : ℕ → S) (k n : ℕ) :
    candPoly d k n = staircasePoly d k n :=
  candMinor_eq_staircaseMinor' _ _ _ _

/-- **`eq:Pnk`.**  `𝒟_{n,k} = X^k P_{n,k}` as polynomials, with `𝒟_{n,k}` written in its
`n × n` `eq:candD` form. -/
theorem candPoly_eq (d : ℕ → S) (k n : ℕ) (hkn : k ≤ n) :
    candPoly d k n = Polynomial.X ^ k * staircaseReduced d k n :=
  candMinor_eq_pow_mul_normP _ _ hkn

/-- The `eq:candD` matrix is linear in the spectral parameter: `X • A + B` with `A` and `B`
over `S`.  The `B` term is the transposed shift `S_n^k`, carrying the single entry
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

/-- `𝒟_{n,k}` has degree at most `n` in the spectral parameter: it is the determinant of an
`n × n` matrix each of whose entries is of degree at most one. -/
theorem natDegree_candPoly_le (d : ℕ → S) (k n : ℕ) : (candPoly d k n).natDegree ≤ n := by
  rw [candPoly, candMinor, candMatrix_X_eq]
  simpa using Polynomial.natDegree_det_X_add_C_le
    (Matrix.of fun i j : Fin n =>
      if (i : ℕ) ≤ k + (j : ℕ) ∧ (i : ℕ) ≠ (j : ℕ) + k
        then d (k + (j : ℕ) - (i : ℕ)) else 0)
    (Matrix.of fun i j : Fin n => if (i : ℕ) = (j : ℕ) + k then (1 : S) else 0)

/-- **The degree bound behind `eq:Pnk`.**  `P_{n,k}` has degree at most `n - k`.  The bound
comes from the `n × n` side, where the matrix is linear in `p`; the `k × k` side has entry
`B_{n-i+j}` of degree `n - i + j`, so its Leibniz expansion bounds the determinant only by
`k n`. -/
theorem natDegree_staircaseReduced_le (d : ℕ → S) (k n : ℕ) (hkn : k ≤ n) :
    (staircaseReduced d k n).natDegree ≤ n - k := by
  rcases eq_or_ne (staircaseReduced d k n) 0 with h | h
  · simp [h]
  · have hnt : Nontrivial S := by
      by_contra hs
      rw [not_nontrivial_iff_subsingleton] at hs
      exact h (Polynomial.ext fun _ => Subsingleton.elim _ _)
    have hdeg := natDegree_candPoly_le d k n
    rw [candPoly_eq d k n hkn,
      Polynomial.natDegree_mul' (by
        rw [Polynomial.leadingCoeff_X_pow, one_mul]
        exact Polynomial.leadingCoeff_ne_zero.mpr h),
      Polynomial.natDegree_X_pow] at hdeg
    omega

end Poly

end EdreiRecon
