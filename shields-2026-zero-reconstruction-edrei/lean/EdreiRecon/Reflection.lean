import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.Nat.Choose.Sum
import EdreiRecon.LowOrderObstruction

/-!
# Edrei reflection duality

Formalizes `shields-2026-zero-reconstruction-edrei.tex`, §3.5 «Reflection duality and
mixed moments» (`subsec:scalar-weak`, `lem:reflection-duality`) and §5.7
(`eq:Pnk-reflection`).

The symbol enters as `h = 1 - f` with `constantCoeff h = 0`; the Edrei reflection is
`edreiRefl h = 1 - 1/f(-t)` and `edreiRefl_edreiRefl` shows it is an involution.  The
reciprocal pencil `reciprocalPencil h p = 1/(1 - p h)` has coefficients `B_n(p)`, and
`pencilCoeff_eq_mul` gives `p ∣ B_n` for `n ≥ 1`, so `redB h p n = B_n/p` is a
coefficient in its own right rather than a quotient.

* `pencil_functional` and `pencil_reflect` are the paper's two intermediate series
  identities, `p f F_p = 1 - (1-p) F_p` and `F^∨_{1-p}(t) = f(-t) F_p(-t)`.
* `redPencil_reflect` is the division-free consequence `h^∨ F^∨_{1-p}(t) = -(h F_p)(-t)`,
  from which `redB_reflection` and `pencilCoeff_reflection` — `eq:Bn-reflection` in its
  cleared form `p B^∨_n(1-p) = (-1)^{n+1} (1-p) B_n(p)` — follow with no cancellation.
* `coeff_one_edreiRefl` proves `d_1^∨ = d_1`, so the normalization `Q_n = B_n/(p d_1^n)`
  of `normQ` reflects with the same sign: `normQ_reflection`.
* `normP_reflection` and `staircase_reflection` are `eq:Pnk-reflection`,
  `P^∨_{n,k}(1-p) = (-1)^{k(n+1)} P_{n,k}(p)`, for the staircase determinant
  `det[B_{n-i+j}]_{i,j=1}^{k}`.  That this determinant equals the paper's other form of
  `eq:candD` is quoted dual Jacobi–Trudi; it is not proved here.
* Over a field, with the spectral parameter taken to be the indeterminate of `K[p]`,
  `roots_redB_reflect` and `roots_normP_reflect` give the zero correspondence: the zero
  multiset of the reflected polynomial is the image of the original's under `ρ ↦ 1 - ρ`,
  multiplicities included.  No real-rootedness is used.
* `momentRefl` is the moment action `m_ℓ ↦ Σ_q (-1)^q C(ℓ,q) m_q` of `cor:tau-duality`;
  `momentRefl_involutive` needs no normalization of `m 0`, and `momentRefl_eq_m1refl`,
  `momentRefl_eq_m2refl` identify its first two levels with `m1refl`, `m2refl`.

Everything is stated for an element `p` of an arbitrary commutative ring, which
specializes at `R := ℚ[p]`, `p := X` to the paper's polynomial identities.

Sorry-free.
-/

namespace EdreiRecon

open PowerSeries

variable {R : Type*} [CommRing R]

/-! ### Inverting a series with constant coefficient one -/

/-- The inverse of a power series whose constant coefficient is `1`. -/
noncomputable def unitInv (φ : R⟦X⟧) : R⟦X⟧ := PowerSeries.invOfUnit φ 1

@[simp] theorem constantCoeff_unitInv (φ : R⟦X⟧) : constantCoeff (unitInv φ) = 1 := by
  simp [unitInv]

theorem mul_unitInv {φ : R⟦X⟧} (hφ : constantCoeff φ = 1) : φ * unitInv φ = 1 :=
  PowerSeries.mul_invOfUnit φ 1 (by simpa using hφ)

theorem unitInv_mul {φ : R⟦X⟧} (hφ : constantCoeff φ = 1) : unitInv φ * φ = 1 := by
  rw [mul_comm]; exact mul_unitInv hφ

/-- Two-sided inverses are unique, so any right inverse of `φ` is `unitInv φ`. -/
theorem eq_unitInv {φ ψ : R⟦X⟧} (hφ : constantCoeff φ = 1) (h : φ * ψ = 1) :
    ψ = unitInv φ := by
  calc ψ = ψ * (φ * unitInv φ) := by rw [mul_unitInv hφ, mul_one]
    _ = (φ * ψ) * unitInv φ := by ring
    _ = unitInv φ := by rw [h, one_mul]

theorem unitInv_unitInv {φ : R⟦X⟧} (hφ : constantCoeff φ = 1) :
    unitInv (unitInv φ) = φ :=
  (eq_unitInv (constantCoeff_unitInv φ) (unitInv_mul hφ)).symm

/-- Substituting `-t` fixes the constants. -/
@[simp] theorem rescale_C (a c : R) : rescale a (C c) = C c := by
  ext n
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rw [coeff_rescale, coeff_C, ite_eq_right (by omega), mul_zero]

@[simp] theorem constantCoeff_rescale (a : R) (φ : R⟦X⟧) :
    constantCoeff (rescale a φ) = constantCoeff φ := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_rescale, ← coeff_zero_eq_constantCoeff_apply,
    pow_zero, one_mul]

/-! ### The Edrei reflection

The paper's symbol is `f = 1 - h` with `h(0) = 0`, and `eq:reflection` reflects it by
`f^∨(t) = 1/f(-t)`.  Since `f(0) = 1`, both `f(-·)` and its inverse are honest power
series, and `h^∨ = 1 - f^∨` again vanishes at the origin. -/

/-- The reflected symbol `f^∨(t) = 1/f(-t)` of `eq:reflection`, as a function of
`h = 1 - f`. -/
noncomputable def reflSymbol (h : R⟦X⟧) : R⟦X⟧ := unitInv (rescale (-1) (1 - h))

/-- Edrei reflection acting on `h = 1 - f`: `h^∨ = 1 - 1/f(-t)`. -/
noncomputable def edreiRefl (h : R⟦X⟧) : R⟦X⟧ := 1 - reflSymbol h

theorem constantCoeff_reflSymbol {h : R⟦X⟧} (hh : constantCoeff h = 0) :
    constantCoeff (rescale (-1) (1 - h)) = 1 := by simp [hh]

theorem reflSymbol_spec {h : R⟦X⟧} (hh : constantCoeff h = 0) :
    rescale (-1) (1 - h) * reflSymbol h = 1 :=
  mul_unitInv (constantCoeff_reflSymbol hh)

@[simp] theorem constantCoeff_edreiRefl (h : R⟦X⟧) :
    constantCoeff (edreiRefl h) = 0 := by simp [edreiRefl, reflSymbol]

/-- Substituting `-t` in `f^∨` inverts `f` itself. -/
theorem rescale_reflSymbol {h : R⟦X⟧} (hh : constantCoeff h = 0) :
    rescale (-1) (reflSymbol h) = unitInv (1 - h) := by
  refine eq_unitInv (by simp [hh]) ?_
  have := congrArg (rescale (-1 : R)) (reflSymbol_spec hh)
  rwa [map_mul, map_one, rescale_rescale, neg_mul_neg, one_mul, rescale_one,
    RingHom.id_apply] at this

/-- `eq:reflection` is an involution: `(f^∨)^∨ = f`. -/
theorem edreiRefl_edreiRefl {h : R⟦X⟧} (hh : constantCoeff h = 0) :
    edreiRefl (edreiRefl h) = h := by
  have h1 : reflSymbol (edreiRefl h) = 1 - h := by
    rw [reflSymbol, show (1 : R⟦X⟧) - edreiRefl h = reflSymbol h from by
      simp [edreiRefl], rescale_reflSymbol hh, unitInv_unitInv (by simp [hh])]
  rw [edreiRefl, h1, sub_sub_cancel]

/-! ### The reciprocal pencil

`eq:intro-pencil` forms `F_p = 1/(1-p+pf) = 1/(1-ph)`, whose constant coefficient is
again `1`.  The spectral parameter is an element `p` of the coefficient ring rather
than an indeterminate: every identity below then holds for **every** commutative ring
and every `p` in it, which specializes at `R := ℚ[p]`, `p := X` to the paper's
statement about polynomials in `p` and is strictly stronger than it. -/

/-- The reciprocal pencil `F_p = 1/(1 - p h)` of `eq:intro-pencil`. -/
noncomputable def reciprocalPencil (h : R⟦X⟧) (p : R) : R⟦X⟧ := unitInv (1 - C p * h)

/-- `B_n(p)`, the Taylor coefficients of `F_p` in `eq:intro-pencil`. -/
noncomputable def pencilCoeff (h : R⟦X⟧) (p : R) (n : ℕ) : R := coeff n (reciprocalPencil h p)

/-- `B_n(p)/p`, which `redB_dvd` shows is an honest element of the coefficient ring:
the coefficients of `h F_p` rather than of `F_p`.  This is the paper's `𝒟_{n,1}/p`,
so `Q_n = redB_n/d_1^n` in `eq:Qn`. -/
noncomputable def redB (h : R⟦X⟧) (p : R) (n : ℕ) : R := coeff n (h * reciprocalPencil h p)

theorem pencil_spec {h : R⟦X⟧} (hh : constantCoeff h = 0) (p : R) :
    (1 - C p * h) * reciprocalPencil h p = 1 :=
  mul_unitInv (by simp [hh])

/-- `F_p = 1 + p h F_p`, the defining relation solved for `F_p`. -/
theorem pencil_eq_one_add {h : R⟦X⟧} (hh : constantCoeff h = 0) (p : R) :
    reciprocalPencil h p = 1 + C p * (h * reciprocalPencil h p) := by
  linear_combination (norm := ring_nf) pencil_spec hh p

/-- `p ∣ B_n` for `n ≥ 1`: the exactness of the division in `eq:Qn`. -/
theorem pencilCoeff_eq_mul {h : R⟦X⟧} (hh : constantCoeff h = 0) (p : R) {n : ℕ}
    (hn : n ≠ 0) : pencilCoeff h p n = p * redB h p n := by
  rw [pencilCoeff, pencil_eq_one_add hh p, map_add, coeff_C_mul, coeff_one, ite_eq_right hn,
    zero_add]
  rfl

/-- `p f F_p = 1 - (1-p) F_p`, the first series identity of the proof of
`lem:reflection-duality`, in the cleared form that keeps everything polynomial. -/
theorem pencil_functional {h : R⟦X⟧} (hh : constantCoeff h = 0) (p : R) :
    C p * (1 - h) * reciprocalPencil h p = 1 - C (1 - p) * reciprocalPencil h p := by
  have hC : (C (1 - p) : R⟦X⟧) = 1 - C p := by rw [map_sub, map_one]
  rw [hC]
  linear_combination (norm := ring_nf) pencil_spec hh p

/-- `F^∨_{1-p}(t) = f(-t) F_p(-t)`, the second series identity of the proof of
`lem:reflection-duality`. -/
theorem pencil_reflect {h : R⟦X⟧} (hh : constantCoeff h = 0) (p : R) :
    reciprocalPencil (edreiRefl h) (1 - p) = rescale (-1) ((1 - h) * reciprocalPencil h p) := by
  refine (eq_unitInv (by simp) ?_).symm
  have hfv : (1 - rescale (-1 : R) h) * reflSymbol h = 1 := by
    have := reflSymbol_spec hh
    rwa [map_sub, map_one] at this
  have hfun : C p * (1 - rescale (-1 : R) h) * rescale (-1 : R) (reciprocalPencil h p)
      = 1 - (1 - C p) * rescale (-1 : R) (reciprocalPencil h p) := by
    have := congrArg (rescale (-1 : R)) (pencil_functional hh p)
    simpa only [map_mul, map_sub, map_one, rescale_C] using this
  rw [edreiRefl]
  simp only [map_mul, map_sub, map_one]
  linear_combination (norm := ring_nf) hfun +
    (rescale (-1 : R) (reciprocalPencil h p) - C p * rescale (-1 : R) (reciprocalPencil h p)) * hfv

/-! ### `eq:Bn-reflection`

The paper reaches `p B^∨_n(1-p) = (-1)^{n+1}(1-p) B_n(p)` by dividing the two
identities above by `p` and by `1-p`.  Neither division is needed: the *reduced*
pencil `h F_p`, whose coefficients are `B_n/p`, satisfies the sharper

    h^∨ F^∨_{1-p}(t) = -(h F_p)(-t),

with no factor to cancel on either side.  `eq:Bn-reflection` is this multiplied
by `p(1-p)`, and the `Q_n` half of `lem:reflection-duality` is this divided by
`d_1^n` alone. -/

/-- `h^∨ F^∨_{1-p}(t) = -(h F_p)(-t)`. -/
theorem redPencil_reflect {h : R⟦X⟧} (hh : constantCoeff h = 0) (p : R) :
    edreiRefl h * reciprocalPencil (edreiRefl h) (1 - p)
      = -rescale (-1) (h * reciprocalPencil h p) := by
  have hfv : (1 - rescale (-1 : R) h) * reflSymbol h = 1 := by
    have := reflSymbol_spec hh
    rwa [map_sub, map_one] at this
  rw [pencil_reflect hh p, edreiRefl, map_mul, map_mul, map_sub, map_one]
  linear_combination (norm := ring_nf) (-rescale (-1 : R) (reciprocalPencil h p)) * hfv

/-- `eq:Bn-reflection` for the reduced coefficients `B_n/p`, with no factor of
`p` or `1-p` on either side and no restriction on `n`. -/
theorem redB_reflection {h : R⟦X⟧} (hh : constantCoeff h = 0) (p : R) (n : ℕ) :
    redB (edreiRefl h) (1 - p) n = (-1) ^ (n + 1) * redB h p n := by
  rw [redB, redPencil_reflect hh p, map_neg, coeff_rescale, redB]
  ring

/-- **`eq:Bn-reflection`**, in the cleared form of the paper's display:
`p B^∨_n(1-p) = (-1)^{n+1} (1-p) B_n(p)` for `n ≥ 1`. -/
theorem pencilCoeff_reflection {h : R⟦X⟧} (hh : constantCoeff h = 0) (p : R) {n : ℕ}
    (hn : n ≠ 0) :
    p * pencilCoeff (edreiRefl h) (1 - p) n = (-1) ^ (n + 1) * ((1 - p) * pencilCoeff h p n) := by
  rw [pencilCoeff_eq_mul (constantCoeff_edreiRefl h) (1 - p) hn, redB_reflection hh p n,
    pencilCoeff_eq_mul hh p hn]
  ring

/-! ### `d_1` is a reflection invariant, and the normalized zeros `Q_n`

`eq:Qn` divides `B_n` by `p d_1^n`.  The first division is `pencilCoeff_eq_mul`;
the second needs `d_1` to be a unit, and needs `d_1^∨ = d_1` so that the *same*
normalizer serves both symbols.  That invariance is proved here rather than
assumed — it is the `n = 1` shadow of the reflection identity itself. -/

/-- Inverting a series negates its linear coefficient. -/
theorem coeff_one_unitInv {φ : R⟦X⟧} (hφ : constantCoeff φ = 1) :
    coeff 1 (unitInv φ) = -coeff 1 φ := by
  have h := congrArg (coeff 1) (mul_unitInv hφ)
  rw [coeff_one_mul, constantCoeff_unitInv, hφ, coeff_one, ite_eq_right one_ne_zero] at h
  linear_combination h

/-- `d_1^∨ = d_1`: Edrei reflection fixes the linear coefficient of `h`. -/
theorem coeff_one_edreiRefl {h : R⟦X⟧} (hh : constantCoeff h = 0) :
    coeff 1 (edreiRefl h) = coeff 1 h := by
  have hu : constantCoeff (rescale (-1 : R) (1 - h)) = 1 := constantCoeff_reflSymbol hh
  have h1 : coeff 1 (rescale (-1 : R) (1 - h)) = coeff 1 h := by
    rw [coeff_rescale, map_sub, coeff_one, ite_eq_right one_ne_zero]
    ring
  rw [edreiRefl, map_sub, coeff_one, ite_eq_right one_ne_zero, reflSymbol,
    coeff_one_unitInv hu, h1]
  ring

/-- `Q_n = B_n/(p d_1^n)` of `eq:Qn`, presented with the normalizer as a unit `u`
of the coefficient ring so that no division is needed.  `redB_eq_normQ` and
`pencilCoeff_eq_normQ` say `u` really does divide out. -/
noncomputable def normQ (h : R⟦X⟧) (u : Rˣ) (p : R) (n : ℕ) : R :=
  ((u⁻¹ : Rˣ) : R) ^ n * redB h p n

theorem redB_eq_normQ (h : R⟦X⟧) (u : Rˣ) (p : R) (n : ℕ) :
    ((u : R)) ^ n * normQ h u p n = redB h p n := by
  rw [normQ, ← mul_assoc, ← mul_pow, Units.mul_inv, one_pow, one_mul]

/-- `B_n = p d_1^n Q_n` for `n ≥ 1`, the content of `eq:Qn`. -/
theorem pencilCoeff_eq_normQ {h : R⟦X⟧} (hh : constantCoeff h = 0) (u : Rˣ) (p : R) {n : ℕ}
    (hn : n ≠ 0) : pencilCoeff h p n = p * ((u : R) ^ n * normQ h u p n) := by
  rw [redB_eq_normQ, pencilCoeff_eq_mul hh p hn]

/-- The same normalizer serves the reflected symbol: if `u = d_1` then `u = d_1^∨`. -/
theorem unit_eq_coeff_one_edreiRefl {h : R⟦X⟧} (hh : constantCoeff h = 0) {u : Rˣ}
    (hu : (u : R) = coeff 1 h) : (u : R) = coeff 1 (edreiRefl h) := by
  rw [coeff_one_edreiRefl hh, hu]

/-- The `Q_n` half of `lem:reflection-duality`: `Q^∨_n(1-p) = (-1)^{n+1} Q_n(p)`.
The normalizing power `d_1^n` is common to both sides by `coeff_one_edreiRefl`, so
it cancels and no `1-p` survives. -/
theorem normQ_reflection {h : R⟦X⟧} (hh : constantCoeff h = 0) (u : Rˣ) (p : R) (n : ℕ) :
    normQ (edreiRefl h) u (1 - p) n = (-1) ^ (n + 1) * normQ h u p n := by
  rw [normQ, normQ, redB_reflection hh p n]
  ring

/-! ### `eq:Pnk-reflection`

The staircase determinant of `eq:candD` is taken here in its dual Jacobi--Trudi form
`𝒟_{n,k} = det[B_{n-i+j}]_{i,j=1}^{k}`.  That this equals the paper's other
presentation of `eq:candD`, the `n × n` Toeplitz minor `det[c_{k+j-i}]_{i,j=0}^{n-1}`,
is the dual Jacobi--Trudi identity, which the paper quotes rather than proves; it is
not a theorem of this file either, so the two forms are not interchanged below.

Each row of the reflected matrix carries `(-1)^{n-i+j+1}`, and `n - i + j + 1` and
`n + 1 + i + j` have the same parity when `i ≤ n`.  So the reflected matrix is
`(-1)^{n+1}` times `D M D` with `D = diag((-1)^i)`, and `det D` squares to `1`,
leaving `((-1)^{n+1})^k = (-1)^{k(n+1)}`.  The hypothesis `k ≤ n` is what makes the
truncated subtraction `n - i` honest; it is also the range in which the paper's
staircase is defined. -/

/-- The staircase determinant `𝒟_{n,k}(p) = det[B_{n-i+j}]_{i,j=1}^{k}` of
`eq:candD`, rows and columns indexed from `0`. -/
noncomputable def staircase (h : R⟦X⟧) (p : R) (n k : ℕ) : R :=
  Matrix.det (Matrix.of fun i j : Fin k => pencilCoeff h p (n - (i : ℕ) + (j : ℕ)))

/-- `P_{n,k}(p) = 𝒟_{n,k}(p)/p^k`, formed without dividing: the same determinant
built from the reduced coefficients `B_m/p`. -/
noncomputable def normP (h : R⟦X⟧) (p : R) (n k : ℕ) : R :=
  Matrix.det (Matrix.of fun i j : Fin k => redB h p (n - (i : ℕ) + (j : ℕ)))

/-- `𝒟_{n,k} = p^k P_{n,k}`: the division defining `P_{n,k}` is exact. -/
theorem staircase_eq_normP {h : R⟦X⟧} (hh : constantCoeff h = 0) (p : R) {n k : ℕ}
    (hk : k ≤ n) : staircase h p n k = p ^ k * normP h p n k := by
  have hM : (Matrix.of fun i j : Fin k => pencilCoeff h p (n - (i : ℕ) + (j : ℕ)))
      = p • (Matrix.of fun i j : Fin k => redB h p (n - (i : ℕ) + (j : ℕ))) := by
    ext i j
    have hne : n - (i : ℕ) + (j : ℕ) ≠ 0 := by have := i.isLt; omega
    simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
    exact pencilCoeff_eq_mul hh p hne
  rw [staircase, hM, Matrix.det_smul, Fintype.card_fin, normP]

/-- `P_{n,1} = B_n/p`, so `eq:Qn` is the `k = 1` column of `eq:candD`. -/
@[simp] theorem normP_one (h : R⟦X⟧) (p : R) (n : ℕ) : normP h p n 1 = redB h p n := by
  simp [normP]

/-- **`eq:Pnk-reflection`**: `P^∨_{n,k}(1-p) = (-1)^{k(n+1)} P_{n,k}(p)`. -/
theorem normP_reflection {h : R⟦X⟧} (hh : constantCoeff h = 0) (p : R) {n k : ℕ}
    (hk : k ≤ n) :
    normP (edreiRefl h) (1 - p) n k = (-1) ^ (k * (n + 1)) * normP h p n k := by
  classical
  set D : Matrix (Fin k) (Fin k) R := Matrix.diagonal fun i => (-1) ^ (i : ℕ) with hD
  set M : Matrix (Fin k) (Fin k) R :=
    Matrix.of fun i j : Fin k => redB h p (n - (i : ℕ) + (j : ℕ)) with hM
  have hsign : ∀ i j : ℕ, i ≤ n →
      (-1 : R) ^ (n - i + j + 1) = (-1) ^ (n + 1) * ((-1) ^ i * (-1) ^ j) := by
    intro i j hi
    rw [← pow_add, ← pow_add, neg_one_pow_eq_pow_mod_two (n := n - i + j + 1),
      neg_one_pow_eq_pow_mod_two (n := n + 1 + (i + j))]
    congr 1
    omega
  have hrefl : (Matrix.of fun i j : Fin k =>
      redB (edreiRefl h) (1 - p) (n - (i : ℕ) + (j : ℕ)))
      = ((-1 : R) ^ (n + 1)) • (D * M * D) := by
    ext i j
    have hi : (i : ℕ) ≤ n := by have := i.isLt; omega
    rw [Matrix.of_apply, redB_reflection hh p, Matrix.smul_apply, smul_eq_mul, hD,
      Matrix.mul_diagonal, Matrix.diagonal_mul, hsign _ _ hi]
    rw [hM, Matrix.of_apply]
    ring
  have hprod : (∏ i : Fin k, (-1 : R) ^ (i : ℕ)) * (∏ i : Fin k, (-1 : R) ^ (i : ℕ)) = 1 := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one fun i _ => ?_
    rw [← pow_add, show (i : ℕ) + (i : ℕ) = 2 * (i : ℕ) by ring, pow_mul]
    norm_num
  rw [normP, hrefl, Matrix.det_smul, Fintype.card_fin, Matrix.det_mul, Matrix.det_mul,
    hD, Matrix.det_diagonal, ← pow_mul, mul_comm (n + 1) k, normP, ← hM]
  calc (-1 : R) ^ (k * (n + 1)) *
        ((∏ i : Fin k, (-1 : R) ^ (i : ℕ)) * M.det * ∏ i : Fin k, (-1 : R) ^ (i : ℕ))
      = (-1 : R) ^ (k * (n + 1)) * M.det *
        ((∏ i : Fin k, (-1 : R) ^ (i : ℕ)) * ∏ i : Fin k, (-1 : R) ^ (i : ℕ)) := by ring
    _ = (-1 : R) ^ (k * (n + 1)) * M.det := by rw [hprod, mul_one]

/-- `eq:Pnk-reflection` written for the undivided staircase `𝒟_{n,k}`, in the cleared
form that avoids dividing by `p`. -/
theorem staircase_reflection {h : R⟦X⟧} (hh : constantCoeff h = 0) (p : R) {n k : ℕ}
    (hk : k ≤ n) :
    p ^ k * staircase (edreiRefl h) (1 - p) n k
      = (-1) ^ (k * (n + 1)) * ((1 - p) ^ k * staircase h p n k) := by
  rw [staircase_eq_normP (constantCoeff_edreiRefl h) (1 - p) hk, staircase_eq_normP hh p hk,
    normP_reflection hh p hk]
  ring

/-! ### `cor:tau-duality` at the level of moments

Reflection acts on a measure on `[0,1]` by the pushforward under `p ↦ 1-p`, hence on
its Hausdorff moments by `m_ℓ ↦ ∑_{q≤ℓ} (-1)^q binom(ℓ,q) m_q`.  That map is an
involution on an *arbitrary* sequence — the normalization `m_0 = 1` is not needed,
and `momentRefl_zero` shows it is preserved anyway.  Mathlib has the alternating
row sum over `ℤ` but no binomial inversion, so the inversion is proved here. -/

/-- The alternating binomial row sum, transported from `ℤ` to an arbitrary
commutative ring. -/
theorem alternating_sum_range_choose (n : ℕ) :
    ∑ q ∈ Finset.range (n + 1), (-1 : R) ^ q * (n.choose q : R) = if n = 0 then 1 else 0 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rw [ite_eq_right (by omega)]
    have h := congrArg (Int.cast : ℤ → R)
      (Int.alternating_sum_range_choose_of_ne (n := n) (by omega))
    rw [Int.cast_sum, Int.cast_zero] at h
    rw [← h]
    exact Finset.sum_congr rfl fun q _ => by push_cast; ring

/-- The inner sum of the inversion: `∑_q (-1)^{q+r} binom(l,q) binom(q,r) = δ_{rl}`. -/
theorem alternating_choose_mul_choose {l r : ℕ} (hr : r ≤ l) :
    ∑ q ∈ Finset.range (l + 1),
        (-1 : R) ^ q * (l.choose q : R) * ((-1) ^ r * (q.choose r : R))
      = if r = l then 1 else 0 := by
  have h1 : ∑ q ∈ Finset.range (l + 1),
      (-1 : R) ^ q * (l.choose q : R) * ((-1) ^ r * (q.choose r : R))
      = ∑ q ∈ Finset.Ico r (l + 1),
        (-1 : R) ^ q * (l.choose q : R) * ((-1) ^ r * (q.choose r : R)) := by
    refine (Finset.sum_subset ?_ ?_).symm
    · intro x hx
      simp only [Finset.mem_Ico, Finset.mem_range] at *
      omega
    · intro x hx hnx
      simp only [Finset.mem_range] at hx
      simp only [Finset.mem_Ico, not_and, not_lt] at hnx
      rw [Nat.choose_eq_zero_of_lt (n := x) (k := r) (by omega)]
      simp
  have hlr : l + 1 - r = (l - r) + 1 := by omega
  rw [h1, Finset.sum_Ico_eq_sum_range, hlr]
  have hterm : ∀ i ∈ Finset.range ((l - r) + 1),
      (-1 : R) ^ (r + i) * (l.choose (r + i) : R) * ((-1) ^ r * ((r + i).choose r : R))
        = (l.choose r : R) * ((-1) ^ i * ((l - r).choose i : R)) := by
    intro i _
    have hc : l.choose (r + i) * (r + i).choose r = l.choose r * (l - r).choose i := by
      have := Nat.choose_mul (n := l) (k := r + i) (s := r) (by omega)
      rwa [Nat.add_sub_cancel_left] at this
    have hsign : (-1 : R) ^ (r + i) * (-1) ^ r = (-1) ^ i := by
      rw [← pow_add, show r + i + r = 2 * r + i by ring, pow_add, pow_mul]
      norm_num
    calc (-1 : R) ^ (r + i) * (l.choose (r + i) : R) * ((-1) ^ r * ((r + i).choose r : R))
        = ((-1 : R) ^ (r + i) * (-1) ^ r) * ((l.choose (r + i) * (r + i).choose r : ℕ) : R) := by
          push_cast; ring
      _ = (-1 : R) ^ i * ((l.choose r * (l - r).choose i : ℕ) : R) := by rw [hsign, hc]
      _ = (l.choose r : R) * ((-1) ^ i * ((l - r).choose i : R)) := by push_cast; ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, alternating_sum_range_choose]
  rcases eq_or_lt_of_le hr with rfl | hlt
  · simp
  · rw [ite_eq_right (by omega : ¬ (l - r = 0)), ite_eq_right (by omega : ¬ (r = l)), mul_zero]

/-- The moment action of Edrei reflection, `cor:tau-duality`: the `ℓ`-th moment of
the pushforward of a measure under `p ↦ 1-p`. -/
def momentRefl (m : ℕ → R) (l : ℕ) : R :=
  ∑ q ∈ Finset.range (l + 1), (-1) ^ q * (l.choose q : R) * m q

@[simp] theorem momentRefl_zero (m : ℕ → R) : momentRefl m 0 = m 0 := by
  simp [momentRefl]

theorem momentRefl_one (m : ℕ → R) : momentRefl m 1 = m 0 - m 1 := by
  simp [momentRefl, Finset.sum_range_succ]
  ring

theorem momentRefl_two (m : ℕ → R) : momentRefl m 2 = m 0 - 2 * m 1 + m 2 := by
  simp [momentRefl, Finset.sum_range_succ]
  ring

/-- Reflection of moments is an involution, with no normalization assumed. -/
theorem momentRefl_involutive (m : ℕ → R) (l : ℕ) : momentRefl (momentRefl m) l = m l := by
  have hext : ∀ q ∈ Finset.range (l + 1),
      (-1 : R) ^ q * (l.choose q : R) * momentRefl m q
        = ∑ r ∈ Finset.range (l + 1),
            (-1 : R) ^ q * (l.choose q : R) * ((-1) ^ r * (q.choose r : R) * m r) := by
    intro q hq
    simp only [Finset.mem_range] at hq
    rw [momentRefl, Finset.mul_sum]
    have hsub : Finset.range (q + 1) ⊆ Finset.range (l + 1) :=
      Finset.range_subset_range.mpr (by omega)
    refine Finset.sum_subset hsub ?_
    intro r _ hnr
    simp only [Finset.mem_range, not_lt] at hnr
    rw [Nat.choose_eq_zero_of_lt (n := q) (k := r) (by omega)]
    simp
  calc momentRefl (momentRefl m) l
      = ∑ q ∈ Finset.range (l + 1), ∑ r ∈ Finset.range (l + 1),
          (-1 : R) ^ q * (l.choose q : R) * ((-1) ^ r * (q.choose r : R) * m r) :=
        Finset.sum_congr rfl hext
    _ = ∑ r ∈ Finset.range (l + 1),
          (∑ q ∈ Finset.range (l + 1),
            (-1 : R) ^ q * (l.choose q : R) * ((-1) ^ r * (q.choose r : R))) * m r := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun q _ => by ring
    _ = m l := by
        refine (Finset.sum_eq_single l ?_ ?_).trans ?_
        · intro r hr hrl
          rw [alternating_choose_mul_choose (by simpa [Nat.lt_succ_iff] using hr), ite_eq_right hrl,
            zero_mul]
        · intro hl
          simp at hl
        · rw [alternating_choose_mul_choose (le_refl l), ite_eq_left rfl, one_mul]

/-! The moment action agrees with the two-moment version of
`EdreiRecon.LowOrderObstruction`, which is where `fig:low-order-region` is drawn. -/

theorem momentRefl_eq_m1refl (m : ℕ → ℚ) (h0 : m 0 = 1) :
    momentRefl m 1 = m1refl (m 1) := by
  rw [momentRefl_one, h0, m1refl]

theorem momentRefl_eq_m2refl (m : ℕ → ℚ) (h0 : m 0 = 1) :
    momentRefl m 2 = m2refl (m 1) (m 2) := by
  rw [momentRefl_two, h0, m2refl]

/-! ### Naturality in the coefficient ring

Every object above is built from `unitInv`, `rescale` and `C`, so a ring hom applied
to the coefficients commutes with all of them.  This is what lets the identities,
proved for an arbitrary `p` in an arbitrary ring, be specialized to the polynomial
ring `K[p]` and to the substitution `p ↦ 1 - p`. -/

section Naturality

variable {S : Type*} [CommRing S]

theorem map_unitInv (φ : R →+* S) {ψ : R⟦X⟧} (hψ : constantCoeff ψ = 1) :
    PowerSeries.map φ (unitInv ψ) = unitInv (PowerSeries.map φ ψ) := by
  refine eq_unitInv ?_ ?_
  · rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply, hψ,
      map_one]
  · rw [← map_mul, mul_unitInv hψ, map_one]

theorem map_reflSymbol (φ : R →+* S) {h : R⟦X⟧} (hh : constantCoeff h = 0) :
    PowerSeries.map φ (reflSymbol h) = reflSymbol (PowerSeries.map φ h) := by
  rw [reflSymbol, map_unitInv φ (constantCoeff_reflSymbol hh), ← rescale_map, reflSymbol]
  simp

theorem map_edreiRefl (φ : R →+* S) {h : R⟦X⟧} (hh : constantCoeff h = 0) :
    PowerSeries.map φ (edreiRefl h) = edreiRefl (PowerSeries.map φ h) := by
  rw [edreiRefl, map_sub, map_one, map_reflSymbol φ hh, edreiRefl]

theorem map_pencil (φ : R →+* S) {h : R⟦X⟧} (hh : constantCoeff h = 0) (p : R) :
    PowerSeries.map φ (reciprocalPencil h p) = reciprocalPencil (PowerSeries.map φ h) (φ p) := by
  rw [reciprocalPencil, map_unitInv φ (by simp [hh]), map_sub, map_one, map_mul,
    PowerSeries.map_C, reciprocalPencil]

theorem map_redB (φ : R →+* S) {h : R⟦X⟧} (hh : constantCoeff h = 0) (p : R) (n : ℕ) :
    φ (redB h p n) = redB (PowerSeries.map φ h) (φ p) n := by
  rw [redB, redB, ← coeff_map, map_mul, map_pencil φ hh]

theorem map_normP (φ : R →+* S) {h : R⟦X⟧} (hh : constantCoeff h = 0) (p : R) (n k : ℕ) :
    φ (normP h p n k) = normP (PowerSeries.map φ h) (φ p) n k := by
  rw [normP, RingHom.map_det, normP]
  congr 1
  ext i j
  simp only [Matrix.of_apply]
  exact map_redB φ hh p _

end Naturality

/-! ### Zeros of the reconstructed polynomials

Fix a symbol with scalar coefficients and let the spectral parameter be the
indeterminate of `K[p]`.  Reflection then acts on the coefficient ring by
`p ↦ 1 - p`, and `redB_reflection` becomes an identity between a polynomial
composed with `1-p` and a nonzero scalar multiple of another.  A polynomial and
its reflection therefore have zero sets exchanged by `ρ ↦ 1 - ρ`, with
multiplicities, over any field — no real-rootedness is used.

The paper's `Q_n = B_n/(p d_1^n)` differs from `redB h p n = B_n/p` by the nonzero
constant `d_1^n`, so the two have the same zeros; the statements below are given for
`redB` and `normP`, and `roots_comp_one_sub` covers any other normalization. -/

section Substitution

variable {K : Type*} [CommRing K]

open Polynomial in
/-- The substitution `p ↦ 1 - p` as a ring endomorphism of `K[p]`. -/
noncomputable def substOneSub : Polynomial K →+* Polynomial K :=
  Polynomial.eval₂RingHom Polynomial.C (1 - Polynomial.X)

open Polynomial in
@[simp] theorem substOneSub_apply (q : Polynomial K) :
    substOneSub q = q.comp (1 - Polynomial.X) := rfl

/-- A symbol with scalar coefficients, viewed over the parameter ring `K[p]`. -/
noncomputable def constSeries (h : PowerSeries K) : PowerSeries (Polynomial K) :=
  PowerSeries.map (Polynomial.C : K →+* Polynomial K) h

@[simp] theorem constantCoeff_constSeries (h : PowerSeries K) :
    constantCoeff (constSeries h) = Polynomial.C (constantCoeff h) := by
  rw [constSeries, ← coeff_zero_eq_constantCoeff_apply, coeff_map,
    coeff_zero_eq_constantCoeff_apply]

theorem map_substOneSub_constSeries (h : PowerSeries K) :
    PowerSeries.map substOneSub (constSeries h) = constSeries h := by
  ext n
  rw [constSeries, coeff_map, coeff_map, substOneSub_apply, Polynomial.C_comp]

open Polynomial in
/-- `B^∨_n/p` composed with `1-p` is `(-1)^{n+1}` times `B_n/p`: `eq:Bn-reflection`
as an identity of polynomials in the spectral parameter. -/
theorem redB_comp_one_sub {h : PowerSeries K} (hh : constantCoeff h = 0) (n : ℕ) :
    (redB (edreiRefl (constSeries h)) Polynomial.X n).comp (1 - Polynomial.X)
      = Polynomial.C ((-1 : K) ^ (n + 1)) * redB (constSeries h) Polynomial.X n := by
  have hc : constantCoeff (constSeries h) = 0 := by simp [hh]
  have h1 : substOneSub (redB (edreiRefl (constSeries h)) Polynomial.X n)
      = redB (edreiRefl (constSeries h)) (1 - Polynomial.X) n := by
    rw [map_redB substOneSub (constantCoeff_edreiRefl _) Polynomial.X n,
      map_edreiRefl substOneSub hc, map_substOneSub_constSeries]
    simp [substOneSub]
  rw [← substOneSub_apply, h1, redB_reflection hc]
  congr 1
  simp

open Polynomial in
/-- `eq:Pnk-reflection` as an identity of polynomials in the spectral parameter. -/
theorem normP_comp_one_sub {h : PowerSeries K} (hh : constantCoeff h = 0) {n k : ℕ}
    (hk : k ≤ n) :
    (normP (edreiRefl (constSeries h)) Polynomial.X n k).comp (1 - Polynomial.X)
      = Polynomial.C ((-1 : K) ^ (k * (n + 1))) * normP (constSeries h) Polynomial.X n k := by
  have hc : constantCoeff (constSeries h) = 0 := by simp [hh]
  have h1 : substOneSub (normP (edreiRefl (constSeries h)) Polynomial.X n k)
      = normP (edreiRefl (constSeries h)) (1 - Polynomial.X) n k := by
    rw [map_normP substOneSub (constantCoeff_edreiRefl _) Polynomial.X n k,
      map_edreiRefl substOneSub hc, map_substOneSub_constSeries]
    simp [substOneSub]
  rw [← substOneSub_apply, h1, normP_reflection hc _ hk]
  congr 1
  simp

end Substitution

section Roots

open Polynomial

variable {K : Type*} [Field K]

/-- `p ↦ 1 - p` is an involution of `K[p]`. -/
theorem comp_one_sub_comp_one_sub (q : Polynomial K) :
    (q.comp (1 - Polynomial.X)).comp (1 - Polynomial.X) = q := by
  rw [comp_assoc]
  simp

theorem dvd_comp_one_sub {d e : Polynomial K} (hde : d ∣ e) :
    d.comp (1 - Polynomial.X) ∣ e.comp (1 - Polynomial.X) := by
  obtain ⟨f, rfl⟩ := hde
  exact ⟨f.comp (1 - Polynomial.X), by rw [mul_comp]⟩

theorem sub_C_pow_comp_one_sub (a : K) (m : ℕ) :
    ((Polynomial.X - Polynomial.C a) ^ m).comp (1 - Polynomial.X)
      = (-1) ^ m * (Polynomial.X - Polynomial.C (1 - a)) ^ m := by
  rw [pow_comp, sub_comp, X_comp, C_comp, map_sub, map_one,
    show (1 : Polynomial K) - Polynomial.X - Polynomial.C a
      = -(Polynomial.X - (1 - Polynomial.C a)) by ring, neg_pow]

theorem comp_one_sub_swap {A B : Polynomial K} {c : K} (hc : c ≠ 0)
    (hAB : A.comp (1 - Polynomial.X) = Polynomial.C c * B) :
    B.comp (1 - Polynomial.X) = Polynomial.C c⁻¹ * A := by
  have h := congrArg (fun q : Polynomial K => q.comp (1 - Polynomial.X)) hAB
  simp only [comp_one_sub_comp_one_sub, mul_comp, C_comp] at h
  rw [h, ← mul_assoc, ← C_mul, inv_mul_cancel₀ hc, C_1, one_mul]

theorem dvd_of_comp_one_sub {A B : Polynomial K} {c : K} (hc : c ≠ 0)
    (hAB : A.comp (1 - Polynomial.X) = Polynomial.C c * B) {a : K} {m : ℕ}
    (hd : (Polynomial.X - Polynomial.C a) ^ m ∣ A) :
    (Polynomial.X - Polynomial.C (1 - a)) ^ m ∣ B := by
  have h1 := dvd_comp_one_sub hd
  rw [sub_C_pow_comp_one_sub, hAB] at h1
  have h3 := ((dvd_mul_left _ _).trans h1).mul_left (Polynomial.C c⁻¹)
  rwa [← mul_assoc, ← C_mul, inv_mul_cancel₀ hc, C_1, one_mul] at h3

/-- Zeros correspond under `ρ ↦ 1 - ρ`, with multiplicity. -/
theorem rootMultiplicity_comp_one_sub {A B : Polynomial K} {c : K} (hc : c ≠ 0)
    (hAB : A.comp (1 - Polynomial.X) = Polynomial.C c * B) (a : K) :
    A.rootMultiplicity a = B.rootMultiplicity (1 - a) := by
  have hzero : ∀ {P Q : Polynomial K} {d : K}, P.comp (1 - Polynomial.X) = Polynomial.C d * Q →
      Q = 0 → P = 0 := by
    intro P Q d hPQ hQ
    rw [hQ, mul_zero] at hPQ
    have := congrArg (fun q : Polynomial K => q.comp (1 - Polynomial.X)) hPQ
    simpa [comp_one_sub_comp_one_sub] using this
  have hBA := comp_one_sub_swap hc hAB
  rcases eq_or_ne B 0 with hB | hB
  · rw [hzero hAB hB, hB, rootMultiplicity_zero, rootMultiplicity_zero]
  · have hA : A ≠ 0 := fun hA0 => hB (hzero hBA hA0)
    refine le_antisymm ?_ ?_
    · rw [le_rootMultiplicity_iff hB]
      exact dvd_of_comp_one_sub hc hAB (pow_rootMultiplicity_dvd A a)
    · rw [le_rootMultiplicity_iff hA]
      simpa using
        dvd_of_comp_one_sub (inv_ne_zero hc) hBA (a := 1 - a) (pow_rootMultiplicity_dvd B (1 - a))

/-- The zero multiset of `A` is the image of that of `B` under `ρ ↦ 1 - ρ`. -/
theorem roots_comp_one_sub {A B : Polynomial K} {c : K} (hc : c ≠ 0)
    (hAB : A.comp (1 - Polynomial.X) = Polynomial.C c * B) :
    A.roots = B.roots.map fun r => 1 - r := by
  classical
  refine Multiset.ext.mpr fun a => ?_
  have hinj : Function.Injective fun r : K => 1 - r := fun x y hxy => by simpa using hxy
  have hcount : Multiset.count a (B.roots.map fun r => 1 - r)
      = Multiset.count (1 - a) B.roots := by
    simpa using Multiset.count_map_eq_count' (fun r : K => 1 - r) B.roots hinj (1 - a)
  rw [hcount, count_roots, count_roots, rootMultiplicity_comp_one_sub hc hAB]

/-- **The zero correspondence of `lem:reflection-duality`.**  The zeros of `B^∨_n/p`
are the reflections `1 - ρ` of the zeros of `B_n/p`, with multiplicity.  Since
`Q_n = (B_n/p)/d_1^n` and `d_1^∨ = d_1` is a nonzero constant, the same holds for
the paper's `Q_n`. -/
theorem roots_redB_reflect {h : PowerSeries K} (hh : constantCoeff h = 0) (n : ℕ) :
    (redB (edreiRefl (constSeries h)) Polynomial.X n).roots
      = (redB (constSeries h) Polynomial.X n).roots.map fun r => 1 - r :=
  roots_comp_one_sub (pow_ne_zero (n + 1) (neg_ne_zero.mpr one_ne_zero))
    (redB_comp_one_sub hh n)

/-- The same for the higher staircase determinants `P_{n,k}` of `eq:Pnk-reflection`. -/
theorem roots_normP_reflect {h : PowerSeries K} (hh : constantCoeff h = 0) {n k : ℕ}
    (hk : k ≤ n) :
    (normP (edreiRefl (constSeries h)) Polynomial.X n k).roots
      = (normP (constSeries h) Polynomial.X n k).roots.map fun r => 1 - r :=
  roots_comp_one_sub (pow_ne_zero (k * (n + 1)) (neg_ne_zero.mpr one_ne_zero))
    (normP_comp_one_sub hh hk)

end Roots

end EdreiRecon
