/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
-/
import EdreiClass.SchoenbergSumPole

/-!
# The antidiagonal of the Padé table, and the ratio bound that bypasses it

`sum_padeBeta_antidiagonal` partitions `a₁/a₀` into the `n+1` strictly positive ratios
`β_{j,n-j}`, and `newtonRatio_of_antidiagonal_antitone` turns the ordering

`(ANTI)   β_{n,0} ≤ β_{j,n-j}` for every `j ≤ n`

into `NewtonRatio`, hence into the factorial and exponential bounds.  This file says exactly
what `(ANTI)` is, reduces it to a local step, and then proves `NewtonRatio` outright in the case
where the Edrei parameters are available.

## The `n = 1` instance is the Laguerre inequality at the origin

`padeBeta_zero_one` and `padeBeta_zero` evaluate the two neighbors,
`β_{0,1} = (a₁² - a₀a₂)/(a₀a₁)` and `β_{1,0} = a₂/a₁`, so their difference is
`(a₁² - 2a₀a₂)/(a₀a₁)` (`padeBeta_zero_one_sub_one_zero`) and the `n = 1` ordering is exactly
`2a₀a₂ ≤ a₁²` (`padeBeta_one_zero_le_zero_one_iff`).  That is `f'(0)² ≥ f(0)f''(0)`, which
`laguerre_nonneg_of_isFinitePFPoly` proves for a finite symbol.

## The local step, and the cleared inequality it is

`(ANTI)` follows by chaining the adjacent comparison

`(STEP)   β_{m+1,n} ≤ β_{m,n+1}`

along the antidiagonal (`antidiagonal_antitone_of_step`, `newtonRatio_of_step`), so a proof of
`(ANTI)` need only move one square at a time.  Cleared of denominators, `(STEP)` is a hexagon
inequality on the six minors surrounding `A_{m+1}^{(n+1)}`,

`A_{m+2}^{(n+1)} A_{m+1}^{(n)} A_m^{(n+2)} ≤ A_{m+1}^{(n+2)} A_m^{(n+1)} A_{m+2}^{(n)}`

(`padeBeta_step_iff_hexagon`) --- the polynomial statement in the minors that a determinantal
route has to attack, with the center `A_{m+1}^{(n+1)}` canceled from both sides.

Neither index carries a monotonicity that settles it, and the reason is not that the two moves
oppose: antitonicity in `m` bounds `β_{m+1,n}` above by `β_{m,n}` and antitonicity in `n` bounds
`β_{m,n+1}` above by the same `β_{m,n}`, so the two would put `(STEP)`'s sides on the same side
of the center.  In `n` the monotonicity fails outright on an entire property-(P) symbol, which
`padeSLimitPoly_eq_one_of_radius_eq_top` already records.

## The table transposes under the reflected reciprocal

`padeBeta_invCoeff`: `β_{m,n}(a) = β_{n,m}(b)` for `b_k = (-1)^k (1/f)_k`, the coefficients of
`1/f(-z)`.  Edrei's Observation I transposes the whole table, so `(STEP)` for `a` is the
*reversed* step for `b`, which is the zero/pole antisymmetry of the target with no
representation theorem in it.  `padeBeta_zero_left` reads the `m = 0` row off it: `β_{0,n}` is
the reciprocal's own coefficient ratio.

## The ratio bound, which reaches `NewtonRatio` without the antidiagonal

`RatioBound s a` is `(n+1)a_{n+1} ≤ s·a_n`, and it is **multiplicative**: under the convolution
the constants add (`RatioBound.convCoeff`), because splitting `n+1 = (n+1-k) + k` inside
`∑_k a_{n+1-k} b_k` sends one half to each factor's hypothesis.  A root factor `1 + rz`
satisfies it with `s = r` and `exp(γz)` with `s = γ`, and `NewtonRatio` is `RatioBound a₁` for a
sequence normalized at the origin, so `NewtonRatio` is closed under convolution
(`newtonRatio_convCoeff`).  No Newton inequality for the Laguerre--Pólya class is invoked, and
no ordering of the table is used.

`newtonRatio_coeff_of_isFinitePFPoly` is the unconditional consequence: a finite
Pólya-frequency symbol satisfies `NewtonRatio`, through the finite Edrei form of
`exists_prod_one_add_of_isFinitePFPoly`, which rests on the sector argument and on no
representation theorem.  Its `n = 1` instance is `laguerre_nonneg_of_isFinitePFPoly`, and
`newtonRatio_exp_mul_of_isFinitePFPoly` adds the exponential factor.

`NewtonRatio` is closed under coefficientwise limits (`newtonRatio_of_tendsto`), so
`newtonRatio_of_tendsto_isFinitePFPoly` carries it to any symbol that is a coefficientwise limit
of finite Pólya-frequency polynomials.  Those approximants are a hypothesis and are not
discharged here; a truncation of a Pólya-frequency sequence need not be one, so they have to be
produced rather than cut out, and the statement is exactly as strong as what supplies them.

Sorry-free.
-/

open scoped BigOperators Topology

namespace EdreiClass

variable {a : ℕ → ℝ}

/-! ### The `n = 1` instance in closed form -/

/-- The `2×2` Toeplitz minor based at `m+1`. -/
theorem toeplitzA_two_succ {R : Type*} [CommRing R] (a : ℕ → R) (m : ℕ) :
    toeplitzA a (m + 1) 2 = a (m + 1) * a (m + 1) - a m * a (m + 2) := by
  rw [toeplitzA, Matrix.det_fin_two]
  simp only [Matrix.of_apply, Fin.isValue, Fin.val_zero, Fin.val_one, Nat.cast_zero,
    Nat.cast_one]
  rw [show (((m + 1 : ℕ) : ℤ) + 0 - 0) = ((m + 1 : ℕ) : ℤ) by push_cast; ring,
    show (((m + 1 : ℕ) : ℤ) + 1 - 1) = ((m + 1 : ℕ) : ℤ) by push_cast; ring,
    show (((m + 1 : ℕ) : ℤ) + 0 - 1) = ((m : ℕ) : ℤ) by push_cast; ring,
    show (((m + 1 : ℕ) : ℤ) + 1 - 0) = ((m + 2 : ℕ) : ℤ) by push_cast; ring]
  simp only [tpEntry_ofNat]

/-- The neighbor above the origin of the antidiagonal. -/
theorem padeBeta_zero_one (a : ℕ → ℝ) :
    padeBeta a 0 1 = (a 1 * a 1 - a 0 * a 2) * a 0 / (a 1 * a 0 ^ 2) := by
  have h12 : toeplitzA a 1 2 = a 1 * a 1 - a 0 * a 2 := by
    simpa using toeplitzA_two_succ a 0
  have h02 : toeplitzA a 0 2 = a 0 ^ 2 := toeplitzA_zero_left a 2
  rw [padeBeta, show (0 : ℕ) + 1 = 1 from rfl, show (1 : ℕ) + 1 = 2 from rfl, h12, h02,
    toeplitzA_one, toeplitzA_one]

/-- **The `n = 1` antidiagonal difference.**  The two neighbors differ by the Laguerre
expression at the origin, divided by `a₀a₁`. -/
theorem padeBeta_zero_one_sub_one_zero (a : ℕ → ℝ) (h0 : a 0 ≠ 0) (h1 : a 1 ≠ 0) :
    padeBeta a 0 1 - padeBeta a 1 0 = (a 1 ^ 2 - 2 * a 0 * a 2) / (a 0 * a 1) := by
  rw [padeBeta_zero_one, padeBeta_zero]
  field_simp
  ring

/-- **The `n = 1` antidiagonal ordering is the Laguerre inequality at the origin.**
`β_{1,0} ≤ β_{0,1}` and `2a₀a₂ ≤ a₁²` are the same statement. -/
theorem padeBeta_one_zero_le_zero_one_iff (h : HasPropertyP a) :
    padeBeta a 1 0 ≤ padeBeta a 0 1 ↔ 2 * a 0 * a 2 ≤ a 1 ^ 2 := by
  have h0 : 0 < a 0 := h.coeff_pos 0
  have h1 : 0 < a 1 := h.coeff_pos 1
  have hc : (0 : ℝ) < a 0 * a 1 := mul_pos h0 h1
  have hd := padeBeta_zero_one_sub_one_zero a (ne_of_gt h0) (ne_of_gt h1)
  have key : (padeBeta a 0 1 - padeBeta a 1 0) * (a 0 * a 1) = a 1 ^ 2 - 2 * a 0 * a 2 := by
    rw [hd]
    field_simp
  constructor
  · intro hle
    have hnn := mul_nonneg (sub_nonneg.mpr hle) hc.le
    rw [key] at hnn
    linarith
  · intro hle
    have hq : (0 : ℝ) ≤ (a 1 ^ 2 - 2 * a 0 * a 2) / (a 0 * a 1) :=
      div_nonneg (by linarith) hc.le
    linarith [hd, hq]

/-! ### The local step along the antidiagonal -/

/-- **The adjacent comparison along an antidiagonal of the table.**  Moving one square down and
one square left does not increase the Padé ratio. -/
def PadeAntidiagonalStep (a : ℕ → ℝ) : Prop :=
  ∀ m n : ℕ, padeBeta a (m + 1) n ≤ padeBeta a m (n + 1)

/-- The step, chained `d` times from `(j, d)` to `(j+d, 0)`. -/
theorem padeBeta_le_of_step (hstep : PadeAntidiagonalStep a) :
    ∀ d j : ℕ, padeBeta a (j + d) 0 ≤ padeBeta a j d := by
  intro d
  induction d with
  | zero => intro j; simp
  | succ d ih =>
    intro j
    have h1 : padeBeta a (j + 1 + d) 0 ≤ padeBeta a (j + 1) d := ih (j + 1)
    have h2 : padeBeta a (j + 1) d ≤ padeBeta a j (d + 1) := hstep j d
    have hj : j + (d + 1) = j + 1 + d := by omega
    rw [hj]
    exact h1.trans h2

/-- **The step chains into the ordering.**  `β_{n,0}` is the least entry of its antidiagonal as
soon as each adjacent pair is ordered, which is `newtonRatio_of_antidiagonal_antitone`'s
hypothesis. -/
theorem antidiagonal_antitone_of_step (hstep : PadeAntidiagonalStep a) (n j : ℕ) (hj : j ≤ n) :
    padeBeta a n 0 ≤ padeBeta a j (n - j) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hj
  simpa using padeBeta_le_of_step hstep d j

/-- **`NewtonRatio` from the local step.** -/
theorem newtonRatio_of_step (h : HasPropertyP a) (hstep : PadeAntidiagonalStep a) :
    NewtonRatio a :=
  newtonRatio_of_antidiagonal_antitone h fun n j hj => antidiagonal_antitone_of_step hstep n j hj

/-! ### `(STEP)` cleared of denominators -/

/-- **`(STEP)` is a hexagon inequality on the six minors around `A_{m+1}^{(n+1)}`.**  Clearing the
denominators leaves the center `A_{m+1}^{(n+1)}` on both sides, and canceling it compares the two
alternating triples of the hexagon. -/
theorem padeBeta_step_iff_hexagon (h : HasPropertyP a) (m n : ℕ) :
    padeBeta a (m + 1) n ≤ padeBeta a m (n + 1)
      ↔ toeplitzA a (m + 1 + 1) (n + 1) * toeplitzA a (m + 1) n * toeplitzA a m (n + 1 + 1)
          ≤ toeplitzA a (m + 1) (n + 1 + 1) * toeplitzA a m (n + 1)
              * toeplitzA a (m + 1 + 1) n := by
  have hc : 0 < toeplitzA a (m + 1) (n + 1) := h (m + 1) (n + 1)
  have p1 : 0 < toeplitzA a (m + 1 + 1) (n + 1) := h (m + 1 + 1) (n + 1)
  have p2 : 0 < toeplitzA a (m + 1) n := h (m + 1) n
  have p3 : 0 < toeplitzA a m (n + 1 + 1) := h m (n + 1 + 1)
  have p4 : 0 < toeplitzA a (m + 1) (n + 1 + 1) := h (m + 1) (n + 1 + 1)
  have p5 : 0 < toeplitzA a m (n + 1) := h m (n + 1)
  have p6 : 0 < toeplitzA a (m + 1 + 1) n := h (m + 1 + 1) n
  rw [padeBeta, padeBeta, div_le_div_iff₀ (by positivity) (by positivity)]
  constructor
  · intro hle
    exact le_of_mul_le_mul_right (by linarith [hle]) hc
  · intro hle
    linarith [mul_le_mul_of_nonneg_right hle hc.le]

/-! ### The reflected reciprocal transposes the table -/

/-- **Observation I at the level of the Padé ratios.**  The table transposes under `a ↦ b` with
`b_k = (-1)^k (1/f)_k`, so the antidiagonal ordering for `a` is the reversed ordering for `b`. -/
theorem padeBeta_invCoeff (a : ℕ → ℝ) (ha0 : a 0 ≠ 0) (m n : ℕ) :
    padeBeta a m n = padeBeta (fun k => (-1) ^ k * invCoeff a k) n m := by
  rw [padeBeta, padeBeta, toeplitzA_invCoeff a ha0 (m + 1) (n + 1),
    toeplitzA_invCoeff a ha0 m n, toeplitzA_invCoeff a ha0 (m + 1) n,
    toeplitzA_invCoeff a ha0 m (n + 1)]
  have hpow : a 0 ^ (m + 1 + (n + 1)) * a 0 ^ (m + n)
      = a 0 ^ (m + 1 + n) * a 0 ^ (m + (n + 1)) := by
    rw [← pow_add, ← pow_add]
    congr 1
    omega
  have hne : a 0 ^ (m + 1 + n) * a 0 ^ (m + (n + 1)) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ ha0) (pow_ne_zero _ ha0)
  rw [mul_mul_mul_comm, mul_mul_mul_comm (a 0 ^ (m + 1 + n)) _ (a 0 ^ (m + (n + 1))) _, hpow,
    mul_div_mul_left _ _ hne, mul_comm (toeplitzA (fun k => (-1) ^ k * invCoeff a k) n (m + 1))]

/-- The `m = 0` row of the table is the reflected reciprocal's coefficient ratio. -/
theorem padeBeta_zero_left (a : ℕ → ℝ) (ha0 : a 0 ≠ 0) (n : ℕ) :
    padeBeta a 0 n
      = ((-1) ^ (n + 1) * invCoeff a (n + 1)) / ((-1) ^ n * invCoeff a n) := by
  rw [padeBeta_invCoeff a ha0 0 n, padeBeta_zero]

/-! ### The ratio bound, and its multiplicativity -/

/-- `RatioBound s a`: the coefficient ratio decays at rate `1/n` with constant `s`, written
multiplicatively so that no positivity is needed to state it.  For a sequence normalized at the
origin, `NewtonRatio a` is `RatioBound (a 1) a`. -/
def RatioBound (s : ℝ) (a : ℕ → ℝ) : Prop :=
  ∀ n : ℕ, ((n : ℝ) + 1) * a (n + 1) ≤ s * a n

/-- **The ratio bound is multiplicative, and the constants add.**  Splitting
`n+1 = (n+1-k) + k` inside `∑_k b_{n+1-k} c_k` sends the first half to `b`'s hypothesis and the
second to `c`'s. -/
theorem RatioBound.convCoeff {s t : ℝ} {b c : ℕ → ℝ} (hb : ∀ n, 0 ≤ b n) (hc : ∀ n, 0 ≤ c n)
    (hs : RatioBound s b) (ht : RatioBound t c) :
    RatioBound (s + t) (Shields.convCoeff b c) := by
  intro n
  have hsplit : ∀ m ∈ Finset.range (n + 1 + 1),
      ((n : ℝ) + 1) * (b (n + 1 - m) * c m)
        = ((n + 1 - m : ℕ) : ℝ) * (b (n + 1 - m) * c m)
          + (m : ℝ) * (b (n + 1 - m) * c m) := by
    intro m hm
    have hm' : m ≤ n + 1 := by
      have := Finset.mem_range.mp hm
      omega
    have hcast : ((n + 1 - m : ℕ) : ℝ) = ((n : ℝ) + 1) - (m : ℝ) := by
      rw [Nat.cast_sub hm']
      push_cast
      ring
    rw [hcast]
    ring
  have hS1 : ∑ m ∈ Finset.range (n + 1 + 1), ((n + 1 - m : ℕ) : ℝ) * (b (n + 1 - m) * c m)
      ≤ s * Shields.convCoeff b c n := by
    rw [Finset.sum_range_succ]
    have hlast : ((n + 1 - (n + 1) : ℕ) : ℝ) * (b (n + 1 - (n + 1)) * c (n + 1)) = 0 := by
      simp
    rw [hlast, add_zero, Shields.convCoeff, Finset.mul_sum]
    refine Finset.sum_le_sum fun m hm => ?_
    have hm' : m ≤ n := by
      have := Finset.mem_range.mp hm
      omega
    have hidx : n + 1 - m = n - m + 1 := by omega
    rw [hidx]
    have hpush : ((n - m + 1 : ℕ) : ℝ) = ((n - m : ℕ) : ℝ) + 1 := by push_cast; ring
    rw [hpush]
    calc (((n - m : ℕ) : ℝ) + 1) * (b (n - m + 1) * c m)
        = (((n - m : ℕ) : ℝ) + 1) * b (n - m + 1) * c m := by ring
      _ ≤ s * b (n - m) * c m := mul_le_mul_of_nonneg_right (hs (n - m)) (hc m)
      _ = s * (b (n - m) * c m) := by ring
  have hS2 : ∑ m ∈ Finset.range (n + 1 + 1), (m : ℝ) * (b (n + 1 - m) * c m)
      ≤ t * Shields.convCoeff b c n := by
    rw [Finset.sum_range_succ']
    have hfirst : ((0 : ℕ) : ℝ) * (b (n + 1 - 0) * c 0) = 0 := by simp
    rw [hfirst, add_zero, Shields.convCoeff, Finset.mul_sum]
    refine Finset.sum_le_sum fun m hm => ?_
    have hm' : m ≤ n := by
      have := Finset.mem_range.mp hm
      omega
    have hidx : n + 1 - (m + 1) = n - m := by omega
    rw [hidx]
    have hpush : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
    rw [hpush]
    calc ((m : ℝ) + 1) * (b (n - m) * c (m + 1))
        = b (n - m) * (((m : ℝ) + 1) * c (m + 1)) := by ring
      _ ≤ b (n - m) * (t * c m) := mul_le_mul_of_nonneg_left (ht m) (hb (n - m))
      _ = t * (b (n - m) * c m) := by ring
  have hexp : ((n : ℝ) + 1) * Shields.convCoeff b c (n + 1)
      = ∑ m ∈ Finset.range (n + 1 + 1), ((n + 1 - m : ℕ) : ℝ) * (b (n + 1 - m) * c m)
        + ∑ m ∈ Finset.range (n + 1 + 1), (m : ℝ) * (b (n + 1 - m) * c m) := by
    rw [Shields.convCoeff, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl hsplit
  rw [hexp]
  have hsum : s * Shields.convCoeff b c n + t * Shields.convCoeff b c n
      = (s + t) * Shields.convCoeff b c n := by ring
  linarith [hS1, hS2]

/-- The convolution's value at the origin. -/
theorem convCoeff_zero (b c : ℕ → ℝ) : Shields.convCoeff b c 0 = b 0 * c 0 := by
  simp [Shields.convCoeff]

/-- The convolution's linear coefficient. -/
theorem convCoeff_one (b c : ℕ → ℝ) :
    Shields.convCoeff b c 1 = b 1 * c 0 + b 0 * c 1 := by
  simp [Shields.convCoeff, Finset.sum_range_succ]

/-- **`NewtonRatio` is closed under convolution**, for sequences normalized at the origin: the
constants are the linear coefficients, and they add exactly as the convolution's does. -/
theorem newtonRatio_convCoeff {b c : ℕ → ℝ} (hb : ∀ n, 0 ≤ b n) (hc : ∀ n, 0 ≤ c n)
    (hb0 : b 0 = 1) (hc0 : c 0 = 1) (hbn : NewtonRatio b) (hcn : NewtonRatio c) :
    NewtonRatio (Shields.convCoeff b c) := by
  have hsb : RatioBound (b 1) b := by
    intro n
    have := hbn n
    rw [hb0, one_mul] at this
    exact this
  have hsc : RatioBound (c 1) c := by
    intro n
    have := hcn n
    rw [hc0, one_mul] at this
    exact this
  have hmul := RatioBound.convCoeff hb hc hsb hsc
  intro n
  have h0 : Shields.convCoeff b c 0 = 1 := by rw [convCoeff_zero, hb0, hc0]; ring
  have h1 : Shields.convCoeff b c 1 = b 1 + c 1 := by
    rw [convCoeff_one, hb0, hc0]; ring
  rw [h0, h1, one_mul]
  exact hmul n

/-- `exp(γz)` satisfies the ratio bound with constant `γ`, with equality. -/
theorem ratioBound_exp (γ : ℝ) :
    RatioBound γ (fun k => γ ^ k / (Nat.factorial k : ℝ)) := by
  intro n
  have hfac : ((Nat.factorial n : ℕ) : ℝ) ≠ 0 := by
    exact_mod_cast Nat.factorial_ne_zero n
  have hsucc : ((Nat.factorial (n + 1) : ℕ) : ℝ) = ((n : ℝ) + 1) * ((Nat.factorial n : ℕ) : ℝ) := by
    rw [Nat.factorial_succ]
    push_cast
    ring
  have hne : ((n : ℝ) + 1) ≠ 0 := by positivity
  refine le_of_eq ?_
  change ((n : ℝ) + 1) * (γ ^ (n + 1) / ((Nat.factorial (n + 1) : ℕ) : ℝ))
      = γ * (γ ^ n / ((Nat.factorial n : ℕ) : ℝ))
  rw [hsucc, ← mul_div_assoc, mul_div_mul_left _ _ hne, pow_succ, mul_comm (γ ^ n) γ,
    mul_div_assoc]

/-- The exponential's coefficient sequence satisfies `NewtonRatio`, with equality. -/
theorem newtonRatio_exp {γ : ℝ} :
    NewtonRatio (fun k => γ ^ k / (Nat.factorial k : ℝ)) := by
  intro n
  have h := ratioBound_exp γ n
  have h0 : (fun k => γ ^ k / (Nat.factorial k : ℝ)) 0 = 1 := by simp
  have h1 : (fun k => γ ^ k / (Nat.factorial k : ℝ)) 1 = γ := by simp
  rw [h0, h1, one_mul]
  exact h

/-! ### The finite case: `NewtonRatio` for a finite Pólya-frequency symbol -/

/-- Every coefficient of `∏(1 + rᵢX)` with nonnegative `rᵢ` is nonnegative. -/
theorem coeff_nonneg_prod_one_add {rs : Multiset ℝ} (hr : ∀ r ∈ rs, 0 ≤ r) (k : ℕ) :
    0 ≤ ((rs.map fun r => 1 + Polynomial.C r * Polynomial.X).prod).coeff k := by
  induction rs using Multiset.induction generalizing k with
  | empty =>
    simp only [Multiset.map_zero, Multiset.prod_zero, Polynomial.coeff_one]
    split <;> norm_num
  | cons r s ih =>
    have hr' : ∀ x ∈ s, 0 ≤ x := fun x hx => hr x (Multiset.mem_cons_of_mem hx)
    have hr0 : 0 ≤ r := hr r (Multiset.mem_cons_self r s)
    rw [Multiset.map_cons, Multiset.prod_cons]
    set Q := (s.map fun x => 1 + Polynomial.C x * Polynomial.X).prod with hQ
    have hexp : (1 + Polynomial.C r * Polynomial.X) * Q
        = Q + Polynomial.C r * (Polynomial.X * Q) := by ring
    rw [hexp, Polynomial.coeff_add, Polynomial.coeff_C_mul]
    cases k with
    | zero => simpa using ih hr' 0
    | succ k =>
      rw [Polynomial.coeff_X_mul]
      have h1 := ih hr' (k + 1)
      have h2 := ih hr' k
      have := mul_nonneg hr0 h2
      linarith

/-- A root factor satisfies the ratio bound with constant its own parameter. -/
theorem ratioBound_one_add (r : ℝ) (hr : 0 ≤ r) :
    RatioBound r (1 + Polynomial.C r * Polynomial.X : Polynomial ℝ).coeff := by
  have h0 : (1 + Polynomial.C r * Polynomial.X : Polynomial ℝ).coeff 0 = 1 := by
    simp
  have h1 : (1 + Polynomial.C r * Polynomial.X : Polynomial ℝ).coeff 1 = r := by
    simp [Polynomial.coeff_one]
  intro n
  cases n with
  | zero => rw [h0, h1]; norm_num
  | succ n =>
    have hz : (1 + Polynomial.C r * Polynomial.X : Polynomial ℝ).coeff (n + 1 + 1) = 0 := by
      simp [Polynomial.coeff_one]
    have hn : 0 ≤ (1 + Polynomial.C r * Polynomial.X : Polynomial ℝ).coeff (n + 1) := by
      cases n with
      | zero => rw [h1]; exact hr
      | succ k => simp [Polynomial.coeff_one]
    rw [hz, mul_zero]
    exact mul_nonneg hr hn

/-- The Cauchy product of two polynomials' coefficient sequences is the convolution. -/
theorem coeff_mul_eq_convCoeff (P Q : Polynomial ℝ) (n : ℕ) :
    (P * Q).coeff n = Shields.convCoeff P.coeff Q.coeff n := by
  rw [Polynomial.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => P.coeff i * Q.coeff j) n,
    Shields.convCoeff,
    ← Finset.sum_range_reflect (fun m => P.coeff (n - m) * Q.coeff m) (n + 1)]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' : j ≤ n := by
    have := Finset.mem_range.mp hj
    omega
  have e1 : n + 1 - 1 - j = n - j := by omega
  rw [e1]
  have e2 : n - (n - j) = j := by omega
  rw [e2, mul_comm]

/-- **The ratio bound on a finite product of root factors, with the sharp constant.** -/
theorem ratioBound_prod_one_add {rs : Multiset ℝ} (hr : ∀ r ∈ rs, 0 ≤ r) :
    RatioBound rs.sum ((rs.map fun r => 1 + Polynomial.C r * Polynomial.X).prod).coeff := by
  induction rs using Multiset.induction with
  | empty =>
    intro n
    simp only [Multiset.map_zero, Multiset.prod_zero, Multiset.sum_zero, Polynomial.coeff_one]
    rw [ite_eq_right (by omega : ¬(n + 1 = 0))]
    simp
  | cons r s ih =>
    have hr' : ∀ x ∈ s, 0 ≤ x := fun x hx => hr x (Multiset.mem_cons_of_mem hx)
    have hr0 : 0 ≤ r := hr r (Multiset.mem_cons_self r s)
    have hbnn : ∀ k, 0 ≤ (1 + Polynomial.C r * Polynomial.X : Polynomial ℝ).coeff k := by
      intro k
      have := coeff_nonneg_prod_one_add
        (rs := ({r} : Multiset ℝ)) (fun x hx => by rw [Multiset.mem_singleton.mp hx]; exact hr0) k
      simpa using this
    have hconv := RatioBound.convCoeff hbnn (coeff_nonneg_prod_one_add hr')
      (ratioBound_one_add r hr0) (ih hr')
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.sum_cons]
    intro n
    have h1 := hconv n
    rw [← coeff_mul_eq_convCoeff, ← coeff_mul_eq_convCoeff] at h1
    exact h1

/-- The coefficients of a finite Pólya-frequency symbol are nonnegative. -/
theorem coeff_nonneg_of_isFinitePFPoly {P : Polynomial ℝ} (hP : IsFinitePFPoly P) (k : ℕ) :
    0 ≤ P.coeff k := by
  obtain ⟨rs, hpos, _, hfac⟩ := exists_prod_one_add_of_isFinitePFPoly hP
  rw [hfac]
  exact coeff_nonneg_prod_one_add (fun r hr => (hpos r hr).le) k

/-- **`NewtonRatio` for a finite Pólya-frequency symbol, unconditionally.**
`(n+1) a₀ a_{n+1} ≤ a₁ a_n` for every `n`, from the finite Edrei form and the multiplicativity
of the ratio bound.  No Newton inequality for the Laguerre--Pólya class is invoked and no
ordering of the Padé table is used.  The `n = 1` instance is
`laguerre_nonneg_of_isFinitePFPoly`. -/
theorem newtonRatio_coeff_of_isFinitePFPoly {P : Polynomial ℝ} (hP : IsFinitePFPoly P) :
    NewtonRatio P.coeff := by
  obtain ⟨rs, hpos, _, hfac⟩ := exists_prod_one_add_of_isFinitePFPoly hP
  have hr : ∀ r ∈ rs, 0 ≤ r := fun r hr => (hpos r hr).le
  have hsum : P.coeff 1 = rs.sum := by
    rw [hfac, coeff_one_prod_one_add]
  intro n
  have hb := ratioBound_prod_one_add hr n
  rw [← hfac] at hb
  rw [hP.one, one_mul, hsum]
  exact hb

/-- **The Edrei entire form with finitely many parameters.**  `exp(γz)` times a finite
Pólya-frequency symbol satisfies `NewtonRatio`. -/
theorem newtonRatio_exp_mul_of_isFinitePFPoly {P : Polynomial ℝ} (hP : IsFinitePFPoly P)
    {γ : ℝ} (hγ : 0 ≤ γ) :
    NewtonRatio (Shields.convCoeff (fun k => γ ^ k / (Nat.factorial k : ℝ)) P.coeff) := by
  refine newtonRatio_convCoeff (fun k => by positivity)
    (coeff_nonneg_of_isFinitePFPoly hP) (by simp) hP.one newtonRatio_exp
    (newtonRatio_coeff_of_isFinitePFPoly hP)

/-! ### Closure under coefficientwise limits -/

/-- **`NewtonRatio` passes to a coefficientwise limit.** -/
theorem newtonRatio_of_tendsto {c : ℕ → ℕ → ℝ} {a : ℕ → ℝ}
    (hc : ∀ i, NewtonRatio (c i))
    (hlim : ∀ k, Filter.Tendsto (fun i => c i k) Filter.atTop (nhds (a k))) :
    NewtonRatio a := by
  intro n
  have hL : Filter.Tendsto (fun i => ((n : ℝ) + 1) * (c i 0 * c i (n + 1)))
      Filter.atTop (nhds (((n : ℝ) + 1) * (a 0 * a (n + 1)))) :=
    ((hlim 0).mul (hlim (n + 1))).const_mul _
  have hR : Filter.Tendsto (fun i => c i 1 * c i n) Filter.atTop (nhds (a 1 * a n)) :=
    (hlim 1).mul (hlim n)
  exact le_of_tendsto_of_tendsto' hL hR fun i => hc i n

/-- **The bridge to the infinite case.**  A symbol that is a coefficientwise limit of finite
Pólya-frequency polynomials satisfies `NewtonRatio`, hence `factorial_mul_le_of_newtonRatio` and
`tsum_mul_pow_le_exp_of_newtonRatio`.  The approximants are a hypothesis: a truncation of a
Pólya-frequency sequence need not be a Pólya-frequency sequence, so they have to be produced
rather than cut out, and the statement is exactly as strong as what supplies them. -/
theorem newtonRatio_of_tendsto_isFinitePFPoly {P : ℕ → Polynomial ℝ} {a : ℕ → ℝ}
    (hP : ∀ i, IsFinitePFPoly (P i))
    (hlim : ∀ k, Filter.Tendsto (fun i => (P i).coeff k) Filter.atTop (nhds (a k))) :
    NewtonRatio a :=
  newtonRatio_of_tendsto (fun i => newtonRatio_coeff_of_isFinitePFPoly (hP i)) hlim

/-! ### Axiom guards -/

section AxiomCheck

/-- info: 'EdreiClass.padeBeta_zero_one_sub_one_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms padeBeta_zero_one_sub_one_zero

/-- info: 'EdreiClass.padeBeta_one_zero_le_zero_one_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms padeBeta_one_zero_le_zero_one_iff

/-- info: 'EdreiClass.newtonRatio_of_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms newtonRatio_of_step

/-- info: 'EdreiClass.padeBeta_step_iff_hexagon' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms padeBeta_step_iff_hexagon

/-- info: 'EdreiClass.padeBeta_invCoeff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms padeBeta_invCoeff

/-- info: 'EdreiClass.RatioBound.convCoeff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms RatioBound.convCoeff

/-- info: 'EdreiClass.newtonRatio_convCoeff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms newtonRatio_convCoeff

/-- info: 'EdreiClass.newtonRatio_coeff_of_isFinitePFPoly' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms newtonRatio_coeff_of_isFinitePFPoly

/-- info: 'EdreiClass.newtonRatio_exp_mul_of_isFinitePFPoly' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms newtonRatio_exp_mul_of_isFinitePFPoly

/-- info: 'EdreiClass.newtonRatio_of_tendsto_isFinitePFPoly' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms newtonRatio_of_tendsto_isFinitePFPoly

end AxiomCheck

end EdreiClass
