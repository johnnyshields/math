/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
-/
import EdreiClass.PadeTable
import EdreiClass.SchoenbergSumPole

/-!
# The reflected reciprocal as a function, and what its radius says about the zeros of `f`

`PadeTable` runs Edrei's construction on the coefficient sequence of `1/f(-z)`
(`HasPropertyP.recip`) and reads off its multipliers `βⱼ'`.  Everything proved there is about the
*sequence*: nonnegativity, summability, and the bound `∑ βⱼ' ≤ a₁/a₀`.  This file supplies the one
analytic fact that turns the leading multiplier into a statement about `f` itself.

The radius bridge already identifies `β₀'` with the reciprocal of the radius of convergence of
`∑ (1/f(-z))_k z^k`.  What is added here is that this series really does invert `f(-z)`: inside its
disc of convergence its sum times `f(-z)` is `1`.  A zero of `f` therefore cannot sit inside that
disc, which is `one_le_norm_mul_reflMultiplier_zero` --- the leading multiplier bounds every zero
of `f` away from the origin, and when it vanishes `f` has no zeros at all.

The identity `f = e^{γz}∏(1 + αⱼ z)` is not proved here.  What is proved is the containment that
identity would refine: the closed disc of radius `1/β₀'` is zero-free, so `β₀'` is at least the
reciprocal of the smallest zero modulus.  Locating the zero *on the ray* needs Pringsheim's theorem,
which Mathlib does not carry.

Sorry-free.
-/

open Filter Metric Set
open scoped Topology NNReal ENNReal

namespace EdreiClass

variable {a : ℕ → ℝ}

/-! ### The reflected symbol and its reciprocal -/

/-- The coefficients of `f(-z)`. -/
def reflCoeff (a : ℕ → ℝ) (k : ℕ) : ℝ := (-1) ^ k * a k

/-- The coefficients of `1/f(-z)`: the sequence Edrei's construction is run on. -/
noncomputable def reflInvCoeff (a : ℕ → ℝ) (k : ℕ) : ℝ := (-1) ^ k * invCoeff a k

/-- The multipliers Edrei's construction produces for `1/f(-z)`. -/
noncomputable def reflMultiplier (a : ℕ → ℝ) (j : ℕ) : ℝ := padeBetaLimit (reflInvCoeff a) j

/-- Property (P) passes to the reflected reciprocal; this is `HasPropertyP.recip` in the present
notation. -/
theorem HasPropertyP.reflInv (h : HasPropertyP a) : HasPropertyP (reflInvCoeff a) := h.recip

/-- The two sequences are convolution inverses: the alternating signs cancel against each other. -/
theorem convCoeff_reflCoeff_reflInvCoeff (ha0 : a 0 ≠ 0) (n : ℕ) :
    Shields.convCoeff (reflCoeff a) (reflInvCoeff a) n = if n = 0 then 1 else 0 := by
  have key : Shields.convCoeff (reflCoeff a) (reflInvCoeff a) n
      = (-1 : ℝ) ^ n * Shields.convCoeff a (invCoeff a) n := by
    rw [Shields.convCoeff, Shields.convCoeff, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [Finset.mem_range] at hm
    have hmn : m ≤ n := by omega
    have hsplit : (-1 : ℝ) ^ n = (-1 : ℝ) ^ (n - m) * (-1 : ℝ) ^ m := by
      rw [← pow_add, Nat.sub_add_cancel hmn]
    rw [reflCoeff, reflInvCoeff, hsplit]
    ring
  rw [key, convCoeff_invCoeff_of_ne_zero ha0 n]
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · simp [hn]

/-! ### Absolute convergence from the leading multiplier

Property (P) makes every coefficient positive, so the norm of the `k`-th term of the complex series
is the `k`-th term of the real series at `‖z‖`, and `HasPropertyP.summable_of_abs_mul_lt` applies
verbatim.
-/

/-- Inside the disc of radius `1/β₀` the complex series converges absolutely. -/
theorem HasPropertyP.summable_norm_ofReal_mul_pow (h : HasPropertyP a) {z : ℂ}
    (hz : ‖z‖ * padeBetaLimit a 0 < 1) :
    Summable fun k => ‖((a k : ℝ) : ℂ) * z ^ k‖ := by
  refine (h.summable_of_abs_mul_lt (x := ‖z‖) ?_).congr fun k => ?_
  · rwa [abs_of_nonneg (norm_nonneg z)]
  · rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (h.coeff_pos k)]

/-- The same for the reflected symbol, whose coefficients differ only in sign. -/
theorem HasPropertyP.summable_norm_reflCoeff (h : HasPropertyP a) {z : ℂ}
    (hz : ‖z‖ * padeBetaLimit a 0 < 1) :
    Summable fun k => ‖((reflCoeff a k : ℝ) : ℂ) * z ^ k‖ := by
  refine (h.summable_norm_ofReal_mul_pow hz).congr fun k => ?_
  have hnorm : ‖((a k : ℝ) : ℂ)‖ = ‖((reflCoeff a k : ℝ) : ℂ)‖ := by
    rw [reflCoeff, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  rw [norm_mul, norm_mul, hnorm]

/-! ### The Cauchy product -/

/-- `convCoeff` as a sum over the antidiagonal. -/
theorem convCoeff_eq_sum_antidiagonal (b g : ℕ → ℝ) (n : ℕ) :
    Shields.convCoeff b g n = ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, b p.1 * g p.2 := by
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Shields.convCoeff]
  refine Eq.trans ?_ (Finset.sum_range_reflect (fun m => b m * g (n - m)) (n + 1))
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [Finset.mem_range] at hm
  simp only [Nat.add_sub_cancel]
  congr 2
  omega

/-- **The product of two absolutely convergent power series is the series of the convolution.** -/
theorem tsum_mul_tsum_eq_tsum_convCoeff {b g : ℕ → ℝ} {z : ℂ}
    (hb : Summable fun k => ‖((b k : ℝ) : ℂ) * z ^ k‖)
    (hg : Summable fun k => ‖((g k : ℝ) : ℂ) * z ^ k‖) :
    (∑' k, ((b k : ℝ) : ℂ) * z ^ k) * (∑' k, ((g k : ℝ) : ℂ) * z ^ k)
      = ∑' n, ((Shields.convCoeff b g n : ℝ) : ℂ) * z ^ n := by
  rw [tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hb hg]
  refine tsum_congr fun n => ?_
  rw [convCoeff_eq_sum_antidiagonal, Complex.ofReal_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
  rw [← hp, pow_add, Complex.ofReal_mul]
  ring

/-! ### The reflected reciprocal inverts `f(-z)`

Both series converge absolutely on the smaller of the two discs, so their Cauchy product is the
series of their convolution, which is `δ₀`.  With `f` entire the first disc is the whole plane, so
the constraint is the reciprocal's own radius `1/β₀'`.
-/

/-- **The product of the two series is `1`.** -/
theorem HasPropertyP.tsum_reflCoeff_mul_tsum_reflInvCoeff (h : HasPropertyP a)
    (hent : padeBetaLimit a 0 = 0) {z : ℂ} (hz : ‖z‖ * reflMultiplier a 0 < 1) :
    (∑' k, ((reflCoeff a k : ℝ) : ℂ) * z ^ k) * (∑' k, ((reflInvCoeff a k : ℝ) : ℂ) * z ^ k)
      = 1 := by
  have hb : Summable fun k => ‖((reflCoeff a k : ℝ) : ℂ) * z ^ k‖ :=
    h.summable_norm_reflCoeff (by rw [hent, mul_zero]; norm_num)
  have hg : Summable fun k => ‖((reflInvCoeff a k : ℝ) : ℂ) * z ^ k‖ :=
    h.reflInv.summable_norm_ofReal_mul_pow hz
  rw [tsum_mul_tsum_eq_tsum_convCoeff hb hg]
  have hconv : ∀ n, ((Shields.convCoeff (reflCoeff a) (reflInvCoeff a) n : ℝ) : ℂ) * z ^ n
      = if n = 0 then (1 : ℂ) else 0 := by
    intro n
    rw [convCoeff_reflCoeff_reflInvCoeff (ne_of_gt (h.coeff_pos 0)) n]
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · simp [hn]
  rw [tsum_congr hconv]
  simp

/-- Reflecting the argument turns the reflected coefficients back into the original ones. -/
theorem reflCoeff_mul_neg_pow (a : ℕ → ℝ) (w : ℂ) (k : ℕ) :
    ((reflCoeff a k : ℝ) : ℂ) * (-w) ^ k = ((a k : ℝ) : ℂ) * w ^ k := by
  have hcast : ((reflCoeff a k : ℝ) : ℂ) = ((-1 : ℂ)) ^ k * ((a k : ℝ) : ℂ) := by
    simp [reflCoeff]
  have hneg : (-w : ℂ) ^ k = ((-1 : ℂ)) ^ k * w ^ k := neg_pow w k
  have hsq : ((-1 : ℂ)) ^ k * ((-1 : ℂ)) ^ k = 1 := by rw [← mul_pow]; norm_num
  rw [hcast, hneg]
  calc ((-1 : ℂ)) ^ k * ((a k : ℝ) : ℂ) * (((-1 : ℂ)) ^ k * w ^ k)
      = (((-1 : ℂ)) ^ k * ((-1 : ℂ)) ^ k) * (((a k : ℝ) : ℂ) * w ^ k) := by ring
    _ = ((a k : ℝ) : ℂ) * w ^ k := by rw [hsq, one_mul]

/-! ### The zero-free disc

Nothing about the ray is used, and nothing about the ray is concluded: the statement is that the
open disc of radius `1/β₀'` contains no zero of `f`, wherever in the plane the zeros lie.
-/

/-- **The leading multiplier of the reflected reciprocal bounds every zero of `f` away from the
origin.**  If `f w = 0` then `‖w‖ β₀' ≥ 1`. -/
theorem HasPropertyP.one_le_norm_mul_reflMultiplier_zero (h : HasPropertyP a)
    (hent : padeBetaLimit a 0 = 0) {f : ℂ → ℂ}
    (hf : ∀ z : ℂ, HasSum (fun k => ((a k : ℝ) : ℂ) * z ^ k) (f z))
    {w : ℂ} (hw : f w = 0) :
    1 ≤ ‖w‖ * reflMultiplier a 0 := by
  by_contra hcon
  rw [not_le] at hcon
  have hkey := h.tsum_reflCoeff_mul_tsum_reflInvCoeff hent (z := -w) (by rwa [norm_neg])
  have hsumw : HasSum (fun k => ((reflCoeff a k : ℝ) : ℂ) * (-w) ^ k) (f w) := by
    simpa only [reflCoeff_mul_neg_pow] using hf w
  rw [hsumw.tsum_eq, hw, zero_mul] at hkey
  exact zero_ne_one hkey

/-- **A vanishing leading multiplier means `f` has no zeros at all.**  The reflected reciprocal is
then entire, and a zero of `f` would be a singularity of it. -/
theorem HasPropertyP.ne_zero_of_reflMultiplier_zero_eq_zero (h : HasPropertyP a)
    (hent : padeBetaLimit a 0 = 0) (h0 : reflMultiplier a 0 = 0) {f : ℂ → ℂ}
    (hf : ∀ z : ℂ, HasSum (fun k => ((a k : ℝ) : ℂ) * z ^ k) (f z)) (w : ℂ) : f w ≠ 0 := by
  intro hw
  have hcon := h.one_le_norm_mul_reflMultiplier_zero hent hf hw
  rw [h0, mul_zero] at hcon
  norm_num at hcon

/-- The same bound in the zero's own coordinate: every zero has modulus at least `1/β₀'`. -/
theorem HasPropertyP.inv_reflMultiplier_zero_le_norm (h : HasPropertyP a)
    (hent : padeBetaLimit a 0 = 0) (hpos : 0 < reflMultiplier a 0) {f : ℂ → ℂ}
    (hf : ∀ z : ℂ, HasSum (fun k => ((a k : ℝ) : ℂ) * z ^ k) (f z))
    {w : ℂ} (hw : f w = 0) : (reflMultiplier a 0)⁻¹ ≤ ‖w‖ := by
  have h1 := h.one_le_norm_mul_reflMultiplier_zero hent hf hw
  have h2 : (reflMultiplier a 0)⁻¹ * 1 ≤ (reflMultiplier a 0)⁻¹ * (‖w‖ * reflMultiplier a 0) :=
    mul_le_mul_of_nonneg_left h1 (le_of_lt (inv_pos.2 hpos))
  rwa [mul_one, show (reflMultiplier a 0)⁻¹ * (‖w‖ * reflMultiplier a 0) = ‖w‖ by
    field_simp] at h2


/-! ### Pringsheim's theorem

A power series with nonnegative coefficients and finite radius of convergence `R` has a singularity
at the point `R` of its circle of convergence: on the positive real axis is where the obstruction
always sits.  Mathlib does not carry this at the pinned revision, so it is built here.

The proof is the classical one.  Expand at a real interior point `c ∈ (0, R)`.  The Taylor
coefficients there are `b_m = ∑_n g_n \binom{n}{m} c^{n-m}`, nonnegative because the `g_n` are, and
the double family `g_n \binom{n}{m} c^{n-m} x^m` on `ℕ × ℕ` sums both ways: fibered over the first
index it is `∑_n g_n (c + x)^n`, fibered over the second it is `∑_m b_m x^m`.  If the function
continues analytically past `R` then the expansion at `c` has radius exceeding `R - c`, so
`∑_m b_m ρ^m` converges for some `ρ > R - c`, and running the rearrangement backwards makes
`∑_n g_n (c + ρ)^n` converge with `c + ρ > R`, which the radius forbids.

Both fiberings are `HasSum.prod_fiberwise`; the summability of the double family in each direction
is `summable_prod_of_nonneg`, which is where nonnegativity of the coefficients is spent. -/

/-- The `m`-th Taylor coefficient at `c` of the series with coefficients `g`, written as a series in
the `g` themselves. -/
noncomputable def shiftCoeff (g : ℕ → ℝ) (c : ℝ) (m : ℕ) : ℝ :=
  ∑' n, g n * (n.choose m : ℝ) * c ^ (n - m)

/-- The double family on `ℕ × ℕ` whose two fiberings are the two sides of the rearrangement.  The
`n - m` is truncated subtraction, which is harmless: `n.choose m = 0` whenever `m > n`. -/
noncomputable def pringTerm (g : ℕ → ℝ) (c x : ℝ) (p : ℕ × ℕ) : ℝ :=
  g p.1 * (p.1.choose p.2 : ℝ) * c ^ (p.1 - p.2) * x ^ p.2

/-- The same family with a complex second variable. -/
noncomputable def pringTermC (g : ℕ → ℝ) (c : ℝ) (w : ℂ) (p : ℕ × ℕ) : ℂ :=
  ((g p.1 : ℝ) : ℂ) * (p.1.choose p.2 : ℂ) * ((c : ℝ) : ℂ) ^ (p.1 - p.2) * w ^ p.2

theorem pringTerm_nonneg {g : ℕ → ℝ} (hg : ∀ k, 0 ≤ g k) {c x : ℝ} (hc : 0 ≤ c) (hx : 0 ≤ x)
    (p : ℕ × ℕ) : 0 ≤ pringTerm g c x p := by
  have h1 : (0 : ℝ) ≤ g p.1 := hg p.1
  have h2 : (0 : ℝ) ≤ (p.1.choose p.2 : ℝ) := Nat.cast_nonneg _
  have h3 : (0 : ℝ) ≤ c ^ (p.1 - p.2) := pow_nonneg hc _
  have h4 : (0 : ℝ) ≤ x ^ p.2 := pow_nonneg hx _
  exact mul_nonneg (mul_nonneg (mul_nonneg h1 h2) h3) h4

theorem shiftCoeff_nonneg {g : ℕ → ℝ} (hg : ∀ k, 0 ≤ g k) {c : ℝ} (hc : 0 ≤ c) (m : ℕ) :
    0 ≤ shiftCoeff g c m := by
  refine tsum_nonneg fun n => ?_
  exact mul_nonneg (mul_nonneg (hg n) (Nat.cast_nonneg _)) (pow_nonneg hc _)

/-- Fibering over the first index: the binomial theorem, since only `m ≤ n` contributes. -/
theorem hasSum_pringTerm_fst (g : ℕ → ℝ) (c x : ℝ) (n : ℕ) :
    HasSum (fun m => pringTerm g c x (n, m)) (g n * (c + x) ^ n) := by
  have hzero : ∀ m ∉ Finset.range (n + 1), pringTerm g c x (n, m) = 0 := by
    intro m hm
    have hlt : n < m := by
      by_contra hle
      exact hm (Finset.mem_range.mpr (Nat.lt_succ_of_le (not_lt.mp hle)))
    simp [pringTerm, Nat.choose_eq_zero_of_lt hlt]
  have hval : ∑ m ∈ Finset.range (n + 1), pringTerm g c x (n, m) = g n * (c + x) ^ n := by
    rw [add_comm c x, add_pow, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    simp only [pringTerm]
    ring
  rw [← hval]
  exact hasSum_sum_of_ne_finset_zero hzero

/-- The complex form of the same fibering. -/
theorem hasSum_pringTermC_fst (g : ℕ → ℝ) (c : ℝ) (w : ℂ) (n : ℕ) :
    HasSum (fun m => pringTermC g c w (n, m)) (((g n : ℝ) : ℂ) * ((c : ℝ) + w) ^ n) := by
  have hzero : ∀ m ∉ Finset.range (n + 1), pringTermC g c w (n, m) = 0 := by
    intro m hm
    have hlt : n < m := by
      by_contra hle
      exact hm (Finset.mem_range.mpr (Nat.lt_succ_of_le (not_lt.mp hle)))
    simp [pringTermC, Nat.choose_eq_zero_of_lt hlt]
  have hval : ∑ m ∈ Finset.range (n + 1), pringTermC g c w (n, m)
      = ((g n : ℝ) : ℂ) * (((c : ℝ) : ℂ) + w) ^ n := by
    rw [add_comm ((c : ℝ) : ℂ) w, add_pow, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    simp only [pringTermC]
    ring
  rw [← hval]
  exact hasSum_sum_of_ne_finset_zero hzero

theorem norm_pringTermC {g : ℕ → ℝ} (hg : ∀ k, 0 ≤ g k) {c : ℝ} (hc : 0 ≤ c) (w : ℂ)
    (p : ℕ × ℕ) : ‖pringTermC g c w p‖ = pringTerm g c ‖w‖ p := by
  simp only [pringTermC, pringTerm, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
    Complex.norm_natCast, abs_of_nonneg (hg p.1), abs_of_nonneg hc]

/-- Summability of the double family, from summability of the first fibering's sums. -/
theorem summable_pringTerm {g : ℕ → ℝ} (hg : ∀ k, 0 ≤ g k) {c x : ℝ} (hc : 0 ≤ c) (hx : 0 ≤ x)
    (hs : Summable fun k => g k * (c + x) ^ k) : Summable (pringTerm g c x) := by
  rw [summable_prod_of_nonneg fun p => pringTerm_nonneg hg hc hx p]
  refine ⟨fun n => (hasSum_pringTerm_fst g c x n).summable, ?_⟩
  exact hs.congr fun n => ((hasSum_pringTerm_fst g c x n).tsum_eq).symm

/-- Fibering over the second index computes the shifted coefficients; no summability is needed,
since the factor `x^m` comes out of the sum unconditionally. -/
theorem tsum_pringTerm_snd (g : ℕ → ℝ) (c x : ℝ) (m : ℕ) :
    ∑' n, pringTerm g c x (n, m) = shiftCoeff g c m * x ^ m := by
  simp only [pringTerm, shiftCoeff]
  exact tsum_mul_right

/-- Each shifted coefficient's own defining series converges, inside the radius. -/
theorem summable_shiftCoeff_series {g : ℕ → ℝ} (hg : ∀ k, 0 ≤ g k) {c x : ℝ} (hc : 0 ≤ c)
    (hx : 0 < x) (hs : Summable fun k => g k * (c + x) ^ k) (m : ℕ) :
    Summable fun n => g n * (n.choose m : ℝ) * c ^ (n - m) := by
  have hsum := summable_pringTerm hg hc hx.le hs
  have h1 : Summable fun n => pringTerm g c x (n, m) := by
    simpa using hsum.prod_symm.prod_factor m
  have hxne : (x : ℝ) ^ m ≠ 0 := pow_ne_zero _ (ne_of_gt hx)
  refine (h1.mul_right (x ^ m)⁻¹).congr fun n => ?_
  simp only [pringTerm]
  field_simp

/-- **The forward rearrangement, real form.** -/
theorem summable_shiftCoeff_mul_pow {g : ℕ → ℝ} (hg : ∀ k, 0 ≤ g k) {c x : ℝ} (hc : 0 ≤ c)
    (hx : 0 ≤ x) (hs : Summable fun k => g k * (c + x) ^ k) :
    Summable fun m => shiftCoeff g c m * x ^ m := by
  have hsum := summable_pringTerm hg hc hx hs
  have hswap : Summable fun p : ℕ × ℕ => pringTerm g c x p.swap := hsum.prod_symm
  rw [summable_prod_of_nonneg fun p => pringTerm_nonneg hg hc hx p.swap] at hswap
  refine hswap.2.congr fun m => ?_
  simpa using tsum_pringTerm_snd g c x m

/-- The second fibering, complex form. -/
theorem hasSum_pringTermC_snd {g : ℕ → ℝ} {c : ℝ} (w : ℂ) (m : ℕ)
    (hfib : Summable fun n => g n * (n.choose m : ℝ) * c ^ (n - m)) :
    HasSum (fun n => pringTermC g c w (n, m)) (((shiftCoeff g c m : ℝ) : ℂ) * w ^ m) := by
  have hR : HasSum (fun n => g n * (n.choose m : ℝ) * c ^ (n - m)) (shiftCoeff g c m) := hfib.hasSum
  have hC : HasSum (fun n => ((g n * (n.choose m : ℝ) * c ^ (n - m) : ℝ) : ℂ))
      ((shiftCoeff g c m : ℝ) : ℂ) := Complex.hasSum_ofReal.mpr hR
  have hfun : (fun n => pringTermC g c w (n, m))
      = fun n => ((g n * (n.choose m : ℝ) * c ^ (n - m) : ℝ) : ℂ) * w ^ m := by
    funext n
    simp only [pringTermC]
    push_cast
    ring
  rw [hfun]
  exact hC.mul_right (w ^ m)

/-- **The forward rearrangement, complex form.**  A power series with nonnegative coefficients,
summed at a complex point `c + w` with `c` real and `c + ‖w‖` inside the radius, is the shifted
series in `w`. -/
theorem hasSum_shiftCoeff_mul_pow {g : ℕ → ℝ} (hg : ∀ k, 0 ≤ g k) {c : ℝ} (hc : 0 ≤ c)
    (hfib : ∀ m, Summable fun n => g n * (n.choose m : ℝ) * c ^ (n - m)) {w : ℂ}
    (hs : Summable fun k => g k * (c + ‖w‖) ^ k) {S : ℂ}
    (hS : HasSum (fun k => ((g k : ℝ) : ℂ) * (((c : ℝ) : ℂ) + w) ^ k) S) :
    HasSum (fun m => ((shiftCoeff g c m : ℝ) : ℂ) * w ^ m) S := by
  have hnorm : ∀ p, ‖pringTermC g c w p‖ = pringTerm g c ‖w‖ p := norm_pringTermC hg hc w
  have hsumR : Summable (pringTerm g c ‖w‖) := summable_pringTerm hg hc (norm_nonneg w) hs
  have hsumC : Summable (pringTermC g c w) :=
    Summable.of_norm (hsumR.congr fun p => (hnorm p).symm)
  have hTs : HasSum (pringTermC g c w) (∑' p, pringTermC g c w p) := hsumC.hasSum
  have h1 : HasSum (fun n => ((g n : ℝ) : ℂ) * (((c : ℝ) : ℂ) + w) ^ n)
      (∑' p, pringTermC g c w p) :=
    hTs.prod_fiberwise fun n => hasSum_pringTermC_fst g c w n
  have hST : S = ∑' p, pringTermC g c w p := hS.unique h1
  have hswap : HasSum (fun p : ℕ × ℕ => pringTermC g c w p.swap)
      (∑' p, pringTermC g c w p) := by
    have := ((Equiv.prodComm ℕ ℕ).hasSum_iff (f := pringTermC g c w)).mpr hTs
    simpa [Function.comp_def] using this
  rw [hST]
  exact hswap.prod_fiberwise fun m => hasSum_pringTermC_snd w m (hfib m)

/-- **The backward rearrangement.**  Convergence of the shifted series at `x` forces convergence of
the original at `c + x`.  This is the direction that makes Pringsheim's conclusion bite. -/
theorem summable_of_summable_shiftCoeff {g : ℕ → ℝ} (hg : ∀ k, 0 ≤ g k) {c x : ℝ} (hc : 0 ≤ c)
    (hx : 0 ≤ x) (hfib : ∀ m, Summable fun n => g n * (n.choose m : ℝ) * c ^ (n - m))
    (hb : Summable fun m => shiftCoeff g c m * x ^ m) :
    Summable fun k => g k * (c + x) ^ k := by
  have hq : Summable fun p : ℕ × ℕ => pringTerm g c x p.swap := by
    rw [summable_prod_of_nonneg fun p => pringTerm_nonneg hg hc hx p.swap]
    refine ⟨fun m => ?_, ?_⟩
    · simpa [pringTerm] using (hfib m).mul_right (x ^ m)
    · exact hb.congr fun m => by simpa using (tsum_pringTerm_snd g c x m).symm
  have hsum : Summable (pringTerm g c x) := by simpa using hq.prod_symm
  rw [summable_prod_of_nonneg fun p => pringTerm_nonneg hg hc hx p] at hsum
  exact hsum.2.congr fun n => (hasSum_pringTerm_fst g c x n).tsum_eq

/-- **Pringsheim's theorem**, in the contrapositive form the application needs: a power series with
nonnegative coefficients whose sum continues analytically over a closed disc centered at a real
`c ∈ (0, R)` and reaching past `R` converges somewhere beyond `R`.

Mathlib carries every ingredient --- `summable_prod_of_nonneg`, `add_pow`,
`DifferentiableOn.hasFPowerSeriesOnBall`, `HasFPowerSeriesAt.eq_formalMultilinearSeries` --- but not
this conclusion. -/
theorem exists_summable_of_differentiableOn {g : ℕ → ℝ} (hg : ∀ k, 0 ≤ g k) {R : ℝ}
    (hgs : ∀ x : ℝ, 0 ≤ x → x < R → Summable fun k => g k * x ^ k) {G : ℂ → ℂ}
    (hGs : ∀ z : ℂ, ‖z‖ < R → HasSum (fun k => ((g k : ℝ) : ℂ) * z ^ k) (G z))
    {c : ℝ} (hc : 0 < c) (hcR : c < R) {r : ℝ} (hr : R - c < r)
    (hdiff : DifferentiableOn ℂ G (Metric.closedBall ((c : ℝ) : ℂ) r)) :
    ∃ x : ℝ, R < x ∧ Summable fun k => g k * x ^ k := by
  have hRc : 0 < R - c := sub_pos.mpr hcR
  set rho0 : ℝ := (R - c) / 2 with hrho0def
  have hrho0 : 0 < rho0 := by rw [hrho0def]; linarith
  have hcrho0 : c + rho0 < R := by rw [hrho0def]; linarith
  have hs0 : Summable fun k => g k * (c + rho0) ^ k := hgs _ (by linarith) hcrho0
  have hfib : ∀ m, Summable fun n => g n * (n.choose m : ℝ) * c ^ (n - m) :=
    fun m => summable_shiftCoeff_series hg hc.le hrho0 hs0 m
  set b : ℕ → ℂ := fun m => ((shiftCoeff g c m : ℝ) : ℂ) with hbdef
  set p : FormalMultilinearSeries ℂ ℂ ℂ := FormalMultilinearSeries.ofScalars ℂ b with hpdef
  have happ : ∀ (y : ℂ) (n : ℕ), p n (fun _ => y) = b n * y ^ n := by
    intro y n
    rw [hpdef, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul]
  have hbnorm : ∀ m, ‖b m‖ = shiftCoeff g c m := by
    intro m
    rw [hbdef]
    simp [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (shiftCoeff_nonneg hg hc.le m)]
  -- the shifted series converges on `[0, ρ₀]`, which bounds the radius below
  set n0 : ℝ≥0 := ⟨rho0, hrho0.le⟩ with hn0def
  have hrad : (n0 : ℝ≥0∞) ≤ p.radius := by
    refine p.le_radius_of_summable_norm ?_
    refine (summable_shiftCoeff_mul_pow hg hc.le hrho0.le hs0).congr fun m => ?_
    rw [hpdef, FormalMultilinearSeries.ofScalars_norm, hbnorm]
    rfl
  -- and it is the expansion of `G` at `c`
  have hexp : ∀ y : ℂ, ‖y‖ < rho0 → HasSum (fun m => b m * y ^ m) (G (((c : ℝ) : ℂ) + y)) := by
    intro y hy
    have hlt : c + ‖y‖ < R := by linarith
    have hsy : Summable fun k => g k * (c + ‖y‖) ^ k := hgs _ (by positivity) hlt
    have hnz : ‖((c : ℝ) : ℂ) + y‖ < R := by
      refine lt_of_le_of_lt (norm_add_le _ _) ?_
      have : ‖((c : ℝ) : ℂ)‖ = c := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc]
      rw [this]
      exact hlt
    exact hasSum_shiftCoeff_mul_pow hg hc.le hfib hsy (hGs _ hnz)
  have hFP : HasFPowerSeriesOnBall G p ((c : ℝ) : ℂ) (ENNReal.ofReal rho0) := by
    refine ⟨?_, ?_, ?_⟩
    · rwa [← ENNReal.ofReal_coe_nnreal] at hrad
    · rwa [ENNReal.ofReal_pos]
    · intro y hy
      rw [mem_eball_zero_iff] at hy
      have hy' : ‖y‖ < rho0 := by
        have := hy
        rwa [← ofReal_norm, ENNReal.ofReal_lt_ofReal_iff hrho0] at this
      simpa only [happ] using hexp y hy'
  have hFPat : HasFPowerSeriesAt G p ((c : ℝ) : ℂ) := ⟨_, hFP⟩
  -- the Cauchy series on the larger disc must be the same series
  have hr0 : 0 < r := lt_trans hRc hr
  set rn : ℝ≥0 := ⟨r, hr0.le⟩ with hrndef
  have hrn0 : 0 < rn := by rw [← NNReal.coe_pos]; exact hr0
  have hcauchy : HasFPowerSeriesOnBall G (cauchyPowerSeries G ((c : ℝ) : ℂ) rn)
      ((c : ℝ) : ℂ) rn := hdiff.hasFPowerSeriesOnBall hrn0
  have heq : cauchyPowerSeries G ((c : ℝ) : ℂ) rn = p :=
    hcauchy.hasFPowerSeriesAt.eq_formalMultilinearSeries hFPat
  have hrle : (rn : ℝ≥0∞) ≤ p.radius := by
    have := hcauchy.r_le
    rwa [heq] at this
  -- so the shifted series converges past `R - c`
  set rho : ℝ := ((R - c) + r) / 2 with hrhodef
  have hrho1 : R - c < rho := by rw [hrhodef]; linarith
  have hrho2 : rho < r := by rw [hrhodef]; linarith
  have hrho0' : 0 < rho := lt_trans hRc hrho1
  have hmem : ((rho : ℝ) : ℂ) ∈ Metric.eball (0 : ℂ) p.radius := by
    rw [mem_eball_zero_iff]
    have hnn : ‖((rho : ℝ) : ℂ)‖₊ < rn := by
      rw [← NNReal.coe_lt_coe, coe_nnnorm, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hrho0']
      exact hrho2
    calc ‖((rho : ℝ) : ℂ)‖ₑ = ((‖((rho : ℝ) : ℂ)‖₊ : ℝ≥0) : ℝ≥0∞) := rfl
      _ < ((rn : ℝ≥0) : ℝ≥0∞) := by exact_mod_cast hnn
      _ ≤ p.radius := hrle
  have hsumb : Summable fun m => shiftCoeff g c m * rho ^ m := by
    refine (p.summable_norm_apply hmem).congr fun m => ?_
    rw [happ, norm_mul, norm_pow, hbnorm, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hrho0']
  refine ⟨c + rho, by linarith, ?_⟩
  exact summable_of_summable_shiftCoeff hg hc.le hrho0'.le hfib hsumb

/-! ### The nearest zero lies on the negative real ray

The zero-free disc above says every zero has modulus at least `1/β₀'`; Pringsheim's theorem says
that on the circle of that radius the point `-1/β₀'` is a zero.  The mechanism is that the
reciprocal `1/f(-z)` is the power series with coefficients `reflInvCoeff a`, and property (P) makes
those coefficients *strictly positive* --- which is exactly the hypothesis Pringsheim consumes.  A
zero of `f` anywhere else on the circle is not excluded; what is proved is that the ray point is
always one of them.
-/

/-- **The reflected reciprocal series sums to `1/f(-z)`.**  Both series converge on the disc, their
Cauchy product is `1`, and the product's factors are therefore units. -/
theorem HasPropertyP.hasSum_reflInvCoeff (h : HasPropertyP a) (hent : padeBetaLimit a 0 = 0)
    {f : ℂ → ℂ} (hf : ∀ z : ℂ, HasSum (fun k => ((a k : ℝ) : ℂ) * z ^ k) (f z))
    {z : ℂ} (hz : ‖z‖ * reflMultiplier a 0 < 1) :
    HasSum (fun k => ((reflInvCoeff a k : ℝ) : ℂ) * z ^ k) (f (-z))⁻¹ := by
  have hg : Summable fun k => ((reflInvCoeff a k : ℝ) : ℂ) * z ^ k :=
    Summable.of_norm (h.reflInv.summable_norm_ofReal_mul_pow hz)
  have hfz : HasSum (fun k => ((reflCoeff a k : ℝ) : ℂ) * z ^ k) (f (-z)) := by
    have hfun : (fun k => ((reflCoeff a k : ℝ) : ℂ) * z ^ k)
        = fun k => ((a k : ℝ) : ℂ) * (-z) ^ k := by
      funext k
      have hk := reflCoeff_mul_neg_pow a (-z) k
      rwa [neg_neg] at hk
    rw [hfun]
    exact hf (-z)
  have hkey := h.tsum_reflCoeff_mul_tsum_reflInvCoeff hent hz
  rw [hfz.tsum_eq] at hkey
  have hne : f (-z) ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hkey
    exact zero_ne_one hkey
  have hval : ∑' k, ((reflInvCoeff a k : ℝ) : ℂ) * z ^ k = (f (-z))⁻¹ := by
    have h2 : (f (-z))⁻¹ * (f (-z) * ∑' k, ((reflInvCoeff a k : ℝ) : ℂ) * z ^ k)
        = (f (-z))⁻¹ * 1 := by rw [hkey]
    rwa [← mul_assoc, inv_mul_cancel₀ hne, one_mul, mul_one] at h2
  rw [← hval]
  exact hg.hasSum

/-- **An entire symbol with property (P) and a positive leading reciprocal multiplier vanishes at
`-1/β₀'`.**

`1/f(-z)` has strictly positive Taylor coefficients and radius of convergence exactly `1/β₀'`, so by
Pringsheim's theorem it is singular at the positive real point of that circle; the only way an
inverse of an entire function is singular is that the function vanishes there.  This is the first
statement in the tree locating a zero of `f`, rather than merely bounding one away from the
origin. -/
theorem HasPropertyP.eq_zero_neg_inv_reflMultiplier (h : HasPropertyP a)
    (hent : padeBetaLimit a 0 = 0) (hpos : 0 < reflMultiplier a 0) {f : ℂ → ℂ}
    (hfd : Differentiable ℂ f)
    (hf : ∀ z : ℂ, HasSum (fun k => ((a k : ℝ) : ℂ) * z ^ k) (f z)) :
    f (-(((reflMultiplier a 0)⁻¹ : ℝ) : ℂ)) = 0 := by
  set R : ℝ := (reflMultiplier a 0)⁻¹ with hRdef
  have hR : 0 < R := inv_pos.2 hpos
  have hRmul : R * reflMultiplier a 0 = 1 := inv_mul_cancel₀ (ne_of_gt hpos)
  have hcomp : Differentiable ℂ fun z : ℂ => f (-z) := by fun_prop
  by_contra hne0
  -- `f(-z)` is nonzero on a disc about `R`
  obtain ⟨eps, heps, hball⟩ :
      ∃ eps > 0, ∀ z : ℂ, ‖z - ((R : ℝ) : ℂ)‖ < eps → f (-z) ≠ 0 := by
    have hev := (hcomp.continuous.continuousAt (x := ((R : ℝ) : ℂ))).eventually_ne hne0
    rw [Metric.eventually_nhds_iff] at hev
    obtain ⟨eps, heps, hb⟩ := hev
    exact ⟨eps, heps, fun z hz => hb (by rwa [dist_eq_norm])⟩
  -- a closed disc centered at a real interior point, reaching past `R`
  set delta : ℝ := min (eps / 4) (R / 2) with hdeltadef
  have hd : 0 < delta := lt_min (by linarith) (by linarith)
  have hde : delta ≤ eps / 4 := min_le_left _ _
  have hdR : delta ≤ R / 2 := min_le_right _ _
  set c : ℝ := R - delta with hcdef
  have hc : 0 < c := by rw [hcdef]; linarith
  have hcR : c < R := by rw [hcdef]; linarith
  set rr : ℝ := 3 * delta / 2 with hrrdef
  have hrr : R - c < rr := by rw [hcdef, hrrdef]; linarith
  have hdisc : ∀ z : ℂ, z ∈ Metric.closedBall ((c : ℝ) : ℂ) rr → f (-z) ≠ 0 := by
    intro z hz
    rw [Metric.mem_closedBall, dist_eq_norm] at hz
    refine hball z ?_
    have hcr : ‖((c : ℝ) : ℂ) - ((R : ℝ) : ℂ)‖ = delta := by
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, hcdef,
        show R - delta - R = -delta by ring, abs_neg, abs_of_pos hd]
    have hsplit : z - ((R : ℝ) : ℂ) = (z - ((c : ℝ) : ℂ)) + (((c : ℝ) : ℂ) - ((R : ℝ) : ℂ)) := by
      ring
    have hle : ‖z - ((R : ℝ) : ℂ)‖ ≤ ‖z - ((c : ℝ) : ℂ)‖ + delta := by
      rw [hsplit]
      exact le_trans (norm_add_le _ _) (by rw [hcr])
    have : ‖z - ((R : ℝ) : ℂ)‖ ≤ rr + delta := by linarith
    rw [hrrdef] at this
    linarith
  have hdiffG : DifferentiableOn ℂ (fun z : ℂ => (f (-z))⁻¹)
      (Metric.closedBall ((c : ℝ) : ℂ) rr) :=
    fun z hz => (((hcomp z).inv (hdisc z hz))).differentiableWithinAt
  -- the two series hypotheses of Pringsheim
  have hgs : ∀ x : ℝ, 0 ≤ x → x < R → Summable fun k => reflInvCoeff a k * x ^ k := by
    intro x hx0 hxR
    refine h.reflInv.summable_of_abs_mul_lt ?_
    change |x| * reflMultiplier a 0 < 1
    rw [abs_of_nonneg hx0]
    have hlt := mul_lt_mul_of_pos_right hxR hpos
    rwa [hRmul] at hlt
  have hGs : ∀ z : ℂ, ‖z‖ < R →
      HasSum (fun k => ((reflInvCoeff a k : ℝ) : ℂ) * z ^ k) (f (-z))⁻¹ := by
    intro z hz
    refine h.hasSum_reflInvCoeff hent hf ?_
    have hlt := mul_lt_mul_of_pos_right hz hpos
    rwa [hRmul] at hlt
  obtain ⟨x, hxR, hxs⟩ := exists_summable_of_differentiableOn
    (g := reflInvCoeff a) (fun k => (h.reflInv.coeff_pos k).le) hgs hGs hc hcR hrr hdiffG
  refine h.reflInv.not_summable_of_one_lt (x := x) ?_ hxs
  change 1 < x * reflMultiplier a 0
  have hlt := mul_lt_mul_of_pos_right hxR hpos
  rwa [hRmul] at hlt

/-- The zero is on the closed negative real ray, in the form the multiplier-product bridge
consumes. -/
theorem HasPropertyP.exists_neg_real_zero (h : HasPropertyP a) (hent : padeBetaLimit a 0 = 0)
    (hpos : 0 < reflMultiplier a 0) {f : ℂ → ℂ} (hfd : Differentiable ℂ f)
    (hf : ∀ z : ℂ, HasSum (fun k => ((a k : ℝ) : ℂ) * z ^ k) (f z)) :
    ∃ t : ℝ, 0 < t ∧ f ((-t : ℝ) : ℂ) = 0 := by
  refine ⟨(reflMultiplier a 0)⁻¹, inv_pos.2 hpos, ?_⟩
  rw [Complex.ofReal_neg]
  exact h.eq_zero_neg_inv_reflMultiplier hent hpos hfd hf

/-- **The ray point is a zero of least modulus.**  Combining the zero-free disc with the ray zero:
the disc `‖z‖ < 1/β₀'` is empty of zeros and `-1/β₀'` sits on its boundary, so the smallest modulus
at which `f` vanishes is attained on the negative real axis.  Other zeros of the same modulus are
not excluded. -/
theorem HasPropertyP.norm_le_of_zero_of_eq_zero_neg_inv (h : HasPropertyP a)
    (hent : padeBetaLimit a 0 = 0) (hpos : 0 < reflMultiplier a 0) {f : ℂ → ℂ}
    (hfd : Differentiable ℂ f)
    (hf : ∀ z : ℂ, HasSum (fun k => ((a k : ℝ) : ℂ) * z ^ k) (f z)) :
    f (-(((reflMultiplier a 0)⁻¹ : ℝ) : ℂ)) = 0 ∧
      ∀ w : ℂ, f w = 0 → ‖(-(((reflMultiplier a 0)⁻¹ : ℝ) : ℂ) : ℂ)‖ ≤ ‖w‖ := by
  refine ⟨h.eq_zero_neg_inv_reflMultiplier hent hpos hfd hf, fun w hw => ?_⟩
  have hn : ‖(-(((reflMultiplier a 0)⁻¹ : ℝ) : ℂ) : ℂ)‖ = (reflMultiplier a 0)⁻¹ := by
    rw [norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (le_of_lt (inv_pos.2 hpos))]
  rw [hn]
  exact h.inv_reflMultiplier_zero_le_norm hent hpos hf hw


/-! ### The truncated-exponent route, and why it is the same hypothesis

The partial products `∏_{j<n}(1 + β'ⱼ z)` have their roots on the ray already, so the natural
approximants to `f` are

  `padeApprox a n z = e^{γ̂ₙ z} ∏_{j<n}(1 + β'ⱼ z)`,   `γ̂ₙ = a₁/a₀ - Σ_{j<n} β'ⱼ`,

with the exponent recomputed at each truncation rather than frozen.  Each one is a member of the
class outright (`isNegRayLimit_padeApprox`), so locally uniform convergence of the approximants to
`f` yields `IsNegRayLimit f` with no induction and no peeling.

That is a genuine reduction, and it is not a weaker one.  `γ̂ₙ → recipExpParam a` and the partial
products converge pointwise to `multiplierProd`, so the approximants converge pointwise to
`e^{γz}∏(1 + β'ⱼ z)` whatever `f` is; a locally uniform limit is in particular a pointwise one, and
uniqueness of limits then forces the representation identity itself
(`padeMultiplierRepr_of_padeApproxTendsto`).  The convergence hypothesis therefore implies the
hypothesis of `isNegRayLimit_of_padeMultiplierRepr`, and the open content is unchanged.
-/

/-- The multipliers this file reads off the reflected reciprocal are the ones `SchoenbergSumPole`
names, on the nose. -/
theorem reflMultiplier_eq_recipMultiplier (a : ℕ → ℝ) : reflMultiplier a = recipMultiplier a := rfl

/-- The exponential parameter left after the first `n` multipliers are subtracted. -/
noncomputable def padeGammaHat (a : ℕ → ℝ) (n : ℕ) : ℝ :=
  a 1 / a 0 - ∑ j ∈ Finset.range n, recipMultiplier a j

theorem padeGammaHat_nonneg (h : HasPropertyP a) (n : ℕ) : 0 ≤ padeGammaHat a n := by
  rw [padeGammaHat, sub_nonneg]
  refine le_trans ((summable_recipMultiplier h).sum_le_tsum _
    (fun j _ => recipMultiplier_nonneg h j)) ?_
  exact h.tsum_padeBetaLimit_recip_le

theorem tendsto_padeGammaHat (h : HasPropertyP a) :
    Tendsto (padeGammaHat a) atTop (𝓝 (recipExpParam a)) := by
  have hs := (summable_recipMultiplier h).hasSum.tendsto_sum_nat
  exact tendsto_const_nhds.sub hs

/-- The `n`-th approximant: the first `n` multipliers as an honest polynomial, and everything the
symbol's linear coefficient has left over as the exponent. -/
noncomputable def padeApprox (a : ℕ → ℝ) (n : ℕ) (z : ℂ) : ℂ :=
  Complex.exp ((padeGammaHat a n : ℂ) * z)
    * (multiplierPoly (recipMultiplier a) (Finset.range n)).eval z

/-- **Each approximant is already a member of the class.**  Its roots are the `-1/β'ⱼ` for `j < n`,
and the exponential contributes none since `γ̂ₙ ≥ 0`. -/
theorem isNegRayLimit_padeApprox (h : HasPropertyP a) (n : ℕ) :
    IsNegRayLimit (padeApprox a n) :=
  (isNegRayLimit_exp_mul (padeGammaHat_nonneg h n)).mul_eval
    (rootsInNegRay_multiplierPoly (fun j => recipMultiplier_nonneg h j) _)

/-- **The approximants converge pointwise to the Edrei entire form**, unconditionally: this uses
only that the multipliers are summable, and says nothing about `f`. -/
theorem tendsto_padeApprox (h : HasPropertyP a) (z : ℂ) :
    Tendsto (fun n => padeApprox a n z) atTop
      (𝓝 (Complex.exp ((recipExpParam a : ℂ) * z) * multiplierProd (recipMultiplier a) z)) := by
  have hexp : Tendsto (fun n => Complex.exp ((padeGammaHat a n : ℂ) * z)) atTop
      (𝓝 (Complex.exp ((recipExpParam a : ℂ) * z))) := by
    refine (Complex.continuous_exp.tendsto _).comp ?_
    exact ((Complex.continuous_ofReal.tendsto _).comp (tendsto_padeGammaHat h)).mul_const z
  have hprod : Tendsto
      (fun n => (multiplierPoly (recipMultiplier a) (Finset.range n)).eval z) atTop
      (𝓝 (multiplierProd (recipMultiplier a) z)) :=
    (tendstoLocallyUniformlyOn_univ.mpr
      (tendstoLocallyUniformly_multiplierPartialProd (summable_recipMultiplier h))).tendsto_at
      (mem_univ z)
  exact hexp.mul hprod

/-- **The reduction the route offers.**  Locally uniform convergence of the approximants to `f` puts
`f` in the class, by the diagonal choice alone. -/
theorem isNegRayLimit_of_padeApproxTendsto (h : HasPropertyP a) {f : ℂ → ℂ}
    (hconv : TendstoLocallyUniformly (padeApprox a) f atTop) : IsNegRayLimit f :=
  isNegRayLimit_of_tendstoLocallyUniformly (isNegRayLimit_padeApprox h) hconv

/-- **And the reduction is not to a weaker statement.**  The same hypothesis returns the
representation identity, which is what `isNegRayLimit_of_padeMultiplierRepr` already consumes.  So
the truncated-exponent route reaches the class exactly when the representation theorem is available,
and does not reduce what is left open. -/
theorem padeMultiplierRepr_of_padeApproxTendsto (h : HasPropertyP a) {f : ℂ → ℂ}
    (hconv : TendstoLocallyUniformly (padeApprox a) f atTop) (z : ℂ) :
    f z = Complex.exp ((recipExpParam a : ℂ) * z) * multiplierProd (recipMultiplier a) z :=
  tendsto_nhds_unique ((tendstoLocallyUniformlyOn_univ.mpr hconv).tendsto_at (mem_univ z))
    (tendsto_padeApprox h z)


/-! ### Axiom footprint -/

/-- info: 'EdreiClass.HasPropertyP.reflInv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms HasPropertyP.reflInv

/-- info: 'EdreiClass.convCoeff_reflCoeff_reflInvCoeff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms convCoeff_reflCoeff_reflInvCoeff

/-- info: 'EdreiClass.HasPropertyP.tsum_reflCoeff_mul_tsum_reflInvCoeff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms HasPropertyP.tsum_reflCoeff_mul_tsum_reflInvCoeff

/-- info: 'EdreiClass.HasPropertyP.one_le_norm_mul_reflMultiplier_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms HasPropertyP.one_le_norm_mul_reflMultiplier_zero

/-- info: 'EdreiClass.HasPropertyP.ne_zero_of_reflMultiplier_zero_eq_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms HasPropertyP.ne_zero_of_reflMultiplier_zero_eq_zero

/-- info: 'EdreiClass.HasPropertyP.inv_reflMultiplier_zero_le_norm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms HasPropertyP.inv_reflMultiplier_zero_le_norm

/-- info: 'EdreiClass.hasSum_shiftCoeff_mul_pow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms hasSum_shiftCoeff_mul_pow

/-- info: 'EdreiClass.summable_of_summable_shiftCoeff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms summable_of_summable_shiftCoeff

/-- info: 'EdreiClass.exists_summable_of_differentiableOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms exists_summable_of_differentiableOn

/-- info: 'EdreiClass.HasPropertyP.hasSum_reflInvCoeff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms HasPropertyP.hasSum_reflInvCoeff

/-- info: 'EdreiClass.HasPropertyP.eq_zero_neg_inv_reflMultiplier' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms HasPropertyP.eq_zero_neg_inv_reflMultiplier

/-- info: 'EdreiClass.HasPropertyP.exists_neg_real_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms HasPropertyP.exists_neg_real_zero

/-- info: 'EdreiClass.HasPropertyP.norm_le_of_zero_of_eq_zero_neg_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms HasPropertyP.norm_le_of_zero_of_eq_zero_neg_inv

/-- info: 'EdreiClass.isNegRayLimit_padeApprox' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms isNegRayLimit_padeApprox

/-- info: 'EdreiClass.tendsto_padeApprox' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms tendsto_padeApprox

/-- info: 'EdreiClass.isNegRayLimit_of_padeApproxTendsto' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms isNegRayLimit_of_padeApproxTendsto

/-- info: 'EdreiClass.padeMultiplierRepr_of_padeApproxTendsto' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms padeMultiplierRepr_of_padeApproxTendsto

end EdreiClass
