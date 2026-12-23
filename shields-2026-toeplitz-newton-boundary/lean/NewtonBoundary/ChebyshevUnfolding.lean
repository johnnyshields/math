import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Complex.Trigonometric
import NewtonBoundary.Mobius

/-!
# The Chebyshev generating function and the sinc endpoint limit

Formalizes `shields-2026-toeplitz-newton-boundary.tex`, §4 «M\"obius collapse and the
point-to-band opening» (`sec:mobius-opening`), `thm:chebyshev-unfolding` (`eq:Cheb-Q`) and
`cor:Cheb-sinc`.

Proved here:

* `pencil_denominator_eq_chebyshev` — the algebraic step opening the proof of
  `thm:chebyshev-unfolding`: the pencil denominator
  `1 + [β + εα - (α+β)(1+ε)p] t + εαβ t²` is exactly `1 - 2xrt + r²t²` for
  `r = √(εαβ)` and `x = (p - m_ε)/h_ε`.
* `cheb_telescope` — the exact finite form of the Chebyshev generating identity: for every
  `N`, multiplying the truncated series by `1 - 2xrt + r²t²` telescopes to `1` up to a
  single boundary term.  No convergence hypothesis.
* `cheb_generating_tsum` — its `tsum` form for `|x| ≤ 1` and `|rt| < 1`, together with
  `abs_uEval_le` (`|U_n(x)| ≤ n+1` on `[-1,1]`) and `summable_cheb`.
* `eval_U_add_eval_U_sub_two` — the recurrence `U_n + U_{n-2} = 2x U_{n-1}` cited in the
  proof.
* `chebQ_eq_generating_coeff` — `Mobius.chebQ` is the generating-function coefficient
  `r^{n-1} U_{n-1}(x)` up to the explicit nonzero factor `((α+β)(1+ε))^{n-1}`.
* `chebQ_eq_zero_iff`, `card_chebQ_zeros` — `eq:Cheb-roots` as an exact characterization:
  the zeros of `Q_{n,ε}` are exactly the `n-1` distinct points `m_ε + h_ε cos(jπ/n)`,
  `1 ≤ j ≤ n-1`.  `Mobius.chebQ_root` gives only the inclusion.
* `one_sub_cos_div_expansion` — the expansion `1 - cos(θ/n) = θ²/(2n²) + O(n⁻⁴)` opening
  `cor:Cheb-sinc`, with an explicit constant.
* `tendsto_uEval_cos_div`, `tendsto_chebQ_sinc` — the Mehler–Heine limit: the `n⁻¹`
  rescaling of `eq:Cheb-Q` at `p = m_ε + h_ε cos(θ/n)` converges to `sinc θ`.
* `uEval_neg`, `tendsto_chebQ_sinc_lower` — the same limit at the lower endpoint
  `p_{ε,-}`, under `p = m_ε - h_ε cos(θ/n)` and after the alternating sign is removed.
* `endpoint_distance_expansion` — the upper parametrization sits at distance
  `h_ε θ²/(2n²) + O(n⁻⁴)` from the band endpoint `p_{ε,+}` of `eq:eps-band`.

**Scope.** `chebQ_eq_generating_coeff` pins `chebQ` to the coefficient of the Chebyshev
generating function; it does **not** establish that `Q_{n,ε}` is the rank-one staircase
polynomial of the pencil.  That identification needs the numerator `C_ε(t)` of
`eq:crossed-unfolding` and the staircase definition, neither of which is formalized here or
in `Mobius`.  The arcsine limit `eq:arcsine` is likewise absent; the substrate for it is
`Polynomial.Chebyshev.measureT`, the measure with density `(√(1-x²))⁻¹` on `Ioc (-1) 1` and
total mass `π`, so `eq:arcsine` is `measureT/π` pushed forward along `x ↦ m_ε + h_ε x`.
Mathlib does not use the word "arcsine" for it.  The two halves of
`cor:Cheb-sinc` are proved against one and the same exact parametrization
`p = m_ε + h_ε cos(θ/n)`, so no limit interchange is required to read them together.

Sorry-free.
-/

namespace NewtonBoundary

open Filter Topology
open Polynomial Polynomial.Chebyshev

/-- `U_n(x)` at a natural index: the coefficient sequence of the generating function used
in the proof of `thm:chebyshev-unfolding`. -/
noncomputable def uEval (x : ℝ) (n : ℕ) : ℝ := (U ℝ (n : ℤ)).eval x

@[simp] theorem uEval_zero (x : ℝ) : uEval x 0 = 1 := by
  simp [uEval, U_zero]

@[simp] theorem uEval_one (x : ℝ) : uEval x 1 = 2 * x := by
  simp [uEval, U_one]

/-- The three-term recurrence, at a natural index. -/
theorem uEval_add_two (x : ℝ) (n : ℕ) :
    uEval x (n + 2) = 2 * x * uEval x (n + 1) - uEval x n := by
  simp [uEval]

/-- The recurrence cited in the proof of `thm:chebyshev-unfolding`:
`U_n + U_{n-2} = 2x U_{n-1}`. -/
theorem eval_U_add_eval_U_sub_two (x : ℝ) (n : ℤ) :
    (U ℝ n).eval x + (U ℝ (n - 2)).eval x = 2 * x * (U ℝ (n - 1)).eval x := by
  have h := congrArg (Polynomial.eval x) (U_sub_two ℝ n)
  simp only [eval_sub, eval_mul, eval_ofNat, eval_X] at h
  linarith

/-- `|U_n(x)| ≤ n + 1` on `[-1,1]`.  This is the bound that makes the generating series of
`thm:chebyshev-unfolding` absolutely convergent for `|rt| < 1`. -/
theorem abs_uEval_le {x : ℝ} (hx : |x| ≤ 1) (n : ℕ) : |uEval x n| ≤ n + 1 := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one =>
    rw [uEval_one, abs_mul]
    have : |(2 : ℝ)| = 2 := by norm_num
    rw [this]
    push_cast
    linarith
  | more n ih1 _ =>
    have hstep : uEval x (n + 2) = 2 * (T ℝ ((n : ℤ) + 2)).eval x + uEval x n := by
      have h := congrArg (Polynomial.eval x) (U_eq_two_mul_T_add_U ℝ (n : ℤ))
      simp only [eval_add, eval_mul, eval_ofNat] at h
      simpa [uEval] using h
    have hT : |(T ℝ ((n : ℤ) + 2)).eval x| ≤ 1 := abs_eval_T_real_le_one _ hx
    have hb : |2 * (T ℝ ((n : ℤ) + 2)).eval x| ≤ 2 := by
      rw [abs_mul]
      have h2 : |(2 : ℝ)| = 2 := by norm_num
      rw [h2]
      linarith
    calc |uEval x (n + 2)| = |2 * (T ℝ ((n : ℤ) + 2)).eval x + uEval x n| := by rw [hstep]
      _ ≤ |2 * (T ℝ ((n : ℤ) + 2)).eval x| + |uEval x n| := abs_add_le _ _
      _ ≤ 2 + ((n : ℝ) + 1) := add_le_add hb ih1
      _ = ((n + 2 : ℕ) : ℝ) + 1 := by push_cast; ring

/-- The exact finite form of the generating identity used in the proof of
`thm:chebyshev-unfolding`.  Multiplying the truncated Chebyshev series by
`1 - 2xrt + r²t²` telescopes to `1` up to one boundary term, for every `N` and with no
convergence hypothesis. -/
theorem cheb_telescope (x r t : ℝ) (N : ℕ) :
    (1 - 2 * x * r * t + r ^ 2 * t ^ 2) *
        ∑ n ∈ Finset.range (N + 1), r ^ n * uEval x n * t ^ n
      = 1 - r ^ (N + 1) * t ^ (N + 1) * (uEval x (N + 1) - r * t * uEval x N) := by
  induction N with
  | zero =>
    rw [Finset.sum_range_one, Nat.zero_add]
    simp only [pow_zero, pow_one, uEval_zero, uEval_one]
    ring
  | succ N ih =>
    have hrec : uEval x (N + 1 + 1) = 2 * x * uEval x (N + 1) - uEval x N := uEval_add_two x N
    rw [Finset.sum_range_succ, mul_add, ih, hrec]
    ring

/-- Absolute convergence of the generating series of `thm:chebyshev-unfolding` on
`|x| ≤ 1`, `|rt| < 1`. -/
theorem summable_cheb {x r t : ℝ} (hx : |x| ≤ 1) (hrt : |r * t| < 1) :
    Summable fun n : ℕ => r ^ n * uEval x n * t ^ n := by
  have hgeo : Summable fun n : ℕ => ((n : ℝ) + 1) * |r * t| ^ n := by
    have h1 : Summable fun n : ℕ => (n : ℝ) ^ 1 * |r * t| ^ n :=
      summable_pow_mul_geometric_of_norm_lt_one 1 (by rwa [Real.norm_eq_abs, abs_abs])
    have h0 : Summable fun n : ℕ => |r * t| ^ n :=
      summable_geometric_of_lt_one (abs_nonneg _) hrt
    simpa [add_mul] using h1.add h0
  refine Summable.of_norm_bounded hgeo fun n => ?_
  have hnorm : ‖r ^ n * uEval x n * t ^ n‖ = |r * t| ^ n * |uEval x n| := by
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_pow, abs_mul]
    ring
  have hp : (0 : ℝ) ≤ |r * t| ^ n := pow_nonneg (abs_nonneg _) n
  rw [hnorm]
  calc |r * t| ^ n * |uEval x n| ≤ |r * t| ^ n * ((n : ℝ) + 1) :=
        mul_le_mul_of_nonneg_left (abs_uEval_le hx n) hp
    _ = ((n : ℝ) + 1) * |r * t| ^ n := by ring

/-- The generating function of `thm:chebyshev-unfolding`:
`∑_{n≥0} rⁿ U_n(x) tⁿ = 1/(1 - 2xrt + r²t²)` for `|x| ≤ 1` and `|rt| < 1`. -/
theorem cheb_generating_tsum {x r t : ℝ} (hx : |x| ≤ 1) (hrt : |r * t| < 1) :
    ∑' n : ℕ, r ^ n * uEval x n * t ^ n = 1 / (1 - 2 * x * r * t + r ^ 2 * t ^ 2) := by
  have hq : (r * t) ^ 2 = r ^ 2 * t ^ 2 := by ring
  have hxq : 2 * x * (r * t) ≤ 2 * |r * t| := by
    have h1 : x * (r * t) ≤ |x * (r * t)| := le_abs_self _
    have h2 : |x * (r * t)| = |x| * |r * t| := abs_mul _ _
    nlinarith [abs_nonneg (r * t), abs_nonneg x]
  have hDpos : 0 < 1 - 2 * x * r * t + r ^ 2 * t ^ 2 := by
    nlinarith [abs_nonneg (r * t), sq_abs (r * t)]
  set D : ℝ := 1 - 2 * x * r * t + r ^ 2 * t ^ 2 with hD
  -- the boundary term of `cheb_telescope` vanishes in the limit
  have hgeo : Summable fun n : ℕ => ((n : ℝ) + 1) * |r * t| ^ n := by
    have h1 : Summable fun n : ℕ => (n : ℝ) ^ 1 * |r * t| ^ n :=
      summable_pow_mul_geometric_of_norm_lt_one 1 (by rwa [Real.norm_eq_abs, abs_abs])
    have h0 : Summable fun n : ℕ => |r * t| ^ n :=
      summable_geometric_of_lt_one (abs_nonneg _) hrt
    simpa [add_mul] using h1.add h0
  have hc : Tendsto (fun n : ℕ => ((n : ℝ) + 1) * |r * t| ^ n) atTop (𝓝 0) :=
    hgeo.tendsto_atTop_zero
  have hc1 : Tendsto (fun N : ℕ => 2 * (((N + 1 : ℕ) : ℝ) + 1) * |r * t| ^ (N + 1))
      atTop (𝓝 0) := by
    have := (hc.comp (tendsto_add_atTop_nat 1)).const_mul (2 : ℝ)
    simpa [Function.comp, mul_assoc] using this
  have hbdry : Tendsto
      (fun N : ℕ => r ^ (N + 1) * t ^ (N + 1) * (uEval x (N + 1) - r * t * uEval x N))
      atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun N => ?_) hc1
    have h1 : |uEval x (N + 1)| ≤ ((N : ℝ) + 1) + 1 := by
      have := abs_uEval_le hx (N + 1); push_cast at this ⊢; linarith
    have h2 : |uEval x N| ≤ (N : ℝ) + 1 := abs_uEval_le hx N
    have hrt' : |r * t| ≤ 1 := le_of_lt hrt
    have hpn : (0 : ℝ) ≤ |r * t| ^ (N + 1) := pow_nonneg (abs_nonneg _) _
    have hsplit : ‖r ^ (N + 1) * t ^ (N + 1) * (uEval x (N + 1) - r * t * uEval x N)‖
        = |r * t| ^ (N + 1) * |uEval x (N + 1) - r * t * uEval x N| := by
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_pow, abs_mul]
      ring
    have hinner : |uEval x (N + 1) - r * t * uEval x N| ≤ 2 * (((N : ℝ) + 1) + 1) := by
      have hsub : |uEval x (N + 1) - r * t * uEval x N|
          ≤ |uEval x (N + 1)| + |r * t * uEval x N| := by
        rw [sub_eq_add_neg]
        exact (abs_add_le _ _).trans_eq (by rw [abs_neg])
      have hmul : |r * t * uEval x N| = |r * t| * |uEval x N| := abs_mul _ _
      nlinarith [abs_nonneg (uEval x N), abs_nonneg (r * t)]
    rw [hsplit]
    have hstep : |r * t| ^ (N + 1) * |uEval x (N + 1) - r * t * uEval x N|
        ≤ |r * t| ^ (N + 1) * (2 * (((N : ℝ) + 1) + 1)) :=
      mul_le_mul_of_nonneg_left hinner hpn
    calc |r * t| ^ (N + 1) * |uEval x (N + 1) - r * t * uEval x N|
        ≤ |r * t| ^ (N + 1) * (2 * (((N : ℝ) + 1) + 1)) := hstep
      _ = 2 * (((N + 1 : ℕ) : ℝ) + 1) * |r * t| ^ (N + 1) := by push_cast; ring
  have hS : Tendsto (fun N : ℕ => ∑ n ∈ Finset.range (N + 1), r ^ n * uEval x n * t ^ n)
      atTop (𝓝 (∑' n : ℕ, r ^ n * uEval x n * t ^ n)) :=
    (summable_cheb hx hrt).hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  have hkey : Tendsto
      (fun N : ℕ => 1 - r ^ (N + 1) * t ^ (N + 1) * (uEval x (N + 1) - r * t * uEval x N))
      atTop (𝓝 (D * ∑' n : ℕ, r ^ n * uEval x n * t ^ n)) := by
    refine (hS.const_mul D).congr fun N => ?_
    rw [hD]
    exact cheb_telescope x r t N
  have hone : Tendsto
      (fun N : ℕ => 1 - r ^ (N + 1) * t ^ (N + 1) * (uEval x (N + 1) - r * t * uEval x N))
      atTop (𝓝 1) := by
    have := (tendsto_const_nhds (x := (1 : ℝ)) (α := ℕ) (f := atTop)).sub hbdry
    simpa using this
  have hlim : D * (∑' n : ℕ, r ^ n * uEval x n * t ^ n) = 1 :=
    (tendsto_nhds_unique hkey hone)
  rw [eq_div_iff (ne_of_gt hDpos)]
  linarith [hlim, mul_comm D (∑' n : ℕ, r ^ n * uEval x n * t ^ n)]

/-- The algebraic step opening the proof of `thm:chebyshev-unfolding`: the pencil
denominator `H_{ε,p}(t) = 1 + [β + εα - (α+β)(1+ε)p] t + εαβ t²` is exactly the Chebyshev
generating denominator `1 - 2xrt + r²t²` for `r = √(εαβ)` and `x = (p - m_ε)/h_ε`, with
`m_ε`, `h_ε` of `eq:mh-eps`. -/
theorem pencil_denominator_eq_chebyshev {α β ε : ℝ} (hα : 0 < α) (hβ : 0 < β) (hε : 0 < ε)
    (p t : ℝ) :
    1 + (β + ε * α - (α + β) * (1 + ε) * p) * t + ε * α * β * t ^ 2
      = 1 - 2 * ((p - mEps α β ε) / hEps α β ε) * Real.sqrt (ε * α * β) * t
          + Real.sqrt (ε * α * β) ^ 2 * t ^ 2 := by
  have hεαβ : (0 : ℝ) < ε * α * β := by positivity
  have hr : Real.sqrt (ε * α * β) ^ 2 = ε * α * β := Real.sq_sqrt (le_of_lt hεαβ)
  have hrne : Real.sqrt (ε * α * β) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hεαβ)
  have hDne : ((α + β) * (1 + ε)) ≠ 0 := by positivity
  have hx2r : 2 * ((p - mEps α β ε) / hEps α β ε) * Real.sqrt (ε * α * β)
      = (α + β) * (1 + ε) * p - (β + ε * α) := by
    rw [mEps, hEps]
    field_simp
  linear_combination t * hx2r - t ^ 2 * hr

/-- `eq:Cheb-Q` at the level of the generating-function coefficient: `Mobius.chebQ` is
`r^{n-1} U_{n-1}(x)` with `r = √(εαβ)` and `x = (p - m_ε)/h_ε`, up to the explicit nonzero
factor `((α+β)(1+ε))^{n-1}`.

This is the Chebyshev closed form of the coefficient of `t^n` in the generating function
`1/H_{ε,p}(t)` of `pencil_denominator_eq_chebyshev`.  It does **not** establish that
`Q_{n,ε}` is the rank-one staircase polynomial of the pencil: that identification consumes
the numerator `C_ε(t)` of `eq:crossed-unfolding` together with the staircase definition,
neither of which is formalized here. -/
theorem chebQ_eq_generating_coeff {α β ε : ℝ} (hα : 0 < α) (hβ : 0 < β) (hε : 0 < ε)
    (n : ℕ) (p : ℝ) :
    Real.sqrt (ε * α * β) ^ (n - 1) *
        (U ℝ ((n : ℤ) - 1)).eval ((p - mEps α β ε) / hEps α β ε)
      = ((α + β) * (1 + ε)) ^ (n - 1) * chebQ α β ε n p := by
  have hDne : ((α + β) * (1 + ε)) ≠ 0 := by positivity
  have hh2 : hEps α β ε / 2 = Real.sqrt (ε * α * β) / ((α + β) * (1 + ε)) := by
    rw [hEps]; ring
  have hDr : ((α + β) * (1 + ε)) * (Real.sqrt (ε * α * β) / ((α + β) * (1 + ε)))
      = Real.sqrt (ε * α * β) := by
    field_simp
  rw [chebQ, hh2, ← mul_assoc, ← mul_pow, hDr]

/-- `eq:Cheb-roots` as an exact characterization.  For `h_ε ≠ 0` and `n ≥ 1` the zeros of
`Q_{n,ε}` are **exactly** the points `m_ε + h_ε cos(jπ/n)` with `1 ≤ j ≤ n-1`: the theorem
asserts that `eq:Cheb-roots` lists every finite zero, and this is the converse direction,
obtained from the Chebyshev root multiset `Polynomial.Chebyshev.roots_U_real` transported
through the affine change of variable `p ↦ (p - m_ε)/h_ε`. -/
theorem chebQ_eq_zero_iff {α β ε : ℝ} (hh : hEps α β ε ≠ 0) {n : ℕ} (hn : 1 ≤ n) (p : ℝ) :
    chebQ α β ε n p = 0 ↔
      ∃ j : ℕ, 1 ≤ j ∧ j < n ∧ p = mEps α β ε + hEps α β ε * Real.cos (j * Real.pi / n) := by
  have hpow : (hEps α β ε / 2) ^ (n - 1) ≠ 0 := pow_ne_zero _ (div_ne_zero hh two_ne_zero)
  have hidx : ((n : ℤ) - 1) = ((n - 1 : ℕ) : ℤ) := by omega
  have hUne : U ℝ ((n - 1 : ℕ) : ℤ) ≠ 0 := U_ne_zero ℝ _ (by omega)
  have hcast : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by
    have h : (n - 1 : ℕ) + 1 = n := by omega
    exact_mod_cast congrArg (Nat.cast (R := ℝ)) h
  rw [chebQ, hidx, mul_eq_zero, or_iff_right hpow, ← Polynomial.IsRoot.def,
    ← Polynomial.mem_roots hUne, roots_U_real (n - 1), Finset.mem_val, Finset.mem_image]
  constructor
  · rintro ⟨k, hk, hkx⟩
    rw [Finset.mem_range] at hk
    rw [hcast, eq_div_iff hh] at hkx
    refine ⟨k + 1, by omega, by omega, ?_⟩
    push_cast
    linear_combination -hkx
  · rintro ⟨j, hj1, hjn, rfl⟩
    have hj : ((j - 1 : ℕ) : ℝ) + 1 = (j : ℝ) := by
      have h : (j - 1 : ℕ) + 1 = j := by omega
      exact_mod_cast congrArg (Nat.cast (R := ℝ)) h
    refine ⟨j - 1, Finset.mem_range.mpr (by omega), ?_⟩
    rw [hcast, hj, add_sub_cancel_left, mul_div_cancel_left₀ _ hh]

/-- The zeros of `chebQ_eq_zero_iff` are `n-1` distinct points, which is the count
`thm:chebyshev-unfolding` attaches to `eq:Cheb-roots`.  Together with
`Polynomial.Chebyshev.natDegree_U_natCast` this says `Q_{n,ε}` has only simple zeros. -/
theorem card_chebQ_zeros {α β ε : ℝ} (hh : hEps α β ε ≠ 0) {n : ℕ} (hn : 1 ≤ n) :
    ((Finset.range (n - 1)).image
        fun k : ℕ => mEps α β ε + hEps α β ε * Real.cos ((k + 1) * Real.pi / n)).card
      = n - 1 := by
  have hcast : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by
    have h : (n - 1 : ℕ) + 1 = n := by omega
    exact_mod_cast congrArg (Nat.cast (R := ℝ)) h
  have hinj : Set.InjOn
      (fun k : ℕ => Real.cos (((k : ℝ) + 1) * Real.pi / (((n - 1 : ℕ) : ℝ) + 1)))
      (Finset.range (n - 1)) :=
    (Finset.range (n - 1)).nodup_map_iff_injOn.mp (roots_U_real_nodup (n - 1))
  rw [Finset.card_image_of_injOn, Finset.card_range]
  intro a ha b hb hab
  refine hinj ha hb ?_
  simp only [hcast]
  simp only at hab
  exact mul_left_cancel₀ hh (by linarith)

/-- The expansion opening the proof of `cor:Cheb-sinc`:
`1 - cos(θ/n) = θ²/(2n²) + O(n⁻⁴)` for fixed `θ`, with an explicit constant. -/
theorem one_sub_cos_div_expansion (θ : ℝ) :
    ∃ C > 0, ∀ n : ℕ, 1 ≤ n →
      |1 - Real.cos (θ / n) - θ ^ 2 / (2 * (n : ℝ) ^ 2)| ≤ C / (n : ℝ) ^ 4 := by
  refine ⟨5 * θ ^ 4 / 96 + (2 + θ ^ 2 / 2) * (|θ| + 1) ^ 4 + 1, by positivity, ?_⟩
  intro n hn
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hnpos : (0 : ℝ) < (n : ℝ) := by linarith
  have hn4 : (0 : ℝ) < (n : ℝ) ^ 4 := by positivity
  have hrest : (0 : ℝ) ≤ (2 + θ ^ 2 / 2) * (|θ| + 1) ^ 4 := by positivity
  have hθ4 : (0 : ℝ) ≤ θ ^ 4 := by positivity
  have hsq : θ ^ 2 / (2 * (n : ℝ) ^ 2) = (θ / (n : ℝ)) ^ 2 / 2 := by
    field_simp
  rcases le_or_gt |θ| (n : ℝ) with hcase | hcase
  · have habs : |θ / (n : ℝ)| ≤ 1 := by
      rw [abs_div, abs_of_pos hnpos]
      exact (div_le_one hnpos).mpr hcase
    have hb := Real.cos_bound habs
    have heq : 1 - Real.cos (θ / (n : ℝ)) - θ ^ 2 / (2 * (n : ℝ) ^ 2)
        = -(Real.cos (θ / (n : ℝ)) - (1 - (θ / (n : ℝ)) ^ 2 / 2)) := by
      rw [hsq]; ring
    rw [heq, abs_neg]
    refine hb.trans ?_
    have h4 : |θ / (n : ℝ)| ^ 4 = θ ^ 4 / (n : ℝ) ^ 4 := by
      rw [← abs_pow, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (θ / (n : ℝ)) ^ 4), div_pow]
    rw [h4, div_mul_eq_mul_div, div_le_div_iff_of_pos_right hn4]
    linarith
  · have hcosb : |1 - Real.cos (θ / (n : ℝ)) - θ ^ 2 / (2 * (n : ℝ) ^ 2)| ≤ 2 + θ ^ 2 / 2 := by
      have h1 : |1 - Real.cos (θ / (n : ℝ))| ≤ 2 := by
        have hle := Real.cos_le_one (θ / (n : ℝ))
        have hge := Real.neg_one_le_cos (θ / (n : ℝ))
        rw [abs_le]; constructor <;> linarith
      have h2 : |θ ^ 2 / (2 * (n : ℝ) ^ 2)| ≤ θ ^ 2 / 2 := by
        rw [abs_of_nonneg (by positivity)]
        have hnn : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
        rw [div_le_iff₀ (by positivity : (0 : ℝ) < 2 * (n : ℝ) ^ 2)]
        nlinarith [sq_nonneg θ]
      calc |1 - Real.cos (θ / (n : ℝ)) - θ ^ 2 / (2 * (n : ℝ) ^ 2)|
          ≤ |1 - Real.cos (θ / (n : ℝ))| + |θ ^ 2 / (2 * (n : ℝ) ^ 2)| := by
            rw [sub_eq_add_neg]
            exact (abs_add_le _ _).trans_eq (by rw [abs_neg])
        _ ≤ 2 + θ ^ 2 / 2 := add_le_add h1 h2
    refine hcosb.trans ?_
    have hnle : (n : ℝ) ^ 4 ≤ (|θ| + 1) ^ 4 := by
      have h0 : (0 : ℝ) ≤ (n : ℝ) := le_of_lt hnpos
      have h1 : (n : ℝ) ≤ |θ| + 1 := by linarith
      gcongr
    have hmul : (2 + θ ^ 2 / 2) * (n : ℝ) ^ 4 ≤ (2 + θ ^ 2 / 2) * (|θ| + 1) ^ 4 :=
      mul_le_mul_of_nonneg_left hnle (by positivity)
    rw [le_div_iff₀ hn4]
    linarith

/-- The Mehler–Heine limit of `cor:Cheb-sinc`: the `n⁻¹` rescaling of `U_{n-1}` at
`cos(θ/n)` converges to the sinc profile `sinc θ`, for every real `θ`. -/
theorem tendsto_uEval_cos_div (θ : ℝ) :
    Tendsto (fun n : ℕ => (U ℝ ((n : ℤ) - 1)).eval (Real.cos (θ / n)) / n) atTop
      (𝓝 (Real.sinc θ)) := by
  rcases eq_or_ne θ 0 with rfl | hθ
  · have hconst : ∀ᶠ n : ℕ in atTop,
        (U ℝ ((n : ℤ) - 1)).eval (Real.cos ((0 : ℝ) / n)) / n = 1 := by
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [zero_div, Real.cos_zero, U_eval_one]
      push_cast
      field_simp
      ring
    rw [Real.sinc_zero]
    exact Tendsto.congr' (hconst.mono fun n h => h.symm) tendsto_const_nhds
  · have hπ := Real.pi_pos
    obtain ⟨N₀, hN₀⟩ := exists_nat_gt (|θ| / Real.pi)
    have hlim : Tendsto (fun n : ℕ => Real.sin θ / (θ * Real.sinc (θ / n))) atTop
        (𝓝 (Real.sinc θ)) := by
      have h0 : Tendsto (fun n : ℕ => θ / (n : ℝ)) atTop (𝓝 0) :=
        tendsto_const_div_atTop_nhds_zero_nat θ
      have hs : Tendsto (fun n : ℕ => Real.sinc (θ / n)) atTop (𝓝 1) := by
        have := (Real.continuous_sinc.tendsto 0).comp h0
        simpa [Function.comp_def] using this
      have hm : Tendsto (fun n : ℕ => θ * Real.sinc (θ / n)) atTop (𝓝 θ) := by
        have := hs.const_mul θ
        simpa using this
      have := (tendsto_const_nhds (x := Real.sin θ) (α := ℕ) (f := atTop)).div hm hθ
      rwa [Real.sinc_of_ne_zero hθ]
    refine Tendsto.congr' ?_ hlim
    filter_upwards [eventually_ge_atTop (max N₀ 1)] with n hn
    have hnN : N₀ ≤ n := le_trans (le_max_left _ _) hn
    have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
    have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
    have hn0 : (n : ℝ) ≠ 0 := ne_of_gt hnpos
    have hN₀' : |θ| / Real.pi < (n : ℝ) := lt_of_lt_of_le hN₀ (by exact_mod_cast hnN)
    have hbound : |θ / (n : ℝ)| < Real.pi := by
      rw [abs_div, abs_of_pos hnpos, div_lt_iff₀ hnpos]
      rw [div_lt_iff₀ hπ] at hN₀'
      linarith
    have hθn : θ / (n : ℝ) ≠ 0 := div_ne_zero hθ hn0
    have hsin : Real.sin (θ / (n : ℝ)) ≠ 0 := by
      obtain ⟨hl, hu⟩ := abs_lt.mp hbound
      exact fun h => hθn ((Real.sin_eq_zero_iff_of_lt_of_lt hl hu).mp h)
    have hU := Polynomial.Chebyshev.U_real_cos (θ / (n : ℝ)) ((n : ℤ) - 1)
    have hcast : ((((n : ℤ) - 1 : ℤ) : ℝ) + 1) * (θ / (n : ℝ)) = θ := by
      push_cast
      field_simp
      ring
    rw [hcast] at hU
    have hval : (U ℝ ((n : ℤ) - 1)).eval (Real.cos (θ / (n : ℝ)))
        = Real.sin θ / Real.sin (θ / (n : ℝ)) := eq_div_of_mul_eq hsin hU
    rw [hval, Real.sinc_of_ne_zero hθn]
    field_simp

/-- `cor:Cheb-sinc` at the upper band endpoint.  With `p = m_ε + h_ε cos(θ/n)`, which
`endpoint_distance_expansion` places at distance `h_ε θ²/(2n²) + O(n⁻⁴)` below
`p_{ε,+} = m_ε + h_ε`, the `n⁻¹`-rescaled `eq:Cheb-Q` converges to the sinc profile.  The
corollary's `n⁻²` is the abscissa scale; the amplitude normalization is `n⁻¹` once the
prefactor `(h_ε/2)^{n-1}` of `eq:Cheb-Q` is divided out. -/
theorem tendsto_chebQ_sinc {α β ε : ℝ} (hh : hEps α β ε ≠ 0) (θ : ℝ) :
    Tendsto (fun n : ℕ =>
        chebQ α β ε n (mEps α β ε + hEps α β ε * Real.cos (θ / n)) /
          ((hEps α β ε / 2) ^ (n - 1) * n)) atTop (𝓝 (Real.sinc θ)) := by
  have hh2 : hEps α β ε / 2 ≠ 0 := div_ne_zero hh two_ne_zero
  refine (tendsto_uEval_cos_div θ).congr fun n => ?_
  have harg : (mEps α β ε + hEps α β ε * Real.cos (θ / n) - mEps α β ε) / hEps α β ε
      = Real.cos (θ / n) := by
    rw [add_sub_cancel_left, mul_comm, mul_div_assoc, div_self hh, mul_one]
  rw [chebQ, harg, mul_div_mul_left _ _ (pow_ne_zero (n - 1) hh2)]

/-- The parity of the Chebyshev array, which carries `tendsto_chebQ_sinc` to the lower
endpoint of `eq:eps-band`. -/
theorem uEval_neg (x : ℝ) (n : ℕ) : uEval (-x) n = (-1) ^ n * uEval x n := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more n ih1 ih2 =>
    rw [uEval_add_two, uEval_add_two, ih1, ih2]
    ring

/-- `cor:Cheb-sinc` at the lower band endpoint `p_{ε,-} = m_ε - h_ε`, reached by the mirror
parametrization `p = m_ε - h_ε cos(θ/n)`.  The limit is the same sinc profile once the
alternating sign of `uEval_neg` is removed, which is what "at either endpoint" in the
corollary amounts to. -/
theorem tendsto_chebQ_sinc_lower {α β ε : ℝ} (hh : hEps α β ε ≠ 0) (θ : ℝ) :
    Tendsto (fun n : ℕ =>
        (-1 : ℝ) ^ (n - 1) *
          chebQ α β ε n (mEps α β ε - hEps α β ε * Real.cos (θ / n)) /
            ((hEps α β ε / 2) ^ (n - 1) * n)) atTop (𝓝 (Real.sinc θ)) := by
  have hh2 : hEps α β ε / 2 ≠ 0 := div_ne_zero hh two_ne_zero
  have alg : ∀ s P A m : ℝ, s * s = 1 → P ≠ 0 → s * (P * (s * A)) / (P * m) = A / m := by
    intro s P A m hs hP
    rw [show s * (P * (s * A)) = P * A by linear_combination (P * A) * hs,
      mul_div_mul_left _ _ hP]
  refine Tendsto.congr' ?_ (tendsto_uEval_cos_div θ)
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hidx : ((n : ℤ) - 1) = ((n - 1 : ℕ) : ℤ) := by omega
  have harg : (mEps α β ε - hEps α β ε * Real.cos (θ / n) - mEps α β ε) / hEps α β ε
      = -Real.cos (θ / n) := by
    field_simp
    ring
  have hpar : (U ℝ ((n : ℤ) - 1)).eval (-Real.cos (θ / n))
      = (-1 : ℝ) ^ (n - 1) * (U ℝ ((n : ℤ) - 1)).eval (Real.cos (θ / n)) := by
    rw [hidx]
    exact uEval_neg (Real.cos (θ / n)) (n - 1)
  have hsq : ((-1 : ℝ) ^ (n - 1)) * ((-1 : ℝ) ^ (n - 1)) = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]
    norm_num
  rw [chebQ, harg, hpar]
  exact (alg _ _ _ _ hsq (pow_ne_zero (n - 1) hh2)).symm

/-- The parametrization of `tendsto_chebQ_sinc` sits at distance
`h_ε θ²/(2n²) + O(n⁻⁴)` from the band endpoint `p_{ε,+} = m_ε + h_ε` of `eq:eps-band`. -/
theorem endpoint_distance_expansion (α β ε θ : ℝ) :
    ∃ C > 0, ∀ n : ℕ, 1 ≤ n →
      |(mEps α β ε + hEps α β ε)
          - (mEps α β ε + hEps α β ε * Real.cos (θ / n))
          - hEps α β ε * θ ^ 2 / (2 * (n : ℝ) ^ 2)|
        ≤ |hEps α β ε| * C / (n : ℝ) ^ 4 := by
  obtain ⟨C, hC, h⟩ := one_sub_cos_div_expansion θ
  refine ⟨C, hC, fun n hn => ?_⟩
  have heq : (mEps α β ε + hEps α β ε)
      - (mEps α β ε + hEps α β ε * Real.cos (θ / n))
      - hEps α β ε * θ ^ 2 / (2 * (n : ℝ) ^ 2)
      = hEps α β ε * (1 - Real.cos (θ / n) - θ ^ 2 / (2 * (n : ℝ) ^ 2)) := by
    ring
  rw [heq, abs_mul]
  calc |hEps α β ε| * |1 - Real.cos (θ / n) - θ ^ 2 / (2 * (n : ℝ) ^ 2)|
      ≤ |hEps α β ε| * (C / (n : ℝ) ^ 4) :=
        mul_le_mul_of_nonneg_left (h n hn) (abs_nonneg _)
    _ = |hEps α β ε| * C / (n : ℝ) ^ 4 := by ring

end NewtonBoundary
