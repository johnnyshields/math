/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
-/
import EdreiClass.Hook
import EdreiClass.PFSymbol
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.Polynomial.Basic
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# A totally positive polynomial symbol has a real negative root

This is the first step of the necessity half of the Aissen--Schoenberg--Whitney theorem, and the one
their proof takes through Pringsheim's theorem on power series with nonnegative coefficients.  It is
proved here without Pringsheim, by an explicit squeeze.

Write `h` for the coefficients of `1/P(-x)`, which `IsPF.reciprocal` shows is again a
Pólya-frequency sequence, so `h ≥ 0` and `h` is log-concave.  Then:

* the ratios `h_{k+1}/h_k` are non-increasing, so they converge to `L = ⨅ h_{k+1}/h_k`, and
  `h_k ≥ L^k`;
* on `0 ≤ x < 1/L` the series `H(x) = ∑ h_k x^k` converges and `P(-x)·H(x) = 1` --- the Cauchy
  product of a polynomial and a convergent series, which is where `convCoeff_neg_invCoeff` enters;
* `h_k ≥ L^k` gives `H(x) ≥ 1/(1-Lx)`, hence the **squeeze** `0 < P(-x) ≤ 1 - Lx`;
* `L > 0` when `P` is nonconstant, since otherwise the squeeze holds on all of `[0,∞)` and bounds a
  nonconstant polynomial;
* letting `x ↑ 1/L` and using continuity, `P(-1/L) = 0`.

So the dominant reciprocal zero is real and positive, which is the statement the classical proof
obtains from Pringsheim: the singularity of `1/P(-x)` of smallest modulus lies on the positive axis.
Everything here is elementary --- the `1×1` and `2×2` minors of the Toeplitz matrix, one Cauchy
product, and one squeeze --- and no complex analysis enters.

What this does **not** do is iterate.  Peeling `(1 + Lz)` leaves a polynomial whose own reciprocal
coefficients are `h_k - L h_{k-1} ≥ 0`, but their log-concavity does not follow from log-concavity
of `h`, and that is what the induction on the degree would need.  See `banked.txt` BANK-71.

Sorry-free.
-/

open Filter Set Topology

namespace EdreiClass

/-! ### The reciprocal coefficients are strictly positive -/

variable {P : Polynomial ℝ}

/-- The coefficients of `1/P(-x)`: `IsPF.reciprocal` is the statement that they are again a
Pólya-frequency sequence. -/
noncomputable def recipCoeff (P : Polynomial ℝ) (n : ℕ) : ℝ := (-1) ^ n * invCoeff P.coeff n

theorem isPF_recipCoeff (hpf : IsPF P.coeff) (h0 : P.coeff 0 = 1) : IsPF (recipCoeff P) :=
  hpf.reciprocal h0

theorem recipCoeff_zero (h0 : P.coeff 0 = 1) : recipCoeff P 0 = 1 := by
  rw [recipCoeff, pow_zero, one_mul]
  have hconv := convCoeff_invCoeff (d := P.coeff) h0 0
  rw [Shields.convCoeff] at hconv
  simpa [h0] using hconv

/-- **The reciprocal coefficients never vanish.**  A vanishing one propagates, and then the top
coefficient of the convolution `P(-x)·H(x)` is `±P_N h_{m}` at a positive index, where the
convolution must be zero. -/
theorem recipCoeff_pos (hpf : IsPF P.coeff) (h0 : P.coeff 0 = 1) (hdeg : 1 ≤ P.natDegree)
    (k : ℕ) : 0 < recipCoeff P k := by
  have hPF := isPF_recipCoeff hpf h0
  have hz := recipCoeff_zero (P := P) h0
  have hP0 : P ≠ 0 := by
    intro hP
    rw [hP] at h0
    simp at h0
  have hne : P.coeff P.natDegree ≠ 0 := fun hc => hP0 (Polynomial.leadingCoeff_eq_zero.mp hc)
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    rcases (hPF.nonneg k).lt_or_eq with hpos | heq
    · exact hpos
    · exfalso
      have hk0 : recipCoeff P k = 0 := heq.symm
      have hk1 : 1 ≤ k := by
        rcases Nat.eq_zero_or_pos k with rfl | hk
        · rw [hz] at hk0; norm_num at hk0
        · exact hk
      obtain ⟨m, hm⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
      have hmpos : 0 < recipCoeff P m := ih m (by omega)
      have hvanish : ∀ j, recipCoeff P (k + j) = 0 :=
        hPF.eq_zero_of_pos_of_eq_zero hz hk0
      -- the convolution at `n = natDegree + m` has exactly one nonzero term
      have hn1 : 1 ≤ P.natDegree + m := by omega
      have hconv : ∑ j ∈ Finset.range (P.natDegree + m + 1),
          (-1 : ℝ) ^ (P.natDegree + m - j) * P.coeff (P.natDegree + m - j) *
            recipCoeff P j = 0 := by
        have hc := convCoeff_neg_invCoeff (d := P.coeff) h0 (P.natDegree + m)
        rw [ite_eq_right (by omega : ¬ P.natDegree + m = 0), Shields.convCoeff] at hc
        exact hc
      have hsingle : ∀ j ∈ Finset.range (P.natDegree + m + 1), j ≠ m →
          (-1 : ℝ) ^ (P.natDegree + m - j) * P.coeff (P.natDegree + m - j) *
            recipCoeff P j = 0 := by
        intro j hj hjm
        rw [Finset.mem_range] at hj
        rcases lt_or_gt_of_ne hjm with hlt | hgt
        · have hdlt : P.natDegree < P.natDegree + m - j := by omega
          rw [Polynomial.coeff_eq_zero_of_natDegree_lt hdlt]
          ring
        · have hzero : recipCoeff P j = 0 := by
            have := hvanish (j - k)
            rwa [show k + (j - k) = j from by omega] at this
          rw [hzero, mul_zero]
      rw [Finset.sum_eq_single m hsingle (fun hmem =>
        absurd (Finset.mem_range.mpr (by omega : m < P.natDegree + m + 1)) hmem)] at hconv
      rw [show P.natDegree + m - m = P.natDegree from by omega] at hconv
      exact (mul_ne_zero (mul_ne_zero (by positivity) hne) (ne_of_gt hmpos)) hconv


/-! ### The bundled hypotheses -/

/-- **A finite Pólya-frequency symbol**: a nonconstant polynomial, normalized at the origin, whose
coefficient sequence has nonnegative Toeplitz minors. -/
structure IsFinitePFPoly (P : Polynomial ℝ) : Prop where
  /-- Every Toeplitz minor of the coefficient sequence is nonnegative. -/
  pf : IsPF P.coeff
  /-- The symbol is normalized at the origin. -/
  one : P.coeff 0 = 1
  /-- The symbol is nonconstant. -/
  deg : 1 ≤ P.natDegree

theorem IsFinitePFPoly.recip_pos (hP : IsFinitePFPoly P) (k : ℕ) : 0 < recipCoeff P k :=
  recipCoeff_pos hP.pf hP.one hP.deg k

/-! ### The ratio infimum -/

/-- The infimum of the reciprocal-coefficient ratios.  It is the reciprocal of the radius of
convergence of `1/P(-x)`, and `-1/ratioInf P` is the root the theorem below produces. -/
noncomputable def ratioInf (P : Polynomial ℝ) : ℝ := ⨅ k, recipCoeff P (k + 1) / recipCoeff P k

theorem ratio_nonneg (hP : IsFinitePFPoly P) (k : ℕ) :
    0 ≤ recipCoeff P (k + 1) / recipCoeff P k :=
  le_of_lt (div_pos (hP.recip_pos _) (hP.recip_pos _))

theorem bddBelow_ratio (hP : IsFinitePFPoly P) :
    BddBelow (Set.range fun k => recipCoeff P (k + 1) / recipCoeff P k) :=
  ⟨0, fun _ hy => by obtain ⟨k, rfl⟩ := hy; exact ratio_nonneg hP k⟩

/-- **The ratios do not increase**, which is log-concavity in the presence of positivity. -/
theorem antitone_ratio (hP : IsFinitePFPoly P) :
    Antitone fun k => recipCoeff P (k + 1) / recipCoeff P k := by
  refine antitone_nat_of_succ_le fun k => ?_
  rw [div_le_div_iff₀ (hP.recip_pos _) (hP.recip_pos _)]
  have hlc := (isPF_recipCoeff hP.pf hP.one).log_concave k
  nlinarith [hlc]

theorem ratioInf_le (hP : IsFinitePFPoly P) (k : ℕ) :
    ratioInf P ≤ recipCoeff P (k + 1) / recipCoeff P k :=
  ciInf_le (bddBelow_ratio hP) k

theorem ratioInf_nonneg (hP : IsFinitePFPoly P) : 0 ≤ ratioInf P :=
  le_ciInf fun k => ratio_nonneg hP k

theorem tendsto_ratio (hP : IsFinitePFPoly P) :
    Tendsto (fun k => recipCoeff P (k + 1) / recipCoeff P k) atTop (𝓝 (ratioInf P)) :=
  tendsto_atTop_ciInf (antitone_ratio hP) (bddBelow_ratio hP)

theorem mul_ratioInf_le (hP : IsFinitePFPoly P) (k : ℕ) :
    ratioInf P * recipCoeff P k ≤ recipCoeff P (k + 1) := by
  have h := ratioInf_le hP k
  rw [le_div_iff₀ (hP.recip_pos k)] at h
  exact h

/-- **The reciprocal coefficients dominate the geometric sequence** of the ratio infimum. -/
theorem pow_ratioInf_le (hP : IsFinitePFPoly P) (k : ℕ) : ratioInf P ^ k ≤ recipCoeff P k := by
  induction k with
  | zero => rw [pow_zero, recipCoeff_zero hP.one]
  | succ m ih =>
      refine le_trans ?_ (mul_ratioInf_le hP m)
      rw [pow_succ, mul_comm (ratioInf P ^ m) (ratioInf P)]
      exact mul_le_mul_of_nonneg_left ih (ratioInf_nonneg hP)

/-! ### Convergence and the Cauchy product -/

/-- The series `∑ h_k x^k` converges on `x·ratioInf P < 1`. -/
theorem summable_recip (hP : IsFinitePFPoly P) {x : ℝ} (hx : 0 ≤ x)
    (hxL : x * ratioInf P < 1) : Summable fun k => recipCoeff P k * x ^ k := by
  -- a ratio bound strictly between the infimum and `1/x`
  obtain ⟨q, hqL, hqx⟩ : ∃ q : ℝ, ratioInf P < q ∧ x * q < 1 := by
    rcases eq_or_lt_of_le hx with rfl | hxpos
    · exact ⟨ratioInf P + 1, by linarith, by norm_num⟩
    · have hLx : ratioInf P < 1 / x := by
        rw [lt_div_iff₀ hxpos, mul_comm]
        exact hxL
      refine ⟨(ratioInf P + 1 / x) / 2, by linarith, ?_⟩
      have h2 : (ratioInf P + 1 / x) / 2 < 1 / x := by linarith
      calc x * ((ratioInf P + 1 / x) / 2) < x * (1 / x) := mul_lt_mul_of_pos_left h2 hxpos
        _ = 1 := by field_simp
  have hq0 : 0 ≤ q := le_trans (ratioInf_nonneg hP) hqL.le
  -- past some index the ratio is below `q`
  obtain ⟨K, hK⟩ := ((tendsto_ratio hP).eventually (eventually_lt_nhds hqL)).exists_forall_of_atTop
  have hratio : ∀ n, K ≤ n → recipCoeff P (n + 1) ≤ q * recipCoeff P n := by
    intro n hn
    have h := (hK n hn).le
    rw [div_le_iff₀ (hP.recip_pos n)] at h
    linarith [h]
  have hcx : ‖(x : ℂ)‖ * q < 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hx]
    exact hqx
  have hC := (isPF_recipCoeff hP.pf hP.one).summable_norm_of_ratio (z := (x : ℂ)) hq0 hcx hratio
  refine hC.congr fun k => ?_
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (hP.recip_pos k).le, abs_of_nonneg hx]

/-- The polynomial side of the Cauchy product, as a `tsum`. -/
theorem tsum_polyPart (P : Polynomial ℝ) (x : ℝ) :
    ∑' j, ((-1 : ℝ) ^ j * P.coeff j) * x ^ j = P.eval (-x) := by
  have hvanish : ∀ j ∉ Finset.range (P.natDegree + 1),
      ((-1 : ℝ) ^ j * P.coeff j) * x ^ j = 0 := by
    intro j hj
    rw [Finset.mem_range, not_lt] at hj
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
    ring
  rw [tsum_eq_sum hvanish, Polynomial.eval_eq_sum_range]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [neg_pow]
  ring

theorem summable_norm_polyPart (P : Polynomial ℝ) (x : ℝ) :
    Summable fun j => ‖((-1 : ℝ) ^ j * P.coeff j) * x ^ j‖ := by
  refine summable_of_ne_finset_zero (s := Finset.range (P.natDegree + 1)) fun j hj => ?_
  rw [Finset.mem_range, not_lt] at hj
  rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
  simp

/-- **The Cauchy product identity**: `P(-x)` and `∑ h_k x^k` are reciprocal wherever the series
converges.  The convolution is `convCoeff_neg_invCoeff`, which is `1` at index `0` and `0` after. -/
theorem eval_mul_tsum_recip (hP : IsFinitePFPoly P) {x : ℝ} (hx : 0 ≤ x)
    (hxL : x * ratioInf P < 1) :
    P.eval (-x) * (∑' k, recipCoeff P k * x ^ k) = 1 := by
  have hg : Summable fun k => ‖recipCoeff P k * x ^ k‖ := by
    refine (summable_recip hP hx hxL).congr fun k => ?_
    rw [Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg (hP.recip_pos k).le (pow_nonneg hx k))]
  have hcauchy := tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm
    (summable_norm_polyPart P x) hg
  rw [tsum_polyPart] at hcauchy
  rw [hcauchy]
  have hterm : ∀ n : ℕ, (∑ kl ∈ Finset.HasAntidiagonal.antidiagonal n,
      ((-1 : ℝ) ^ kl.1 * P.coeff kl.1) * x ^ kl.1 * (recipCoeff P kl.2 * x ^ kl.2))
      = if n = 0 then (1 : ℝ) else 0 := by
    intro n
    have hconv := convCoeff_neg_invCoeff (d := P.coeff) hP.one n
    rw [Shields.convCoeff] at hconv
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    have hsplit : ∀ k ∈ Finset.range (n + 1),
        ((-1 : ℝ) ^ k * P.coeff k) * x ^ k * (recipCoeff P (n - k) * x ^ (n - k))
          = x ^ n * (((-1 : ℝ) ^ k * P.coeff k) * recipCoeff P (n - k)) := by
      intro k hk
      rw [Finset.mem_range] at hk
      have hpow : x ^ k * x ^ (n - k) = x ^ n := by
        rw [← pow_add, show k + (n - k) = n from by omega]
      calc ((-1 : ℝ) ^ k * P.coeff k) * x ^ k * (recipCoeff P (n - k) * x ^ (n - k))
          = (((-1 : ℝ) ^ k * P.coeff k) * recipCoeff P (n - k)) * (x ^ k * x ^ (n - k)) := by
            ring
        _ = x ^ n * (((-1 : ℝ) ^ k * P.coeff k) * recipCoeff P (n - k)) := by
            rw [hpow]; ring
    rw [Finset.sum_congr rfl hsplit, ← Finset.mul_sum]
    have hrefl := Finset.sum_range_reflect
      (fun j => ((-1 : ℝ) ^ j * P.coeff j) * recipCoeff P (n - j)) (n + 1)
    simp only [Nat.add_sub_cancel] at hrefl
    have hmatch : (∑ m ∈ Finset.range (n + 1),
        ((-1 : ℝ) ^ (n - m) * P.coeff (n - m)) * recipCoeff P (n - (n - m)))
        = ∑ m ∈ Finset.range (n + 1),
          ((-1 : ℝ) ^ (n - m) * P.coeff (n - m)) * recipCoeff P m := by
      refine Finset.sum_congr rfl fun m hm => ?_
      rw [Finset.mem_range] at hm
      rw [show n - (n - m) = m from by omega]
    have hconv' : (∑ m ∈ Finset.range (n + 1),
        ((-1 : ℝ) ^ (n - m) * P.coeff (n - m)) * recipCoeff P m)
        = if n = 0 then (1 : ℝ) else 0 := hconv
    rw [← hrefl, hmatch, hconv']
    by_cases hn : n = 0
    · subst hn; simp
    · simp [hn]
  rw [tsum_congr hterm, tsum_ite_eq]

/-- The geometric lower bound the domination `h_k ≥ L^k` gives. -/
theorem tsum_recip_ge (hP : IsFinitePFPoly P) {x : ℝ} (hx : 0 ≤ x)
    (hxL : x * ratioInf P < 1) :
    1 / (1 - x * ratioInf P) ≤ ∑' k, recipCoeff P k * x ^ k := by
  have hxL0 : 0 ≤ x * ratioInf P := mul_nonneg hx (ratioInf_nonneg hP)
  have hgeom : ∑' k, (x * ratioInf P) ^ k = 1 / (1 - x * ratioInf P) := by
    rw [tsum_geometric_of_lt_one hxL0 hxL, one_div]
  rw [← hgeom]
  refine (summable_geometric_of_lt_one hxL0 hxL).tsum_le_tsum (fun k => ?_)
    (summable_recip hP hx hxL)
  rw [mul_pow, mul_comm (x ^ k) (ratioInf P ^ k)]
  exact mul_le_mul_of_nonneg_right (pow_ratioInf_le hP k) (by positivity)

/-- **The squeeze.**  On `0 ≤ x < 1/L` the reflected symbol is trapped between `0` and `1 - Lx`. -/
theorem eval_pos_and_le (hP : IsFinitePFPoly P) {x : ℝ} (hx : 0 ≤ x)
    (hxL : x * ratioInf P < 1) :
    0 < P.eval (-x) ∧ P.eval (-x) ≤ 1 - x * ratioInf P := by
  have hlow := tsum_recip_ge hP hx hxL
  have hpos : (0 : ℝ) < 1 / (1 - x * ratioInf P) := by
    refine one_div_pos.mpr ?_
    linarith
  have hH : 0 < ∑' k, recipCoeff P k * x ^ k := lt_of_lt_of_le hpos hlow
  have hid := eval_mul_tsum_recip hP hx hxL
  have hE : P.eval (-x) = 1 / (∑' k, recipCoeff P k * x ^ k) := by
    field_simp
    linarith [hid]
  refine ⟨by rw [hE]; exact one_div_pos.mpr hH, ?_⟩
  rw [hE]
  have h1 : 1 / (∑' k, recipCoeff P k * x ^ k) ≤ 1 / (1 / (1 - x * ratioInf P)) :=
    one_div_le_one_div_of_le hpos hlow
  rw [one_div_one_div] at h1
  exact h1

/-! ### The ratio infimum is positive, and the root -/

/-- **The ratio infimum is positive** for a nonconstant symbol: otherwise the squeeze bounds
`|P(-x)|` by `1` on the whole positive axis, which a nonconstant polynomial does not obey. -/
theorem ratioInf_pos (hP : IsFinitePFPoly P) : 0 < ratioInf P := by
  rcases (ratioInf_nonneg hP).lt_or_eq with hlt | heq
  · exact hlt
  exfalso
  have hL : ratioInf P = 0 := heq.symm
  have hbd : ∀ x : ℝ, 0 ≤ x → |P.eval (-x)| ≤ 1 := by
    intro x hx
    have hxL : x * ratioInf P < 1 := by rw [hL]; simp
    obtain ⟨h1, h2⟩ := eval_pos_and_le hP hx hxL
    rw [hL, mul_zero, sub_zero] at h2
    rw [abs_of_pos h1]
    exact h2
  -- the reflected polynomial has the same degree, so its modulus is unbounded
  have hrefl : ∀ x : ℝ, (P.comp (-Polynomial.X)).eval x = P.eval (-x) := by
    intro x
    rw [Polynomial.eval_comp]
    simp
  have hdegpos : 0 < (P.comp (-Polynomial.X)).degree := by
    rw [← Polynomial.natDegree_pos_iff_degree_pos, Polynomial.natDegree_comp]
    have : (-Polynomial.X : Polynomial ℝ).natDegree = 1 := by simp
    rw [this, mul_one]
    exact hP.deg
  have htend := Polynomial.abs_tendsto_atTop _ hdegpos
  obtain ⟨y, hy1, hy2⟩ := ((htend.eventually_gt_atTop 1).and (eventually_ge_atTop (0 : ℝ))).exists
  rw [hrefl] at hy1
  exact absurd (hbd y hy2) (not_le.mpr hy1)

/-- **A totally positive polynomial symbol has a real negative root**, namely `-1/L` where `L` is
the infimum of the reciprocal-coefficient ratios.

This is the statement the classical proof reaches through Pringsheim's theorem: the singularity of
`1/P(-x)` of smallest modulus lies on the positive axis.  Here it is a squeeze: `0 < P(-x) ≤ 1 - Lx`
on `[0, 1/L)`, and both ends close at `x = 1/L`. -/
theorem eval_neg_inv_ratioInf (hP : IsFinitePFPoly P) : P.eval (-(1 / ratioInf P)) = 0 := by
  have hLpos := ratioInf_pos hP
  set R : ℝ := 1 / ratioInf P with hR
  have hRpos : 0 < R := by rw [hR]; positivity
  have hRL : R * ratioInf P = 1 := by rw [hR]; field_simp
  -- the two one-sided limits
  have hcont : Tendsto (fun y : ℝ => P.eval (-y)) (𝓝[<] R) (𝓝 (P.eval (-R))) := by
    refine Tendsto.mono_left ?_ nhdsWithin_le_nhds
    exact ((Polynomial.continuous P).comp continuous_neg).tendsto R
  have hlin : Tendsto (fun y : ℝ => 1 - y * ratioInf P) (𝓝[<] R) (𝓝 0) := by
    have h : Tendsto (fun y : ℝ => 1 - y * ratioInf P) (𝓝 R) (𝓝 (1 - R * ratioInf P)) := by
      exact (tendsto_const_nhds.sub (tendsto_id.mul tendsto_const_nhds))
    rw [hRL, sub_self] at h
    exact h.mono_left nhdsWithin_le_nhds
  -- on `(0, R)` the squeeze applies
  have hmem : Set.Ioo 0 R ∈ 𝓝[<] R := by
    refine mem_nhdsWithin.mpr ⟨Set.Ioi 0, isOpen_Ioi, hRpos, ?_⟩
    intro y hy
    exact ⟨hy.1, hy.2⟩
  have hub : ∀ᶠ y in 𝓝[<] R, P.eval (-y) ≤ 1 - y * ratioInf P := by
    filter_upwards [hmem] with y hy
    refine (eval_pos_and_le hP hy.1.le ?_).2
    calc y * ratioInf P < R * ratioInf P := by
          exact mul_lt_mul_of_pos_right hy.2 hLpos
      _ = 1 := hRL
  have hlb : ∀ᶠ y in 𝓝[<] R, (0 : ℝ) ≤ P.eval (-y) := by
    filter_upwards [hmem] with y hy
    refine le_of_lt (eval_pos_and_le hP hy.1.le ?_).1
    calc y * ratioInf P < R * ratioInf P := by
          exact mul_lt_mul_of_pos_right hy.2 hLpos
      _ = 1 := hRL
  have hle : P.eval (-R) ≤ 0 := le_of_tendsto_of_tendsto hcont hlin hub
  have hge : (0 : ℝ) ≤ P.eval (-R) := le_of_tendsto_of_tendsto tendsto_const_nhds hcont hlb
  linarith

/-- **The root, stated as an existence.** -/
theorem exists_neg_root (hP : IsFinitePFPoly P) : ∃ x : ℝ, 0 < x ∧ P.eval (-x) = 0 :=
  ⟨1 / ratioInf P, by rw [one_div]; exact inv_pos.mpr (ratioInf_pos hP),
    eval_neg_inv_ratioInf hP⟩



/-! ### The reversed symbol

`IsPF.reverse` says the reversed coefficient sequence is again Pólya-frequency, so the whole
machinery applies to it and produces a *second* real negative root of `P` --- the one at the other
end of the modulus scale.
-/

/-- The reversed symbol, normalized at the origin. -/
noncomputable def revPoly (P : Polynomial ℝ) : Polynomial ℝ :=
  Polynomial.C (P.coeff P.natDegree)⁻¹ * P.reverse

theorem coeff_revPoly (P : Polynomial ℝ) (k : ℕ) :
    (revPoly P).coeff k = revSeq P.coeff P.natDegree k := by
  rw [revPoly, Polynomial.coeff_C_mul, Polynomial.coeff_reverse, revSeq]
  by_cases hk : k ≤ P.natDegree
  · rw [ite_eq_left hk, Polynomial.revAt_le hk, div_eq_inv_mul]
  · rw [ite_eq_right hk, Polynomial.revAt_eq_self_of_lt (not_le.mp hk),
      Polynomial.coeff_eq_zero_of_natDegree_lt (not_le.mp hk), mul_zero]

theorem IsFinitePFPoly.coeff_natDegree_pos (hP : IsFinitePFPoly P) : 0 < P.coeff P.natDegree := by
  have hP0 : P ≠ 0 := by
    intro h
    rw [h] at hP
    have := hP.one
    simp at this
  have hne : P.coeff P.natDegree ≠ 0 := fun hc => hP0 (Polynomial.leadingCoeff_eq_zero.mp hc)
  exact lt_of_le_of_ne (hP.pf.nonneg _) (Ne.symm hne)

/-- **The reversed symbol is again a finite Pólya-frequency symbol.** -/
theorem isFinitePFPoly_revPoly (hP : IsFinitePFPoly P) : IsFinitePFPoly (revPoly P) := by
  have hlead := hP.coeff_natDegree_pos
  have hvan : ∀ n, P.natDegree < n → P.coeff n = 0 := fun n hn =>
    Polynomial.coeff_eq_zero_of_natDegree_lt hn
  have hcoeff : (revPoly P).coeff = revSeq P.coeff P.natDegree := funext (coeff_revPoly P)
  have hzero : (revPoly P).coeff 0 = 1 := by
    rw [hcoeff]
    exact revSeq_zero (ne_of_gt hlead)
  refine ⟨?_, hzero, ?_⟩
  · rw [hcoeff]
    exact hP.pf.reverse hlead hvan
  · -- the top coefficient of the reversal is `1 / (leading coefficient)`
    have htop : (revPoly P).coeff P.natDegree = (P.coeff P.natDegree)⁻¹ := by
      rw [hcoeff, revSeq_of_le (le_refl _), Nat.sub_self, hP.one, one_div]
    have hne : (revPoly P).coeff P.natDegree ≠ 0 := by
      rw [htop]
      exact inv_ne_zero (ne_of_gt hlead)
    exact le_trans hP.deg (Polynomial.le_natDegree_of_ne_zero hne)

/-- **A second real negative root**, from the reversed symbol: `P` vanishes at `-L'` where `L'` is
the ratio infimum of the reversed symbol's reciprocal coefficients.

Together with `eval_neg_inv_ratioInf`, which gives the root `-1/L`, this locates the two extremes of
the modulus scale.  When `L·L' ≠ 1` the two roots are distinct. -/
theorem eval_neg_ratioInf_rev (hP : IsFinitePFPoly P) :
    P.eval (-(ratioInf (revPoly P))) = 0 := by
  have hrev := isFinitePFPoly_revPoly hP
  have hLpos := ratioInf_pos hrev
  have hroot := eval_neg_inv_ratioInf hrev
  -- strip the normalizing constant
  have hlead := hP.coeff_natDegree_pos
  have hrev0 : (Polynomial.C (P.coeff P.natDegree)⁻¹ : Polynomial ℝ) ≠ 0 := by
    rw [Ne, Polynomial.C_eq_zero]
    exact inv_ne_zero (ne_of_gt hlead)
  have hreverse : P.reverse.eval (-(1 / ratioInf (revPoly P))) = 0 := by
    have := hroot
    rw [revPoly, Polynomial.eval_mul, Polynomial.eval_C, mul_eq_zero] at this
    rcases this with h | h
    · exact absurd h (inv_ne_zero (ne_of_gt hlead))
    · exact h
  -- and transfer the root through `reverse`
  set x : ℝ := -(ratioInf (revPoly P)) with hx
  have hxne : x ≠ 0 := by
    rw [hx]
    exact neg_ne_zero.mpr (ne_of_gt hLpos)
  haveI : Invertible x := invertibleOfNonzero hxne
  have hinv : (⅟x : ℝ) = -(1 / ratioInf (revPoly P)) := by
    rw [invOf_eq_inv, hx, one_div]
    simp
  have := (Polynomial.eval₂_reverse_eq_zero_iff (RingHom.id ℝ) x P)
  simp only [Polynomial.eval₂_id, hinv] at this
  exact this.mp hreverse


/-! ### The classification, named, and the degree-two instance

Everything above is the first half of the finite Aissen--Schoenberg--Whitney necessity.  The
statement itself is isolated here as one proposition, so that consumers are written against it and
the remaining work is a single named target rather than a scattered hypothesis.
-/

/-- **The finite Aissen--Schoenberg--Whitney necessity**: every finite Pólya-frequency symbol has
all its complex zeros on the closed negative ray. -/
def FiniteASW : Prop :=
  ∀ P : Polynomial ℝ, IsFinitePFPoly P → RootsInNegRay (P.map (algebraMap ℝ ℂ))

theorem eval_map_of_natDegree_le_two (P : Polynomial ℝ) (h2 : P.natDegree ≤ 2) (z : ℂ) :
    (P.map (algebraMap ℝ ℂ)).eval z
      = ((P.coeff 0 : ℝ) : ℂ) + ((P.coeff 1 : ℝ) : ℂ) * z + ((P.coeff 2 : ℝ) : ℂ) * z ^ 2 := by
  rw [Polynomial.eval_map, Polynomial.eval₂_eq_sum_range' _ (by omega : P.natDegree < 3)]
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]
  simp [algebraMap]

/-- A complex number whose square is a nonnegative real is itself real. -/
theorem im_eq_zero_of_sq_eq_ofReal {w : ℂ} {r : ℝ} (hr : 0 ≤ r) (hw : w ^ 2 = (r : ℂ)) :
    w.im = 0 := by
  have him : 2 * w.re * w.im = 0 := by
    have := congrArg Complex.im hw
    rw [pow_two, Complex.mul_im, Complex.ofReal_im] at this
    linarith
  have hre : w.re ^ 2 - w.im ^ 2 = r := by
    have := congrArg Complex.re hw
    rw [pow_two, Complex.mul_re, Complex.ofReal_re] at this
    nlinarith [this]
  rcases mul_eq_zero.mp him with h | h
  · rcases mul_eq_zero.mp h with h2 | h2
    · norm_num at h2
    · nlinarith [hre, sq_nonneg w.im]
  · exact h

/-- **The degree-two instance of the classification, discharged.**  A real root exists by
`exists_neg_root`, and that alone forces the discriminant: `b² - 4c = (2cx₀ - b)²`.  With the
discriminant nonnegative, `2cz + b` squares to a nonnegative real for every root `z`, hence is real,
hence so is `z`; and a positive `z` would make `1 + bz + cz²` positive. -/
theorem finiteASW_of_natDegree_le_two (hP : IsFinitePFPoly P) (h2 : P.natDegree ≤ 2) :
    RootsInNegRay (P.map (algebraMap ℝ ℂ)) := by
  obtain ⟨x₀, hx₀, hroot⟩ := exists_neg_root hP
  set b : ℝ := P.coeff 1 with hb
  set c : ℝ := P.coeff 2 with hc
  have hb0 : 0 ≤ b := hP.pf.nonneg 1
  have hc0 : 0 ≤ c := hP.pf.nonneg 2
  have h1 : P.coeff 0 = 1 := hP.one
  -- the real root, written out
  have hrooteq : 1 - b * x₀ + c * x₀ ^ 2 = 0 := by
    have := hroot
    rw [Polynomial.eval_eq_sum_range' (by omega : P.natDegree < 3)] at this
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_zero] at this
    rw [h1] at this
    ring_nf at this ⊢
    linarith [this]
  intro z hz
  rw [eval_map_of_natDegree_le_two P h2, h1, ← hb, ← hc] at hz
  push_cast at hz
  rcases eq_or_lt_of_le hc0 with hc0' | hcpos
  · -- the linear case
    have hceq : c = 0 := hc0'.symm
    rw [hceq] at hz hrooteq
    push_cast at hz
    have hbx : b * x₀ = 1 := by linarith [hrooteq]
    have hbne : b ≠ 0 := by
      intro h
      rw [h] at hbx
      norm_num at hbx
    have hzval : z = -((1 / b : ℝ) : ℂ) := by
      have hbC : ((b : ℝ) : ℂ) ≠ 0 := by simpa using hbne
      field_simp at hz ⊢
      push_cast
      field_simp
      linear_combination hz
    rw [hzval]
    refine ⟨by simp, ?_⟩
    simp only [Complex.neg_re, Complex.ofReal_re, neg_nonpos]
    positivity
  · -- the quadratic case
    have hdisc : 0 ≤ b ^ 2 - 4 * c := by
      have : b ^ 2 - 4 * c = (2 * c * x₀ - b) ^ 2 := by nlinarith [hrooteq]
      rw [this]
      exact sq_nonneg _
    have hquad : (c : ℂ) * z ^ 2 + (b : ℂ) * z + 1 = 0 := by linear_combination hz
    have hw : (2 * (c : ℂ) * z + (b : ℂ)) ^ 2 = ((b ^ 2 - 4 * c : ℝ) : ℂ) := by
      push_cast
      linear_combination 4 * (c : ℂ) * hquad
    have him := im_eq_zero_of_sq_eq_ofReal hdisc hw
    have hzim : z.im = 0 := by
      simp only [Complex.add_im, Complex.mul_im, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, Complex.re_ofNat, Complex.im_ofNat] at him
      have hzero : 2 * c * z.im = 0 := by linarith [him]
      have hcne : (2 : ℝ) * c ≠ 0 := by positivity
      exact (mul_eq_zero.mp hzero).resolve_left hcne
    refine ⟨hzim, ?_⟩
    by_contra hpos
    push Not at hpos
    have hzreal : z = ((z.re : ℝ) : ℂ) := by
      apply Complex.ext <;> simp [hzim]
    rw [hzreal] at hquad
    have : (c * z.re ^ 2 + b * z.re + 1 : ℝ) = 0 := by
      have := hquad
      exact_mod_cast this
    nlinarith [this, hpos, hb0, hcpos]

/-- **Wiring**: with the classification, a locally uniform limit of finite Pólya-frequency symbols
is a member of the negative-ray class, so its zeros lie on the ray and `SchoenbergGrowth`'s
conclusions apply with no root hypothesis on the approximants. -/
theorem isNegRayLimit_of_finiteASW (h : FiniteASW) {p : ℕ → Polynomial ℝ}
    (hp : ∀ n, IsFinitePFPoly (p n)) {f : ℂ → ℂ}
    (hconv : TendstoLocallyUniformly
      (fun n z => ((p n).map (algebraMap ℝ ℂ)).eval z) f atTop) :
    IsNegRayLimit f :=
  ⟨fun n => (p n).map (algebraMap ℝ ℂ), fun n => h (p n) (hp n), hconv⟩

/-- The same wiring at degree two, where the classification is discharged rather than assumed. -/
theorem isNegRayLimit_of_natDegree_le_two {p : ℕ → Polynomial ℝ}
    (hp : ∀ n, IsFinitePFPoly (p n)) (h2 : ∀ n, (p n).natDegree ≤ 2) {f : ℂ → ℂ}
    (hconv : TendstoLocallyUniformly
      (fun n z => ((p n).map (algebraMap ℝ ℂ)).eval z) f atTop) :
    IsNegRayLimit f :=
  ⟨fun n => (p n).map (algebraMap ℝ ℂ), fun n => finiteASW_of_natDegree_le_two (hp n) (h2 n),
    hconv⟩

/-! ### Non-vacuity

The hypothesis is inhabited by the smallest finite Pólya-frequency symbol, `1 + αz` with `α > 0`,
where the conclusion is checkable by hand: the reciprocal coefficients are `α^k`, the ratio infimum
is `α`, and the root produced is `-1/α`.
-/

/-- `1 + αz` for `α > 0` is a finite Pólya-frequency symbol. -/
theorem isFinitePFPoly_linear {α : ℝ} (hα : 0 < α) :
    IsFinitePFPoly (Polynomial.C α * Polynomial.X + 1) := by
  set P : Polynomial ℝ := Polynomial.C α * Polynomial.X + 1 with hP
  have hlin : P = Polynomial.C α * Polynomial.X + Polynomial.C 1 := by
    rw [hP, Polynomial.C_1]
  have hcoeff : P.coeff = Shields.rootProdCoeff [α] := by
    funext m
    rw [rootProdCoeff_singleton, hlin]
    match m with
    | 0 => simp
    | 1 => simp [Polynomial.coeff_one]
    | (j + 2) => simp [Polynomial.coeff_one]
  refine ⟨?_, ?_, ?_⟩
  · rw [hcoeff]
    exact isPF_rootProdCoeff (by simpa using hα.le)
  · rw [hcoeff, rootProdCoeff_singleton]
    simp
  · rw [hlin, Polynomial.natDegree_linear (ne_of_gt hα)]

/-- The root the theorem produces at `1 + αz` is `-1/α`, so the statement is not vacuous and its
`ratioInf` is the reciprocal-root modulus it should be. -/
theorem eval_neg_inv_ratioInf_linear {α : ℝ} (hα : 0 < α) :
    (Polynomial.C α * Polynomial.X + 1).eval
      (-(1 / ratioInf (Polynomial.C α * Polynomial.X + 1))) = 0 :=
  eval_neg_inv_ratioInf (isFinitePFPoly_linear hα)

/-! ### Axiom footprint -/

/-- info: 'EdreiClass.recipCoeff_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms recipCoeff_pos

/-- info: 'EdreiClass.pow_ratioInf_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms pow_ratioInf_le

/-- info: 'EdreiClass.eval_mul_tsum_recip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms eval_mul_tsum_recip

/-- info: 'EdreiClass.eval_pos_and_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms eval_pos_and_le

/-- info: 'EdreiClass.ratioInf_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ratioInf_pos

/-- info: 'EdreiClass.eval_neg_inv_ratioInf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms eval_neg_inv_ratioInf

/-- info: 'EdreiClass.exists_neg_root' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms exists_neg_root

/-- info: 'EdreiClass.isFinitePFPoly_revPoly' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms isFinitePFPoly_revPoly

/-- info: 'EdreiClass.eval_neg_ratioInf_rev' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms eval_neg_ratioInf_rev

/-- info: 'EdreiClass.finiteASW_of_natDegree_le_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms finiteASW_of_natDegree_le_two

/-- info: 'EdreiClass.isNegRayLimit_of_finiteASW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms isNegRayLimit_of_finiteASW

end EdreiClass
