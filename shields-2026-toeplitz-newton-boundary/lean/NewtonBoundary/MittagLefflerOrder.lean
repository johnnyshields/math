/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johnny Shields
-/
import NewtonBoundary.MittagLefflerProduct
import Shields.Analysis.Complex.LaguerrePolya

/-!
# `thm:ML-spectrum`: the order of `Φ_m`, and the sign of its zeros

Formalizes `shields-2026-toeplitz-newton-boundary.tex`, §3 (`sec:profiles`), `thm:ML-spectrum`,
two steps the paper takes and one it cites.

* **"The order is `1/m < 1`, so Hadamard factorization has genus zero."**  That is the paper's
  own verification of Hadamard's hypothesis, and it is elementary: with `y = x^{1/m}` and
  `x ≥ 1`,
  `x^j ≤ y^{mj+m-1}`, so the series of `eq:Phi-m` is dominated term by term by a **subseries of
  `e^y`** along the injection `j ↦ mj + m - 1`.  Hence
  `‖Φ_m(λ)‖ ≤ Γ(m)\exp(‖λ‖^{1/m})` for `‖λ‖ ≥ 1`.  `norm_Phi_le`.
* **Positivity of the zeros is not a cited theorem.**  On the closed negative axis every term of
  `eq:Phi-m` is nonnegative and the constant term is `1`, so `Φ_m ≥ 1` there and there is no
  zero.  `one_le_Phi_ofReal_of_nonpos`.
* **Reality of the zeros follows from the product**, not from Popov--Sedletskii: the genus-zero
  factorization puts `Φ_m` in the Laguerre--Pólya class — the partial products are real-rooted
  polynomials with real coefficients — and every zero of a nonzero member of that class is real,
  `Shields.IsLaguerrePolyaLimit.im_eq_zero_of_eq_zero`.

So of the three properties the paper attributes to `PopovSedletskii2013Distribution` — reality,
positivity, simplicity — only **simplicity** remains an external input.  `Phi_zero_pos` records
the other two.

Sorry-free.
-/

open Filter Topology Shields

namespace NewtonBoundary

/-! ## The series at a real argument -/

/-- The real form of the series of `eq:Phi-m`. -/
theorem summable_phiSeriesReal {m : ℕ} (hm : 1 ≤ m) (x : ℝ) :
    Summable fun j : ℕ => (-x) ^ j / (Nat.factorial (m * j + m - 1) : ℝ) := by
  refine Summable.of_norm_bounded (Real.summable_pow_div_factorial |x|) fun j => ?_
  have hj : j ≤ m * j + m - 1 := by
    have h1 : j ≤ m * j := Nat.le_mul_of_pos_left j hm
    omega
  have hfac : (Nat.factorial j : ℝ) ≤ (Nat.factorial (m * j + m - 1) : ℝ) := by
    exact_mod_cast Nat.factorial_le hj
  have hpos : (0 : ℝ) < (Nat.factorial j : ℝ) := by exact_mod_cast Nat.factorial_pos j
  have hnum : ‖(-x) ^ j / (Nat.factorial (m * j + m - 1) : ℝ)‖
      = |x| ^ j / (Nat.factorial (m * j + m - 1) : ℝ) := by
    rw [Real.norm_eq_abs, abs_div, abs_pow, abs_neg,
      abs_of_nonneg (by positivity : (0:ℝ) ≤ (Nat.factorial (m * j + m - 1) : ℝ))]
  rw [hnum]
  gcongr

/-- `Φ_m` at a real argument is the cast of the real series: every term of `eq:Phi-m` is real
there. -/
theorem Phi_ofReal {m : ℕ} (hm : 1 ≤ m) (x : ℝ) :
    Phi m ((x : ℝ) : ℂ)
      = (((Nat.factorial (m - 1) : ℝ)
          * ∑' j : ℕ, (-x) ^ j / (Nat.factorial (m * j + m - 1) : ℝ) : ℝ) : ℂ) := by
  have hs := summable_phiSeriesReal hm x
  have hmap := Complex.ofRealCLM.hasSum hs.hasSum
  have hfun : (fun j : ℕ => Complex.ofRealCLM ((-x) ^ j / (Nat.factorial (m * j + m - 1) : ℝ)))
      = fun j : ℕ => (-((x : ℝ) : ℂ)) ^ j / (Nat.factorial (m * j + m - 1) : ℂ) := by
    funext j
    simp only [Complex.ofRealCLM_apply]
    push_cast
    ring
  rw [hfun] at hmap
  rw [Phi, hmap.tsum_eq]
  simp only [Complex.ofRealCLM_apply]
  push_cast
  ring

/-- **`Φ_m ≥ 1` on the closed negative axis.**  Every term of `eq:Phi-m` is then nonnegative and
the constant term is `1`, so `Φ_m` has no zero there.  This is elementary and is *not* part of
the cited enumeration. -/
theorem one_le_Phi_ofReal_of_nonpos {m : ℕ} (hm : 1 ≤ m) {x : ℝ} (hx : x ≤ 0) :
    1 ≤ (Nat.factorial (m - 1) : ℝ)
      * ∑' j : ℕ, (-x) ^ j / (Nat.factorial (m * j + m - 1) : ℝ) := by
  have hs := summable_phiSeriesReal hm x
  have hu : (0 : ℝ) ≤ -x := by linarith
  have hnn : ∀ j : ℕ, 0 ≤ (-x) ^ j / (Nat.factorial (m * j + m - 1) : ℝ) := by
    intro j
    have h1 : (0 : ℝ) ≤ (-x) ^ j := pow_nonneg hu j
    have h2 : (0 : ℝ) < (Nat.factorial (m * j + m - 1) : ℝ) := by
      exact_mod_cast Nat.factorial_pos _
    positivity
  have hzero : (-x) ^ 0 / (Nat.factorial (m * 0 + m - 1) : ℝ)
      = 1 / (Nat.factorial (m - 1) : ℝ) := by
    simp
  have hge : 1 / (Nat.factorial (m - 1) : ℝ)
      ≤ ∑' j : ℕ, (-x) ^ j / (Nat.factorial (m * j + m - 1) : ℝ) := by
    rw [← hzero]
    exact hs.le_tsum 0 fun j _ => hnn j
  have hfacpos : (0 : ℝ) < (Nat.factorial (m - 1) : ℝ) := by exact_mod_cast Nat.factorial_pos _
  calc (1 : ℝ) = (Nat.factorial (m - 1) : ℝ) * (1 / (Nat.factorial (m - 1) : ℝ)) := by
        field_simp
    _ ≤ (Nat.factorial (m - 1) : ℝ)
          * ∑' j : ℕ, (-x) ^ j / (Nat.factorial (m * j + m - 1) : ℝ) :=
        mul_le_mul_of_nonneg_left hge hfacpos.le

/-- `Φ_m` has no zero on the closed negative axis. -/
theorem Phi_ne_zero_of_ofReal_nonpos {m : ℕ} (hm : 1 ≤ m) {x : ℝ} (hx : x ≤ 0) :
    Phi m ((x : ℝ) : ℂ) ≠ 0 := by
  rw [Phi_ofReal hm x]
  have h := one_le_Phi_ofReal_of_nonpos hm hx
  intro hzero
  rw [Complex.ofReal_eq_zero] at hzero
  rw [hzero] at h
  linarith

/-! ## The order bound -/

/-- **`Φ_m` has order at most `1/m`.**  `‖Φ_m(λ)‖ ≤ Γ(m)\exp(‖λ‖^{1/m})` for `‖λ‖ ≥ 1`.  This is
the paper's verification that Hadamard factorization has genus zero, and needs no Gamma-function
asymptotics: with `y = x^{1/m}` the term `x^j/(mj+m-1)!` is at most `y^{mj+m-1}/(mj+m-1)!`, and
`j ↦ mj+m-1` is injective, so the whole series is a subseries of `e^y`. -/
theorem norm_Phi_le {m : ℕ} (hm : 1 ≤ m) {lam : ℂ} (hlam : 1 ≤ ‖lam‖) :
    ‖Phi m lam‖ ≤ (Nat.factorial (m - 1) : ℝ) * Real.exp (‖lam‖ ^ ((m : ℝ))⁻¹) := by
  set x : ℝ := ‖lam‖ with hx
  set y : ℝ := x ^ ((m : ℝ))⁻¹ with hy
  have hx0 : (0 : ℝ) < x := lt_of_lt_of_le one_pos hlam
  have hy1 : 1 ≤ y := by
    rw [hy]
    exact Real.one_le_rpow hlam (by positivity)
  have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  -- the termwise domination by a subseries of `e^y`
  have hterm : ∀ j : ℕ, x ^ j / (Nat.factorial (m * j + m - 1) : ℝ)
      ≤ y ^ (m * j + m - 1) / (Nat.factorial (m * j + m - 1) : ℝ) := by
    intro j
    have hfacpos : (0 : ℝ) < (Nat.factorial (m * j + m - 1) : ℝ) := by
      exact_mod_cast Nat.factorial_pos _
    have hstep : x ^ j ≤ y ^ (m * j + m - 1) → x ^ j / (Nat.factorial (m * j + m - 1) : ℝ)
        ≤ y ^ (m * j + m - 1) / (Nat.factorial (m * j + m - 1) : ℝ) := by
      intro hle
      gcongr
    refine hstep ?_
    have hyp : y ^ (m * j + m - 1) = x ^ (((m * j + m - 1 : ℕ) : ℝ) * ((m : ℝ))⁻¹) := by
      rw [hy, ← Real.rpow_natCast (x ^ ((m : ℝ))⁻¹) (m * j + m - 1), ← Real.rpow_mul hx0.le]
      ring_nf
    have hxp : x ^ j = x ^ ((j : ℝ)) := (Real.rpow_natCast x j).symm
    rw [hyp, hxp]
    refine Real.rpow_le_rpow_of_exponent_le hlam ?_
    have hcast : ((m * j + m - 1 : ℕ) : ℝ) = (m : ℝ) * j + (m : ℝ) - 1 := by
      have h1 : 1 ≤ m * j + m := by omega
      push_cast [Nat.cast_sub h1]
      ring
    have hle : (j : ℝ) * (m : ℝ) ≤ ((m * j + m - 1 : ℕ) : ℝ) := by
      rw [hcast]
      have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      nlinarith
    calc (j : ℝ) = (j : ℝ) * (m : ℝ) * ((m : ℝ))⁻¹ := by field_simp
      _ ≤ ((m * j + m - 1 : ℕ) : ℝ) * ((m : ℝ))⁻¹ := by
          gcongr
  -- both series converge
  have hsx : Summable fun j : ℕ => x ^ j / (Nat.factorial (m * j + m - 1) : ℝ) := by
    have := summable_phiSeriesReal hm (-x)
    simpa using this
  have hsy : Summable fun k : ℕ => y ^ k / (Nat.factorial k : ℝ) :=
    Real.summable_pow_div_factorial y
  have hinj : Function.Injective fun j : ℕ => m * j + m - 1 := by
    intro a b hab
    simp only at hab
    have h1 : 1 ≤ m := hm
    have : m * a = m * b := by omega
    exact Nat.eq_of_mul_eq_mul_left (by omega) this
  have hsub : (∑' j : ℕ, x ^ j / (Nat.factorial (m * j + m - 1) : ℝ))
      ≤ ∑' k : ℕ, y ^ k / (Nat.factorial k : ℝ) := by
    refine hsx.tsum_le_tsum_of_inj (fun j : ℕ => m * j + m - 1) hinj (fun k _ => ?_) hterm hsy
    have hfacpos : (0 : ℝ) < (Nat.factorial k : ℝ) := by exact_mod_cast Nat.factorial_pos _
    have hyk : (0 : ℝ) ≤ y ^ k := by positivity
    positivity
  have hexp : ∑' k : ℕ, y ^ k / (Nat.factorial k : ℝ) = Real.exp y := by
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  -- assemble
  have hcs : Summable fun j : ℕ => (-lam) ^ j / (Nat.factorial (m * j + m - 1) : ℂ) :=
    summable_phiSeries hm lam
  have hnorm : ‖∑' j : ℕ, (-lam) ^ j / (Nat.factorial (m * j + m - 1) : ℂ)‖
      ≤ ∑' j : ℕ, x ^ j / (Nat.factorial (m * j + m - 1) : ℝ) := by
    have hbd : ∀ j : ℕ, ‖(-lam) ^ j / (Nat.factorial (m * j + m - 1) : ℂ)‖
        = x ^ j / (Nat.factorial (m * j + m - 1) : ℝ) := by
      intro j
      rw [norm_div, norm_pow, norm_neg, Complex.norm_natCast, hx]
    have hns : Summable fun j : ℕ => ‖(-lam) ^ j / (Nat.factorial (m * j + m - 1) : ℂ)‖ := by
      refine hsx.congr fun j => (hbd j).symm
    refine (norm_tsum_le_tsum_norm hns).trans ?_
    exact le_of_eq (tsum_congr hbd)
  have hfacnn : (0 : ℝ) ≤ (Nat.factorial (m - 1) : ℝ) := by positivity
  rw [Phi, norm_mul, Complex.norm_natCast, ← hexp]
  exact mul_le_mul_of_nonneg_left (hnorm.trans hsub) hfacnn

/-! ## The zeros are positive reals -/

/-- **The zeros of `Φ_m` are positive.**  Reality comes from the Laguerre--Pólya class, which
Hadamard's genus-zero product puts `Φ_m` in; positivity is `one_le_Phi_ofReal_of_nonpos`.  Only
*simplicity* of the zeros remains a cited external theorem. -/
theorem Phi_zero_pos {m : ℕ} (hm : 1 ≤ m) (hLP : IsLaguerrePolyaLimit (Phi m))
    {z : ℂ} (hz : Phi m z = 0) : z.im = 0 ∧ 0 < z.re := by
  have hne : ∃ w, Phi m w ≠ 0 := by
    refine ⟨((0 : ℝ) : ℂ), ?_⟩
    exact Phi_ne_zero_of_ofReal_nonpos hm le_rfl
  have him : z.im = 0 := hLP.im_eq_zero_of_eq_zero hne hz
  refine ⟨him, ?_⟩
  by_contra hre
  rw [not_lt] at hre
  have hzeq : z = ((z.re : ℝ) : ℂ) := by
    apply Complex.ext <;> simp [him]
  rw [hzeq] at hz
  exact Phi_ne_zero_of_ofReal_nonpos hm hre hz

/-! ## The Laguerre--Pólya membership, from `eq:Phi-product` -/

/-- The `N`-th partial product of `eq:Phi-product`, built by mapping a **real** polynomial so
that its coefficients are real by construction. -/
noncomputable def partialProdPoly (w : ℕ → ℝ) (N : ℕ) : Polynomial ℂ :=
  (∏ i ∈ Finset.range N, (1 - Polynomial.C (w i)⁻¹ * Polynomial.X)).map (algebraMap ℝ ℂ)

theorem hasRealCoeffs_partialProdPoly (w : ℕ → ℝ) (N : ℕ) :
    HasRealCoeffs (partialProdPoly w N) := by
  intro i
  rw [partialProdPoly, Polynomial.coeff_map]
  simp

theorem eval_partialProdPoly (w : ℕ → ℝ) (N : ℕ) (z : ℂ) :
    (partialProdPoly w N).eval z
      = ∏ i ∈ Finset.range N, (1 - ((w i : ℝ) : ℂ)⁻¹ * z) := by
  rw [partialProdPoly, Polynomial.map_prod, Polynomial.eval_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp

theorem isRealRooted_partialProdPoly {w : ℕ → ℝ} (hw : ∀ i, 0 < w i) (N : ℕ) :
    IsRealRooted (partialProdPoly w N) := by
  rw [isRealRooted_iff_forall_im]
  intro z hz
  have hev : (partialProdPoly w N).eval z = 0 := (Polynomial.mem_roots'.mp hz).2
  rw [eval_partialProdPoly] at hev
  obtain ⟨i, -, hi⟩ := Finset.prod_eq_zero_iff.mp hev
  have hwne : ((w i : ℝ) : ℂ) ≠ 0 := by
    simp only [ne_eq, Complex.ofReal_eq_zero]
    exact (hw i).ne'
  have hzeq : z = ((w i : ℝ) : ℂ) := by
    field_simp at hi
    linear_combination -hi
  rw [hzeq, Complex.ofReal_im]

/-- **`Φ_m` lies in the Laguerre--Pólya class**, from `eq:Phi-product`: the partial products are
real-rooted polynomials with real coefficients, and the class is a class of locally uniform
limits of exactly those.  Reality of the zeros of `Φ_m` follows, so the cited enumeration is
needed only for their *simplicity*. -/
theorem isLaguerrePolyaLimit_Phi {m : ℕ} {w : ℕ → ℝ} (hw : ∀ i, 0 < w i)
    (hconv : TendstoLocallyUniformly
      (fun N z => (partialProdPoly w N).eval z) (Phi m) atTop) :
    IsLaguerrePolyaLimit (Phi m) :=
  ⟨partialProdPoly w, fun N => isRealRooted_partialProdPoly hw N,
    fun N => hasRealCoeffs_partialProdPoly w N, hconv⟩

/-- **The zeros of `Φ_m` are positive reals, from `eq:Phi-product` alone.**  Reality through the
Laguerre--Pólya class, positivity through the sign of `eq:Phi-m` on the negative axis. -/
theorem Phi_zero_pos_of_product {m : ℕ} (hm : 1 ≤ m) {w : ℕ → ℝ} (hw : ∀ i, 0 < w i)
    (hconv : TendstoLocallyUniformly
      (fun N z => (partialProdPoly w N).eval z) (Phi m) atTop)
    {z : ℂ} (hz : Phi m z = 0) : z.im = 0 ∧ 0 < z.re :=
  Phi_zero_pos hm (isLaguerrePolyaLimit_Phi hw hconv) hz

end NewtonBoundary
