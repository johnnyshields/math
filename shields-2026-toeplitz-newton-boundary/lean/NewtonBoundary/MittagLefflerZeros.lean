import NewtonBoundary.MittagLeffler
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Root-of-unity filtering and the two-term zero pattern of `Φ_m`

Formalizes `shields-2026-toeplitz-newton-boundary.tex`, §3 «Finite Newton-face classification of
local profiles» (`sec:profiles`), `thm:ML-spectrum` (`eq:root-unity-ML`, `eq:ML-two-term`,
`eq:ML-two-term-zeros`, `eq:ML-gap`).

For integer `m ≥ 2` the profile `Φ_m(λ) = Γ(m)E_{m,m}(-λ)` of `eq:Phi-m` has `Γ(m) = (m-1)!` and
`Γ(mj+m) = (mj+m-1)!`, so it is the entire series `(m-1)! Σ_j (-λ)^j/(mj+m-1)!`.  What is proved
here:

* `Phi_root_unity_cleared` — `eq:root-unity-ML` in the form cleared of the negative power
  `s^{1-m}`, valid for every `s : ℂ` including `s = 0`; `Phi_root_unity` is the displayed
  quotient form for `s ≠ 0`.
* `mlRoot_two_term` — `eq:ML-two-term`, the dominant conjugate pair `ω_0, ω_{m-1}` summing to
  `2e^{s\cos(π/m)}\cos(s\sin(π/m) + π/m)` for real `s`.
* `two_term_cos_zero_iff` and `two_term_zero_iff` — `eq:ML-two-term-zeros`, the positive zeros of
  the two-term function as the exact arithmetic progression `π/\sin(π/m) · (j + 1/2 - 1/m)`.
* `mlGap_pos` — `eq:ML-gap`, positivity of `ϰ_m = \cos(π/m) - \cos(3π/m)` for `m ≥ 3`.
* `mlRoot_re_le`, `norm_mlRoot_mul_exp_le`, `exp_mul_cos_three_eq` — the dominance behind
  `eq:ML-gap`: the `m-2` subdominant exponents have real part at most `\cos(3π/m)`, so each of
  their terms is bounded by the dominant scale times `e^{-ϰ_m s}`.

**Scope.** The passage from the two-term zeros to the zeros of `Φ_m` itself is not here.  That is
the Rouché transfer of `thm:ML-spectrum`, together with `eq:ML-zero-asymptotic` and the
Popov--Sedletskii input giving reality and simplicity of the `w_{m,j}`; none of those is
formalized.  The `m = 2` profile `Φ_2(λ) = \sinc\sqrt λ` and its zeros are in
`NewtonBoundary.MittagLeffler`.  The paper has no `Appendix B` and no `app:ML` label — its
appendices are `app:Newton-proof` and `app:notation` — so the citations above are to §3 only.

Sorry-free.
-/

namespace NewtonBoundary

open Finset

/-- The angle `(2ν+1)π/m` carried by the exponent `ω_ν` of `eq:root-unity-ML`. -/
noncomputable def mlAngle (m ν : ℕ) : ℝ := (2 * ν + 1) * Real.pi / m

/-- The exponent `ω_ν = e^{(2ν+1)πi/m}` of `eq:root-unity-ML`. -/
noncomputable def mlRoot (m ν : ℕ) : ℂ := Complex.exp (mlAngle m ν * Complex.I)

/-- The spectral gap `ϰ_m = \cos(π/m) - \cos(3π/m)` of `eq:ML-gap`. -/
noncomputable def mlGap (m : ℕ) : ℝ := Real.cos (Real.pi / m) - Real.cos (3 * Real.pi / m)

/-- `Φ_m(λ) = Γ(m)E_{m,m}(-λ)` of `eq:Phi-m`, written for integer `m ≥ 1` through
`Γ(m) = (m-1)!` and `Γ(mj+m) = (mj+m-1)!`.

**This body is load-bearing outside this module.**  `RepeatedFactor.Phi_eq_mlSeries` is proved
by `rfl`, which is what certifies that the transverse-face profile and this `Φ_m` are the same
function rather than two lookalikes.  The price is that changing the shape of the expression
below — reassociating the factorial cast, moving the sign inside the summand — breaks
`RepeatedFactor.Phi_zero`, `faceProfile_one_div` and `faceProfile_pred_div`, even for a change
that is propositionally an identity.  A restatement therefore has to go through those three, or
weaken `Phi_eq_mlSeries` to a proof through the series first. -/
noncomputable def Phi (m : ℕ) (lam : ℂ) : ℂ :=
  (Nat.factorial (m - 1) : ℂ) * ∑' j : ℕ, (-lam) ^ j / (Nat.factorial (m * j + m - 1) : ℂ)

section Series

variable {m : ℕ}

/-- The series of `eq:Phi-m` converges: its terms are dominated by those of `e^{|λ|}`. -/
theorem summable_phiSeries (hm : 1 ≤ m) (lam : ℂ) :
    Summable fun j : ℕ => (-lam) ^ j / (Nat.factorial (m * j + m - 1) : ℂ) := by
  refine Summable.of_norm_bounded (Real.summable_pow_div_factorial ‖lam‖) fun j => ?_
  have hj : j ≤ m * j + m - 1 := by
    have h1 : j ≤ m * j := Nat.le_mul_of_pos_left j hm
    omega
  have hfac : (Nat.factorial j : ℝ) ≤ (Nat.factorial (m * j + m - 1) : ℝ) := by
    exact_mod_cast Nat.factorial_le hj
  have hpos : (0 : ℝ) < (Nat.factorial j : ℝ) := by
    exact_mod_cast Nat.factorial_pos j
  rw [norm_div, norm_pow, norm_neg, Complex.norm_natCast]
  gcongr

end Series

section RootFiltering

variable {m : ℕ}

/-- The geometric sum of the `m`-th roots of unity: `Σ_{ν<m} ζ^{νa}` is `m` when `m ∣ a` and `0`
otherwise. -/
theorem sum_pow_primitiveRoot (hm : m ≠ 0) (a : ℕ) :
    ∑ ν ∈ range m, (Complex.exp (2 * Real.pi * Complex.I / m)) ^ (ν * a)
      = if m ∣ a then (m : ℂ) else 0 := by
  set ξ : ℂ := Complex.exp (2 * Real.pi * Complex.I / m) with hξ
  have hprim : IsPrimitiveRoot ξ m := Complex.isPrimitiveRoot_exp m hm
  have hpow : ∀ ν : ℕ, ξ ^ (ν * a) = (ξ ^ a) ^ ν := fun ν => by rw [mul_comm ν a, pow_mul]
  simp_rw [hpow]
  by_cases hd : m ∣ a
  · rw [ite_eq_left hd, (hprim.pow_eq_one_iff_dvd a).mpr hd]
    simp
  · have h1 : ξ ^ a ≠ 1 := fun h => hd ((hprim.pow_eq_one_iff_dvd a).mp h)
    have h2 : (ξ ^ a) ^ m = 1 := by
      rw [← pow_mul, mul_comm, pow_mul, hprim.pow_eq_one, one_pow]
    rw [ite_eq_right hd, geom_sum_eq h1, h2, sub_self, zero_div]

/-- `ω_ν^n` split into the `ν`-free phase `e^{nπi/m}` and a power of `e^{2πi/m}`. -/
theorem mlRoot_pow (hm : m ≠ 0) (ν n : ℕ) :
    mlRoot m ν ^ n
      = Complex.exp ((n * Real.pi / m : ℝ) * Complex.I)
          * (Complex.exp (2 * Real.pi * Complex.I / m)) ^ (ν * n) := by
  have hm' : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm
  rw [mlRoot, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add]
  congr 1
  simp only [mlAngle]
  push_cast
  field_simp
  ring

/-- Root-of-unity filtering: `Σ_{ν<m} ω_ν^n` vanishes unless `m ∣ n`. -/
theorem sum_mlRoot_pow (hm : m ≠ 0) (n : ℕ) :
    ∑ ν ∈ range m, mlRoot m ν ^ n
      = if m ∣ n then (m : ℂ) * Complex.exp ((n * Real.pi / m : ℝ) * Complex.I) else 0 := by
  simp_rw [mlRoot_pow hm]
  rw [← Finset.mul_sum, sum_pow_primitiveRoot hm n]
  by_cases hd : m ∣ n <;> simp [hd, mul_comm]

end RootFiltering

section RootUnityML

variable {m : ℕ}

/-- `eq:root-unity-ML`, cleared of the negative power `s^{1-m}`:
`s^{m-1}Φ_m(s^m)·m = -Γ(m)Σ_{ν<m}ω_ν e^{sω_ν}`, valid for every `s : ℂ`. -/
theorem Phi_root_unity_cleared (hm : 2 ≤ m) (s : ℂ) :
    s ^ (m - 1) * Phi m (s ^ m) * m
      = -(Nat.factorial (m - 1) : ℂ)
          * ∑ ν ∈ range m, mlRoot m ν * Complex.exp (s * mlRoot m ν) := by
  classical
  have hm0 : m ≠ 0 := by omega
  obtain ⟨F, hF⟩ : ∃ F : ℕ → ℂ, F = fun k : ℕ => (s ^ k / (Nat.factorial k : ℂ)) *
      (if m ∣ (k + 1) then
        (m : ℂ) * Complex.exp ((((k + 1 : ℕ) : ℝ) * Real.pi / m : ℝ) * Complex.I) else 0) :=
    ⟨_, rfl⟩
  -- The exponential sum, expanded coefficientwise and filtered.
  have hsum : HasSum F (∑ ν ∈ range m, mlRoot m ν * Complex.exp (s * mlRoot m ν)) := by
    have hν : ∀ ν ∈ range m,
        HasSum (fun k : ℕ => mlRoot m ν * ((s * mlRoot m ν) ^ k / (Nat.factorial k : ℂ)))
          (mlRoot m ν * Complex.exp (s * mlRoot m ν)) := fun ν _ =>
      HasSum.mul_left _ (by
        rw [Complex.exp_eq_exp_ℂ]; exact NormedSpace.expSeries_div_hasSum_exp _)
    have h2 := hasSum_sum hν
    have hfun : (fun k : ℕ => ∑ ν ∈ range m,
        mlRoot m ν * ((s * mlRoot m ν) ^ k / (Nat.factorial k : ℂ))) = F := by
      funext k
      have hstep : ∀ ν : ℕ, mlRoot m ν * ((s * mlRoot m ν) ^ k / (Nat.factorial k : ℂ))
          = (s ^ k / (Nat.factorial k : ℂ)) * mlRoot m ν ^ (k + 1) := by
        intro ν; rw [mul_pow, pow_succ]; ring
      rw [Finset.sum_congr rfl fun ν _ => hstep ν, ← Finset.mul_sum, sum_mlRoot_pow hm0 (k + 1),
        hF]
    rwa [hfun] at h2
  -- Only the indices `k = mj + m - 1` survive the filter.
  have hginj : Function.Injective fun j : ℕ => m * j + (m - 1) := fun a b hab => by
    simpa using Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hm0) (Nat.add_right_cancel hab)
  have hvanish : ∀ k : ℕ, k ∉ Set.range (fun j : ℕ => m * j + (m - 1)) → F k = 0 := by
    intro k hk
    have hnd : ¬ m ∣ (k + 1) := by
      rintro ⟨c, hc⟩
      have hc0 : c ≠ 0 := by rintro rfl; simp at hc
      obtain ⟨d, rfl⟩ : ∃ d, c = d + 1 := ⟨c - 1, by omega⟩
      refine hk ⟨d, ?_⟩
      change m * d + (m - 1) = k
      have hmul : m * (d + 1) = m * d + m := by ring
      omega
    simp [hF, hnd]
  have hreindex : HasSum (fun j : ℕ => F (m * j + (m - 1)))
      (∑ ν ∈ range m, mlRoot m ν * Complex.exp (s * mlRoot m ν)) :=
    (hginj.hasSum_iff hvanish).mpr hsum
  -- The surviving coefficients are exactly the terms of `Φ_m(s^m)` up to `-(m-1)!`.
  have hPhi : HasSum (fun j : ℕ =>
      s ^ (m - 1) * (Nat.factorial (m - 1) : ℂ) * m *
        ((-(s ^ m)) ^ j / (Nat.factorial (m * j + m - 1) : ℂ)))
      (s ^ (m - 1) * Phi m (s ^ m) * m) := by
    have hbase := (summable_phiSeries (m := m) (by omega) (s ^ m)).hasSum
    have h3 := hbase.mul_left (s ^ (m - 1) * (Nat.factorial (m - 1) : ℂ) * m)
    have heq : s ^ (m - 1) * (Nat.factorial (m - 1) : ℂ) * m *
        (∑' j : ℕ, (-(s ^ m)) ^ j / (Nat.factorial (m * j + m - 1) : ℂ))
          = s ^ (m - 1) * Phi m (s ^ m) * m := by
      simp only [Phi]; ring
    rwa [heq] at h3
  have hmatch : ∀ j : ℕ,
      s ^ (m - 1) * (Nat.factorial (m - 1) : ℂ) * m *
          ((-(s ^ m)) ^ j / (Nat.factorial (m * j + m - 1) : ℂ))
        = -(Nat.factorial (m - 1) : ℂ) * F (m * j + (m - 1)) := by
    intro j
    have hmul : m * (j + 1) = m * j + m := by ring
    have hidx : m * j + (m - 1) + 1 = m * (j + 1) := by omega
    have hdvd : m ∣ (m * j + (m - 1) + 1) := ⟨j + 1, hidx⟩
    have hfacidx : m * j + (m - 1) = m * j + m - 1 := by omega
    have hphase : Complex.exp ((((m * j + (m - 1) + 1 : ℕ) : ℝ) * Real.pi / m : ℝ) * Complex.I)
        = (-1) ^ (j + 1) := by
      rw [hidx]
      have hm' : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm0
      rw [show ((((m * (j + 1) : ℕ) : ℝ) * Real.pi / m : ℝ) : ℂ) * Complex.I
          = ((j : ℂ) + 1) * (Real.pi * Complex.I) by push_cast; field_simp]
      rw [show ((j : ℂ) + 1) = ((j + 1 : ℕ) : ℂ) by push_cast; ring,
        Complex.exp_nat_mul, Complex.exp_pi_mul_I]
    rw [hF]
    simp only [ite_eq_left hdvd, hphase]
    rw [hfacidx.symm, neg_pow, pow_succ]
    have hpow : s ^ (m - 1) * (s ^ m) ^ j = s ^ (m * j + (m - 1)) := by
      rw [← pow_mul, add_comm, pow_add]
    field_simp
    rw [← hpow]
    ring
  have hfinal : HasSum (fun j : ℕ => -(Nat.factorial (m - 1) : ℂ) * F (m * j + (m - 1)))
      (s ^ (m - 1) * Phi m (s ^ m) * m) := by
    simpa only [hmatch] using hPhi
  exact hfinal.unique (hreindex.mul_left _)

/-- `eq:root-unity-ML` as displayed:
`Φ_m(s^m) = -(Γ(m)/m)s^{1-m}Σ_{ν<m}ω_ν e^{sω_ν}` for `s ≠ 0`. -/
theorem Phi_root_unity (hm : 2 ≤ m) {s : ℂ} (hs : s ≠ 0) :
    Phi m (s ^ m)
      = -((Nat.factorial (m - 1) : ℂ) / m) * s ^ (1 - (m : ℤ))
          * ∑ ν ∈ range m, mlRoot m ν * Complex.exp (s * mlRoot m ν) := by
  have hkey := Phi_root_unity_cleared hm s
  have hmc : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsp : s ^ (m - 1) ≠ 0 := pow_ne_zero _ hs
  have hz : s ^ (1 - (m : ℤ)) = (s ^ (m - 1))⁻¹ := by
    rw [show (1 - (m : ℤ)) = -((m - 1 : ℕ) : ℤ) by omega, zpow_neg, zpow_natCast]
  obtain ⟨S, hS⟩ : ∃ S : ℂ,
      ∑ ν ∈ range m, mlRoot m ν * Complex.exp (s * mlRoot m ν) = S := ⟨_, rfl⟩
  rw [hS] at hkey ⊢
  rw [hz]
  field_simp
  linear_combination hkey

end RootUnityML

section TwoTerm

variable {m : ℕ}

theorem mlAngle_zero (m : ℕ) : mlAngle m 0 = Real.pi / m := by
  simp [mlAngle]

theorem mlAngle_last (hm : 1 ≤ m) : mlAngle m (m - 1) = 2 * Real.pi - Real.pi / m := by
  have hm' : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hcast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
    push_cast [Nat.cast_sub hm]; ring
  simp only [mlAngle, hcast]
  field_simp
  ring

/-- The two exponents of maximal real part are conjugate: `ω_{m-1} = \overline{ω_0}`. -/
theorem mlRoot_last_eq_conj (hm : 1 ≤ m) :
    mlRoot m (m - 1) = (starRingEnd ℂ) (mlRoot m 0) := by
  rw [mlRoot, mlRoot, ← Complex.exp_conj, mlAngle_zero m, mlAngle_last hm, map_mul,
    Complex.conj_I, Complex.conj_ofReal,
    show ((2 * Real.pi - Real.pi / m : ℝ) : ℂ) * Complex.I
      = (1 : ℕ) * (2 * Real.pi * Complex.I) + (-(Real.pi / m : ℝ) * Complex.I) by push_cast; ring,
    Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, one_mul]
  push_cast
  ring_nf

/-- `eq:ML-two-term`: for real `s` the dominant conjugate pair contributes
`2e^{s\cos(π/m)}\cos(s\sin(π/m) + π/m)`. -/
theorem mlRoot_two_term (hm : 1 ≤ m) (s : ℝ) :
    mlRoot m 0 * Complex.exp (s * mlRoot m 0)
        + mlRoot m (m - 1) * Complex.exp (s * mlRoot m (m - 1))
      = ((2 * Real.exp (s * Real.cos (Real.pi / m))
            * Real.cos (s * Real.sin (Real.pi / m) + Real.pi / m) : ℝ) : ℂ) := by
  set θ : ℝ := Real.pi / m with hθ
  have h0 : mlRoot m 0 = Complex.exp ((θ : ℝ) * Complex.I) := by
    rw [mlRoot, mlAngle_zero m]
  set w : ℂ := ((s * Real.cos θ : ℝ) : ℂ) + ((s * Real.sin θ + θ : ℝ) : ℂ) * Complex.I with hw
  have hwre : w.re = s * Real.cos θ := by
    rw [hw, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring
  have hwim : w.im = s * Real.sin θ + θ := by
    rw [hw, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring
  have hz : mlRoot m 0 * Complex.exp ((s : ℂ) * mlRoot m 0) = Complex.exp w := by
    rw [h0, ← Complex.exp_add]
    congr 1
    rw [Complex.exp_mul_I, hw, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    push_cast
    ring
  have hstar : mlRoot m (m - 1) * Complex.exp ((s : ℂ) * mlRoot m (m - 1))
      = (starRingEnd ℂ) (mlRoot m 0 * Complex.exp ((s : ℂ) * mlRoot m 0)) := by
    rw [map_mul, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, ← mlRoot_last_eq_conj hm]
  rw [hstar, hz, Complex.add_conj, Complex.ofReal_inj, Complex.exp_re, hwre, hwim]
  ring

end TwoTerm

section TwoTermZeros

variable {m : ℕ}

theorem sin_pi_div_pos (hm : 2 ≤ m) : 0 < Real.sin (Real.pi / m) := by
  have hm0 : (0 : ℝ) < m := by
    have : (2 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  refine Real.sin_pos_of_pos_of_lt_pi (by positivity) ?_
  have hle : Real.pi / m ≤ Real.pi / 2 := by
    have h2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
    gcongr
  linarith [Real.pi_pos]

/-- `eq:ML-two-term-zeros`: the positive zeros of `s ↦ \cos(s\sin(π/m) + π/m)` are exactly the
arithmetic progression `π/\sin(π/m)·(j + 1/2 - 1/m)`, `j ≥ 0`. -/
theorem two_term_cos_zero_iff (hm : 2 ≤ m) {s : ℝ} (hs : 0 < s) :
    Real.cos (s * Real.sin (Real.pi / m) + Real.pi / m) = 0
      ↔ ∃ j : ℕ, s = Real.pi / Real.sin (Real.pi / m) * (j + 1 / 2 - 1 / m) := by
  have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0 : ℝ) < m := by linarith
  have hσ : 0 < Real.sin (Real.pi / m) := sin_pi_div_pos hm
  have hpi := Real.pi_pos
  rw [Real.cos_eq_zero_iff]
  constructor
  · rintro ⟨k, hk⟩
    have hval : s = Real.pi / Real.sin (Real.pi / m) * ((k : ℝ) + 1 / 2 - 1 / m) := by
      field_simp at hk ⊢
      linarith [hk]
    have hk0 : (0 : ℤ) ≤ k := by
      by_contra hneg
      have hkle : (k : ℝ) ≤ -1 := by exact_mod_cast (by omega : k ≤ -1)
      have hinv : 0 < 1 / (m : ℝ) := by positivity
      have hneg2 : (k : ℝ) + 1 / 2 - 1 / m < 0 := by linarith
      have hposf : 0 < Real.pi / Real.sin (Real.pi / m) := by positivity
      nlinarith [hval, hneg2, hposf]
    refine ⟨k.toNat, ?_⟩
    rwa [show ((k.toNat : ℕ) : ℝ) = (k : ℝ) by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg hk0]]
  · rintro ⟨j, hj⟩
    refine ⟨(j : ℤ), ?_⟩
    rw [hj]
    push_cast
    field_simp
    ring

/-- The positive zeros of the two-term function `ω_0e^{sω_0} + ω_{m-1}e^{sω_{m-1}}` are exactly
the progression of `eq:ML-two-term-zeros`. -/
theorem two_term_zero_iff (hm : 2 ≤ m) {s : ℝ} (hs : 0 < s) :
    mlRoot m 0 * Complex.exp (s * mlRoot m 0)
        + mlRoot m (m - 1) * Complex.exp (s * mlRoot m (m - 1)) = 0
      ↔ ∃ j : ℕ, s = Real.pi / Real.sin (Real.pi / m) * (j + 1 / 2 - 1 / m) := by
  rw [mlRoot_two_term (by omega) s, Complex.ofReal_eq_zero, ← two_term_cos_zero_iff hm hs]
  have hexp : Real.exp (s * Real.cos (Real.pi / m)) ≠ 0 := (Real.exp_pos _).ne'
  constructor
  · intro h
    rcases mul_eq_zero.mp h with h' | h'
    · rcases mul_eq_zero.mp h' with h'' | h''
      · norm_num at h''
      · exact absurd h'' hexp
    · exact h'
  · intro h
    rw [h, mul_zero]

end TwoTermZeros

section Gap

variable {m ν : ℕ}

/-- `eq:ML-gap`: `ϰ_m = \cos(π/m) - \cos(3π/m) > 0` for `m ≥ 3`. -/
theorem mlGap_pos (hm : 3 ≤ m) : 0 < mlGap m := by
  have hm3 : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0 : ℝ) < m := by linarith
  have hpi := Real.pi_pos
  have hlt : Real.pi / m < 3 * Real.pi / m := by
    have hd : 3 * Real.pi / m - Real.pi / m = 2 * Real.pi / m := by ring
    have : (0 : ℝ) < 2 * Real.pi / m := by positivity
    linarith
  have hle : 3 * Real.pi / m ≤ Real.pi := by
    rw [div_le_iff₀ hm0]
    nlinarith
  have := Real.cos_lt_cos_of_nonneg_of_le_pi (by positivity) hle hlt
  simpa [mlGap] using this

theorem mlRoot_re (m ν : ℕ) : (mlRoot m ν).re = Real.cos (mlAngle m ν) :=
  Complex.exp_ofReal_mul_I_re _

theorem norm_mlRoot (m ν : ℕ) : ‖mlRoot m ν‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

/-- The dominant pair has real part `\cos(π/m)`. -/
theorem mlRoot_zero_re (m : ℕ) : (mlRoot m 0).re = Real.cos (Real.pi / m) := by
  rw [mlRoot_re, mlAngle_zero m]

theorem mlRoot_last_re (hm : 1 ≤ m) : (mlRoot m (m - 1)).re = Real.cos (Real.pi / m) := by
  rw [mlRoot_re, mlAngle_last hm, Real.cos_two_pi_sub]

/-- The `m-2` subdominant exponents have real part at most `\cos(3π/m)`. -/
theorem mlRoot_re_le (hm : 3 ≤ m) (h1 : 1 ≤ ν) (h2 : ν ≤ m - 2) :
    (mlRoot m ν).re ≤ Real.cos (3 * Real.pi / m) := by
  have hm3 : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0 : ℝ) < m := by linarith
  have hpi := Real.pi_pos
  set c : ℝ := Real.pi / m with hc
  have hcpos : 0 < c := by positivity
  have hmc : (m : ℝ) * c = Real.pi := by rw [hc]; field_simp
  have hν1 : (1 : ℝ) ≤ ν := by exact_mod_cast h1
  have hν2 : (ν : ℝ) ≤ (m : ℝ) - 2 := by
    have : (ν : ℝ) ≤ ((m - 2 : ℕ) : ℝ) := by exact_mod_cast h2
    rwa [show ((m - 2 : ℕ) : ℝ) = (m : ℝ) - 2 by push_cast [Nat.cast_sub (by omega : 2 ≤ m)]; ring]
      at this
  have hφ : mlAngle m ν = (2 * ν + 1) * c := by rw [mlAngle, hc]; ring
  have h3c : 3 * Real.pi / m = 3 * c := by rw [hc]; ring
  have hlow : 3 * c ≤ (2 * (ν : ℝ) + 1) * c := by nlinarith
  have hhigh : (2 * (ν : ℝ) + 1) * c ≤ 2 * Real.pi - 3 * c := by nlinarith
  have h3le : 3 * c ≤ Real.pi := by nlinarith
  rw [mlRoot_re, hφ, h3c]
  rcases le_or_gt ((2 * (ν : ℝ) + 1) * c) Real.pi with hcase | hcase
  · exact Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) hcase hlow
  · have hswap : Real.cos ((2 * (ν : ℝ) + 1) * c)
        = Real.cos (2 * Real.pi - (2 * (ν : ℝ) + 1) * c) := (Real.cos_two_pi_sub _).symm
    rw [hswap]
    refine Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (by linarith) (by linarith)

/-- `e^{s\cos(3π/m)}` is `e^{s\cos(π/m)}` damped by `e^{-ϰ_m s}`. -/
theorem exp_mul_cos_three_eq (m : ℕ) (s : ℝ) :
    Real.exp (s * Real.cos (3 * Real.pi / m))
      = Real.exp (s * Real.cos (Real.pi / m)) * Real.exp (-(mlGap m) * s) := by
  rw [← Real.exp_add]
  congr 1
  simp only [mlGap]
  ring

/-- The subdominant terms of `eq:root-unity-ML` are smaller than the dominant scale by the factor
`e^{-ϰ_m s}` of `eq:ML-gap`. -/
theorem norm_mlRoot_mul_exp_le (hm : 3 ≤ m) (h1 : 1 ≤ ν) (h2 : ν ≤ m - 2)
    {s : ℝ} (hs : 0 ≤ s) :
    ‖mlRoot m ν * Complex.exp (s * mlRoot m ν)‖
      ≤ Real.exp (s * Real.cos (Real.pi / m)) * Real.exp (-(mlGap m) * s) := by
  rw [← exp_mul_cos_three_eq, norm_mul, norm_mlRoot, one_mul, Complex.norm_exp]
  have hre : ((s : ℂ) * mlRoot m ν).re = s * (mlRoot m ν).re := by
    simp [Complex.mul_re]
  rw [hre]
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (mlRoot_re_le hm h1 h2) hs)

end Gap

end NewtonBoundary
