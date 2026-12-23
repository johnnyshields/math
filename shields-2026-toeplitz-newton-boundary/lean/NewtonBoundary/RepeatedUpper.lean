/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johnny Shields
-/
import NewtonBoundary.RepeatedFactor
import NewtonBoundary.LaguerrePolya

/-!
# `thm:repeated-factor`: `eq:repeated-upper` and the root laws

Formalizes `shields-2026-toeplitz-newton-boundary.tex`, §3 (`sec:profiles`),
`thm:repeated-factor`, the two clauses `RepeatedFactor` left open.

`RepeatedFactor` proves `eq:repeated-exterior` at all three ranks the theorem names, and in
particular `faceProfile_one_div`: `𝒥_1(λ)/𝒥_1(0) = Φ_m(λ)`.  What `eq:repeated-upper` adds is
the passage from the two **asymptotics** — `prop:app-Newton-expansion` at `k = 1`, once at the
scaling `1-p = λ/n^m` and once at `λ = 0` — to their **ratio**.  The two share the prefactor
`τ^{-n}n^{r-ν-1}`, so it cancels, and that cancellation is the whole content of the
normalization by `B_n(1)`: the factor `Γ(m) = 1/E_{m,m}(0)` the paper attributes to it is
exactly `1/𝒥_1(0)`.

For the root laws, `cor:appNF-LP` already supplies the attraction: a simple real zero of the
limit carries exactly one zero of the approximating polynomial in every small enough disc, for
all large `n`.  What is added here is the **scaling**, which is where the upper and lower laws
differ: a simple zero `w` of `Φ_m` is a simple zero of `λ ↦ Φ_m(λ/K_+)` at `λ = K_+w` and of
`λ ↦ Φ_m(λK_-)` at `λ = w/K_-`.  So the upper law multiplies the zeros by `K_+` where the lower
divides by `K_-` — the paper's "a pole reverses the scaling".

## Main results

* `tendsto_ratio_of_common_prefactor` — the cancellation.
* `tendsto_repeated_upper` — **`eq:repeated-upper`**.
* `hasDerivAt_Phi_div`, `hasDerivAt_Phi_mul` — the scaling of a simple zero, in both directions.
* `repeated_root_upper`, `repeated_root_lower` — the two root laws, as the attraction statement
  at the scaled zero.

Sorry-free.
-/

open Filter Topology Shields

namespace NewtonBoundary

/-! ## The cancellation of the common prefactor -/

/-- **Two asymptotics with the same prefactor have a convergent ratio.**  If `a/A → X` and
`b/A → Y` with `Y ≠ 0`, then `a/b → X/Y`; the prefactor `A` never appears in the conclusion,
which is why the normalization of `eq:repeated-upper` needs no knowledge of it. -/
theorem tendsto_ratio_of_common_prefactor {A a b : ℕ → ℂ} {X Y : ℂ}
    (ha : Tendsto (fun n => a n / A n) atTop (𝓝 X))
    (hb : Tendsto (fun n => b n / A n) atTop (𝓝 Y)) (hY : Y ≠ 0) :
    Tendsto (fun n => a n / b n) atTop (𝓝 (X / Y)) := by
  have hdiv := ha.div hb hY
  refine hdiv.congr' ?_
  have hbne : ∀ᶠ n in atTop, b n / A n ≠ 0 := hb.eventually_ne hY
  filter_upwards [hbne] with n hn
  have hAne : A n ≠ 0 := by
    intro h
    rw [h, div_zero] at hn
    exact hn rfl
  have hbne' : b n ≠ 0 := by
    intro h
    rw [h, zero_div] at hn
    exact hn rfl
  simp only [Pi.div_apply]
  field_simp

/-! ## `eq:repeated-upper` -/

/-- **`eq:repeated-upper`.**  The `k = 1` asymptotic of `prop:app-Newton-expansion` at the
scaling `1-p = λ/n^m` and at `λ = 0` share their prefactor, so
`B_n(1-λ/n^m)/B_n(1) → 𝒥_1(λ/K_+)/𝒥_1(0)`, which `RepeatedFactor.faceProfile_one_div` is
`Φ_m(λ/K_+)`. -/
theorem tendsto_repeated_upper {m : ℕ} {c : ℂ} {ζ : Fin m → ℂ} (hζ : IsFaceRoots m c ζ)
    (hm : m ≠ 0) (hc : c ≠ 0) {A B B₀ : ℕ → ℂ}
    (hB : Tendsto (fun n => B n / A n) atTop (𝓝 (faceProfile ζ 1)))
    (hB₀ : Tendsto (fun n => B₀ n / A n) atTop (𝓝 (mlSeries m 0))) :
    Tendsto (fun n => B n / B₀ n) atTop (𝓝 (Phi m c)) := by
  have hne : mlSeries m 0 ≠ 0 := by
    rw [mlSeries_zero]
    have : ((Nat.factorial (m - 1) : ℕ) : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    exact one_div_ne_zero this
  have hres := tendsto_ratio_of_common_prefactor hB hB₀ hne
  rwa [faceProfile_one_div hζ hm hc] at hres

/-! ## The scaling of the root laws -/

/-- **The upper law multiplies the zeros.**  A simple zero `w` of `Φ_m` is a simple zero of
`λ ↦ Φ_m(λ/K)` at `λ = Kw`: the chain rule divides the derivative by `K`, which is nonzero. -/
theorem hasDerivAt_Phi_div {m : ℕ} {K d w : ℂ} (hK : K ≠ 0)
    (hd : HasDerivAt (Phi m) d w) :
    HasDerivAt (fun lam : ℂ => Phi m (lam / K)) (d / K) (K * w) := by
  have hw : (K * w) / K = w := by field_simp
  have hinner : HasDerivAt (fun lam : ℂ => lam / K) (1 / K) (K * w) := by
    simpa using (hasDerivAt_id (K * w)).div_const K
  have hd' : HasDerivAt (Phi m) d ((fun lam : ℂ => lam / K) (K * w)) := by
    simpa [hw] using hd
  have hcomp := hd'.comp (K * w) hinner
  have heq : d / K = d * (1 / K) := by ring
  rw [heq]
  exact hcomp

/-- **The lower law divides the zeros.**  A simple zero `w` of `Φ_m` is a simple zero of
`λ ↦ Φ_m(λK)` at `λ = w/K`.  Against `hasDerivAt_Phi_div` this is the paper's "a pole reverses
the scaling": `K_-` multiplies the argument where `K_+` divides it. -/
theorem hasDerivAt_Phi_mul {m : ℕ} {K d w : ℂ} (hK : K ≠ 0)
    (hd : HasDerivAt (Phi m) d w) :
    HasDerivAt (fun lam : ℂ => Phi m (lam * K)) (d * K) (w / K) := by
  have hw : (w / K) * K = w := by field_simp
  have hinner : HasDerivAt (fun lam : ℂ => lam * K) K (w / K) := by
    simpa using (hasDerivAt_id (w / K)).mul_const K
  have hd' : HasDerivAt (Phi m) d ((fun lam : ℂ => lam * K) (w / K)) := by
    simpa [hw] using hd
  have hcomp := hd'.comp (w / K) hinner
  exact hcomp

/-- The scaled profile really does vanish at the scaled point. -/
theorem Phi_div_eq_zero {m : ℕ} {K w : ℂ} (hK : K ≠ 0) (hw : Phi m w = 0) :
    (fun lam : ℂ => Phi m (lam / K)) (K * w) = 0 := by
  have hrw : (K * w) / K = w := by field_simp
  simpa [hrw] using hw

/-- The same for the lower law. -/
theorem Phi_mul_eq_zero {m : ℕ} {K w : ℂ} (hK : K ≠ 0) (hw : Phi m w = 0) :
    (fun lam : ℂ => Phi m (lam * K)) (w / K) = 0 := by
  have hrw : (w / K) * K = w := by field_simp
  simpa [hrw] using hw

/-! ## The root laws -/

/-- **`eq:repeated-root-upper`.**  With `eq:repeated-upper` in force — the normalized rank-one
polynomials converging locally uniformly to `λ ↦ Φ_m(λ/K_+)` — a simple zero `w` of `Φ_m` puts
exactly one zero of the polynomial in **every** small enough disc about `K_+w`, for all large
`n`.  That quantifier over the radius is the limit `n^m(1-ρ_{n,j}) → K_+w_{m,j}`, with the
labeling a conclusion rather than an assumption.

Simplicity of `w` is the one hypothesis that stays external, `PopovSedletskii2013Distribution`;
reality and positivity are `MittagLefflerOrder.Phi_zero_pos`. -/
theorem repeated_root_upper {m : ℕ} {Kp : ℝ} (hK : (Kp : ℂ) ≠ 0) {p : ℕ → Polynomial ℂ}
    (hreal : ∀ n, IsRealRooted (p n)) (hcoeff : ∀ n, HasRealCoeffs (p n))
    (hconv : TendstoLocallyUniformly
      (fun n z => (p n).eval z) (fun lam : ℂ => Phi m (lam / (Kp : ℂ))) atTop)
    (hne : ∃ v, Phi m (v / (Kp : ℂ)) ≠ 0)
    {w : ℝ} (hw : Phi m ((w : ℝ) : ℂ) = 0) {d : ℂ} (hd : HasDerivAt (Phi m) d ((w : ℝ) : ℂ))
    (hdne : d ≠ 0) :
    ∃ r > 0, ∀ ε, 0 < ε → ε ≤ r →
      ∀ᶠ n in atTop, (rootsIn (p n) (((Kp * w : ℝ)) : ℂ) ε).card = 1 := by
  have hreK : ((Kp : ℂ) * ((w : ℝ) : ℂ)) = ((Kp * w : ℝ) : ℂ) := by push_cast; ring
  have hzero : (fun lam : ℂ => Phi m (lam / (Kp : ℂ))) (((Kp * w : ℝ)) : ℂ) = 0 := by
    rw [← hreK]
    exact Phi_div_eq_zero hK hw
  have hder : HasDerivAt (fun lam : ℂ => Phi m (lam / (Kp : ℂ))) (d / (Kp : ℂ))
      (((Kp * w : ℝ)) : ℂ) := by
    rw [← hreK]
    exact hasDerivAt_Phi_div hK hd
  have hsimple : deriv (fun lam : ℂ => Phi m (lam / (Kp : ℂ))) (((Kp * w : ℝ)) : ℂ) ≠ 0 := by
    rw [hder.deriv]
    exact div_ne_zero hdne hK
  exact (appNF_LP hreal hcoeff hconv hne).2.2.2.2 (Kp * w) hzero hsimple

/-- **`eq:repeated-root-lower`.**  The same at the pole side, where the profile is `Φ_m(λK_-)`
and the zeros are therefore `w_{m,j}/K_-`. -/
theorem repeated_root_lower {m : ℕ} {Km : ℝ} (hK : (Km : ℂ) ≠ 0) {p : ℕ → Polynomial ℂ}
    (hreal : ∀ n, IsRealRooted (p n)) (hcoeff : ∀ n, HasRealCoeffs (p n))
    (hconv : TendstoLocallyUniformly
      (fun n z => (p n).eval z) (fun lam : ℂ => Phi m (lam * (Km : ℂ))) atTop)
    (hne : ∃ v, Phi m (v * (Km : ℂ)) ≠ 0)
    {w : ℝ} (hw : Phi m ((w : ℝ) : ℂ) = 0) {d : ℂ} (hd : HasDerivAt (Phi m) d ((w : ℝ) : ℂ))
    (hdne : d ≠ 0) :
    ∃ r > 0, ∀ ε, 0 < ε → ε ≤ r →
      ∀ᶠ n in atTop, (rootsIn (p n) (((w / Km : ℝ)) : ℂ) ε).card = 1 := by
  have hreK : (((w : ℝ) : ℂ) / (Km : ℂ)) = ((w / Km : ℝ) : ℂ) := by push_cast; ring
  have hzero : (fun lam : ℂ => Phi m (lam * (Km : ℂ))) (((w / Km : ℝ)) : ℂ) = 0 := by
    rw [← hreK]
    exact Phi_mul_eq_zero hK hw
  have hder : HasDerivAt (fun lam : ℂ => Phi m (lam * (Km : ℂ))) (d * (Km : ℂ))
      (((w / Km : ℝ)) : ℂ) := by
    rw [← hreK]
    exact hasDerivAt_Phi_mul hK hd
  have hsimple : deriv (fun lam : ℂ => Phi m (lam * (Km : ℂ))) (((w / Km : ℝ)) : ℂ) ≠ 0 := by
    rw [hder.deriv]
    exact mul_ne_zero hdne hK
  exact (appNF_LP hreal hcoeff hconv hne).2.2.2.2 (w / Km) hzero hsimple

end NewtonBoundary
