/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johnny Shields
-/
import NewtonBoundary.EffectiveRankConverse
import NewtonBoundary.HankelForm
import NewtonBoundary.ScalingLimit

/-!
# `eq:appNF-scaled-sum`: the profile along the scaling orbit

Formalizes `shields-2026-toeplitz-newton-boundary.tex`, appendix A (`app:Newton-proof`), the
substitution `z_a = cw_a` of the converse of `lem:appNF-effective-rank`:

  `𝒥_k(λ(σ)) = c^{k(k-1)-k(r-1)+kν}Ψ_k(c)`,  `Ψ_k(c) = \det[L_c(w^{s+t})]`,
  `L_c(q) = (2πi)^{-1}∮_Γ q(w)e^{cw}G(w)\,dw`.

**The `k`-fold substitution is not performed.**  `HankelForm.Jk_eq_hankel_det` has already
turned `𝒥_k` into a Hankel determinant of *one-variable* moments, so the change of variable
happens once per moment rather than once per contour, and what it produces is a **diagonal
rescaling of the Hankel matrix**: the weight `e^{cw}` and the contour radius `‖c‖^{-1}ρ` come out
of `∮_{|z|=ρ}z^se^zH_σ(z)/P_σ(z)\,dz` as `Ac^{s+1}` times the corresponding moment of
`e^{cw}H/P`, and `Ac^{s+t+1}` factors as `c^s·Ac^{t+1}`.  The determinant therefore picks up
`A^kc^{k^2}`, and at the paper's weighted homogeneity `A = c^{ν-r}` that is
`c^{k(k-1)-k(r-1)+kν}` — the exponent `eq:appNF-scaled-sum` states.

The only hypothesis on the orbit is that the *ratio* is homogeneous,
`H_σ(z)/P_σ(z) = A·(H/P)(z/c)`, which is weaker than asking each of `H_σ`, `P_σ` to be, and is
all the substitution uses.

## Main results

* `weightMoment_scale` — the one-variable substitution.
* `det_scale_hankel` — the diagonal rescaling of a Hankel matrix.
* `Jk_eq_scaled` — **`eq:appNF-scaled-sum`**.
* `exists_scaled_Jk_ne_zero` — the converse of `lem:appNF-effective-rank` as the paper states
  its conclusion: some point of the scaling orbit has `𝒥_k ≠ 0`.

Sorry-free.
-/

open Complex Finset Polynomial Filter

open scoped Real Matrix

namespace NewtonBoundary

/-! ### The one-variable substitution -/

/-- **The substitution `z = cw` in a moment.**  A weight homogeneous of factor `A` under `z ↦ z/c`
has its `s`-th moment on the circle of radius `‖c‖ρ` equal to `Ac^{s+1}` times the `s`-th moment
of the unscaled weight on the circle of radius `ρ`. -/
theorem weightMoment_scale {Fs F : ℂ → ℂ} {ρ : ℝ} {c A : ℂ} (hc : c ≠ 0) (hρ : 0 ≤ ρ)
    (hrel : ∀ z ∈ Metric.sphere (0 : ℂ) (‖c‖ * ρ), Fs z = A * F (z / c)) (s : ℕ) :
    weightMoment Fs (‖c‖ * ρ) s = A * c ^ (s + 1) * weightMoment F ρ s := by
  have hcn : (0 : ℝ) ≤ ‖c‖ * ρ := by positivity
  have hcongr : (∮ w in C((0 : ℂ), ‖c‖ * ρ), Fs w * w ^ s)
      = ∮ w in C((0 : ℂ), ‖c‖ * ρ), (fun w => A * F (w / c) * w ^ s) w :=
    circleIntegral.integral_congr hcn fun z hz => by rw [hrel z hz]
  have hfun : ∀ z : ℂ, (fun w => A * F (w / c) * w ^ s) (0 + c * z)
      = (A * c ^ s) * (F z * z ^ s) := by
    intro z
    change A * F ((0 + c * z) / c) * (0 + c * z) ^ s = (A * c ^ s) * (F z * z ^ s)
    rw [zero_add, mul_div_cancel_left₀ z hc, mul_pow]
    ring
  rw [weightMoment, weightMoment, hcongr,
    circleIntegral_affine (fun w => A * F (w / c) * w ^ s) 0 c ρ,
    circleIntegral.integral_congr hρ fun z _ => hfun z,
    circleIntegral.integral_const_mul]
  ring

/-! ### The diagonal rescaling of a Hankel matrix -/

private theorem sum_range_two_step (k : ℕ) :
    ∑ i ∈ Finset.range k, (i + (i + 1)) = k * k := by
  induction k with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih]; ring

/-- **The rescaling.**  Multiplying the `(i,j)` entry by `Ac^{i+j+1}` multiplies the determinant
by `A^kc^{k^2}`: the factor splits as `c^i · Ac^{j+1}`, one diagonal matrix on each side. -/
theorem det_scale_hankel {k : ℕ} (A c : ℂ) (m : Fin k → Fin k → ℂ) :
    (Matrix.of fun i j : Fin k => A * c ^ ((i : ℕ) + (j : ℕ) + 1) * m i j).det
      = A ^ k * c ^ (k * k) * (Matrix.of m).det := by
  set M : Matrix (Fin k) (Fin k) ℂ := Matrix.of m with hM
  have hdiag : (Matrix.of fun i j : Fin k => A * c ^ ((i : ℕ) + (j : ℕ) + 1) * m i j)
      = Matrix.diagonal (fun i : Fin k => c ^ (i : ℕ)) * M
        * Matrix.diagonal (fun j : Fin k => A * c ^ ((j : ℕ) + 1)) := by
    ext i j
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.of_apply, hM, Matrix.of_apply]
    ring
  have hsum : (∑ i : Fin k, (i : ℕ)) + (∑ j : Fin k, ((j : ℕ) + 1)) = k * k := by
    rw [Fin.sum_univ_eq_sum_range (fun i => i) k, Fin.sum_univ_eq_sum_range (fun j => j + 1) k,
      ← Finset.sum_add_distrib]
    exact sum_range_two_step k
  rw [hdiag, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_diagonal,
    Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_pow_eq_pow_sum,
    Finset.prod_pow_eq_pow_sum, Finset.card_univ, Fintype.card_fin, ← hsum, pow_add]
  ring

/-! ### `eq:appNF-scaled-sum` -/

/-- **`eq:appNF-scaled-sum`.**  The rank-`k` profile of a homogeneously rescaled pair is the
Hankel determinant of the moments of `e^{cw}H/P`, up to the constant `A^kc^{k^2}`. -/
theorem Jk_eq_scaled {H P Hs Ps : ℂ[X]} {k : ℕ} {ρ : ℝ} {c A : ℂ}
    (hρ : 0 < ρ) (hc : c ≠ 0) (hPs : RootsInside Ps (‖c‖ * ρ))
    (hrel : ∀ z ∈ Metric.sphere (0 : ℂ) (‖c‖ * ρ),
      Hs.eval z / Ps.eval z = A * (H.eval (z / c) / P.eval (z / c))) :
    Jk Hs Ps k (‖c‖ * ρ)
      = A ^ k * c ^ (k * k)
        * (Matrix.of fun i j : Fin k =>
            weightMoment (fun z => Complex.exp (c * z) * (H.eval z / P.eval z)) ρ
              ((i : ℕ) + (j : ℕ))).det := by
  have hcρ : (0 : ℝ) < ‖c‖ * ρ := by
    have hcn : (0 : ℝ) < ‖c‖ := norm_pos_iff.mpr hc
    positivity
  have hrel' : ∀ z ∈ Metric.sphere (0 : ℂ) (‖c‖ * ρ),
      Complex.exp z * (Hs.eval z / Ps.eval z)
        = A * ((fun w => Complex.exp (c * w) * (H.eval w / P.eval w)) (z / c)) := by
    intro z hz
    rw [hrel z hz]
    have hz' : c * (z / c) = z := by field_simp
    simp only [hz']
    ring
  have hpm : ∀ s : ℕ, profileMoment Hs Ps (‖c‖ * ρ) s
      = A * c ^ (s + 1)
        * weightMoment (fun z => Complex.exp (c * z) * (H.eval z / P.eval z)) ρ s :=
    fun s => weightMoment_scale hc hρ.le hrel' s
  rw [Jk_eq_hankel_det hcρ hPs,
    show (Matrix.of fun i j : Fin k => profileMoment Hs Ps (‖c‖ * ρ) ((i : ℕ) + (j : ℕ)))
        = Matrix.of fun i j : Fin k => A * c ^ ((i : ℕ) + (j : ℕ) + 1)
            * weightMoment (fun z => Complex.exp (c * z) * (H.eval z / P.eval z)) ρ
                ((i : ℕ) + (j : ℕ))
      from by ext i j; rw [Matrix.of_apply, Matrix.of_apply, hpm],
    det_scale_hankel A c (fun i j : Fin k =>
      weightMoment (fun z => Complex.exp (c * z) * (H.eval z / P.eval z)) ρ ((i : ℕ) + (j : ℕ)))]

/-! ### The converse, as the paper states its conclusion -/

/-- **The converse of `lem:appNF-effective-rank` on the scaling orbit.**  With the pole data of
`G = H/P` as `EffectiveRankConverse.exists_moment_det_ne_zero` asks for it, and an orbit whose
ratio is homogeneous, some point of the orbit has `𝒥_k ≠ 0`.

`Afun c` is the paper's `c^{ν-r}`, which is where the weighted homogeneity of `eq:appNF-P` and
`eq:appNF-H` enters; nothing below uses more about it than that it is nonzero. -/
theorem exists_scaled_Jk_ne_zero {p : ℕ} {ζ : Fin p → ℂ} (hζ : Function.Injective ζ)
    {e : Fin p → ℕ} (he : ∀ i, 1 ≤ e i) {β : Fin p → ℕ → ℂ}
    (hβtop : ∀ i, β i (e i) ≠ 0) (hβ0 : ∀ i l, e i < l → β i l = 0)
    {k : ℕ} (hk : k ≤ ∑ i, e i)
    {H P : ℂ[X]} {ρ : ℝ} (hρ : 0 < ρ) (hζρ : ∀ i, ζ i ∈ Metric.ball (0 : ℂ) ρ)
    {Pe : ℂ → ℂ} (hPe : Differentiable ℂ Pe)
    (hGdec : ∀ z ∈ Metric.sphere (0 : ℂ) ρ, H.eval z / P.eval z
      = Pe z + ∑ i : Fin p, ∑ l ∈ Finset.range (e i + 1), β i l / (z - ζ i) ^ l)
    {Hf Pf : ℂ → ℂ[X]} {Afun : ℂ → ℂ}
    (hA : ∀ c : ℂ, c ≠ 0 → Afun c ≠ 0)
    (hroots : ∀ c : ℂ, c ≠ 0 → RootsInside (Pf c) (‖c‖ * ρ))
    (hfam : ∀ c : ℂ, c ≠ 0 → ∀ z ∈ Metric.sphere (0 : ℂ) (‖c‖ * ρ),
      (Hf c).eval z / (Pf c).eval z = Afun c * (H.eval (z / c) / P.eval (z / c))) :
    ∃ c : ℂ, c ≠ 0 ∧ Jk (Hf c) (Pf c) k (‖c‖ * ρ) ≠ 0 := by
  obtain ⟨c, hc0, hcdet⟩ := exists_moment_det_ne_zero hζ he hβtop hβ0 hk
  refine ⟨c, hc0, ?_⟩
  have hpi : (2 * (Real.pi : ℂ) * I) ≠ 0 := two_pi_I_ne_zero
  have hwm : ∀ s : ℕ,
      weightMoment (fun z => Complex.exp (c * z) * (H.eval z / P.eval z)) ρ s
        = momentValue ζ e β c s := by
    intro s
    have hcongr : (∮ z in C((0 : ℂ), ρ), Complex.exp (c * z) * (H.eval z / P.eval z) * z ^ s)
        = ∮ w in C((0 : ℂ), ρ), w ^ s * Complex.exp (c * w)
            * (Pe w + ∑ i : Fin p, ∑ l ∈ Finset.range (e i + 1), β i l / (w - ζ i) ^ l) := by
      refine circleIntegral.integral_congr hρ.le fun z hz => ?_
      rw [hGdec z hz]
      ring
    rw [weightMoment, hcongr, circleIntegral_principal_parts s ζ e β c hρ hρ hζρ hPe,
      ← mul_assoc, inv_mul_cancel₀ hpi, one_mul]
  rw [Jk_eq_scaled hρ hc0 (hroots c hc0) (hfam c hc0)]
  refine mul_ne_zero (mul_ne_zero (pow_ne_zero _ (hA c hc0)) (pow_ne_zero _ hc0)) ?_
  rw [show (Matrix.of fun i j : Fin k =>
        weightMoment (fun z => Complex.exp (c * z) * (H.eval z / P.eval z)) ρ
          ((i : ℕ) + (j : ℕ)))
      = Matrix.of fun i j : Fin k => momentValue ζ e β c ((i : ℕ) + (j : ℕ))
    from by ext i j; rw [Matrix.of_apply, Matrix.of_apply, hwm]]
  exact hcdet

end NewtonBoundary
