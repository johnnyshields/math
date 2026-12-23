/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johnny Shields
-/
import NewtonBoundary.EffectiveRankLimit

/-!
# The converse of `lem:appNF-effective-rank`

Formalizes `shields-2026-toeplitz-newton-boundary.tex`, appendix A (`app:Newton-proof`), the
converse direction, from `eq:appNF-VGV` to the end: with distinct nodes `ζ_i`, pole orders
`e_i ≥ 1` whose top principal parts are nonzero, and `k ≤ r_{\mathrm{eff}} = ∑_ie_i`, some `c`
makes `Ψ_k(c) = \det[L_c(w^{s+t})]` nonzero.  `HankelForm.Jk_eq_hankel_det` identifies that
determinant with `𝒥_k`.  What is not formalized is the *setup* the lemma states this on — the
generic choice of `λ^0` by upper semicontinuity of `\deg\gcd`, and the change of variables
`eq:appNF-scaled-sum` relating `𝒥_k` along the scaling orbit to `Ψ_k(e^σ)`.

## The route

The paper expands `\det V\Theta V^{\mathsf T}` by Cauchy--Binet over pairs of `k`-subsets, kills
the pairs whose block counts differ, maximizes `∑_ik_i\Re(e^{iψ}ζ_i)` over the remaining
multi-indices, and then runs a second comparison — the degree count on `Θ_{i_*}` — inside the
winning multi-index.

The same conclusion is reached here without Cauchy--Binet, by a change of basis and a diagonal
scaling.  Let `A^0 = \{(i,j) : j < k^0_i\}` be the greedy multi-index's columns and `T` the
inverse of `V_{A^0}`, which is nonsingular because it is a confluent Vandermonde on distinct
nodes.  Then `U = TV` has `U_{\bullet,A^0} = I`, and `\det(U\Theta U^{\mathsf T})` differs from
`\det(V\Theta V^{\mathsf T})` by the nonzero factor `(\det T)^2`.  Scale row and column `s` of
`U\Theta U^{\mathsf T}` by

  `D_s(w) = e^{w^2ζ_{i(s)}/2}\,w^{e_{i(s)}-1}\,w^{-2j(s)}`,   `w^2 = c`,

the square root of `c` being carried by parametrizing the ray in `w` rather than `c`, so that
every exponent stays an integer.  Every entry of the scaled matrix then converges, and the limit
is block diagonal with the factorial Hankel blocks of `eq:appNF-factorial-hankel`:

* the diagonal-block term is `c^{j(s)+j(t)-(e_i-1)}γ_{i,j(s)+j(t)}(c)`, which is
  `EffectiveRankLimit.tendsto_scaled_gammaCoeff`;
* every other term either sits across two blocks, where `Θ` vanishes, or carries a column outside
  `A^0`.  A column outside `A^0` lies in a block the greedy multi-index did **not** saturate, so
  `Greedy` puts its `Re(e^{iψ}ζ)` at or below that of every drawn-on block: the exponential
  decays, and in the one case where it does not — all three blocks equal — the omitted column has
  `j ≥ k^0_i` while the drawn ones have `j < k^0_i`, so the power of `w` is strictly negative.

So the whole of the paper's two comparisons is carried by `Greedy` together with injectivity of
`i ↦ \Re(e^{iψ}ζ_i)`, and the limit determinant is `∏_iβ_{i,e_i}^{k^0_i}D_{k^0_i,e_i-1} ≠ 0`.

## Main results

* `exists_injective_rayRe` — the paper's choice of `ψ`: the bad set is a finite union of
  countable sets and `ℝ` is not countable.
* `tendsto_scaled_gammaCoeff_lt` — the off-diagonal power case.
* `tendsto_quotient_main`, `tendsto_quotient_lt`, `tendsto_quotient_neg` — the three cases of the
  scaled entry: the diagonal-block limit, the same block at a strictly smaller power, and the
  exponentially decaying one.
* `exists_moment_det_ne_zero` — **the converse**: some `c` makes the moment determinant nonzero.
* `exists_hankel_det_ne_zero` — the same in the contour form `eq:appNF-Jk-Hankel` states it in.

Sorry-free.
-/

open Filter Topology Finset Complex

open scoped Matrix

namespace NewtonBoundary

/-! ### The choice of the ray -/

/-- `\Re(e^{iψ}z)`, the linear functional on the nodes that the ray orders them by. -/
noncomputable def rayRe (ψ : ℝ) (z : ℂ) : ℝ := (z * Complex.exp ((ψ : ℂ) * I)).re

theorem rayRe_sub (ψ : ℝ) (z z' : ℂ) : rayRe ψ (z - z') = rayRe ψ z - rayRe ψ z' := by
  simp [rayRe, sub_mul]

theorem rayRe_lin (ψ : ℝ) (a b c : ℂ) :
    rayRe ψ (a - b / 2 - c / 2) = rayRe ψ a - rayRe ψ b / 2 - rayRe ψ c / 2 := by
  have hhalf : ∀ z : ℂ, (z / 2).re = z.re / 2 := by
    intro z
    conv_rhs => rw [show z = 2 * (z / 2) by ring]
    rw [Complex.mul_re]
    norm_num
  simp only [rayRe]
  rw [show (a - b / 2 - c / 2) * Complex.exp ((ψ : ℂ) * I)
      = a * Complex.exp ((ψ : ℂ) * I) - (b * Complex.exp ((ψ : ℂ) * I)) / 2
        - (c * Complex.exp ((ψ : ℂ) * I)) / 2 from by ring,
    Complex.sub_re, Complex.sub_re, hhalf, hhalf]

theorem rayRe_eq_norm_mul_cos (ψ : ℝ) (z : ℂ) :
    rayRe ψ z = ‖z‖ * Real.cos (ψ + Complex.arg z) := by
  conv_lhs => rw [rayRe, ← Complex.norm_mul_exp_arg_mul_I z]
  rw [mul_assoc, ← Complex.exp_add]
  have : (Complex.arg z : ℂ) * I + (ψ : ℂ) * I = ((ψ + Complex.arg z : ℝ) : ℂ) * I := by
    push_cast; ring
  rw [this, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.exp_ofReal_mul_I_re]
  ring

/-- For a nonzero `δ` the set of rays on which `δ` has no real part is countable: it is the
solution set of `\cos(ψ + \arg δ) = 0`. -/
theorem countable_rayRe_eq_zero {δ : ℂ} (hδ : δ ≠ 0) : {ψ : ℝ | rayRe ψ δ = 0}.Countable := by
  have hnorm : ‖δ‖ ≠ 0 := norm_ne_zero_iff.mpr hδ
  have hsub : {ψ : ℝ | rayRe ψ δ = 0}
      ⊆ Set.range (fun n : ℤ => (2 * (n : ℝ) + 1) * Real.pi / 2 - Complex.arg δ) := by
    intro ψ hψ
    rw [Set.mem_ofPred_eq, rayRe_eq_norm_mul_cos] at hψ
    have hcos : Real.cos (ψ + Complex.arg δ) = 0 := by
      rcases mul_eq_zero.mp hψ with h | h
      · exact absurd h hnorm
      · exact h
    obtain ⟨n, hn⟩ := Real.cos_eq_zero_iff.mp hcos
    refine ⟨n, ?_⟩
    change (2 * (n : ℝ) + 1) * Real.pi / 2 - Complex.arg δ = ψ
    linarith [hn]
  exact Set.Countable.mono hsub (Set.countable_range _)

/-- **The paper's choice of `ψ`**: some ray makes the numbers `\Re(e^{iψ}ζ_i)` pairwise
distinct. -/
theorem exists_injective_rayRe {p : ℕ} {ζ : Fin p → ℂ} (hζ : Function.Injective ζ) :
    ∃ ψ : ℝ, Function.Injective fun i => rayRe ψ (ζ i) := by
  classical
  set bad : Set ℝ := ⋃ q : {q : Fin p × Fin p // ζ q.1 ≠ ζ q.2},
    {ψ : ℝ | rayRe ψ (ζ q.1.1 - ζ q.1.2) = 0} with hbad
  have hcount : bad.Countable := by
    refine Set.countable_iUnion fun q => ?_
    exact countable_rayRe_eq_zero (sub_ne_zero.mpr q.2)
  obtain ⟨ψ, hψ⟩ : ∃ ψ : ℝ, ψ ∉ bad := by
    by_contra hcon
    push Not at hcon
    exact Cardinal.not_countable_real (Set.Countable.mono (fun x _ => hcon x) hcount)
  refine ⟨ψ, fun i i' hii => ?_⟩
  have hii' : rayRe ψ (ζ i) = rayRe ψ (ζ i') := hii
  by_contra hne
  have hζne : ζ i ≠ ζ i' := fun h => hne (hζ h)
  refine hψ ?_
  rw [hbad, Set.mem_iUnion]
  refine ⟨⟨(i, i'), hζne⟩, ?_⟩
  change rayRe ψ (ζ i - ζ i') = 0
  rw [rayRe_sub, hii', sub_self]

/-! ### The off-diagonal power case -/

/-- The scaled `γ` at a *smaller* power tends to zero: the scaling that makes `c^mγ_m` finite
leaves a strictly negative power of `c` behind when the numerator carries only `J < m`. -/
theorem tendsto_scaled_gammaCoeff_lt {β : ℕ → ℂ} {e : ℕ} (he : 1 ≤ e)
    (hβ : ∀ l, e < l → β l = 0) {m J : ℕ} (hJ : J < m) {cf : ℝ → ℂ}
    (hcf : Tendsto (fun R => ‖cf R‖) atTop atTop) :
    Tendsto (fun R => gammaCoeff β e m (cf R) * (cf R) ^ J / (cf R) ^ (e - 1)) atTop (𝓝 0) := by
  have h1 := tendsto_scaled_gammaCoeff he hβ m hcf
  have h2 : Tendsto (fun R => (cf R) ^ J / (cf R) ^ m) atTop (𝓝 0) := by
    have hd : 0 < m - J := by omega
    have hnorm : Tendsto (fun R => ‖cf R‖ ^ (m - J)) atTop atTop :=
      (tendsto_pow_atTop hd.ne').comp hcf
    have hinv : Tendsto (fun R => (‖cf R‖ ^ (m - J))⁻¹) atTop (𝓝 0) := hnorm.inv_tendsto_atTop
    refine squeeze_zero_norm' ?_ hinv
    filter_upwards [hcf.eventually_gt_atTop 0] with R hR
    have hne : cf R ≠ 0 := by
      intro h
      rw [h, norm_zero] at hR
      exact lt_irrefl 0 hR
    have hsplit : (cf R) ^ m = (cf R) ^ J * (cf R) ^ (m - J) := by
      rw [← pow_add]
      congr 1
      omega
    have hpos : ((‖cf R‖ ^ J : ℝ)) ≠ 0 := by positivity
    rw [hsplit, norm_div, norm_mul, norm_pow, norm_pow, div_mul_eq_div_div, div_self hpos,
      one_div]
  have hmul := h1.mul h2
  rw [mul_zero] at hmul
  refine hmul.congr' ?_
  filter_upwards [hcf.eventually_gt_atTop 0] with R hR
  have hne : cf R ≠ 0 := by
    intro h
    rw [h, norm_zero] at hR
    exact lt_irrefl 0 hR
  field_simp

/-! ### The square-root parametrization of the ray -/

/-- The ray in the square-root variable: `w = re^{iψ/2}`, so that `w^2 = r^2e^{iψ}` runs along
the ray `ψ` and every exponent below stays an integer. -/
noncomputable def rayW (ψ r : ℝ) : ℂ := ray (ψ / 2) r

theorem rayW_sq (ψ r : ℝ) : (rayW ψ r) ^ 2 = ray ψ (r ^ 2) := by
  have h : ((ψ / 2 : ℝ) : ℂ) * I + ((ψ / 2 : ℝ) : ℂ) * I = (ψ : ℂ) * I := by push_cast; ring
  rw [rayW, ray, ray, mul_pow, pow_two (Complex.exp _), ← Complex.exp_add, h]
  push_cast
  ring

theorem norm_rayW {ψ r : ℝ} (hr : 0 ≤ r) : ‖rayW ψ r‖ = r := by
  rw [rayW, ray, norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg hr, mul_one]

theorem rayW_ne_zero {ψ r : ℝ} (hr : 0 < r) : rayW ψ r ≠ 0 := by
  intro h
  have := norm_rayW (ψ := ψ) hr.le
  rw [h, norm_zero] at this
  exact hr.ne this

theorem tendsto_norm_rayW_sq (ψ : ℝ) :
    Tendsto (fun r : ℝ => ‖(rayW ψ r) ^ 2‖) atTop atTop := by
  refine (tendsto_pow_atTop (n := 2) (by norm_num)).congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with r hr
  rw [norm_pow, norm_rayW hr]

theorem re_rayW_sq_mul (ψ r : ℝ) (lam : ℂ) :
    ((rayW ψ r) ^ 2 * lam).re = r ^ 2 * rayRe ψ lam := by
  rw [rayW_sq, ray, rayRe, mul_assoc, mul_comm (Complex.exp ((ψ : ℂ) * I)) lam,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
  ring

/-! ### The scaled block entry -/

/-- One diagonal scaling factor `e^{w^2ζ/2}w^{e-1}w^{-2j}`. -/
noncomputable def scaleD (zi : ℂ) (ei ji : ℕ) (w : ℂ) : ℂ :=
  Complex.exp (w ^ 2 * zi / 2) * w ^ (ei - 1) / w ^ (2 * ji)

theorem scaleD_ne_zero {zi : ℂ} {ei ji : ℕ} {w : ℂ} (hw : w ≠ 0) : scaleD zi ei ji w ≠ 0 := by
  rw [scaleD]
  exact div_ne_zero (mul_ne_zero (Complex.exp_ne_zero _) (pow_ne_zero _ hw)) (pow_ne_zero _ hw)

/-- The `(u,v)` entry of `Θ` inside one block. -/
noncomputable def thetaEntry (zi : ℂ) (bi : ℕ → ℂ) (ei m : ℕ) (c : ℂ) : ℂ :=
  Complex.exp (c * zi) * gammaCoeff bi ei m c

/-- **Inside one block the scaling cancels the exponential**, leaving exactly the quantity
`EffectiveRankLimit.tendsto_scaled_gammaCoeff` controls. -/
theorem thetaEntry_div_scaleD_same {zi : ℂ} {bi : ℕ → ℂ} {ei m js jt : ℕ} {w : ℂ} (hw : w ≠ 0) :
    thetaEntry zi bi ei m (w ^ 2) / (scaleD zi ei js w * scaleD zi ei jt w)
      = gammaCoeff bi ei m (w ^ 2) * (w ^ 2) ^ (js + jt) / (w ^ 2) ^ (ei - 1) := by
  have hE : Complex.exp (w ^ 2 * zi)
      = Complex.exp (w ^ 2 * zi / 2) * Complex.exp (w ^ 2 * zi / 2) := by
    rw [← Complex.exp_add]
    congr 1
    ring
  rw [thetaEntry, hE, scaleD, scaleD]
  have hexp : Complex.exp (w ^ 2 * zi / 2) ≠ 0 := Complex.exp_ne_zero _
  field_simp
  ring

/-- **Across blocks the quotient splits into three factors**: an exponential in the *difference*
of the nodes, the scaled `γ` that converges, and a bare monomial in `w`. -/
theorem thetaEntry_div_scaleD_eq {zi zs zt : ℂ} {bi : ℕ → ℂ} {ei es et m js jt : ℕ} {w : ℂ}
    (hw : w ≠ 0) :
    thetaEntry zi bi ei m (w ^ 2) / (scaleD zs es js w * scaleD zt et jt w)
      = Complex.exp (w ^ 2 * (zi - zs / 2 - zt / 2))
        * (gammaCoeff bi ei m (w ^ 2) * (w ^ 2) ^ m / (w ^ 2) ^ (ei - 1))
        * (w ^ (2 * (ei - 1) + 2 * js + 2 * jt)
            / w ^ (2 * m + (es - 1) + (et - 1))) := by
  have hE : Complex.exp (w ^ 2 * zi)
      = Complex.exp (w ^ 2 * (zi - zs / 2 - zt / 2))
        * (Complex.exp (w ^ 2 * zs / 2) * Complex.exp (w ^ 2 * zt / 2)) := by
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1
    ring
  rw [thetaEntry, hE, scaleD, scaleD]
  have h1 : Complex.exp (w ^ 2 * zs / 2) ≠ 0 := Complex.exp_ne_zero _
  have h2 : Complex.exp (w ^ 2 * zt / 2) ≠ 0 := Complex.exp_ne_zero _
  field_simp
  ring

/-! ### The three limits -/

/-- **The diagonal-block term.**  Inside one block, at the matching power, the scaled entry
converges to `β_{i,e_i}` times the factorial Hankel entry. -/
theorem tendsto_quotient_main {ψ : ℝ} {zi : ℂ} {bi : ℕ → ℂ} {ei js jt : ℕ}
    (hei : 1 ≤ ei) (hbi : ∀ l, ei < l → bi l = 0) :
    Tendsto (fun r : ℝ => thetaEntry zi bi ei (js + jt) ((rayW ψ r) ^ 2)
        / (scaleD zi ei js (rayW ψ r) * scaleD zi ei jt (rayW ψ r))) atTop
      (𝓝 (bi ei * factEntry (ei - 1) (js + jt))) := by
  have hbase := tendsto_scaled_gammaCoeff hei hbi (js + jt) (cf := fun r => (rayW ψ r) ^ 2)
    (tendsto_norm_rayW_sq ψ)
  refine hbase.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
  rw [thetaEntry_div_scaleD_same (rayW_ne_zero hr)]
  ring

/-- **The same block, a strictly smaller power.**  The scaling is set by the two drawn columns;
an omitted column raises the power of `γ` and leaves a negative power of `c` behind. -/
theorem tendsto_quotient_lt {ψ : ℝ} {zi : ℂ} {bi : ℕ → ℂ} {ei m js jt : ℕ}
    (hei : 1 ≤ ei) (hbi : ∀ l, ei < l → bi l = 0) (hlt : js + jt < m) :
    Tendsto (fun r : ℝ => thetaEntry zi bi ei m ((rayW ψ r) ^ 2)
        / (scaleD zi ei js (rayW ψ r) * scaleD zi ei jt (rayW ψ r))) atTop (𝓝 0) := by
  have hbase := tendsto_scaled_gammaCoeff_lt hei hbi hlt (cf := fun r => (rayW ψ r) ^ 2)
    (tendsto_norm_rayW_sq ψ)
  refine hbase.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
  rw [thetaEntry_div_scaleD_same (rayW_ne_zero hr)]

/-- **The decaying case.**  When the block of the entry sits strictly below the average of the
two scaling blocks on the ray, the exponential beats every power. -/
theorem tendsto_quotient_neg {ψ : ℝ} {zi zs zt : ℂ} {bi : ℕ → ℂ} {ei es et m js jt : ℕ}
    (hei : 1 ≤ ei) (hbi : ∀ l, ei < l → bi l = 0)
    (hneg : rayRe ψ (zi - zs / 2 - zt / 2) < 0) :
    Tendsto (fun r : ℝ => thetaEntry zi bi ei m ((rayW ψ r) ^ 2)
        / (scaleD zs es js (rayW ψ r) * scaleD zt et jt (rayW ψ r))) atTop (𝓝 0) := by
  have hG : Tendsto (fun r : ℝ => gammaCoeff bi ei m ((rayW ψ r) ^ 2)
      * ((rayW ψ r) ^ 2) ^ m / ((rayW ψ r) ^ 2) ^ (ei - 1)) atTop
      (𝓝 (bi ei * factEntry (ei - 1) m)) := by
    refine (tendsto_scaled_gammaCoeff hei hbi m (cf := fun r => (rayW ψ r) ^ 2)
      (tendsto_norm_rayW_sq ψ)).congr fun r => ?_
    ring
  have hbound : ∀ᶠ r : ℝ in atTop, ‖gammaCoeff bi ei m ((rayW ψ r) ^ 2)
      * ((rayW ψ r) ^ 2) ^ m / ((rayW ψ r) ^ 2) ^ (ei - 1)‖
        ≤ ‖bi ei * factEntry (ei - 1) m‖ + 1 := by
    have h := hG.norm.eventually (eventually_lt_nhds
      (by linarith : ‖bi ei * factEntry (ei - 1) m‖ < ‖bi ei * factEntry (ei - 1) m‖ + 1))
    filter_upwards [h] with r hr
    exact hr.le
  have hlim : Tendsto (fun r : ℝ => (‖bi ei * factEntry (ei - 1) m‖ + 1)
      * (r ^ (2 * (ei - 1) + 2 * js + 2 * jt)
        * Real.exp (-(-rayRe ψ (zi - zs / 2 - zt / 2) * r)))) atTop (𝓝 0) := by
    have h := tendsto_pow_mul_exp_neg_mul_atTop_nhds_zero
      (by linarith : (0 : ℝ) < -rayRe ψ (zi - zs / 2 - zt / 2))
      (2 * (ei - 1) + 2 * js + 2 * jt)
    simpa using h.const_mul (‖bi ei * factEntry (ei - 1) m‖ + 1)
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [hbound, eventually_ge_atTop (1 : ℝ)] with r hb hr1
  have hr0 : (0 : ℝ) < r := by linarith
  have hw : rayW ψ r ≠ 0 := rayW_ne_zero hr0
  have hE : ‖Complex.exp ((rayW ψ r) ^ 2 * (zi - zs / 2 - zt / 2))‖
      = Real.exp (r ^ 2 * rayRe ψ (zi - zs / 2 - zt / 2)) := by
    rw [Complex.norm_exp, re_rayW_sq_mul]
  have hP : ‖(rayW ψ r) ^ (2 * (ei - 1) + 2 * js + 2 * jt)
        / (rayW ψ r) ^ (2 * m + (es - 1) + (et - 1))‖
      = r ^ (2 * (ei - 1) + 2 * js + 2 * jt) / r ^ (2 * m + (es - 1) + (et - 1)) := by
    rw [norm_div, norm_pow, norm_pow, norm_rayW hr0.le]
  rw [thetaEntry_div_scaleD_eq hw, norm_mul, norm_mul, hE, hP]
  have hBone : (1 : ℝ) ≤ r ^ (2 * m + (es - 1) + (et - 1)) := one_le_pow₀ hr1
  have hApos : (0 : ℝ) < r ^ (2 * (ei - 1) + 2 * js + 2 * jt) := pow_pos hr0 _
  have h1 : r ^ (2 * (ei - 1) + 2 * js + 2 * jt) / r ^ (2 * m + (es - 1) + (et - 1))
      ≤ r ^ (2 * (ei - 1) + 2 * js + 2 * jt) := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have h2 : Real.exp (r ^ 2 * rayRe ψ (zi - zs / 2 - zt / 2))
      ≤ Real.exp (-(-rayRe ψ (zi - zs / 2 - zt / 2) * r)) := by
    refine Real.exp_le_exp.mpr ?_
    have hrr : r ≤ r ^ 2 := by nlinarith
    have hkey : (r ^ 2 - r) * (-rayRe ψ (zi - zs / 2 - zt / 2)) ≥ 0 :=
      mul_nonneg (by linarith) (by linarith)
    nlinarith [hkey]
  calc Real.exp (r ^ 2 * rayRe ψ (zi - zs / 2 - zt / 2))
        * ‖gammaCoeff bi ei m ((rayW ψ r) ^ 2) * ((rayW ψ r) ^ 2) ^ m
            / ((rayW ψ r) ^ 2) ^ (ei - 1)‖
        * (r ^ (2 * (ei - 1) + 2 * js + 2 * jt) / r ^ (2 * m + (es - 1) + (et - 1)))
      ≤ Real.exp (-(-rayRe ψ (zi - zs / 2 - zt / 2) * r))
          * (‖bi ei * factEntry (ei - 1) m‖ + 1)
          * r ^ (2 * (ei - 1) + 2 * js + 2 * jt) :=
        mul_le_mul (mul_le_mul h2 hb (norm_nonneg _) (Real.exp_pos _).le) h1
          (by positivity) (by positivity)
    _ = (‖bi ei * factEntry (ei - 1) m‖ + 1)
          * (r ^ (2 * (ei - 1) + 2 * js + 2 * jt)
            * Real.exp (-(-rayRe ψ (zi - zs / 2 - zt / 2) * r))) := by ring

/-! ### Sigma-index bookkeeping -/

/-- A dependent pair over `Fin` is determined by its block and the *value* of its second
component, which is what lets every index identity below avoid `HEq`. -/
private def sigVal {p : ℕ} {n : Fin p → ℕ} (z : (i : Fin p) × Fin (n i)) : Fin p × ℕ :=
  (z.1, (z.2 : ℕ))

private theorem sigVal_injective {p : ℕ} {n : Fin p → ℕ} :
    Function.Injective (sigVal (n := n)) := by
  rintro ⟨i, j⟩ ⟨i', j'⟩ h
  rw [sigVal, sigVal, Prod.mk.injEq] at h
  obtain ⟨rfl, h2⟩ := h
  simp only [Sigma.mk.injEq, heq_eq_eq, true_and]
  exact Fin.val_injective h2

private theorem sigVal_eq {p : ℕ} {n : Fin p → ℕ} {z z' : (i : Fin p) × Fin (n i)} (h : z = z') :
    z.1 = z'.1 ∧ ((z.2 : ℕ) = (z'.2 : ℕ)) := by
  subst h; exact ⟨rfl, rfl⟩

/-- The entry of a block-diagonal matrix of `limitBlock`s, with the dependent cast discharged. -/
private theorem blockDiagonal'_limitBlock_apply {p : ℕ} {κ e : Fin p → ℕ} {b : Fin p → ℂ}
    (xs xt : (i : Fin p) × Fin (κ i)) :
    Matrix.blockDiagonal' (fun i => limitBlock (b i) (e i) (κ i)) xs xt
      = if xs.1 = xt.1 then b xs.1 * factEntry (e xs.1 - 1) ((xs.2 : ℕ) + (xt.2 : ℕ)) else 0 := by
  obtain ⟨i, j⟩ := xs
  obtain ⟨i', j'⟩ := xt
  dsimp only
  by_cases h : i = i'
  · subst h
    rw [Matrix.blockDiagonal'_apply_eq, ite_eq_left rfl, limitBlock, Matrix.of_apply]
  · rw [Matrix.blockDiagonal'_apply_ne (fun i => limitBlock (b i) (e i) (κ i)) j j' h,
      ite_eq_right h]

/-! ### The converse -/

/-- **The converse of `lem:appNF-effective-rank`.**  With distinct nodes `ζ_i`, pole orders
`e_i ≥ 1` whose top principal parts `β_{i,e_i}` are nonzero, and `k ≤ r_{\mathrm{eff}} = ∑_ie_i`,
some `c` makes the moment determinant `Ψ_k(c) = \det[L_c(w^{s+t})]` nonzero — so `𝒥_k ≢ 0` on the
scaling orbit. -/
theorem exists_moment_det_ne_zero {p : ℕ} {ζ : Fin p → ℂ} (hζ : Function.Injective ζ)
    {e : Fin p → ℕ} (he : ∀ i, 1 ≤ e i) {β : Fin p → ℕ → ℂ}
    (hβtop : ∀ i, β i (e i) ≠ 0) (hβ0 : ∀ i l, e i < l → β i l = 0)
    {k : ℕ} (hk : k ≤ ∑ i, e i) :
    ∃ c : ℂ, c ≠ 0 ∧
      (Matrix.of fun s t : Fin k => momentValue ζ e β c ((s : ℕ) + (t : ℕ))).det ≠ 0 := by
  classical
  obtain ⟨ψ, hψ⟩ := exists_injective_rayRe hζ
  obtain ⟨κ, hκmem, hκg, -⟩ :=
    exists_greedy_max (x := fun i => rayRe ψ (ζ i)) (e := e) (k := k) hk
  rw [mem_admissible] at hκmem
  obtain ⟨hκle, hκsum⟩ := hκmem
  set N : ℕ := ∑ i, e i with hN
  have hcardN : Fintype.card ((i : Fin p) × Fin (e i)) = N := by rw [hN]; simp
  have hcardk : Fintype.card ((i : Fin p) × Fin (κ i)) = k := by rw [← hκsum]; simp
  set enum : Fin N ≃ (i : Fin p) × Fin (e i) := (Fintype.equivFinOfCardEq hcardN).symm with hen
  set enum' : Fin k ≃ (i : Fin p) × Fin (κ i) := (Fintype.equivFinOfCardEq hcardk).symm with hen'
  set Iidx : Fin k → Fin p := fun t => (enum' t).1 with hI
  set Jidx : Fin k → ℕ := fun t => ((enum' t).2 : ℕ) with hJ
  set incl : ((i : Fin p) × Fin (κ i)) → ((i : Fin p) × Fin (e i)) :=
    fun z => ⟨z.1, Fin.castLE (hκle z.1) z.2⟩ with hincl
  set f₀ : Fin k → Fin N := fun t => enum.symm (incl (enum' t)) with hf₀
  -- the index dictionary
  have hEf : ∀ t : Fin k, enum (f₀ t) = incl (enum' t) := fun t => by
    rw [hf₀]; exact enum.apply_symm_apply _
  have hIf : ∀ t : Fin k, (enum (f₀ t)).1 = Iidx t := fun t => by
    simp only [hEf, hincl, hI]
  have hincl2 : ∀ z : (i : Fin p) × Fin (κ i), ((incl z).2 : ℕ) = ((z.2 : ℕ)) := fun _ => rfl
  have hJf : ∀ t : Fin k, ((enum (f₀ t)).2 : ℕ) = Jidx t := fun t => by
    have h2 := (sigVal_eq (hEf t)).2
    rw [hincl2] at h2
    exact h2
  have hJlt : ∀ t : Fin k, Jidx t < κ (Iidx t) := fun t => (enum' t).2.isLt
  have hinclinj : Function.Injective incl := by
    intro z z' h
    obtain ⟨ha, hb⟩ := sigVal_eq h
    exact sigVal_injective (by rw [sigVal, sigVal, Prod.mk.injEq]; exact ⟨ha, hb⟩)
  have hf₀inj : Function.Injective f₀ := by
    intro t t' h
    rw [hf₀] at h
    exact enum'.injective (hinclinj (enum.symm.injective h))
  have hrange : ∀ u : Fin N, (∃ t, f₀ t = u) ↔ ((enum u).2 : ℕ) < κ (enum u).1 := by
    intro u
    constructor
    · rintro ⟨t, rfl⟩
      rw [hJf, hIf]
      exact hJlt t
    · intro h
      refine ⟨enum'.symm ⟨(enum u).1, ⟨((enum u).2 : ℕ), h⟩⟩, ?_⟩
      have hz : incl ⟨(enum u).1, ⟨((enum u).2 : ℕ), h⟩⟩ = enum u :=
        sigVal_injective (by rw [sigVal, sigVal, Prod.mk.injEq]; exact ⟨rfl, rfl⟩)
      rw [hf₀]
      simp only [Equiv.apply_symm_apply]
      rw [hz, Equiv.symm_apply_apply]
  -- the three matrices
  set V : Matrix (Fin k) (Fin N) ℂ :=
    Matrix.of fun s u => confEntry (ζ (enum u).1) (s : ℕ) ((enum u).2 : ℕ) with hV
  set Th : ℂ → Matrix (Fin N) (Fin N) ℂ := fun c => Matrix.of fun u v =>
    if (enum u).1 = (enum v).1 then
      Complex.exp (c * ζ (enum u).1) *
        gammaCoeff (β (enum u).1) (e (enum u).1) (((enum u).2 : ℕ) + ((enum v).2 : ℕ)) c
    else 0 with hTh
  have hMeq : ∀ c : ℂ, (Matrix.of fun s t : Fin k => momentValue ζ e β c ((s : ℕ) + (t : ℕ)))
      = V * Th c * Vᵀ := by
    intro c
    simp only [hV, hTh]
    exact momentMatrix_eq ζ e β c enum
  have hV₀ : (V.submatrix id f₀)
      = Matrix.of fun s t : Fin k => confEntry (ζ (Iidx t)) (s : ℕ) (Jidx t) := by
    ext s t
    simp only [Matrix.submatrix_apply, hV, Matrix.of_apply, hJf, hIf, id_eq]
  have hV₀ne : (V.submatrix id f₀).det ≠ 0 := by
    rw [hV₀]
    exact det_confVandermonde_ne_zero hζ hκsum enum'
  set T : Matrix (Fin k) (Fin k) ℂ := (V.submatrix id f₀)⁻¹ with hT
  have hTV : T * (V.submatrix id f₀) = 1 :=
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hV₀ne)
  set U : Matrix (Fin k) (Fin N) ℂ := T * V with hU
  have hUsub : U.submatrix id f₀ = 1 := by
    have hstep : (T * V).submatrix id f₀ = T * (V.submatrix id f₀) := by
      ext s t
      simp [Matrix.mul_apply]
    rw [hU, hstep, hTV]
  have hUf₀ : ∀ s t : Fin k, U s (f₀ t) = if s = t then 1 else 0 := by
    intro s t
    have h : (U.submatrix id f₀) s t = (1 : Matrix (Fin k) (Fin k) ℂ) s t := by rw [hUsub]
    simp only [Matrix.submatrix_apply, id_eq] at h
    rw [h, Matrix.one_apply]
  -- the scaling and its limit
  set Dfun : Fin k → ℝ → ℂ := fun s r =>
    scaleD (ζ (Iidx s)) (e (Iidx s)) (Jidx s) (rayW ψ r) with hD
  set Phi : Matrix (Fin k) (Fin k) ℂ :=
    (Matrix.blockDiagonal' fun i => limitBlock (β i (e i)) (e i) (κ i)).submatrix enum' enum'
    with hPhi
  have hPhient : ∀ s t : Fin k, Phi s t
      = if Iidx s = Iidx t then
          β (Iidx s) (e (Iidx s)) * factEntry (e (Iidx s) - 1) (Jidx s + Jidx t) else 0 := by
    intro s t
    rw [hPhi, Matrix.submatrix_apply, blockDiagonal'_limitBlock_apply]
  have hPhidet : Phi.det ≠ 0 := by
    have hinv : (Matrix.blockDiagonal' fun i => (limitBlock (β i (e i)) (e i) (κ i))⁻¹)
        * (Matrix.blockDiagonal' fun i => limitBlock (β i (e i)) (e i) (κ i)) = 1 := by
      rw [← Matrix.blockDiagonal'_mul,
        show (fun i => (limitBlock (β i (e i)) (e i) (κ i))⁻¹
              * limitBlock (β i (e i)) (e i) (κ i))
            = fun i => (1 : Matrix (Fin (κ i)) (Fin (κ i)) ℂ)
          from funext fun i => Matrix.nonsing_inv_mul _
            (isUnit_iff_ne_zero.mpr (det_limitBlock_ne_zero (hβtop i) (he i) (hκle i)))]
      exact Matrix.blockDiagonal'_one
    have hd : (Matrix.blockDiagonal' fun i => limitBlock (β i (e i)) (e i) (κ i)).det ≠ 0 := by
      intro h0
      have hcon := congrArg Matrix.det hinv
      rw [Matrix.det_mul, h0, mul_zero, Matrix.det_one] at hcon
      exact one_ne_zero hcon.symm
    rw [hPhi, Matrix.det_submatrix_equiv_self]
    exact hd
  set Ms : ℝ → Matrix (Fin k) (Fin k) ℂ := fun r => Matrix.of fun s t =>
    (U * Th ((rayW ψ r) ^ 2) * Uᵀ) s t / (Dfun s r * Dfun t r) with hMs
  -- the key per-pair limit
  have hQ : ∀ (s t : Fin k) (u v : Fin N),
      (u = f₀ s ∨ ¬ (∃ w, f₀ w = u)) → (v = f₀ t ∨ ¬ (∃ w, f₀ w = v)) →
      Tendsto (fun r : ℝ => Th ((rayW ψ r) ^ 2) u v / (Dfun s r * Dfun t r)) atTop
        (𝓝 (if u = f₀ s ∧ v = f₀ t then Phi s t else 0)) := by
    intro s t u v hu hv
    by_cases hblk : (enum u).1 = (enum v).1
    · have hThe : ∀ c : ℂ, Th c u v
          = thetaEntry (ζ (enum u).1) (β (enum u).1) (e (enum u).1)
              (((enum u).2 : ℕ) + ((enum v).2 : ℕ)) c := by
        intro c
        rw [hTh, thetaEntry]
        simp only [Matrix.of_apply, ite_eq_left hblk]
      by_cases hmain : u = f₀ s ∧ v = f₀ t
      · obtain ⟨hus, hvt⟩ := hmain
        subst hus
        subst hvt
        rw [ite_eq_left ⟨rfl, rfl⟩, hPhient]
        have hIst : Iidx s = Iidx t := by rw [← hIf, ← hIf]; exact hblk
        rw [ite_eq_left hIst]
        have hrwfun : ∀ r : ℝ,
            Th ((rayW ψ r) ^ 2) (f₀ s) (f₀ t) / (Dfun s r * Dfun t r)
              = thetaEntry (ζ (Iidx s)) (β (Iidx s)) (e (Iidx s)) (Jidx s + Jidx t)
                  ((rayW ψ r) ^ 2)
                / (scaleD (ζ (Iidx s)) (e (Iidx s)) (Jidx s) (rayW ψ r)
                    * scaleD (ζ (Iidx s)) (e (Iidx s)) (Jidx t) (rayW ψ r)) := by
          intro r
          simp only [hThe, hD, hJf, hIf, hIst]
        simp only [hrwfun]
        exact tendsto_quotient_main (he _) (hβ0 _)
      · rw [ite_eq_right hmain]
        have hJs : Jidx s < κ (Iidx s) := hJlt s
        have hJt : Jidx t < κ (Iidx t) := hJlt t
        have hu' : (u = f₀ s ∧ (enum u).1 = Iidx s ∧ ((enum u).2 : ℕ) = Jidx s)
            ∨ (κ (enum u).1 ≤ ((enum u).2 : ℕ)) := by
          rcases hu with hu | hu
          · exact Or.inl ⟨hu, by rw [hu]; exact hIf s, by rw [hu]; exact hJf s⟩
          · refine Or.inr ?_
            by_contra hc
            exact hu ((hrange u).mpr (by omega))
        have hv' : (v = f₀ t ∧ (enum v).1 = Iidx t ∧ ((enum v).2 : ℕ) = Jidx t)
            ∨ (κ (enum v).1 ≤ ((enum v).2 : ℕ)) := by
          rcases hv with hv | hv
          · exact Or.inl ⟨hv, by rw [hv]; exact hIf t, by rw [hv]; exact hJf t⟩
          · refine Or.inr ?_
            by_contra hc
            exact hv ((hrange v).mpr (by omega))
        have huLt : ((enum u).2 : ℕ) < e (enum u).1 := (enum u).2.isLt
        have hvLt : ((enum v).2 : ℕ) < e (enum v).1 := (enum v).2.isLt
        have hxs : rayRe ψ (ζ (enum u).1) ≤ rayRe ψ (ζ (Iidx s)) := by
          rcases hu' with ⟨-, h1, -⟩ | h1
          · rw [h1]
          · exact hκg _ _ (by omega) (by omega)
        have hxt : rayRe ψ (ζ (enum u).1) ≤ rayRe ψ (ζ (Iidx t)) := by
          rcases hv' with ⟨-, h1, -⟩ | h1
          · rw [hblk, h1]
          · rw [hblk]
            exact hκg _ _ (by omega) (by omega)
        have hLam : rayRe ψ (ζ (enum u).1 - ζ (Iidx s) / 2 - ζ (Iidx t) / 2)
            = rayRe ψ (ζ (enum u).1) - rayRe ψ (ζ (Iidx s)) / 2 - rayRe ψ (ζ (Iidx t)) / 2 :=
          rayRe_lin ψ _ _ _
        rcases lt_or_eq_of_le
            (show rayRe ψ (ζ (enum u).1 - ζ (Iidx s) / 2 - ζ (Iidx t) / 2) ≤ 0 by
              rw [hLam]; linarith) with hneg | heq0
        · have hfun : ∀ r : ℝ, Th ((rayW ψ r) ^ 2) u v / (Dfun s r * Dfun t r)
              = thetaEntry (ζ (enum u).1) (β (enum u).1) (e (enum u).1)
                  (((enum u).2 : ℕ) + ((enum v).2 : ℕ)) ((rayW ψ r) ^ 2)
                / (scaleD (ζ (Iidx s)) (e (Iidx s)) (Jidx s) (rayW ψ r)
                   * scaleD (ζ (Iidx t)) (e (Iidx t)) (Jidx t) (rayW ψ r)) := by
            intro r
            simp only [hThe, hD]
          simp only [hfun]
          exact tendsto_quotient_neg (he _) (hβ0 _) hneg
        · rw [hLam] at heq0
          have hi1 : (enum u).1 = Iidx s := hψ (by linarith)
          have hi2 : (enum u).1 = Iidx t := hψ (by linarith)
          have hIst : Iidx t = Iidx s := hi2.symm.trans hi1
          have hlt : Jidx s + Jidx t < ((enum u).2 : ℕ) + ((enum v).2 : ℕ) := by
            have hκu : κ (enum u).1 = κ (Iidx s) := by rw [hi1]
            have hκv : κ (enum v).1 = κ (Iidx t) := by rw [← hblk, hi2]
            rcases hu' with ⟨hus, -, hju⟩ | hju
            · rcases hv' with ⟨hvt, -, -⟩ | hjv
              · exact absurd ⟨hus, hvt⟩ hmain
              · omega
            · rcases hv' with ⟨-, -, hjv⟩ | hjv
              · omega
              · omega
          have hfun : ∀ r : ℝ, Th ((rayW ψ r) ^ 2) u v / (Dfun s r * Dfun t r)
              = thetaEntry (ζ (Iidx s)) (β (Iidx s)) (e (Iidx s))
                  (((enum u).2 : ℕ) + ((enum v).2 : ℕ)) ((rayW ψ r) ^ 2)
                / (scaleD (ζ (Iidx s)) (e (Iidx s)) (Jidx s) (rayW ψ r)
                   * scaleD (ζ (Iidx s)) (e (Iidx s)) (Jidx t) (rayW ψ r)) := by
            intro r
            simp only [hThe, hD, hIst, hi1]
          simp only [hfun]
          exact tendsto_quotient_lt (he _) (hβ0 _) hlt
    · have hzero : ∀ r : ℝ, Th ((rayW ψ r) ^ 2) u v = 0 := fun r => by
        rw [hTh]; simp only [Matrix.of_apply, ite_eq_right hblk]
      have htarget : (if u = f₀ s ∧ v = f₀ t then Phi s t else 0) = 0 := by
        by_cases hc : u = f₀ s ∧ v = f₀ t
        · obtain ⟨hus, hvt⟩ := hc
          subst hus
          subst hvt
          rw [ite_eq_left ⟨rfl, rfl⟩, hPhient, ite_eq_right]
          intro hIst
          exact hblk (by rw [hIf, hIf, hIst])
        · rw [ite_eq_right hc]
      rw [htarget]
      simp only [hzero, zero_div]
      exact tendsto_const_nhds
  -- each term of the double sum
  have hterm : ∀ (s t : Fin k) (u v : Fin N),
      Tendsto (fun r : ℝ => U s u * U t v
          * (Th ((rayW ψ r) ^ 2) u v / (Dfun s r * Dfun t r))) atTop
        (𝓝 (if u = f₀ s ∧ v = f₀ t then Phi s t else 0)) := by
    intro s t u v
    by_cases hu : u = f₀ s ∨ ¬ (∃ w, f₀ w = u)
    · by_cases hv : v = f₀ t ∨ ¬ (∃ w, f₀ w = v)
      · have hlim := (hQ s t u v hu hv).const_mul (U s u * U t v)
        by_cases hc : u = f₀ s ∧ v = f₀ t
        · obtain ⟨hus, hvt⟩ := hc
          subst hus
          subst hvt
          rw [ite_eq_left ⟨rfl, rfl⟩]
          have hco : U s (f₀ s) * U t (f₀ t) = 1 := by
            rw [hUf₀, hUf₀, ite_eq_left rfl, ite_eq_left rfl, one_mul]
          simp only [hco, one_mul]
          have hmainlim := hQ s t (f₀ s) (f₀ t) (Or.inl rfl) (Or.inl rfl)
          rw [ite_eq_left ⟨rfl, rfl⟩] at hmainlim
          exact hmainlim
        · rw [ite_eq_right hc] at hlim ⊢
          simpa using hlim
      · push Not at hv
        obtain ⟨hvne, w, hw⟩ := hv
        have h0 : U t v = 0 := by
          rw [← hw, hUf₀, ite_eq_right]
          intro hcon
          exact hvne (by rw [← hw, hcon])
        rw [ite_eq_right (by intro hc; exact hvne hc.2)]
        simp only [h0, mul_zero, zero_mul]
        exact tendsto_const_nhds
    · push Not at hu
      obtain ⟨hune, w, hw⟩ := hu
      have h0 : U s u = 0 := by
        rw [← hw, hUf₀, ite_eq_right]
        intro hcon
        exact hune (by rw [← hw, hcon])
      rw [ite_eq_right (by intro hc; exact hune hc.1)]
      simp only [h0, zero_mul]
      exact tendsto_const_nhds
  -- the entries converge
  have hentry : ∀ s t : Fin k, Tendsto (fun r : ℝ => (Ms r) s t) atTop (𝓝 (Phi s t)) := by
    intro s t
    have hsum : ∑ v : Fin N, ∑ u : Fin N,
        (if u = f₀ s ∧ v = f₀ t then Phi s t else 0) = Phi s t := by
      have hin : ∀ v : Fin N, (∑ u : Fin N, if u = f₀ s ∧ v = f₀ t then Phi s t else 0)
          = if v = f₀ t then Phi s t else 0 := by
        intro v
        by_cases hv : v = f₀ t <;> simp [hv]
      rw [Finset.sum_congr rfl fun v _ => hin v]
      simp
    have hlim : Tendsto (fun r : ℝ => ∑ v : Fin N, ∑ u : Fin N,
        U s u * U t v * (Th ((rayW ψ r) ^ 2) u v / (Dfun s r * Dfun t r))) atTop
        (𝓝 (∑ v : Fin N, ∑ u : Fin N, (if u = f₀ s ∧ v = f₀ t then Phi s t else 0))) :=
      tendsto_finsetSum _ fun v _ => tendsto_finsetSum _ fun u _ => hterm s t u v
    rw [hsum] at hlim
    refine hlim.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    simp only [hMs, Matrix.of_apply]
    rw [Matrix.mul_apply, Finset.sum_div]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul, Finset.sum_div]
    exact Finset.sum_congr rfl fun u _ => by ring
  have hdet : Tendsto (fun r : ℝ => (Ms r).det) atTop (𝓝 Phi.det) := by
    simp only [Matrix.det_apply']
    refine tendsto_finsetSum _ fun σ _ => ?_
    exact Tendsto.const_mul _ (tendsto_finsetProd _ fun i _ => hentry _ _)
  -- pick a good ray parameter and unwind the two similarity transformations
  obtain ⟨r, hrne, hrpos⟩ :=
    ((hdet.eventually_ne hPhidet).and (eventually_gt_atTop (0 : ℝ))).exists
  refine ⟨(rayW ψ r) ^ 2, pow_ne_zero _ (rayW_ne_zero hrpos), fun hzero => hrne ?_⟩
  have hUTU : U * Th ((rayW ψ r) ^ 2) * Uᵀ
      = T * (Matrix.of fun s t : Fin k =>
          momentValue ζ e β ((rayW ψ r) ^ 2) ((s : ℕ) + (t : ℕ))) * Tᵀ := by
    rw [hMeq, hU, Matrix.transpose_mul]
    simp [Matrix.mul_assoc]
  have h1 : (U * Th ((rayW ψ r) ^ 2) * Uᵀ).det = 0 := by
    rw [hUTU, Matrix.det_mul, Matrix.det_mul, hzero, mul_zero, zero_mul]
  have hdiag : Ms r = Matrix.diagonal (fun s => (Dfun s r)⁻¹)
      * (U * Th ((rayW ψ r) ^ 2) * Uᵀ) * Matrix.diagonal (fun s => (Dfun s r)⁻¹) := by
    ext s t
    simp only [hMs, Matrix.of_apply]
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
    field_simp
  rw [hdiag, Matrix.det_mul, Matrix.det_mul, h1]
  ring

/-- **The converse in contour form.**  The matrix above is the moment matrix
`eq:appNF-Jk-Hankel` forms from `L_c(q) = (2πi)^{-1}∮_Γ q(w)e^{cw}G(w)\,dw`, so what
`exists_moment_det_ne_zero` makes nonzero is `Ψ_k(c)` itself. -/
theorem exists_hankel_det_ne_zero {p : ℕ} {ζ : Fin p → ℂ} (hζ : Function.Injective ζ)
    {e : Fin p → ℕ} (he : ∀ i, 1 ≤ e i) {β : Fin p → ℕ → ℂ}
    (hβtop : ∀ i, β i (e i) ≠ 0) (hβ0 : ∀ i l, e i < l → β i l = 0)
    {k : ℕ} (hk : k ≤ ∑ i, e i) {R ρ : ℝ} (hR : 0 < R) (hρ : 0 < ρ)
    (hζR : ∀ i, ζ i ∈ Metric.ball (0 : ℂ) R) {Pe : ℂ → ℂ} (hPe : Differentiable ℂ Pe) :
    ∃ c : ℂ, c ≠ 0 ∧ (Matrix.of fun s t : Fin k =>
        (2 * (Real.pi : ℂ) * I)⁻¹ * ∮ w in C((0 : ℂ), R), w ^ ((s : ℕ) + (t : ℕ))
          * Complex.exp (c * w)
          * (Pe w + ∑ i : Fin p, ∑ l ∈ Finset.range (e i + 1), β i l / (w - ζ i) ^ l)).det
      ≠ 0 := by
  obtain ⟨c, hc0, hc⟩ := exists_moment_det_ne_zero hζ he hβtop hβ0 hk
  refine ⟨c, hc0, ?_⟩
  have hpi : (2 * (Real.pi : ℂ) * I) ≠ 0 := by
    exact Complex.two_pi_I_ne_zero
  have hEq : (Matrix.of fun s t : Fin k =>
      (2 * (Real.pi : ℂ) * I)⁻¹ * ∮ w in C((0 : ℂ), R), w ^ ((s : ℕ) + (t : ℕ))
        * Complex.exp (c * w)
        * (Pe w + ∑ i : Fin p, ∑ l ∈ Finset.range (e i + 1), β i l / (w - ζ i) ^ l))
      = Matrix.of fun s t : Fin k => momentValue ζ e β c ((s : ℕ) + (t : ℕ)) := by
    ext s t
    rw [Matrix.of_apply, Matrix.of_apply,
      circleIntegral_principal_parts ((s : ℕ) + (t : ℕ)) ζ e β c hR hρ hζR hPe,
      ← mul_assoc, inv_mul_cancel₀ hpi, one_mul]
  rw [hEq]
  exact hc

end NewtonBoundary
