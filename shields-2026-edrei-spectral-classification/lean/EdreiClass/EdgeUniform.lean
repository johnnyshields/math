/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johnny Shields
-/
import EdreiClass.TwoCluster

/-!
# `eq:sinc-upper`, uniformly in the microscopic parameter

Formalizes `shields-2026-edrei-spectral-classification.tex`, §9 «Generic bi-infinite bands
and two sinc edges» (`thm:two-sinc`, `eq:sinc-upper`, `eq:sinc-lower`).

`TwoCluster.tendsto_edgeRatio` proves the microscopic limit at each microscopic parameter
separately, along an arbitrary edge scaling.  `SincEdge` and `ZeroCounting` consume it as
`hunif`, which asks for uniformity on compact `λ`-intervals with `0 < a`.  This module
closes that gap: `tendstoUniformlyOn_edgeRatio` is the uniform statement.

## Why `0 < a`, and what it is not needed for

Three inputs of the pointwise argument depend on `L ≠ 0`.  One of them is removable and is
removed here:

* **the exponent.**  `TwoCluster.tendsto_nat_mul_sub_of_hasDerivAt` routes through
  `hasDerivAt_iff_tendsto_slope`, whose slope limit is taken within `{0}ᶜ`, so it needs
  `M ≠ 0`.  Through `dslope` instead there is no puncture at all: `sub_smul_dslope` gives
  `Lg(θ) - Lg(0) = θ · dslope Lg 0 θ` for *every* `θ`, so
  `n(Lg(θ_n) - Lg 0) = (nθ_n) · dslope Lg 0 θ_n` unconditionally, and
  `continuousAt_dslope_same` makes the second factor tend to `Lg'(0) = i`.
  `tendstoUniformlyOn_natMul_sub` is that step, and it holds with no lower bound on `L`.
* **`θ_n ≠ 0`**, needed for the `T_n/D_n` representation of the ratio, and
* **`D_n` bounded away from `0`**, needed for the quotient.

The last two do need `L` bounded away from `0`, and both come from the same
`m ≤ ‖L x‖`: `‖nθ_n‖ ≥ m/2` eventually and uniformly.  On an interval containing the origin
the representation degenerates to `0/0` at that point, which is why `hunif` is stated with
`0 < a`; the *statement* is true there anyway, but this route does not reach it.

## The uniform toolkit

Mathlib's `TendstoUniformlyOn.mul` is the multiplicative uniform-group lemma and does not
apply to `ℂ` under multiplication, so the two algebraic steps are proved here with the
boundedness that makes them true:

* `tendstoUniformlyOn_mul` — products, both limits bounded.
* `tendstoUniformlyOn_div` — quotients, numerator bounded and denominator bounded below.
* `tendstoUniformlyOn_comp` — composition with a continuous map, the limit family
  uniformly bounded; uniform continuity on a closed ball supplies the modulus.

## The theorem

`tendstoUniformlyOn_edgeRatio`: with `A`, `Lg` the analytic edge data of `eq:edge-analytic`,
and an edge scaling `θ_n` with `nθ_n → L` **uniformly** on `s` and `m ≤ ‖L‖ ≤ M` there,

  `divSine Φ_n(θ_n)/divSine Φ_n(0) → csinc L`   uniformly on `s`.

`edgeRatio_eq_div` is the pointwise representation it transports, extracted from the proof
of `TwoCluster.tendsto_edgeRatio`.

`scripts/verify_edge_uniform.py` checks the four ingredients and the sup-norm rate.

Sorry-free.
-/

open Set Filter Topology Metric

namespace EdreiClass

namespace EdgeUniform

/-! ## Uniform convergence: products, quotients, compositions -/

variable {ι α : Type*} {l : Filter ι} {s : Set α}

/-- **Uniform convergence of a product.**  Mathlib's `TendstoUniformlyOn.mul` is the
uniform-*group* statement and does not apply to `ℂ` under multiplication; boundedness of the
two limits is what makes the product statement true. -/
theorem tendstoUniformlyOn_mul {f g : ι → α → ℂ} {F G : α → ℂ} {Mf Mg : ℝ}
    (hf : TendstoUniformlyOn f F l s) (hg : TendstoUniformlyOn g G l s)
    (hFb : ∀ x ∈ s, ‖F x‖ ≤ Mf) (hGb : ∀ x ∈ s, ‖G x‖ ≤ Mg) :
    TendstoUniformlyOn (fun n x => f n x * g n x) (fun x => F x * G x) l s := by
  rw [Metric.tendstoUniformlyOn_iff] at hf hg ⊢
  intro ε hε
  set Mf' : ℝ := max Mf 0 with hMf'
  set Mg' : ℝ := max Mg 0 with hMg'
  have hMf0 : 0 ≤ Mf' := le_max_right _ _
  have hMg0 : 0 ≤ Mg' := le_max_right _ _
  have hd1 : 0 < ε / (2 * (Mg' + 1)) := by positivity
  have hd2 : 0 < min 1 (ε / (2 * (Mf' + 1))) := lt_min one_pos (by positivity)
  filter_upwards [hf _ hd1, hg _ hd2] with n h1 h2 x hx
  have hFx : ‖F x‖ ≤ Mf' := le_trans (hFb x hx) (le_max_left _ _)
  have hGx : ‖G x‖ ≤ Mg' := le_trans (hGb x hx) (le_max_left _ _)
  have e1 : ‖F x - f n x‖ < ε / (2 * (Mg' + 1)) := by
    rw [← dist_eq_norm]; exact h1 x hx
  have e2 : ‖G x - g n x‖ < min 1 (ε / (2 * (Mf' + 1))) := by
    rw [← dist_eq_norm]; exact h2 x hx
  have e2a : ‖G x - g n x‖ < 1 := lt_of_lt_of_le e2 (min_le_left _ _)
  have e2b : ‖G x - g n x‖ < ε / (2 * (Mf' + 1)) := lt_of_lt_of_le e2 (min_le_right _ _)
  have hgb : ‖g n x‖ ≤ Mg' + 1 := by
    have he : G x - (G x - g n x) = g n x := by ring
    have h : ‖g n x‖ ≤ ‖G x‖ + ‖G x - g n x‖ := by
      calc ‖g n x‖ = ‖G x - (G x - g n x)‖ := by rw [he]
        _ ≤ ‖G x‖ + ‖G x - g n x‖ := norm_sub_le _ _
    linarith
  rw [dist_eq_norm]
  have hsplit : F x * G x - f n x * g n x
      = (F x - f n x) * g n x + F x * (G x - g n x) := by ring
  calc ‖F x * G x - f n x * g n x‖
      ≤ ‖(F x - f n x) * g n x‖ + ‖F x * (G x - g n x)‖ := by
        rw [hsplit]; exact norm_add_le _ _
    _ = ‖F x - f n x‖ * ‖g n x‖ + ‖F x‖ * ‖G x - g n x‖ := by rw [norm_mul, norm_mul]
    _ < ε := by
        have hg1 : (0:ℝ) < Mg' + 1 := by linarith
        have hf1 : (0:ℝ) < Mf' + 1 := by linarith
        have b1 : ‖F x - f n x‖ * ‖g n x‖ ≤ ‖F x - f n x‖ * (Mg' + 1) :=
          mul_le_mul_of_nonneg_left hgb (norm_nonneg _)
        have b1' : ‖F x - f n x‖ * (Mg' + 1) < ε / 2 := by
          rw [← lt_div_iff₀ hg1]
          calc ‖F x - f n x‖ < ε / (2 * (Mg' + 1)) := e1
            _ = ε / 2 / (Mg' + 1) := by field_simp
        have b2 : ‖F x‖ * ‖G x - g n x‖ ≤ (Mf' + 1) * ‖G x - g n x‖ := by
          nlinarith [norm_nonneg (G x - g n x)]
        have b2' : (Mf' + 1) * ‖G x - g n x‖ < ε / 2 := by
          rw [mul_comm, ← lt_div_iff₀ hf1]
          calc ‖G x - g n x‖ < ε / (2 * (Mf' + 1)) := e2b
            _ = ε / 2 / (Mf' + 1) := by field_simp
        linarith

/-- **Uniform convergence of a quotient**, with the denominator's limit bounded away from
zero.  This is where `0 < a` enters `hunif`: on an interval containing the origin the
denominator's limit vanishes at that point and no such bound exists. -/
theorem tendstoUniformlyOn_div {f g : ι → α → ℂ} {F G : α → ℂ} {Mf Mg m : ℝ} (hm : 0 < m)
    (hf : TendstoUniformlyOn f F l s) (hg : TendstoUniformlyOn g G l s)
    (hFb : ∀ x ∈ s, ‖F x‖ ≤ Mf) (hGb : ∀ x ∈ s, ‖G x‖ ≤ Mg)
    (hGlb : ∀ x ∈ s, m ≤ ‖G x‖) :
    TendstoUniformlyOn (fun n x => f n x / g n x) (fun x => F x / G x) l s := by
  rw [Metric.tendstoUniformlyOn_iff] at hf hg ⊢
  intro ε hε
  set Mf' : ℝ := max Mf 0 with hMf'
  set Mg' : ℝ := max Mg 0 with hMg'
  have hMf0 : 0 ≤ Mf' := le_max_right _ _
  have hMg0 : 0 ≤ Mg' := le_max_right _ _
  -- the target smallness for the numerator `F g - f G`
  set c : ℝ := ε * m * m / 2 with hc
  have hcpos : 0 < c := by positivity
  have hd1 : 0 < c / (2 * (Mg' + 1)) := by positivity
  have hd2 : 0 < min (m / 2) (c / (2 * (Mf' + 1))) := lt_min (by positivity) (by positivity)
  filter_upwards [hf _ hd1, hg _ hd2] with n h1 h2 x hx
  have hFx : ‖F x‖ ≤ Mf' := le_trans (hFb x hx) (le_max_left _ _)
  have hGx : ‖G x‖ ≤ Mg' := le_trans (hGb x hx) (le_max_left _ _)
  have hGm : m ≤ ‖G x‖ := hGlb x hx
  have e1 : ‖F x - f n x‖ < c / (2 * (Mg' + 1)) := by rw [← dist_eq_norm]; exact h1 x hx
  have e2 : ‖G x - g n x‖ < min (m / 2) (c / (2 * (Mf' + 1))) := by
    rw [← dist_eq_norm]; exact h2 x hx
  have e2a : ‖G x - g n x‖ < m / 2 := lt_of_lt_of_le e2 (min_le_left _ _)
  have e2b : ‖G x - g n x‖ < c / (2 * (Mf' + 1)) := lt_of_lt_of_le e2 (min_le_right _ _)
  -- the denominators are bounded below
  have hglb : m / 2 ≤ ‖g n x‖ := by
    have he : g n x + (G x - g n x) = G x := by ring
    have h : ‖G x‖ ≤ ‖g n x‖ + ‖G x - g n x‖ := by
      calc ‖G x‖ = ‖g n x + (G x - g n x)‖ := by rw [he]
        _ ≤ ‖g n x‖ + ‖G x - g n x‖ := norm_add_le _ _
    linarith
  have hGne : G x ≠ 0 := by
    intro h; rw [h, norm_zero] at hGm; linarith
  have hgne : g n x ≠ 0 := by
    intro h; rw [h, norm_zero] at hglb; linarith
  rw [dist_eq_norm, div_sub_div _ _ hGne hgne, norm_div, norm_mul]
  have hnum : F x * g n x - G x * f n x
      = F x * (g n x - G x) + (F x - f n x) * G x := by ring
  have hb : ‖F x * g n x - G x * f n x‖ < c := by
    calc ‖F x * g n x - G x * f n x‖
        ≤ ‖F x * (g n x - G x)‖ + ‖(F x - f n x) * G x‖ := by
          rw [hnum]; exact norm_add_le _ _
      _ = ‖F x‖ * ‖g n x - G x‖ + ‖F x - f n x‖ * ‖G x‖ := by rw [norm_mul, norm_mul]
      _ < c := by
          rw [norm_sub_rev (g n x) (G x)]
          have b1 : ‖F x‖ * ‖G x - g n x‖ ≤ (Mf' + 1) * ‖G x - g n x‖ := by
            nlinarith [norm_nonneg (G x - g n x)]
          have b1' : (Mf' + 1) * ‖G x - g n x‖ < c / 2 := by
            rw [mul_comm, ← lt_div_iff₀ (by positivity : (0:ℝ) < Mf' + 1)]
            calc ‖G x - g n x‖ < c / (2 * (Mf' + 1)) := e2b
              _ = c / 2 / (Mf' + 1) := by field_simp
          have b2 : ‖F x - f n x‖ * ‖G x‖ ≤ ‖F x - f n x‖ * (Mg' + 1) := by
            nlinarith [norm_nonneg (F x - f n x)]
          have b2' : ‖F x - f n x‖ * (Mg' + 1) < c / 2 := by
            rw [← lt_div_iff₀ (by positivity : (0:ℝ) < Mg' + 1)]
            calc ‖F x - f n x‖ < c / (2 * (Mg' + 1)) := e1
              _ = c / 2 / (Mg' + 1) := by field_simp
          linarith
  have hden : m * (m / 2) ≤ ‖G x‖ * ‖g n x‖ := by
    have h1 : (0:ℝ) < m := hm
    nlinarith [norm_nonneg (G x), norm_nonneg (g n x)]
  have hdpos : (0:ℝ) < ‖G x‖ * ‖g n x‖ := by nlinarith
  rw [div_lt_iff₀ hdpos]
  calc ‖F x * g n x - G x * f n x‖ < c := hb
    _ = ε * (m * (m / 2)) := by rw [hc]; ring
    _ ≤ ε * (‖G x‖ * ‖g n x‖) := by nlinarith

/-- **Negligible remainders do not disturb a uniform quotient limit.**  The uniform counterpart
of `TwoCluster.tendsto_div_add_of_negligible`, and the join that lets `eq:two-cluster` be stated
with a remainder uniform in the microscopic parameter rather than at each fixed value of it.

The route is the pointwise one written uniformly: divide through by `D`, so the quotient becomes
`(N/D + rN/D) / (1 + rD/D)`, whose denominator tends uniformly to the constant `1` — bounded below
by `1` with no hypothesis, which is why this needs none of the `0 < a` care that
`tendstoUniformlyOn_div` needs in general.  Boundedness of `L` is the one genuine hypothesis, and
it is what `tendstoUniformlyOn_div` asks of a limit it estimates against.

`hne` asks only for `D ≠ 0` eventually on `s`.  Non-vanishing of `D + rD`, which the identity at
the original quotient also needs, is **not** a second hypothesis: `rD/D → 0` uniformly puts
`‖rD/D‖ < 1/2` eventually, so `‖1 + rD/D‖ > 1/2` and `D + rD = D(1 + rD/D)` is a product of
non-zeros.  The pointwise version carries it separately, which is avoidable there too. -/
theorem tendstoUniformlyOn_div_add_of_negligible {N D rN rD : ι → α → ℂ} {L : α → ℂ} {ML : ℝ}
    (hND : TendstoUniformlyOn (fun n x => N n x / D n x) L l s)
    (hrN : TendstoUniformlyOn (fun n x => rN n x / D n x) (fun _ => 0) l s)
    (hrD : TendstoUniformlyOn (fun n x => rD n x / D n x) (fun _ => 0) l s)
    (hLb : ∀ x ∈ s, ‖L x‖ ≤ ML)
    (hne : ∀ᶠ n in l, ∀ x ∈ s, D n x ≠ 0) :
    TendstoUniformlyOn (fun n x => (N n x + rN n x) / (D n x + rD n x)) L l s := by
  -- `D + rD ≠ 0` is derived, not assumed: the remainder is eventually under half of `D`.
  have hsmall : ∀ᶠ n in l, ∀ x ∈ s, ‖rD n x / D n x‖ < 1 / 2 := by
    have h := (Metric.tendstoUniformlyOn_iff.mp hrD) (1 / 2) (by norm_num)
    filter_upwards [h] with n hn x hx
    simpa [dist_eq_norm] using hn x hx
  have hDr : ∀ᶠ n in l, ∀ x ∈ s, D n x + rD n x ≠ 0 := by
    filter_upwards [hsmall, hne] with n hlt hD x hx
    have hDx : D n x ≠ 0 := hD x hx
    have h1 : (1 : ℂ) + rD n x / D n x ≠ 0 := by
      intro hc
      have hval : rD n x / D n x = -1 := by linear_combination hc
      have := hlt x hx
      rw [hval] at this
      simp at this
      linarith
    have hfac : D n x + rD n x = D n x * (1 + rD n x / D n x) := by
      field_simp
    rw [hfac]
    exact mul_ne_zero hDx h1
  have hnum : TendstoUniformlyOn
      (fun n x => N n x / D n x + rN n x / D n x) L l s := by
    -- `.add` concludes about the Pi-type sum, so the limit needs rewriting before it
    -- matches the lambda form; the function side is definitionally the same.
    have h := hND.add hrN
    rw [show (L + fun _ : α => (0 : ℂ)) = L by funext x; simp] at h
    exact h
  have hden : TendstoUniformlyOn
      (fun n x => 1 + rD n x / D n x) (fun _ : α => (1 : ℂ)) l s := by
    rw [Metric.tendstoUniformlyOn_iff] at hrD ⊢
    intro ε hε
    filter_upwards [hrD ε hε] with n h x hx
    simpa [dist_eq_norm] using h x hx
  have hquot : TendstoUniformlyOn
      (fun n x => (N n x / D n x + rN n x / D n x) / (1 + rD n x / D n x))
      (fun x => L x / 1) l s :=
    tendstoUniformlyOn_div one_pos hnum hden hLb (fun _ _ => le_of_eq norm_one)
      (fun _ _ => le_of_eq norm_one.symm)
  rw [show (fun x => L x / 1) = L by funext x; rw [div_one]] at hquot
  refine hquot.congr ?_
  filter_upwards [hne, hDr] with n hn hn' x hx
  have hD := hn x hx
  have hDrx := hn' x hx
  change (N n x / D n x + rN n x / D n x) / (1 + rD n x / D n x)
      = (N n x + rN n x) / (D n x + rD n x)
  field_simp

/-- **Uniform convergence through a continuous map**, the limit family uniformly bounded.
Uniform continuity on a closed ball supplies the modulus; `Complex.exp` is the instance the
edge ratio needs, and it is not uniformly continuous on all of `ℂ`. -/
theorem tendstoUniformlyOn_comp {h : ℂ → ℂ} {u : ι → α → ℂ} {U : α → ℂ} {R : ℝ}
    (hh : Continuous h) (hUb : ∀ x ∈ s, ‖U x‖ ≤ R)
    (hu : TendstoUniformlyOn u U l s) :
    TendstoUniformlyOn (fun n x => h (u n x)) (fun x => h (U x)) l s := by
  set R' : ℝ := max R 0 with hR'
  have hR0 : (0:ℝ) ≤ R' := le_max_right _ _
  have hUb' : ∀ x ∈ s, ‖U x‖ ≤ R' := fun x hx => (hUb x hx).trans (le_max_left _ _)
  have hcpt : IsCompact (Metric.closedBall (0:ℂ) (R' + 1)) := isCompact_closedBall _ _
  have huc : UniformContinuousOn h (Metric.closedBall (0:ℂ) (R' + 1)) :=
    hcpt.uniformContinuousOn_of_continuous hh.continuousOn
  rw [Metric.tendstoUniformlyOn_iff] at hu ⊢
  intro ε hε
  obtain ⟨δ, hδ, hδ'⟩ := Metric.uniformContinuousOn_iff.mp huc ε hε
  filter_upwards [hu _ (lt_min hδ one_pos)] with n hn x hx
  have hlt : dist (U x) (u n x) < min δ 1 := hn x hx
  have hUm : U x ∈ Metric.closedBall (0:ℂ) (R' + 1) := by
    simp only [Metric.mem_closedBall, dist_zero_right]
    linarith [hUb' x hx]
  have hum : u n x ∈ Metric.closedBall (0:ℂ) (R' + 1) := by
    simp only [Metric.mem_closedBall, dist_zero_right]
    have he : U x - (U x - u n x) = u n x := by ring
    have hb : ‖u n x‖ ≤ ‖U x‖ + ‖U x - u n x‖ := by
      calc ‖u n x‖ = ‖U x - (U x - u n x)‖ := by rw [he]
        _ ≤ ‖U x‖ + ‖U x - u n x‖ := norm_sub_le _ _
    have h1 : dist (U x) (u n x) < 1 := lt_of_lt_of_le hlt (min_le_right _ _)
    rw [dist_eq_norm] at h1
    linarith [hUb' x hx]
  exact hδ' _ hUm _ hum (lt_of_lt_of_le hlt (min_le_left _ _))

/-- **The edge scaling is uniformly small.**  `sup_x ‖θ_n x‖ → 0`, from `nθ_n → L`
uniformly with `L` uniformly bounded.  This is the first of the four ingredients the
uniform argument consumes, and it needs no lower bound on `L`. -/
theorem tendstoUniformlyOn_of_natMul {θ : ℕ → α → ℂ} {L : α → ℂ} {M : ℝ}
    (hLb : ∀ x ∈ s, ‖L x‖ ≤ M)
    (hθ : TendstoUniformlyOn (fun (n : ℕ) x => (n : ℂ) * θ n x) L atTop s) :
    TendstoUniformlyOn θ (fun _ => (0 : ℂ)) atTop s := by
  set M' : ℝ := max M 0 with hM'
  have hM0 : (0:ℝ) ≤ M' := le_max_right _ _
  rw [Metric.tendstoUniformlyOn_iff] at hθ ⊢
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt ((M' + 1) / ε)
  filter_upwards [hθ 1 one_pos, eventually_ge_atTop (max N 1)] with n hn hnN x hx
  have hnN1 : (1:ℕ) ≤ n := le_trans (le_max_right N 1) hnN
  have hnR : (0:ℝ) < (n : ℝ) := by exact_mod_cast hnN1
  have hbig : (M' + 1) / ε < (n : ℝ) :=
    lt_of_lt_of_le hN (by exact_mod_cast le_trans (le_max_left N 1) hnN)
  have hd : ‖L x - (n : ℂ) * θ n x‖ < 1 := by rw [← dist_eq_norm]; exact hn x hx
  have hLx : ‖L x‖ ≤ M' := le_trans (hLb x hx) (le_max_left _ _)
  have hb : ‖(n : ℂ) * θ n x‖ ≤ M' + 1 := by
    have he : L x - (L x - (n : ℂ) * θ n x) = (n : ℂ) * θ n x := by ring
    have h : ‖(n : ℂ) * θ n x‖ ≤ ‖L x‖ + ‖L x - (n : ℂ) * θ n x‖ := by
      calc ‖(n : ℂ) * θ n x‖ = ‖L x - (L x - (n : ℂ) * θ n x)‖ := by rw [he]
        _ ≤ ‖L x‖ + ‖L x - (n : ℂ) * θ n x‖ := norm_sub_le _ _
    linarith
  rw [norm_mul, Complex.norm_natCast] at hb
  rw [dist_comm, dist_eq_norm, sub_zero]
  have : ‖θ n x‖ ≤ (M' + 1) / (n : ℝ) := by
    rw [le_div_iff₀ hnR]; linarith [hb]
  have hlt : (M' + 1) / (n : ℝ) < ε := by
    rw [div_lt_iff₀ hnR, ← div_lt_iff₀' hε] at *
    linarith
  linarith

/-- **Uniform convergence through a map continuous at the limit point.**  `A` is only
differentiable at the edge, so the global continuity `tendstoUniformlyOn_comp` asks for is
not available for it; a constant limit is enough. -/
theorem tendstoUniformlyOn_comp_const {h : ℂ → ℂ} {c : ℂ} {u : ι → α → ℂ}
    (hh : ContinuousAt h c) (hu : TendstoUniformlyOn u (fun _ => c) l s) :
    TendstoUniformlyOn (fun n x => h (u n x)) (fun _ => h c) l s := by
  rw [Metric.tendstoUniformlyOn_iff] at hu ⊢
  intro ε hε
  obtain ⟨δ, hδ, hδ'⟩ := Metric.continuousAt_iff.mp hh ε hε
  filter_upwards [hu _ hδ] with n hn x hx
  have hd : dist c (u n x) < δ := hn x hx
  rw [dist_comm]
  exact hδ' (by rwa [dist_comm] at hd)

/-- Uniform convergence survives multiplication by a constant. -/
theorem tendstoUniformlyOn_const_mul {f : ι → α → ℂ} {F : α → ℂ} (c : ℂ)
    (hf : TendstoUniformlyOn f F l s) :
    TendstoUniformlyOn (fun n x => c * f n x) (fun x => c * F x) l s := by
  rw [Metric.tendstoUniformlyOn_iff] at hf ⊢
  intro ε hε
  have hc : 0 < ‖c‖ + 1 := by positivity
  filter_upwards [hf (ε / (‖c‖ + 1)) (by positivity)] with n hn x hx
  have h := hn x hx
  rw [dist_eq_norm] at h ⊢
  have hmul : c * F x - c * f n x = c * (F x - f n x) := by ring
  rw [hmul, norm_mul]
  calc ‖c‖ * ‖F x - f n x‖ ≤ (‖c‖ + 1) * ‖F x - f n x‖ := by
        nlinarith [norm_nonneg (F x - f n x)]
    _ < (‖c‖ + 1) * (ε / (‖c‖ + 1)) := mul_lt_mul_of_pos_left h hc
    _ = ε := by field_simp

/-! ## The exponent, with no puncture -/

/-- **The exponent along the edge scaling, uniformly.**  `n(Lg(θ_n) - Lg 0) → L·Lg'(0)`
uniformly, with **no** lower bound on `L`: `sub_smul_dslope` gives
`Lg(θ) - Lg(0) = θ·dslope Lg 0 θ` for every `θ`, so the factorization has no puncture at
`θ = 0`, and `continuousAt_dslope_same` supplies the limit of the second factor.  The
pointwise `TwoCluster.tendsto_nat_mul_sub_of_hasDerivAt` needs `M ≠ 0` only because it goes
through `slope` on `{0}ᶜ` instead. -/
theorem tendstoUniformlyOn_natMul_sub {Lg : ℂ → ℂ} {d : ℂ} (hLg : HasDerivAt Lg d 0)
    {θ : ℕ → α → ℂ} {L : α → ℂ} {M : ℝ}
    (hLb : ∀ x ∈ s, ‖L x‖ ≤ M)
    (hθ : TendstoUniformlyOn (fun (n : ℕ) x => (n : ℂ) * θ n x) L atTop s)
    (hθ0 : TendstoUniformlyOn θ (fun _ => (0 : ℂ)) atTop s) :
    TendstoUniformlyOn (fun (n : ℕ) x => (n : ℂ) * (Lg (θ n x) - Lg 0))
      (fun x => L x * d) atTop s := by
  have hdd : dslope Lg 0 0 = d := by rw [dslope_same, hLg.deriv]
  have hcont : ContinuousAt (dslope Lg 0) 0 :=
    continuousAt_dslope_same.mpr hLg.differentiableAt
  -- `dslope Lg 0 ∘ θ_n → d` uniformly, from continuity at the origin
  have hds : TendstoUniformlyOn (fun n x => dslope Lg 0 (θ n x)) (fun _ => d) atTop s := by
    have h := tendstoUniformlyOn_comp_const hcont hθ0
    rwa [hdd] at h
  have hprod := tendstoUniformlyOn_mul hθ hds hLb (fun x _ => le_rfl : ∀ x ∈ s, ‖d‖ ≤ ‖d‖)
  refine hprod.congr (Filter.Eventually.of_forall fun n x hx => ?_)
  have hfac : Lg (θ n x) - Lg 0 = θ n x * dslope Lg 0 (θ n x) := by
    have h := sub_smul_dslope Lg 0 (θ n x)
    simpa using h.symm
  change (n : ℂ) * θ n x * dslope Lg 0 (θ n x) = (n : ℂ) * (Lg (θ n x) - Lg 0)
  rw [hfac]; ring

/-! ## `eq:sinc-upper`, uniformly -/

/-- **`eq:sinc-upper`, uniformly in the microscopic parameter.**  Along an edge scaling
whose rescaling `nθ_n` converges to `L` *uniformly* on `s`, with `L` bounded above and
bounded away from zero there, the edge ratio converges to `sinc L` uniformly on `s`.

The lower bound `m ≤ ‖L‖` is used exactly twice — to keep `θ_n` off the origin, so that
`TwoCluster.edgeRatio_eq_div` applies, and to keep the denominator's limit away from zero
for `tendstoUniformlyOn_div`.  Nothing else in the argument needs it: the exponent step is
`tendstoUniformlyOn_natMul_sub`, which has no such hypothesis. -/
theorem tendstoUniformlyOn_edgeRatio {A Lg : ℂ → ℂ} {a' : ℂ}
    (hA : HasDerivAt A a' 0) (hA0 : A 0 ≠ 0) (hLg : HasDerivAt Lg Complex.I 0)
    {θ : ℕ → α → ℂ} {L : α → ℂ} {m M : ℝ} (hm : 0 < m)
    (hLlb : ∀ x ∈ s, m ≤ ‖L x‖) (hLub : ∀ x ∈ s, ‖L x‖ ≤ M)
    (hθ : TendstoUniformlyOn (fun (n : ℕ) x => (n : ℂ) * θ n x) L atTop s) :
    TendstoUniformlyOn
      (fun (n : ℕ) x =>
        divSine (edgeProfileFn A Lg n) (θ n x) / divSine (edgeProfileFn A Lg n) 0)
      (fun x => csinc (L x)) atTop s := by
  have hA0n : 0 < ‖A 0‖ := norm_pos_iff.mpr hA0
  have hθ0 : TendstoUniformlyOn θ (fun _ => (0 : ℂ)) atTop s :=
    tendstoUniformlyOn_of_natMul hLub hθ
  -- the reflected scaling
  have hθn : TendstoUniformlyOn (fun (n : ℕ) x => (n : ℂ) * (-θ n x)) (fun x => -L x)
      atTop s := by
    refine hθ.neg.congr (Filter.Eventually.of_forall fun n x hx => ?_)
    change -((n : ℂ) * θ n x) = (n : ℂ) * (-θ n x)
    ring
  have hθ0n : TendstoUniformlyOn (fun (n : ℕ) x => -θ n x) (fun _ => (0 : ℂ)) atTop s := by
    have h := hθ0.neg
    refine h.congr_right fun x _ => ?_
    simp
  have hLubn : ∀ x ∈ s, ‖-L x‖ ≤ M := fun x hx => by rw [norm_neg]; exact hLub x hx
  -- the two exponents and their exponentials
  have hE1 := tendstoUniformlyOn_natMul_sub hLg hLub hθ hθ0
  have hE2 := tendstoUniformlyOn_natMul_sub hLg hLubn hθn hθ0n
  have hexpbound : ∀ z : ℂ, ‖z‖ ≤ M → ‖Complex.exp z‖ ≤ Real.exp M := by
    intro z hz
    rw [Complex.norm_exp]
    exact Real.exp_le_exp.mpr (le_trans (le_trans (le_abs_self z.re)
      (Complex.abs_re_le_norm z)) hz)
  have hb1 : ∀ x ∈ s, ‖-(L x * Complex.I)‖ ≤ M := by
    intro x hx
    rw [norm_neg, norm_mul, Complex.norm_I, mul_one]
    exact hLub x hx
  have hb2 : ∀ x ∈ s, ‖-(-L x * Complex.I)‖ ≤ M := by
    intro x hx
    rw [norm_neg, norm_mul, Complex.norm_I, mul_one, norm_neg]
    exact hLub x hx
  have hexp1 : TendstoUniformlyOn
      (fun (n : ℕ) x => Complex.exp (-((n : ℂ) * (Lg (θ n x) - Lg 0))))
      (fun x => Complex.exp (-(L x * Complex.I))) atTop s :=
    tendstoUniformlyOn_comp Complex.continuous_exp hb1 hE1.neg
  have hexp2 : TendstoUniformlyOn
      (fun (n : ℕ) x => Complex.exp (-((n : ℂ) * (Lg (-θ n x) - Lg 0))))
      (fun x => Complex.exp (L x * Complex.I)) atTop s := by
    refine (tendstoUniformlyOn_comp Complex.continuous_exp hb2 hE2.neg).congr_right
      fun x _ => ?_
    ring
  -- the amplitudes
  have hAmp1 : TendstoUniformlyOn (fun (n : ℕ) x => A (θ n x)) (fun _ => A 0) atTop s :=
    tendstoUniformlyOn_comp_const hA.continuousAt hθ0
  have hAmp2 : TendstoUniformlyOn (fun (n : ℕ) x => A (-θ n x)) (fun _ => A 0) atTop s :=
    tendstoUniformlyOn_comp_const hA.continuousAt hθ0n
  -- the numerator
  have hT : TendstoUniformlyOn
      (fun (n : ℕ) x => A (θ n x) * Complex.exp (-((n : ℂ) * (Lg (θ n x) - Lg 0)))
        - A (-θ n x) * Complex.exp (-((n : ℂ) * (Lg (-θ n x) - Lg 0))))
      (fun x => A 0 * Complex.exp (-(L x * Complex.I))
        - A 0 * Complex.exp (L x * Complex.I)) atTop s :=
    (tendstoUniformlyOn_mul hAmp1 hexp1 (fun _ _ => le_rfl)
        (fun x hx => hexpbound _ (hb1 x hx))).sub
      (tendstoUniformlyOn_mul hAmp2 hexp2 (fun _ _ => le_rfl)
        (fun x hx => by
          refine hexpbound _ ?_
          rw [norm_mul, Complex.norm_I, mul_one]
          exact hLub x hx))
  -- the denominator
  have hD : TendstoUniformlyOn
      (fun (n : ℕ) x => 2 * (θ n x * a' - (n : ℂ) * θ n x * A 0 * Complex.I))
      (fun x => -2 * L x * A 0 * Complex.I) atTop s := by
    have p1 := tendstoUniformlyOn_const_mul a' hθ0
    have p2 := tendstoUniformlyOn_const_mul (A 0 * Complex.I) hθ
    have hsum := tendstoUniformlyOn_const_mul (2 : ℂ) (p1.sub p2)
    have h1 := hsum.congr (Filter.Eventually.of_forall fun n x (_ : x ∈ s) => by
      change 2 * (a' * θ n x - A 0 * Complex.I * ((n : ℂ) * θ n x))
        = 2 * (θ n x * a' - (n : ℂ) * θ n x * A 0 * Complex.I)
      ring)
    refine h1.congr_right fun x _ => ?_
    change 2 * (a' * 0 - A 0 * Complex.I * L x) = -2 * L x * A 0 * Complex.I
    ring
  -- the three bounds
  have hnormD : ∀ x, ‖-2 * L x * A 0 * Complex.I‖ = 2 * ‖L x‖ * ‖A 0‖ := by
    intro x
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, mul_one]
    norm_num
  have hTb : ∀ x ∈ s, ‖A 0 * Complex.exp (-(L x * Complex.I))
      - A 0 * Complex.exp (L x * Complex.I)‖ ≤ 2 * ‖A 0‖ * Real.exp M := by
    intro x hx
    have h1 : ‖A 0 * Complex.exp (-(L x * Complex.I))‖ ≤ ‖A 0‖ * Real.exp M := by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hexpbound _ (hb1 x hx)) (norm_nonneg _)
    have h2 : ‖A 0 * Complex.exp (L x * Complex.I)‖ ≤ ‖A 0‖ * Real.exp M := by
      rw [norm_mul]
      refine mul_le_mul_of_nonneg_left (hexpbound _ ?_) (norm_nonneg _)
      rw [norm_mul, Complex.norm_I, mul_one]
      exact hLub x hx
    calc ‖A 0 * Complex.exp (-(L x * Complex.I)) - A 0 * Complex.exp (L x * Complex.I)‖
        ≤ ‖A 0 * Complex.exp (-(L x * Complex.I))‖
          + ‖A 0 * Complex.exp (L x * Complex.I)‖ := norm_sub_le _ _
      _ ≤ 2 * ‖A 0‖ * Real.exp M := by linarith
  have hDb : ∀ x ∈ s, ‖-2 * L x * A 0 * Complex.I‖ ≤ 2 * M * ‖A 0‖ := by
    intro x hx
    rw [hnormD x]
    have := hLub x hx
    nlinarith [norm_nonneg (A 0)]
  have hDlb : ∀ x ∈ s, 2 * m * ‖A 0‖ ≤ ‖-2 * L x * A 0 * Complex.I‖ := by
    intro x hx
    rw [hnormD x]
    have := hLlb x hx
    nlinarith [norm_nonneg (A 0)]
  have hmpos : 0 < 2 * m * ‖A 0‖ := by positivity
  -- the quotient, and its limit
  have hquot := tendstoUniformlyOn_div hmpos hT hD hTb hDb hDlb
  have hlim : ∀ x ∈ s, (A 0 * Complex.exp (-(L x * Complex.I))
      - A 0 * Complex.exp (L x * Complex.I)) / (-2 * L x * A 0 * Complex.I)
      = csinc (L x) := by
    intro x hx
    have hLne : L x ≠ 0 := by
      intro h
      have := hLlb x hx
      rw [h, norm_zero] at this
      linarith
    exact divSineLimit_eq_csinc hA0 hLne
  have hquot2 := hquot.congr_right hlim
  -- back to the ratio, where the representation is valid
  have hθne : ∀ᶠ n : ℕ in atTop, ∀ x ∈ s, θ n x ≠ 0 := by
    rw [Metric.tendstoUniformlyOn_iff] at hθ
    filter_upwards [hθ (m / 2) (by positivity)] with n hn x hx h
    have hd : dist (L x) ((n : ℂ) * θ n x) < m / 2 := hn x hx
    rw [h, mul_zero, dist_zero_right] at hd
    linarith [hLlb x hx]
  have hfacne : ∀ᶠ n : ℕ in atTop, a' - (n : ℂ) * A 0 * Complex.I ≠ 0 := by
    obtain ⟨N, hN⟩ := exists_nat_gt (‖a'‖ / ‖A 0‖)
    rw [div_lt_iff₀ hA0n] at hN
    filter_upwards [eventually_ge_atTop N] with n hn h
    have heq : a' = (n : ℂ) * A 0 * Complex.I := by linear_combination h
    have hnorm : ‖a'‖ = (n : ℝ) * ‖A 0‖ := by
      rw [heq, norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_natCast]
    have hnN : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    nlinarith
  refine hquot2.congr ?_
  filter_upwards [hθne, hfacne] with n hne hfac x hx
  exact (edgeRatio_eq_div hA hLg n (hne x hx) hfac).symm

/-! ## `hunif`, in the shape `SincEdge` and `ZeroCounting` consume -/

/-- A real family converges uniformly iff its complexification does. -/
theorem tendstoUniformlyOn_ofReal {F : ι → α → ℝ} {G : α → ℝ}
    (h : TendstoUniformlyOn (fun n x => ((F n x : ℝ) : ℂ)) (fun x => ((G x : ℝ) : ℂ)) l s) :
    TendstoUniformlyOn F G l s := by
  rw [Metric.tendstoUniformlyOn_iff] at h ⊢
  intro ε hε
  filter_upwards [h ε hε] with n hn x hx
  have h2 := hn x hx
  rwa [dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
    ← Real.dist_eq] at h2

/-- `edgeArg` is monotone in the microscopic parameter, and positive above the origin. -/
theorem edgeArg_le_edgeArg {C : ℝ} (hC : 0 < C) {x y : ℝ} (hxy : x ≤ y) :
    edgeArg C x ≤ edgeArg C y := by
  unfold edgeArg
  exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by gcongr)) Real.pi_pos.le

theorem edgeArg_pos {C : ℝ} (hC : 0 < C) {x : ℝ} (hx : 0 < x) : 0 < edgeArg C x :=
  mul_pos Real.pi_pos (Real.sqrt_pos.mpr (div_pos hx hC))

/-- **`hunif`.**  The edge ratio, taken along an edge scaling that converges uniformly to
`π√(λ/𝒞)` on `[a,b]` with `0 < a` and real-valued there, converges uniformly to
`edgeProfile 𝒞`.  That is exactly the hypothesis `SincEdge.eventually_exists_root_near_lattice`
and `ZeroCounting` take.

Two hypotheses are carried rather than derived, and both are statements about the paper's
own `𝒟_{n,k}` that this development does not supply:

* `hθ`, that the edge scaling's rescaling converges to `π√(λ/𝒞)` **uniformly** on the
  interval.  `TwoCluster.tendsto_nat_sq_mul_edgeParam` is the pointwise form, from
  `eq:edge-morse`; the uniform form is an equicontinuity statement about `edgeParam` on a
  compact `λ`-interval, not proved here.
* `hreal`, that the ratio is real on the interval.  For the paper's `𝒟_{n,k}` this is
  conjugation symmetry of the selected packet — `𝔯_-(θ) = conj 𝔯_+(θ)` and
  `𝒜_- = conj 𝒜_+` for real `p` — which `prop:two-cluster` states and this development does
  not formalize. -/
theorem tendstoUniformlyOn_edgeProfile {A Lg : ℂ → ℂ} {a' : ℂ}
    (hA : HasDerivAt A a' 0) (hA0 : A 0 ≠ 0) (hLg : HasDerivAt Lg Complex.I 0)
    {F : ℕ → ℝ → ℝ} {θ : ℕ → ℝ → ℂ} {C a b : ℝ} (hC : 0 < C) (ha : 0 < a)
    (hθ : TendstoUniformlyOn (fun (n : ℕ) x => (n : ℂ) * θ n x)
      (fun x => ((edgeArg C x : ℝ) : ℂ)) atTop (Icc a b))
    (hreal : ∀ (n : ℕ), ∀ x ∈ Icc a b,
      divSine (edgeProfileFn A Lg n) (θ n x) / divSine (edgeProfileFn A Lg n) 0
        = ((F n x : ℝ) : ℂ)) :
    TendstoUniformlyOn F (edgeProfile C) atTop (Icc a b) := by
  have hmpos : 0 < edgeArg C a := edgeArg_pos hC ha
  have hlb : ∀ x ∈ Icc a b, edgeArg C a ≤ ‖((edgeArg C x : ℝ) : ℂ)‖ := by
    intro x hx
    rw [Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (edgeArg_pos hC (lt_of_lt_of_le ha hx.1))]
    exact edgeArg_le_edgeArg hC hx.1
  have hub : ∀ x ∈ Icc a b, ‖((edgeArg C x : ℝ) : ℂ)‖ ≤ edgeArg C b := by
    intro x hx
    rw [Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (edgeArg_pos hC (lt_of_lt_of_le ha hx.1))]
    exact edgeArg_le_edgeArg hC hx.2
  have h := tendstoUniformlyOn_edgeRatio hA hA0 hLg hmpos hlb hub hθ
  -- rewrite the family as a complexified real family and the limit as `edgeProfile`
  have h1 := h.congr (Filter.Eventually.of_forall fun n x hx => hreal n x hx)
  have h2 : TendstoUniformlyOn (fun (n : ℕ) x => ((F n x : ℝ) : ℂ))
      (fun x => ((edgeProfile C x : ℝ) : ℂ)) atTop (Icc a b) := by
    refine h1.congr_right fun x _ => ?_
    simp only [edgeProfile]
    rw [csinc_ofReal]
  exact tendstoUniformlyOn_ofReal h2

/-! ## `hunif'`: uniform convergence of the derivatives -/

/-- **`hunif'`.**  If a real family is the restriction to `ℝ` of a family holomorphic on an
open `U ⊆ ℂ` containing the compact `K`, and the complex family converges locally uniformly
on `U`, then the real derivatives converge uniformly on `K`.

The upgrade is Mathlib's `TendstoLocallyUniformlyOn.deriv`, which is the Cauchy estimate
(`Complex.cderiv`, `norm_cderiv_sub_lt`) and needs no normal-families theorem.  What is
added here is the descent to the real axis, through `HasDerivAt.real_of_complex` and
`|w.re| ≤ ‖w‖`.

The hypothesis that genuinely costs something is `hloc`: locally uniform convergence on a
complex **neighborhood** of `K`, which is strictly stronger than uniform convergence on `K`
itself.  For the edge ratio it is available from `tendstoUniformlyOn_edgeRatio`, whose
domain `s` is an arbitrary set in an arbitrary type — instantiate it at a complex
neighborhood of the `λ`-interval, where `π√(λ/𝒞)` is still bounded above and away from
zero. -/
theorem tendstoUniformlyOn_deriv_ofComplex
    {F : ℕ → ℝ → ℝ} {𝔽 : ℕ → ℂ → ℂ} {𝔤 : ℂ → ℂ} {U : Set ℂ} {K : Set ℝ}
    (hU : IsOpen U) (hK : IsCompact K) (hKU : (fun x : ℝ => (x : ℂ)) '' K ⊆ U)
    (hF : ∀ n, DifferentiableOn ℂ (𝔽 n) U)
    (hFr : ∀ (n : ℕ) (x : ℝ), F n x = (𝔽 n (x : ℂ)).re)
    (hloc : TendstoLocallyUniformlyOn 𝔽 𝔤 atTop U) :
    TendstoUniformlyOn (fun n => deriv (F n)) (fun x : ℝ => (deriv 𝔤 (x : ℂ)).re)
      atTop K := by
  -- the Cauchy-estimate upgrade, restricted to the compact image of `K`
  have hd : TendstoLocallyUniformlyOn (deriv ∘ 𝔽) (deriv 𝔤) atTop U :=
    hloc.deriv (Filter.Eventually.of_forall hF) hU
  have hcpt : IsCompact ((fun x : ℝ => (x : ℂ)) '' K) :=
    hK.image Complex.continuous_ofReal
  have hres : TendstoUniformlyOn (deriv ∘ 𝔽) (deriv 𝔤) atTop ((fun x : ℝ => (x : ℂ)) '' K) :=
    (tendstoLocallyUniformlyOn_iff_forall_isCompact hU).mp hd _ hKU hcpt
  -- the real derivative is the real part of the complex one
  have hreal : ∀ (n : ℕ), ∀ x ∈ K, deriv (F n) x = (deriv (𝔽 n) (x : ℂ)).re := by
    intro n x hx
    have hmem : ((x : ℝ) : ℂ) ∈ U := hKU ⟨x, hx, rfl⟩
    have hdiff : DifferentiableAt ℂ (𝔽 n) ((x : ℝ) : ℂ) :=
      ((hF n).differentiableAt (hU.mem_nhds hmem))
    have hhas : HasDerivAt (fun y : ℝ => (𝔽 n (y : ℂ)).re)
        (deriv (𝔽 n) ((x : ℝ) : ℂ)).re x := hdiff.hasDerivAt.real_of_complex
    have hfun : F n = fun y : ℝ => (𝔽 n (y : ℂ)).re := funext (hFr n)
    rw [hfun, hhas.deriv]
  -- transfer the estimate, `|w.re| ≤ ‖w‖`
  rw [Metric.tendstoUniformlyOn_iff] at hres ⊢
  intro ε hε
  filter_upwards [hres ε hε] with n hn x hx
  have h := hn ((x : ℝ) : ℂ) ⟨x, hx, rfl⟩
  rw [hreal n x hx, Real.dist_eq, ← Complex.sub_re]
  rw [Function.comp_apply, dist_eq_norm] at h
  exact lt_of_le_of_lt (Complex.abs_re_le_norm _) h

/-! ## `hreal`: the edge ratio is real on the band side

`prop:two-cluster` states the conjugation symmetry `𝔯_-(θ) = conj 𝔯_+(θ)` and
`𝒜_- = conj 𝒜_+` for real `p`, and `lem:edge-normal-form` records it as
`A(-θ) = conj A(θ)`.  In the `edgeProfileFn` variables the symmetry is Schwarz reflection of
the two analytic data `A` and `Lg`, and from it the ratio is real with no further input. -/

/-- Schwarz reflection of the edge data.  At real `z` this is the paper's
`A(-θ) = conj A(θ)`; for an analytic `A` the two are equivalent by the identity theorem, and
the reflected form is what differentiating needs. -/
def EdgeReflective (g : ℂ → ℂ) : Prop :=
  ∀ z : ℂ, g (-z) = starRingEnd ℂ (g (starRingEnd ℂ z))

theorem EdgeReflective.ofReal {g : ℂ → ℂ} (h : EdgeReflective g) (x : ℝ) :
    g (-(x : ℂ)) = starRingEnd ℂ (g (x : ℂ)) := by
  have := h ((x : ℝ) : ℂ)
  rwa [Complex.conj_ofReal] at this

/-- The profile of `eq:edge-analytic` inherits the reflection from `A` and `Lg`. -/
theorem edgeProfileFn_reflective {A Lg : ℂ → ℂ} (hA : EdgeReflective A)
    (hL : EdgeReflective Lg) (n : ℕ) : EdgeReflective (edgeProfileFn A Lg n) := by
  intro z
  simp only [edgeProfileFn, hA z, hL z]
  rw [map_mul, ← Complex.exp_conj]
  congr 2
  simp

/-- The on-the-nose reflections give the profile's reflection, hence the results below.  This is
the form that fails at the lower edge, where `𝔯_+(0) < 0` and no branch of the logarithm reflects
exactly; `EdgeBranch.edgeProfileFn_reflective_of_periodic` is the version that survives. -/
theorem edgeReflective_edgeProfileFn {A Lg : ℂ → ℂ} (hA : EdgeReflective A)
    (hL : EdgeReflective Lg) (n : ℕ) : EdgeReflective (edgeProfileFn A Lg n) :=
  edgeProfileFn_reflective hA hL n

/-- **The divided sine is real at real `θ`.**  The numerator `Φ(θ) - Φ(-θ)` is
`2i·Im Φ(θ)`, purely imaginary, and dividing by `iθ` returns it to `ℝ`; at `θ = 0` the value
is `-2i Φ'(0)` with `Φ'(0)` purely imaginary. -/
theorem divSine_conj_eq {A Lg : ℂ → ℂ} {a' l' : ℂ} (hA' : HasDerivAt A a' 0)
    (hLg' : HasDerivAt Lg l' 0) {n : ℕ} (hrefl' : EdgeReflective (edgeProfileFn A Lg n))
    (x : ℝ) :
    starRingEnd ℂ (divSine (edgeProfileFn A Lg n) (x : ℂ))
      = divSine (edgeProfileFn A Lg n) (x : ℂ) := by
  set Φ := edgeProfileFn A Lg n with hΦ
  have hrefl : ∀ y : ℝ, Φ (-(y : ℂ)) = starRingEnd ℂ (Φ (y : ℂ)) := hrefl'.ofReal
  rcases eq_or_ne (x : ℂ) 0 with hx | hx
  · -- at the edge: `Φ'(0)` is purely imaginary
    have hd : HasDerivAt Φ (Complex.exp (-((n : ℂ) * Lg 0)) * (a' - (n : ℂ) * A 0 * l')) 0 :=
      hasDerivAt_edgeProfileFn hA' hLg' n
    set d := deriv Φ 0 with hdd
    have hdv : HasDerivAt Φ d 0 := by rw [hdd, hd.deriv]; exact hd
    have hg : HasDerivAt (fun y : ℝ => Φ ((y : ℝ) : ℂ)) d 0 := by
      have h := hdv
      have h0 : HasDerivAt Φ d (((0 : ℝ) : ℂ)) := by simpa using h
      exact h0.comp_ofReal
    have hnegC : HasDerivAt (fun z : ℂ => Φ (-z)) (-d) 0 := by
      have hdv0 : HasDerivAt Φ d (-(0 : ℂ)) := by rw [neg_zero]; exact hdv
      refine (hdv0.comp 0 ((hasDerivAt_id' (x := (0 : ℂ))).neg)).congr_deriv ?_
      ring
    have hneg : HasDerivAt (fun y : ℝ => Φ (-((y : ℝ) : ℂ))) (-d) 0 := by
      have h0 : HasDerivAt (fun z : ℂ => Φ (-z)) (-d) (((0 : ℝ) : ℂ)) := by simpa using hnegC
      exact h0.comp_ofReal
    have hconj : HasDerivAt (fun y : ℝ => starRingEnd ℂ (Φ ((y : ℝ) : ℂ)))
        (starRingEnd ℂ d) 0 := by
      have h := (Complex.conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hg
      simpa [Function.comp_def] using h
    have hfun : (fun y : ℝ => Φ (-((y : ℝ) : ℂ)))
        = fun y : ℝ => starRingEnd ℂ (Φ ((y : ℝ) : ℂ)) := funext hrefl
    have himag : -d = starRingEnd ℂ d := (hfun ▸ hneg).unique hconj
    rw [hx, divSine_zero, map_mul, map_mul, Complex.conj_I, ← himag]
    simp only [map_ofNat, map_neg]
    ring
  · rw [divSine_of_ne_zero hx, map_div₀, map_sub, map_mul,
      Complex.conj_I, Complex.conj_ofReal]
    have h1 : starRingEnd ℂ (Φ (x : ℂ)) = Φ (-(x : ℂ)) := (hrefl x).symm
    have h2 : starRingEnd ℂ (Φ (-(x : ℂ))) = Φ (x : ℂ) := by
      rw [hrefl x, Complex.conj_conj]
    rw [h1, h2]
    field_simp
    ring

/-- **`hreal`.**  Under the conjugation symmetry of `prop:two-cluster`, the edge ratio is
real at every real `θ`, so it is the complexification of a real family — which is the form
`tendstoUniformlyOn_edgeProfile` consumes. -/
theorem edgeRatio_ofReal {A Lg : ℂ → ℂ} {a' l' : ℂ} (hA' : HasDerivAt A a' 0)
    (hLg' : HasDerivAt Lg l' 0) {n : ℕ} (hrefl' : EdgeReflective (edgeProfileFn A Lg n))
    (x : ℝ) :
    divSine (edgeProfileFn A Lg n) (x : ℂ) / divSine (edgeProfileFn A Lg n) 0
      = (((divSine (edgeProfileFn A Lg n) (x : ℂ)
            / divSine (edgeProfileFn A Lg n) 0).re : ℝ) : ℂ) := by
  have hnum := divSine_conj_eq hA' hLg' hrefl' x
  have hden := divSine_conj_eq hA' hLg' hrefl' 0
  rw [Complex.ofReal_zero] at hden
  have hconj : starRingEnd ℂ (divSine (edgeProfileFn A Lg n) (x : ℂ)
      / divSine (edgeProfileFn A Lg n) 0)
      = divSine (edgeProfileFn A Lg n) (x : ℂ) / divSine (edgeProfileFn A Lg n) 0 := by
    rw [map_div₀, hnum, hden]
  exact (Complex.conj_eq_iff_re.mp hconj).symm

/-! ## `hθ`: the edge scaling, uniformly

Scoping first, because the shape of the argument decides the work.  `hθ` is **not** an
equicontinuity statement and needs no Arzelà–Ascoli and no mean-value criterion.  In the
Morse coordinate `eq:edge-morse` is an *identity* (`TwoCluster.edgeParam_level`), so the
edge scaling is available in closed form:

* `edgeParam_sq_mul` — `u²·κ p_* P = P - p_*` exactly, so with `P = p_* - λ/n²` the
  rescaling is `(n u_n(λ))² = -λ/(κ p_*(p_* - λ/n²))`.  The right-hand
  side converges uniformly on a compact `λ`-interval by inspection, being a quotient of
  polynomials in `λ` and `1/n²` with denominator bounded away from zero.
* `tendstoUniformlyOn_of_sq` — the square root, on a branch.  This is the only genuinely new
  ingredient: `w_n² → W²` uniformly does not give `w_n → W` without a branch condition,
  and `‖w_n - W‖ ≤ ‖w_n + W‖` is that condition (for the edge, the choice of `t_+` in the
  closed upper half-plane).
* `tendstoUniformlyOn_natMul_edgeTheta` — from `n u_n → σ` uniformly to
  `n θ(u_n) → σ·θ'(0)` uniformly.  `TwoCluster.edgeTheta_zero` makes `θ(0) = 0`, so this is
  `tendstoUniformlyOn_natMul_sub` with nothing left over — and, as there, it carries no
  lower bound on `σ`. -/

/-- **Uniform square roots, on a branch.**  `w_n² → W²` uniformly, `‖W‖ ≥ m > 0`, and `w_n`
on the same branch as `W`, give `w_n → W` uniformly.  The branch hypothesis is what the
two-valued square root costs and cannot be dropped: `w_n = -W` satisfies every other
hypothesis. -/
theorem tendstoUniformlyOn_of_sq {w : ι → α → ℂ} {W : α → ℂ} {m : ℝ} (hm : 0 < m)
    (hlb : ∀ x ∈ s, m ≤ ‖W x‖)
    (hbranch : ∀ (n : ι), ∀ x ∈ s, ‖w n x - W x‖ ≤ ‖w n x + W x‖)
    (hsq : TendstoUniformlyOn (fun n x => w n x ^ 2) (fun x => W x ^ 2) l s) :
    TendstoUniformlyOn w W l s := by
  rw [Metric.tendstoUniformlyOn_iff] at hsq ⊢
  intro ε hε
  filter_upwards [hsq (ε * m) (by positivity)] with n hn x hx
  have hd : ‖W x ^ 2 - w n x ^ 2‖ < ε * m := by rw [← dist_eq_norm]; exact hn x hx
  -- `‖W + w‖ ≥ ‖W‖`, from `2W = (W + w) + (W - w)` and the branch condition
  have hb : ‖W x - w n x‖ ≤ ‖W x + w n x‖ := by
    have h1 := hbranch n x hx
    rw [norm_sub_rev (w n x) (W x)] at h1
    rwa [add_comm (W x) (w n x)]
  have hlow : m ≤ ‖W x + w n x‖ := by
    have hsum : ‖(2 : ℂ) * W x‖ ≤ ‖W x + w n x‖ + ‖W x - w n x‖ := by
      have he : (2 : ℂ) * W x = (W x + w n x) + (W x - w n x) := by ring
      rw [he]; exact norm_add_le _ _
    have h2 : ‖(2 : ℂ) * W x‖ = 2 * ‖W x‖ := by
      rw [norm_mul]; norm_num
    have := hlb x hx
    rw [h2] at hsum
    linarith
  -- factor the difference of squares
  have hfac : ‖W x ^ 2 - w n x ^ 2‖ = ‖W x - w n x‖ * ‖W x + w n x‖ := by
    rw [← norm_mul]
    congr 1
    ring
  rw [dist_eq_norm]
  by_contra hcon
  push Not at hcon
  have : ε * m ≤ ‖W x - w n x‖ * ‖W x + w n x‖ := by
    have h1 : ε ≤ ‖W x - w n x‖ := hcon
    nlinarith [norm_nonneg (W x - w n x)]
  rw [← hfac] at this
  linarith

/-- **`eq:edge-morse` cleared of denominators.**  If the parameter reached from the Morse
coordinate `u` is `P`, then `u²·κ p_* P = P - p_*`, exactly.  With `P = p_* - λ/n²` the
right-hand side is `-λ/n²`, so `(nu)² = -λ/(κ p_* P)` — the closed form the edge scaling
needs, with no expansion anywhere. -/
theorem edgeParam_sq_mul {pc κ P u : ℂ} (hpc : pc ≠ 0) (hP : P ≠ 0)
    (hu : edgeParam pc κ u = P) : u ^ 2 * (κ * pc * P) = P - pc := by
  rw [edgeParam] at hu
  have hne : pc⁻¹ - κ * u ^ 2 ≠ 0 := by
    intro h
    rw [h, inv_zero] at hu
    exact hP hu.symm
  have h2 : pc⁻¹ - κ * u ^ 2 = P⁻¹ := by rw [← hu, inv_inv]
  field_simp at h2
  linear_combination -h2

/-- **From the Morse coordinate to the uniformizer.**  `n θ(u_n) → σ·θ'(0)` uniformly.
`TwoCluster.edgeTheta_zero` gives `θ(0) = 0`, so this is `tendstoUniformlyOn_natMul_sub`
with the subtraction vacuous — and it carries no lower bound on `σ`. -/
theorem tendstoUniformlyOn_natMul_edgeTheta {Lg : ℂ → ℂ} {l' : ℂ}
    (hLg : HasDerivAt Lg l' 0) {u : ℕ → α → ℂ} {σ : α → ℂ} {M : ℝ}
    (hσb : ∀ x ∈ s, ‖σ x‖ ≤ M)
    (hu : TendstoUniformlyOn (fun (n : ℕ) x => (n : ℂ) * u n x) σ atTop s)
    (hu0 : TendstoUniformlyOn u (fun _ => (0 : ℂ)) atTop s) :
    TendstoUniformlyOn (fun (n : ℕ) x => (n : ℂ) * edgeTheta Lg (u n x))
      (fun x => σ x * (l' / Complex.I)) atTop s := by
  have h := tendstoUniformlyOn_natMul_sub (hasDerivAt_edgeTheta hLg) hσb hu hu0
  refine h.congr (Filter.Eventually.of_forall fun n x _ => ?_)
  change (n : ℂ) * (edgeTheta Lg (u n x) - edgeTheta Lg 0) = (n : ℂ) * edgeTheta Lg (u n x)
  rw [edgeTheta_zero, sub_zero]

/-! ### The assembly

Three steps, in the order the closed form dictates: the rescaled square converges by
`tendstoUniformlyOn_div`, the square root is taken on the paper's branch, and the
uniformizer follows with the constant identified through `eq:Cpm`. -/

/-- The rescaled Morse coordinate, in closed form: `(nu)² = -λ/(κ p_*(p_* - λ/n²))`. -/
theorem natMul_edgeParam_sq {pc κ : ℂ} (hpc : pc ≠ 0) (hκ : κ ≠ 0) {n : ℕ} (hn : (n : ℂ) ≠ 0)
    {u lam : ℂ} (hP : pc - lam / (n : ℂ) ^ 2 ≠ 0)
    (hu : edgeParam pc κ u = pc - lam / (n : ℂ) ^ 2) :
    ((n : ℂ) * u) ^ 2 = -lam / (κ * pc * (pc - lam / (n : ℂ) ^ 2)) := by
  have h := edgeParam_sq_mul hpc hP hu
  have hsub : pc - lam / (n : ℂ) ^ 2 - pc = -lam / (n : ℂ) ^ 2 := by ring
  rw [hsub] at h
  rw [eq_div_iff (mul_ne_zero (mul_ne_zero hκ hpc) hP)]
  have hn2 : ((n : ℂ)) ^ 2 ≠ 0 := pow_ne_zero _ hn
  field_simp at h ⊢
  linear_combination h

/-- **Step 1.**  The rescaled square converges uniformly.  Numerator `-λ` is constant in `n`
and bounded; denominator `κp_*(p_* - λ/n²)` converges uniformly to `κp_*²`, which is a
nonzero constant, so `tendstoUniformlyOn_div` applies with no further input. -/
theorem tendstoUniformlyOn_natMul_sq {pc κ : ℂ} (hpc : pc ≠ 0) (hκ : κ ≠ 0)
    {v : ℕ → α → ℂ} {lam : α → ℂ} {B : ℝ} (hlamb : ∀ x ∈ s, ‖lam x‖ ≤ B)
    (hv : ∀ᶠ (n : ℕ) in atTop, ∀ x ∈ s,
      v n x = -lam x / (κ * pc * (pc - lam x / (n : ℂ) ^ 2))) :
    TendstoUniformlyOn v (fun x => -lam x / (κ * pc * pc)) atTop s := by
  set B' : ℝ := max B 0 with hB'
  have hB0 : (0 : ℝ) ≤ B' := le_max_right _ _
  have hlamb' : ∀ x ∈ s, ‖lam x‖ ≤ B' := fun x hx => (hlamb x hx).trans (le_max_left _ _)
  have hcne : κ * pc * pc ≠ 0 := mul_ne_zero (mul_ne_zero hκ hpc) hpc
  -- numerator: constant in `n`
  have hnum : TendstoUniformlyOn (fun (_ : ℕ) x => -lam x) (fun x => -lam x) atTop s := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards with n x hx
    simpa using hε
  -- denominator: `κ p_* λ / n²` is uniformly small
  have hden : TendstoUniformlyOn (fun (n : ℕ) x => κ * pc * (pc - lam x / (n : ℂ) ^ 2))
      (fun x => κ * pc * pc) atTop s := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    set K : ℝ := ‖κ * pc‖ * B' + 1 with hK
    have hKpos : 0 < K := by positivity
    obtain ⟨N, hN⟩ := exists_nat_gt (K / ε)
    rw [div_lt_iff₀ hε] at hN
    filter_upwards [eventually_ge_atTop (max N 1)] with n hn x hx
    have hn1 : (1 : ℕ) ≤ n := le_trans (le_max_right N 1) hn
    have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
    have hn1R : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
    have hnN : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_trans (le_max_left N 1) hn
    have hnC : ((n : ℂ)) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [dist_eq_norm]
    have hdiffeq : κ * pc * pc - κ * pc * (pc - lam x / (n : ℂ) ^ 2)
        = κ * pc * lam x / (n : ℂ) ^ 2 := by field_simp; ring
    rw [hdiffeq, norm_div, norm_pow, Complex.norm_natCast, norm_mul]
    have hb : ‖κ * pc‖ * ‖lam x‖ ≤ K := by
      have h1 : ‖lam x‖ ≤ B' := hlamb' x hx
      have h2 : (0 : ℝ) ≤ ‖κ * pc‖ := norm_nonneg _
      nlinarith [norm_nonneg (lam x)]
    have hnn : (n : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
    calc ‖κ * pc‖ * ‖lam x‖ / (n : ℝ) ^ 2 ≤ K / (n : ℝ) ^ 2 := by gcongr
      _ ≤ K / (n : ℝ) := by
          refine div_le_div_of_nonneg_left hKpos.le hnR hnn
      _ < ε := by rw [div_lt_iff₀ hnR]; nlinarith
  have hdiv := tendstoUniformlyOn_div (m := ‖κ * pc * pc‖) (norm_pos_iff.mpr hcne)
    hnum hden (fun x hx => by rw [norm_neg]; exact hlamb' x hx)
    (fun _ _ => le_rfl) (fun _ _ => le_rfl)
  refine hdiv.congr ?_
  filter_upwards [hv] with n hn x hx
  exact (hn x hx).symm

/-- **The branch, algebraically.**  `w² = v²` with `v ≠ 0` leaves `w = ±v`, and the branch
condition `‖w - v‖ ≤ ‖w + v‖` excludes `w = -v`, where it would read `2‖v‖ ≤ 0`. -/
theorem eq_of_sq_eq_of_branch {w v : ℂ} (hv : v ≠ 0) (hsq : w ^ 2 = v ^ 2)
    (hbr : ‖w - v‖ ≤ ‖w + v‖) : w = v := by
  have hfac : (w - v) * (w + v) = 0 := by linear_combination hsq
  rcases mul_eq_zero.mp hfac with h | h
  · linear_combination h
  · exfalso
    have hw : w = -v := by linear_combination h
    rw [hw] at hbr
    have h1 : ‖(-v) + v‖ = 0 := by simp
    have h2 : ‖(-v) - v‖ = 2 * ‖v‖ := by
      rw [show (-v) - v = (-2 : ℂ) * v by ring, norm_mul]
      norm_num
    rw [h1, h2] at hbr
    have := norm_pos_iff.mpr hv
    linarith

/-- **Step 2.**  The edge scaling itself: `n u_n → σ` uniformly, `σ` a branch of the square
root of `-λ/(κp_*²)`.  The branch condition is carried, not derived — `w_n = -σ` satisfies
every other hypothesis — and it is the paper's choice of `t_+` in the closed upper
half-plane. -/
theorem tendstoUniformlyOn_edgeScaling {pc κ : ℂ} (hpc : pc ≠ 0) (hκ : κ ≠ 0)
    {u : ℕ → α → ℂ} {lam σ : α → ℂ} {B m : ℝ} (hm : 0 < m)
    (hlamb : ∀ x ∈ s, ‖lam x‖ ≤ B) (hσlb : ∀ x ∈ s, m ≤ ‖σ x‖)
    (hσsq : ∀ x ∈ s, σ x ^ 2 = -lam x / (κ * pc * pc))
    (hbranch : ∀ (n : ℕ), ∀ x ∈ s, ‖(n : ℂ) * u n x - σ x‖ ≤ ‖(n : ℂ) * u n x + σ x‖)
    (hu : ∀ᶠ (n : ℕ) in atTop, ∀ x ∈ s, edgeParam pc κ (u n x) = pc - lam x / (n : ℂ) ^ 2)
    (hP : ∀ᶠ (n : ℕ) in atTop, ∀ x ∈ s, pc - lam x / (n : ℂ) ^ 2 ≠ 0) :
    TendstoUniformlyOn (fun (n : ℕ) x => (n : ℂ) * u n x) σ atTop s := by
  refine tendstoUniformlyOn_of_sq hm hσlb hbranch ?_
  have hsq : TendstoUniformlyOn (fun (n : ℕ) x => ((n : ℂ) * u n x) ^ 2)
      (fun x => -lam x / (κ * pc * pc)) atTop s := by
    refine tendstoUniformlyOn_natMul_sq hpc hκ hlamb ?_
    filter_upwards [hu, hP, eventually_ne_atTop 0] with n hun hPn hn0 x hx
    exact natMul_edgeParam_sq hpc hκ (Nat.cast_ne_zero.mpr hn0) (hPn x hx) (hun x hx)
  exact hsq.congr_right fun x hx => (hσsq x hx).symm

/-- **Step 3, the constants.**  `(σ·l'/i)² = (π√(λ/𝒞))²` from `σ² = -λ/(κp_*²)` and the
scalar identity `𝒞 l'² = π²κp_*²`, which is `eq:Cpm` (`scaleConst_div_pi_sq`) together with
`l' = ψ'(0)/τ` (`EdgeUniformizer.branchDeriv_eq`). -/
theorem edgeScalingLimit_sq {pc κ l' σ : ℂ} {C x : ℝ} (hC : 0 < C) (hx : 0 ≤ x)
    (hpc : pc ≠ 0) (hκ : κ ≠ 0)
    (hσsq : σ ^ 2 = -((x : ℝ) : ℂ) / (κ * pc * pc))
    (hconst : ((C : ℝ) : ℂ) * l' ^ 2 = ((Real.pi : ℝ) : ℂ) ^ 2 * κ * pc ^ 2) :
    (σ * (l' / Complex.I)) ^ 2 = (((edgeArg C x : ℝ)) : ℂ) ^ 2 := by
  have hCne : ((C : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hC.ne'
  have hedge : ((edgeArg C x : ℝ) : ℂ) ^ 2
      = ((Real.pi : ℝ) : ℂ) ^ 2 * ((x : ℝ) : ℂ) / ((C : ℝ) : ℂ) := by
    rw [← Complex.ofReal_pow, edgeArg, mul_pow, Real.sq_sqrt (by positivity)]
    push_cast
    field_simp
  rw [hedge]
  have hI : Complex.I ^ 2 = -1 := Complex.I_sq
  have hlhs : (σ * (l' / Complex.I)) ^ 2 = σ ^ 2 * l' ^ 2 / Complex.I ^ 2 := by
    field_simp
  rw [hlhs, hI, hσsq]
  field_simp
  linear_combination ((x : ℝ) : ℂ) * hconst

/-- **`hθ`.**  The edge uniformizer, rescaled, converges to `π√(λ/𝒞)` uniformly on a
compact `λ`-interval with `0 < a`.  This is the hypothesis
`tendstoUniformlyOn_edgeProfile` carries.

The parametrization is the **upper** edge's, `p = p_* - λ/n²`, where `eq:Cpm` has
`f''(τ_+) > 0`, so `κ = f''/2 > 0` and `𝒞 = π²κp_*²τ² > 0`; then `σ² = -λ/(κp_*²) < 0`,
`σ` is imaginary and `σ·l'/i` is real, which is what makes `θ` real on the band side.  The
**lower** edge runs `p = p_* + λ/n²` with `f''(τ_-) < 0`, and in these variables it is the
same statement with `κ` replaced by `-κ`: `σ² = λ/(κp_*²) = -λ/((-κ)p_*²)`, and the explicit
minus of `eq:Cpm` makes `𝒞 = -π²κp_*²τ² > 0`.  Mixing the two — a lower-edge `κ` with the
upper-edge parametrization — is inconsistent and fails the square identity. -/
theorem tendstoUniformlyOn_edgeTheta_edgeArg {Lg : ℂ → ℂ} {l' : ℂ}
    (hLg : HasDerivAt Lg l' 0) {pc κ : ℂ} (hpc : pc ≠ 0) (hκ : κ ≠ 0)
    {u : ℕ → ℝ → ℂ} {σ : ℝ → ℂ} {C a b M : ℝ} (hC : 0 < C) (ha : 0 < a)
    (hσub : ∀ x ∈ Icc a b, ‖σ x‖ ≤ M)
    (hσsq : ∀ x ∈ Icc a b, σ x ^ 2 = -((x : ℝ) : ℂ) / (κ * pc * pc))
    (hconst : ((C : ℝ) : ℂ) * l' ^ 2 = ((Real.pi : ℝ) : ℂ) ^ 2 * κ * pc ^ 2)
    (hbr : ∀ x ∈ Icc a b, ‖σ x * (l' / Complex.I) - ((edgeArg C x : ℝ) : ℂ)‖
      ≤ ‖σ x * (l' / Complex.I) + ((edgeArg C x : ℝ) : ℂ)‖)
    (hu : TendstoUniformlyOn (fun (n : ℕ) x => (n : ℂ) * u n x) σ atTop (Icc a b))
    (hu0 : TendstoUniformlyOn u (fun _ => (0 : ℂ)) atTop (Icc a b)) :
    TendstoUniformlyOn (fun (n : ℕ) x => (n : ℂ) * edgeTheta Lg (u n x))
      (fun x => ((edgeArg C x : ℝ) : ℂ)) atTop (Icc a b) := by
  refine (tendstoUniformlyOn_natMul_edgeTheta hLg hσub hu hu0).congr_right fun x hx => ?_
  have hxpos : 0 < x := lt_of_lt_of_le ha hx.1
  have hne : ((edgeArg C x : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (edgeArg_pos hC hxpos).ne'
  exact eq_of_sq_eq_of_branch hne
    (edgeScalingLimit_sq hC hxpos.le hpc hκ (hσsq x hx) hconst) (hbr x hx)

/-- The scalar identity `hconst` asks for, discharged from `eq:Cpm` and the normalization
`ψ'(0) = 1`: with `𝒞 = scaleConst p_* τ f''(τ)`, `κ = kappa f''(τ)` and `l' = 1/τ`,
`𝒞 l'² = π² κ p_*²`.  This is the upper-edge instance, where `f''(τ_+) > 0` makes both `κ`
and `𝒞` positive; the lower edge substitutes `-f''(τ_-)` for `f''(τ)` in both, which is
`eq:Cpm`'s explicit minus. -/
theorem edgeConst_identity {pc τ f2 : ℝ} (hτ : (τ : ℂ) ≠ 0) :
    ((scaleConst pc τ f2 : ℝ) : ℂ) * (1 / (τ : ℂ)) ^ 2
      = ((Real.pi : ℝ) : ℂ) ^ 2 * ((kappa f2 : ℝ) : ℂ) * ((pc : ℝ) : ℂ) ^ 2 := by
  rw [scaleConst, kappa]
  push_cast
  field_simp

end EdgeUniform

/-! ## Axiom footprint

The guards of `EdreiClass.AxiomCheck` for the declarations of this module. -/

/-- info: 'EdreiClass.EdgeUniform.tendstoUniformlyOn_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EdgeUniform.tendstoUniformlyOn_mul

/-- info: 'EdreiClass.EdgeUniform.tendstoUniformlyOn_div' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EdgeUniform.tendstoUniformlyOn_div

/-- info: 'EdreiClass.EdgeUniform.tendstoUniformlyOn_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EdgeUniform.tendstoUniformlyOn_comp

/-- info: 'EdreiClass.EdgeUniform.tendstoUniformlyOn_of_natMul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EdgeUniform.tendstoUniformlyOn_of_natMul

/-- info: 'EdreiClass.EdgeUniform.tendstoUniformlyOn_natMul_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EdgeUniform.tendstoUniformlyOn_natMul_sub

/-- info: 'EdreiClass.EdgeUniform.tendstoUniformlyOn_edgeRatio' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EdgeUniform.tendstoUniformlyOn_edgeRatio

/-- info: 'EdreiClass.EdgeUniform.tendstoUniformlyOn_edgeProfile' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EdgeUniform.tendstoUniformlyOn_edgeProfile

/-- info: 'EdreiClass.EdgeUniform.tendstoUniformlyOn_deriv_ofComplex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EdgeUniform.tendstoUniformlyOn_deriv_ofComplex

/-- info: 'EdreiClass.EdgeUniform.edgeRatio_ofReal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EdgeUniform.edgeRatio_ofReal

/-- info: 'EdreiClass.EdgeUniform.tendstoUniformlyOn_of_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EdgeUniform.tendstoUniformlyOn_of_sq

/-- info: 'EdreiClass.EdgeUniform.edgeParam_sq_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EdgeUniform.edgeParam_sq_mul

/-- info: 'EdreiClass.EdgeUniform.tendstoUniformlyOn_natMul_edgeTheta' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EdgeUniform.tendstoUniformlyOn_natMul_edgeTheta

/-- info: 'EdreiClass.EdgeUniform.natMul_edgeParam_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EdgeUniform.natMul_edgeParam_sq

/-- info: 'EdreiClass.EdgeUniform.tendstoUniformlyOn_natMul_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EdgeUniform.tendstoUniformlyOn_natMul_sq

/-- info: 'EdreiClass.EdgeUniform.eq_of_sq_eq_of_branch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EdgeUniform.eq_of_sq_eq_of_branch

/-- info: 'EdreiClass.EdgeUniform.tendstoUniformlyOn_edgeScaling' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EdgeUniform.tendstoUniformlyOn_edgeScaling

/-- info: 'EdreiClass.EdgeUniform.edgeScalingLimit_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EdgeUniform.edgeScalingLimit_sq

/-- info: 'EdreiClass.EdgeUniform.tendstoUniformlyOn_edgeTheta_edgeArg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EdgeUniform.tendstoUniformlyOn_edgeTheta_edgeArg

/-- info: 'EdreiClass.EdgeUniform.edgeConst_identity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EdgeUniform.edgeConst_identity

/-- info: 'EdreiClass.EdgeUniform.tendstoUniformlyOn_div_add_of_negligible' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms EdgeUniform.tendstoUniformlyOn_div_add_of_negligible

end EdreiClass
