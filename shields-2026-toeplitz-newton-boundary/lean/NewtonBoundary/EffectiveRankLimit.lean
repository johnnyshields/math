/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johnny Shields
-/
import NewtonBoundary.ResidueMoment
import NewtonBoundary.RayDominance

/-!
# The degree count on `Θ_{i_*}`, in limit form

Formalizes `shields-2026-toeplitz-newton-boundary.tex`, appendix A (`app:Newton-proof`), the step
of the converse of `lem:appNF-effective-rank` that reads

> Since the `(s,t)` entry of `Θ_{i_*}` has degree `e-1-s-t` in `c`, the initial segment
> `{0,…,ϱ-1}` is the unique `ϱ`-subset of that block maximizing the total degree, so `A^0`
> paired with itself is the only pair contributing to the coefficient of `c^{ϱ(e-ϱ)}`.

The degree count is carried out here as a **limit** rather than through polynomial degrees.
Scaling row `j` by `c^j`, column `j'` by `c^{j'}` and the whole block by `c^{-(e-1)}` sends
`γ_{i,j+j'}(c)` to `c^{j+j'-(e-1)}γ_{i,j+j'}(c)`, and that tends to `β_{i,e_i}/(e_i-1-j-j')!` as
`|c| → ∞`: only the `l = e_i` term of `γ` survives, every lower `l` carrying a strictly negative
power of `c`, and the terms with `j+j' ≥ e_i` are identically zero on both sides.  So the scaled
block converges to `β_{i,e_i}` times the factorial Hankel matrix `D_{ϱ,e-1}` of
`eq:appNF-factorial-hankel`, whose determinant `FactorialHankel.det_factHankel_ne_zero` says is
nonzero.

This replaces the whole polynomial-degree bookkeeping — degrees of determinants of matrices of
polynomials, and the extraction of one coefficient from a Leibniz expansion — with continuity of
`Matrix.det` and one limit per entry.

## Main results

* `tendsto_scaled_gammaCoeff` — `c^{j+j'-(e-1)}γ_{j+j'}(c) → β_e·[1/(e-1-j-j')!]`.
* `tendsto_det_scaledBlock` — hence the determinant of the scaled leading `ϱ × ϱ` block
  converges.
* `det_limitBlock_ne_zero` — and the limit is `β_e^ϱD_{ϱ,e-1} ≠ 0` for `ϱ ≤ e`, which is the
  nonvanishing the paper's coefficient of `c^{ϱ(e-ϱ)}` asserts.

Sorry-free.
-/

open Filter Topology Finset

namespace NewtonBoundary

/-! ### The entry of the factorial Hankel matrix, over `ℂ` -/

/-- `1/(N-m)!`, with the paper's convention `1/(-j)! = 0` for `j > 0`. -/
noncomputable def factEntry (N m : ℕ) : ℂ :=
  if m ≤ N then (1 : ℂ) / ((Nat.factorial (N - m) : ℕ) : ℂ) else 0

theorem factEntry_eq_cast (N s t : ℕ) :
    ((factHankelEntry N s t : ℚ) : ℂ) = factEntry N (s + t) := by
  rw [factHankelEntry, factEntry]
  by_cases h : s + t ≤ N
  · rw [ite_eq_left h, ite_eq_left h, Nat.sub_sub]
    push_cast
    ring
  · rw [ite_eq_right h, ite_eq_right h]
    push_cast
    ring

/-! ### The scaled entry converges -/

/-- A negative power of `c` vanishes as `‖c‖ → ∞`. -/
private theorem tendsto_pow_div_pow {cf : ℝ → ℂ} (hcf : Tendsto (fun R => ‖cf R‖) atTop atTop)
    {a b : ℕ} (hab : a < b) :
    Tendsto (fun R => (cf R) ^ a / (cf R) ^ b) atTop (𝓝 0) := by
  have hd : 0 < b - a := by omega
  have hnorm : Tendsto (fun R => ‖cf R‖ ^ (b - a)) atTop atTop :=
    (tendsto_pow_atTop hd.ne').comp hcf
  have hinv : Tendsto (fun R => (‖cf R‖ ^ (b - a))⁻¹) atTop (𝓝 0) := hnorm.inv_tendsto_atTop
  refine squeeze_zero_norm' ?_ hinv
  filter_upwards [hcf.eventually_gt_atTop 0] with R hR
  have hne : cf R ≠ 0 := by
    intro h
    rw [h, norm_zero] at hR
    exact lt_irrefl 0 hR
  have hsplit : (cf R) ^ b = (cf R) ^ a * (cf R) ^ (b - a) := by
    rw [← pow_add]
    congr 1
    omega
  have hpos : ((‖cf R‖ ^ a : ℝ)) ≠ 0 := by positivity
  rw [hsplit, norm_div, norm_mul, norm_pow, norm_pow, div_mul_eq_div_div,
    div_self hpos, one_div]

/-- **The scaled entry of `Θ_i`.**  `c^{m-(e-1)}γ_m(c) → β_e/(e-1-m)!`: only the `l = e` term of
`γ_m` survives the scaling, and for `m ≥ e` both sides are zero. -/
theorem tendsto_scaled_gammaCoeff {β : ℕ → ℂ} {e : ℕ} (he : 1 ≤ e)
    (hβ : ∀ l, e < l → β l = 0) (m : ℕ) {cf : ℝ → ℂ}
    (hcf : Tendsto (fun R => ‖cf R‖) atTop atTop) :
    Tendsto (fun R => (cf R) ^ m * gammaCoeff β e m (cf R) / (cf R) ^ (e - 1)) atTop
      (𝓝 (β e * factEntry (e - 1) m)) := by
  classical
  have hsum : ∀ R : ℝ, cf R ≠ 0 →
      (cf R) ^ m * gammaCoeff β e m (cf R) / (cf R) ^ (e - 1)
        = ∑ l ∈ Finset.range (e + 1),
            β l * ((cf R) ^ m * expMoment (cf R) m l / (cf R) ^ (e - 1)) := by
    intro R _
    rw [gammaCoeff, Finset.mul_sum, Finset.sum_div]
    exact Finset.sum_congr rfl fun l _ => by ring
  -- each summand converges
  have hterm : ∀ l ∈ Finset.range (e + 1),
      Tendsto (fun R => β l * ((cf R) ^ m * expMoment (cf R) m l / (cf R) ^ (e - 1))) atTop
        (𝓝 (if l = e then β e * factEntry (e - 1) m else 0)) := by
    intro l hl
    have hle : l ≤ e := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
    by_cases hml : m < l
    · -- the pole survives: the term is `β_l c^{l-1}/c^{e-1}/(l-1-m)!`
      have hrw : ∀ R : ℝ, cf R ≠ 0 →
          β l * ((cf R) ^ m * expMoment (cf R) m l / (cf R) ^ (e - 1))
            = (β l / (Nat.factorial (l - 1 - m) : ℂ)) * ((cf R) ^ (l - 1) / (cf R) ^ (e - 1)) := by
        intro R hR
        rw [expMoment, ite_eq_left hml]
        have hpow : (cf R) ^ m * (cf R) ^ (l - 1 - m) = (cf R) ^ (l - 1) := by
          rw [← pow_add]
          congr 1
          omega
        field_simp
        rw [← hpow]
        ring
      by_cases hle' : l = e
      · subst hle'
        have hconst : ∀ R : ℝ, cf R ≠ 0 →
            β l * ((cf R) ^ m * expMoment (cf R) m l / (cf R) ^ (l - 1))
              = β l / (Nat.factorial (l - 1 - m) : ℂ) := by
          intro R hR
          rw [hrw R hR, div_self (pow_ne_zero _ hR), mul_one]
        have hlim : Tendsto (fun _ : ℝ => β l / (Nat.factorial (l - 1 - m) : ℂ)) atTop
            (𝓝 (β l / (Nat.factorial (l - 1 - m) : ℂ))) := tendsto_const_nhds
        have hval : (if l = l then β l * factEntry (l - 1) m else 0)
            = β l / (Nat.factorial (l - 1 - m) : ℂ) := by
          rw [ite_eq_left rfl, factEntry, ite_eq_left (by omega : m ≤ l - 1)]
          have : l - 1 - m = l - 1 - m := rfl
          field_simp
        rw [hval]
        refine hlim.congr' ?_
        filter_upwards [hcf.eventually_gt_atTop 0] with R hR
        have hne : cf R ≠ 0 := by
          intro h
          rw [h, norm_zero] at hR
          exact lt_irrefl 0 hR
        exact (hconst R hne).symm
      · rw [ite_eq_right hle']
        have hlt : l - 1 < e - 1 := by omega
        have hlim := (tendsto_pow_div_pow hcf hlt).const_mul
          (β l / (Nat.factorial (l - 1 - m) : ℂ))
        rw [mul_zero] at hlim
        refine hlim.congr' ?_
        filter_upwards [hcf.eventually_gt_atTop 0] with R hR
        have hne : cf R ≠ 0 := by
          intro h
          rw [h, norm_zero] at hR
          exact lt_irrefl 0 hR
        exact (hrw R hne).symm
    · -- the monomial swallows the pole
      have hzero : l ≠ e ∨ m ≥ e := by
        by_cases h : l = e
        · exact Or.inr (by omega)
        · exact Or.inl h
      have hval : (if l = e then β e * factEntry (e - 1) m else 0) = 0 := by
        rcases hzero with h | h
        · rw [ite_eq_right h]
        · by_cases h' : l = e
          · rw [ite_eq_left h', factEntry, ite_eq_right (by omega : ¬ m ≤ e - 1), mul_zero]
          · rw [ite_eq_right h']
      rw [hval]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards with R
      rw [expMoment, ite_eq_right hml]
      ring
  have hlimsum := tendsto_finsetSum (Finset.range (e + 1)) hterm
  have hval : ∑ l ∈ Finset.range (e + 1), (if l = e then β e * factEntry (e - 1) m else 0)
      = β e * factEntry (e - 1) m := by
    rw [Finset.sum_ite_eq' (Finset.range (e + 1)) e
      (fun _ => β e * factEntry (e - 1) m)]
    rw [ite_eq_left (Finset.mem_range.mpr (by omega))]
  rw [hval] at hlimsum
  refine hlimsum.congr' ?_
  filter_upwards [hcf.eventually_gt_atTop 0] with R hR
  have hne : cf R ≠ 0 := by
    intro h
    rw [h, norm_zero] at hR
    exact lt_irrefl 0 hR
  exact (hsum R hne).symm

/-! ### The scaled block and its determinant -/

/-- The leading `ϱ × ϱ` block of `Θ_i`, scaled: row `j` by `c^j`, column `j'` by `c^{j'}`, and
the whole block by `c^{-(e-1)}`. -/
noncomputable def scaledBlock (β : ℕ → ℂ) (e ϱ : ℕ) (c : ℂ) : Matrix (Fin ϱ) (Fin ϱ) ℂ :=
  Matrix.of fun j j' =>
    c ^ ((j : ℕ) + (j' : ℕ)) * gammaCoeff β e ((j : ℕ) + (j' : ℕ)) c / c ^ (e - 1)

/-- Its limit: `β_e` times the factorial Hankel matrix `D_{ϱ,e-1}`. -/
noncomputable def limitBlock (b : ℂ) (e ϱ : ℕ) : Matrix (Fin ϱ) (Fin ϱ) ℂ :=
  Matrix.of fun j j' => b * factEntry (e - 1) ((j : ℕ) + (j' : ℕ))

theorem tendsto_det_scaledBlock {β : ℕ → ℂ} {e ϱ : ℕ} (he : 1 ≤ e)
    (hβ : ∀ l, e < l → β l = 0) {cf : ℝ → ℂ} (hcf : Tendsto (fun R => ‖cf R‖) atTop atTop) :
    Tendsto (fun R => (scaledBlock β e ϱ (cf R)).det) atTop (𝓝 (limitBlock (β e) e ϱ).det) := by
  simp only [Matrix.det_apply', scaledBlock, limitBlock, Matrix.of_apply]
  refine tendsto_finsetSum _ fun σ _ => ?_
  refine Tendsto.const_mul _ ?_
  exact tendsto_finsetProd _ fun i _ => tendsto_scaled_gammaCoeff he hβ _ hcf

/-- **The nonvanishing of the paper's coefficient of `c^{ϱ(e-ϱ)}`.**  The limit block is `b`
times the cast of `factHankel ϱ (e-1)`, whose determinant is nonzero for `ϱ ≤ e`. -/
theorem det_limitBlock_ne_zero {b : ℂ} (hb : b ≠ 0) {e ϱ : ℕ} (he : 1 ≤ e) (hϱ : ϱ ≤ e) :
    (limitBlock b e ϱ).det ≠ 0 := by
  have hcast : limitBlock b e ϱ
      = b • ((factHankel ϱ (e - 1)).map (fun q : ℚ => (q : ℂ))) := by
    ext j j'
    rw [limitBlock, Matrix.of_apply, Matrix.smul_apply, Matrix.map_apply, factHankel,
      Matrix.of_apply, factEntry_eq_cast, smul_eq_mul]
  rw [hcast, Matrix.det_smul]
  refine mul_ne_zero (pow_ne_zero _ hb) ?_
  have hmap : ((factHankel ϱ (e - 1)).map (fun q : ℚ => (q : ℂ))).det
      = (((factHankel ϱ (e - 1)).det : ℚ) : ℂ) :=
    (RingHom.map_det (Rat.castHom ℂ) (factHankel ϱ (e - 1))).symm
  rw [hmap]
  exact_mod_cast Rat.cast_ne_zero.mpr (det_factHankel_ne_zero ϱ (e - 1) (by omega))

end NewtonBoundary
