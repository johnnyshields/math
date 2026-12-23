/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johnny Shields
-/
import NewtonBoundary.WeierstrassExpansion
import NewtonBoundary.NewtonFace
import Mathlib.Analysis.Complex.Liouville

/-!
# `lem:appNF-face-expansion` for the analytic family

Formalizes `shields-2026-toeplitz-newton-boundary.tex`, appendix A (`app:Newton-proof`), the
input that `lem:appNF-localization` was recorded as still lacking:

> `lem:appNF-face-expansion` **for the analytic family of `hyp:appNF-packet`** rather than for
> an abstract summable weighted family.

`NewtonFace.mono_face_expansion` is the estimate, and its one hypothesis of substance is
absolute summability of the monomial family `a_{j,κ}z^jλ^κ` on a polydisc.  `NewtonFace` proves
the estimate for an abstract such family because the coefficients `a_{j,κ}` of `eq:appNF-W` were
not available; `WeierstrassExpansion` now produces them at one parameter, and this file supplies
the summability, so the estimate applies to the object the appendix actually constructs.

Two facts do it.  **Cauchy's estimate** bounds the Taylor coefficients of each Weierstrass
coefficient geometrically — `norm_weierstrassCoeff_le`, from
`Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le`, the factorials canceling exactly.
And the `j`-range is **finite**: `W` is monic of degree `r`, so `a_{j,κ} = 0` for `j > r` and the
double family is a finite sum of geometric series.  `summable_monoValue_weierstrass` is the
conclusion, in the exact shape `mono_face_expansion` consumes.

So the face expansion holds for the analytic family, at `d = 1` — the dimension at which
`eq:appNF-W` is available at all, `WeierstrassExpansion` recording why.

Sorry-free.
-/

open Complex Metric Filter Topology NewtonBoundary.PacketFamily

namespace NewtonBoundary

section CauchyBound

/-- **Cauchy's estimate for the Weierstrass coefficients.**  The `κ`-th Taylor coefficient of the
`j`-th coefficient of `W` decays geometrically: the factorial in the estimate cancels the one in
the Taylor coefficient. -/
theorem norm_weierstrassCoeff_le {W : ℂ → Polynomial ℂ} {u₀ : ℂ} {ρ' C : ℝ} (hρ' : 0 < ρ')
    {j : ℕ} (hdc : DiffContOnCl ℂ (fun u => (W u).coeff j) (ball u₀ ρ'))
    (hC : ∀ u ∈ sphere u₀ ρ', ‖(W u).coeff j‖ ≤ C) (κ : ℕ) :
    ‖weierstrassCoeff W u₀ j κ‖ ≤ C / ρ' ^ κ := by
  have h := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le κ hρ' hdc hC
  have hfac : (0 : ℝ) < (Nat.factorial κ : ℝ) := by exact_mod_cast Nat.factorial_pos κ
  rw [weierstrassCoeff, norm_mul, norm_inv, Complex.norm_natCast]
  rw [inv_mul_le_iff₀ hfac]
  calc ‖iteratedDeriv κ (fun v => (W v).coeff j) u₀‖
      ≤ (Nat.factorial κ : ℝ) * C / ρ' ^ κ := h
    _ = (Nat.factorial κ : ℝ) * (C / ρ' ^ κ) := by ring

/-- A holomorphic coefficient is bounded on the smaller sphere, which is the input Cauchy's
estimate needs. -/
theorem exists_bound_on_sphere {W : ℂ → Polynomial ℂ} {u₀ : ℂ} {ρ' : ℝ} (hρ' : 0 < ρ') (j : ℕ)
    (hcont : ContinuousOn (fun u => (W u).coeff j) (sphere u₀ ρ')) :
    ∃ C : ℝ, ∀ u ∈ sphere u₀ ρ', ‖(W u).coeff j‖ ≤ C := by
  obtain ⟨u₁, hu₁, hmax⟩ :=
    (isCompact_sphere u₀ ρ').exists_isMaxOn
      ⟨u₀ + (ρ' : ℂ), by
        rw [mem_sphere, dist_eq_norm, add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos hρ']⟩
      hcont.norm
  exact ⟨‖(W u₁).coeff j‖, fun u hu => hmax hu⟩

end CauchyBound

section Summability

variable {W : ℂ → Polynomial ℂ} {u₀ : ℂ} {r : ℕ}

/-- The monomial coefficients of `eq:appNF-W` at one parameter, in the index type
`NewtonFace.mono_face_expansion` uses. -/
noncomputable def monoWeierstrassCoeff (W : ℂ → Polynomial ℂ) (u₀ : ℂ)
    (i : ℕ × (Fin 1 → ℕ)) : ℂ :=
  weierstrassCoeff W u₀ i.1 (i.2 0)

/-- Past the degree the coefficients vanish, so the `j`-range of the family is finite. -/
theorem monoWeierstrassCoeff_eq_zero (hdeg : ∀ u, (W u).natDegree = r) {i : ℕ × (Fin 1 → ℕ)}
    (hi : r < i.1) : monoWeierstrassCoeff W u₀ i = 0 := by
  have hzero : ∀ v : ℂ, (W v).coeff i.1 = 0 := fun v =>
    Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hdeg v]; exact hi)
  have hfun : (fun v => (W v).coeff i.1) = fun _ : ℂ => (0 : ℂ) := funext hzero
  rw [monoWeierstrassCoeff, weierstrassCoeff, hfun]
  simp

/-- **The monomial family of `eq:appNF-W` is absolutely summable on a polydisc.**  This is the
hypothesis `NewtonFace.mono_face_expansion` takes, now discharged for the family
`hyp:appNF-packet` produces rather than assumed of an abstract one. -/
theorem summable_monoValue_weierstrass {ρ' : ℝ} (hρ' : 0 < ρ')
    (hdeg : ∀ u, (W u).natDegree = r)
    (hdc : ∀ j, DiffContOnCl ℂ (fun u => (W u).coeff j) (ball u₀ ρ'))
    (hcont : ∀ j, ContinuousOn (fun u => (W u).coeff j) (sphere u₀ ρ'))
    {z : ℂ} {lam : Fin 1 → ℂ} (hlam : ‖lam 0‖ < ρ') :
    Summable fun i : ℕ × (Fin 1 → ℕ) =>
      ‖monoWeierstrassCoeff W u₀ i * monoValue z lam i‖ := by
  classical
  -- reindex the multi-index `Fin 1 → ℕ` as `ℕ`
  set e : (Fin 1 → ℕ) ≃ ℕ := Equiv.funUnique (Fin 1) ℕ with he
  set E : ℕ × ℕ ≃ ℕ × (Fin 1 → ℕ) := (Equiv.refl ℕ).prodCongr e.symm with hE
  refine (Equiv.summable_iff E).mp ?_
  simp only [Function.comp_def]
  -- the reindexed family
  have hval : ∀ p : ℕ × ℕ,
      ‖monoWeierstrassCoeff W u₀ (E p) * monoValue z lam (E p)‖
        = ‖weierstrassCoeff W u₀ p.1 p.2‖ * (‖z‖ ^ p.1 * ‖lam 0‖ ^ p.2) := by
    intro p
    have h1 : monoValue z lam (E p) = z ^ p.1 * lam 0 ^ p.2 := by
      rw [monoValue, Fin.prod_univ_one]
      rfl
    rw [norm_mul, h1, norm_mul, norm_pow, norm_pow]
    rfl
  simp only [hval]
  -- geometric bounds, coefficient by coefficient
  choose C hCbound using fun j => exists_bound_on_sphere hρ' j (hcont j)
  have hgeo : ∀ j : ℕ, Summable fun κ : ℕ =>
      ‖weierstrassCoeff W u₀ j κ‖ * (‖z‖ ^ j * ‖lam 0‖ ^ κ) := by
    intro j
    have hb : ∀ κ : ℕ, ‖weierstrassCoeff W u₀ j κ‖ * (‖z‖ ^ j * ‖lam 0‖ ^ κ)
        ≤ (C j * ‖z‖ ^ j) * (‖lam 0‖ / ρ') ^ κ := by
      intro κ
      have h1 := norm_weierstrassCoeff_le hρ' (hdc j) (hCbound j) κ
      have h2 : (0 : ℝ) ≤ ‖z‖ ^ j := by positivity
      have h3 : (0 : ℝ) ≤ ‖lam 0‖ ^ κ := by positivity
      calc ‖weierstrassCoeff W u₀ j κ‖ * (‖z‖ ^ j * ‖lam 0‖ ^ κ)
          ≤ (C j / ρ' ^ κ) * (‖z‖ ^ j * ‖lam 0‖ ^ κ) := by
            exact mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = (C j * ‖z‖ ^ j) * (‖lam 0‖ / ρ') ^ κ := by
            rw [div_pow]; field_simp
    refine Summable.of_nonneg_of_le (fun κ => by positivity) hb ?_
    exact (summable_geometric_of_lt_one (by positivity)
      (by rw [div_lt_one hρ']; exact hlam)).mul_left _
  refine (summable_prod_of_nonneg (fun p => by positivity)).mpr ⟨hgeo, ?_⟩
  -- the outer sum has finite support: `W` is monic of degree `r`
  refine summable_of_hasFiniteSupport (Set.Finite.subset (Set.finite_Iic r) fun j hj => ?_)
  simp only [Function.mem_support] at hj
  rw [Set.mem_Iic]
  by_contra hcon
  have hlt : r < j := Nat.lt_of_not_le hcon
  refine hj ?_
  have hzero : ∀ κ : ℕ, weierstrassCoeff W u₀ j κ = 0 := by
    intro κ
    have hmz := monoWeierstrassCoeff_eq_zero (W := W) (u₀ := u₀) (r := r) hdeg
      (i := (j, fun _ => κ)) hlt
    simpa [monoWeierstrassCoeff] using hmz
  simp [hzero]

/-- **The family sums to `W` at the displaced parameter.**  Together with
`summable_monoValue_weierstrass` this is `eq:appNF-W` in the form
`NewtonFace.mono_face_expansion` consumes: the monomial series *is* the Weierstrass polynomial,
so the face expansion is an estimate about the analytic family and not about an abstract one. -/
theorem tsum_monoValue_weierstrass {ρ' : ℝ} (hρ' : 0 < ρ')
    (hdeg : ∀ u, (W u).natDegree = r)
    (hdc : ∀ j, DiffContOnCl ℂ (fun u => (W u).coeff j) (ball u₀ ρ'))
    (hcont : ∀ j, ContinuousOn (fun u => (W u).coeff j) (sphere u₀ ρ'))
    {z : ℂ} {lam : Fin 1 → ℂ} (hlam : ‖lam 0‖ < ρ')
    (hexp : ∀ j : ℕ, ∀ u ∈ ball u₀ ρ',
      HasSum (fun k : ℕ => (Nat.factorial k : ℂ)⁻¹ • (u - u₀) ^ k •
        iteratedDeriv k (fun v => (W v).coeff j) u₀) ((W u).coeff j)) :
    ∑' i : ℕ × (Fin 1 → ℕ), monoWeierstrassCoeff W u₀ i * monoValue z lam i
      = (W (u₀ + lam 0)).eval z := by
  classical
  set e : (Fin 1 → ℕ) ≃ ℕ := Equiv.funUnique (Fin 1) ℕ with he
  set E : ℕ × ℕ ≃ ℕ × (Fin 1 → ℕ) := (Equiv.refl ℕ).prodCongr e.symm with hE
  have hnorm := summable_monoValue_weierstrass hρ' hdeg hdc hcont (z := z) (lam := lam) hlam
  have hsummable : Summable fun i : ℕ × (Fin 1 → ℕ) =>
      monoWeierstrassCoeff W u₀ i * monoValue z lam i := Summable.of_norm hnorm
  have hE' : ∀ p : ℕ × ℕ, monoWeierstrassCoeff W u₀ (E p) * monoValue z lam (E p)
      = weierstrassCoeff W u₀ p.1 p.2 * (z ^ p.1 * lam 0 ^ p.2) := by
    intro p
    have h1 : monoValue z lam (E p) = z ^ p.1 * lam 0 ^ p.2 := by
      rw [monoValue, Fin.prod_univ_one]; rfl
    rw [h1]; rfl
  have hmem : u₀ + lam 0 ∈ ball u₀ ρ' := by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left]; exact hlam
  -- reindex, then sum in `κ` first
  rw [← E.tsum_eq]
  have hsum' : Summable fun p : ℕ × ℕ =>
      weierstrassCoeff W u₀ p.1 p.2 * (z ^ p.1 * lam 0 ^ p.2) := by
    refine (E.summable_iff (f := fun i => monoWeierstrassCoeff W u₀ i * monoValue z lam i)).mpr
      hsummable |>.congr fun p => ?_
    exact hE' p
  simp only [hE']
  rw [hsum'.tsum_prod' fun j => hsum'.prod_factor j]
  -- the inner sum is the coefficient at the displaced parameter
  have hinner : ∀ j : ℕ, ∑' κ : ℕ, weierstrassCoeff W u₀ j κ * (z ^ j * lam 0 ^ κ)
      = (W (u₀ + lam 0)).coeff j * z ^ j := by
    intro j
    have hco := (hexp j (u₀ + lam 0) hmem).tsum_eq
    have hrw : ∀ κ : ℕ, weierstrassCoeff W u₀ j κ * (z ^ j * lam 0 ^ κ)
        = z ^ j * ((Nat.factorial κ : ℂ)⁻¹ • (u₀ + lam 0 - u₀) ^ κ •
            iteratedDeriv κ (fun v => (W v).coeff j) u₀) := by
      intro κ
      rw [add_sub_cancel_left, weierstrassCoeff]
      simp only [smul_eq_mul]
      ring
    rw [tsum_congr hrw, tsum_mul_left, hco, mul_comm]
  simp only [hinner]
  -- the outer sum is finite: `W` has degree `r`
  have hzero : ∀ j : ℕ, r < j → (W (u₀ + lam 0)).coeff j * z ^ j = 0 := by
    intro j hj
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hdeg]; exact hj), zero_mul]
  rw [tsum_eq_sum (s := Finset.range (r + 1)) fun j hj => hzero j (by
    simpa [Finset.mem_range] using Nat.lt_of_not_le fun h => hj (Finset.mem_range.mpr (by omega)))]
  rw [Polynomial.eval_eq_sum_range' (n := r + 1) (by rw [hdeg]; omega)]

end Summability

end NewtonBoundary
