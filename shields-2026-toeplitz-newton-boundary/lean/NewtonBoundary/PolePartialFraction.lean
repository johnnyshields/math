/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johnny Shields
-/
import NewtonBoundary.ScaledSum
import Mathlib.Algebra.Polynomial.PartialFractions

/-!
# The principal parts of `G = H/P`

Formalizes `shields-2026-toeplitz-newton-boundary.tex`, appendix A (`app:Newton-proof`), the
setup sentence of the converse of `lem:appNF-effective-rank`:

> Write `P_{λ^0} = ∏_i(z-ζ_i)^{m_i}`, `h_i = \ord_{ζ_i}H_{λ^0}`, `e_i = \max(0, m_i-h_i)`, the
> `ζ_i` distinct, so that `G = H_{λ^0}/P_{λ^0}` has a pole of order exactly `e_i` at `ζ_i` and
> `r_{\mathrm{eff}} = ∑_ie_i`.

`EffectiveRankConverse` and `ScaledSum` take that data — the nodes, the orders and the
coefficients `β_{i,l}` — as hypotheses.  Here it is **constructed**, from the factored denominator
and a numerator not vanishing at any node, which is the reduced pair `(H_1, P_1) = (H/g, P/g)`
the proof works with; there `h_i = 0`, `e_i = m_i` and `r_{\mathrm{eff}} = \deg P_1 = ∑_im_i`.

Mathlib's `Polynomial.eq_quo_mul_prod_pow_add_sum_rem_mul_prod_pow` supplies the decomposition as
a *polynomial identity*, which is what makes it usable pointwise: no field of rational functions
is formed, and the pointwise statement is one division by `∏_k(z-ζ_k)^{m_k}`.  With
`g_i = X - ζ_i` the remainders have degree `< 1`, so they are constants, and reflecting
`j ↦ m_i-1-j` turns `∑_{j<m_i}b_{i,j}(z-ζ_i)^{j-m_i}` into `∑_{l=1}^{m_i}β_{i,l}(z-ζ_i)^{-l}`.

That the top coefficient does not vanish — the paper's "a pole of order **exactly** `e_i`" — is
one evaluation: at `z = ζ_i` every term of the identity dies except `b_{i,0}∏_{k≠i}(ζ_i-ζ_k)^{m_k}`,
so `b_{i,0} = 0` would force `H(ζ_i) = 0`.

Sorry-free.
-/

open Complex Finset Polynomial

open scoped Real

namespace NewtonBoundary

/-- The monic denominator with prescribed distinct roots and multiplicities. -/
noncomputable def nodalPoly {p : ℕ} (ζ : Fin p → ℂ) (m : Fin p → ℕ) : ℂ[X] :=
  ∏ i, (X - Polynomial.C (ζ i)) ^ m i

theorem eval_nodalPoly {p : ℕ} (ζ : Fin p → ℂ) (m : Fin p → ℕ) (z : ℂ) :
    (nodalPoly ζ m).eval z = ∏ i, (z - ζ i) ^ m i := by
  rw [nodalPoly, Polynomial.eval_prod]
  exact Finset.prod_congr rfl fun i _ => by simp

theorem eval_nodalPoly_ne_zero {p : ℕ} {ζ : Fin p → ℂ} {m : Fin p → ℕ} {z : ℂ}
    (hz : ∀ i, z ≠ ζ i) : (nodalPoly ζ m).eval z ≠ 0 := by
  rw [eval_nodalPoly]
  exact Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (sub_ne_zero.mpr (hz i))

/-- **The principal parts of `H/P` at the nodes.**  With the nodes distinct, every multiplicity
at least one, and the numerator vanishing at none of them, `H/P` is an entire part plus a
principal part of order exactly `m_i` at each `ζ_i`. -/
theorem exists_principal_parts {p : ℕ} {ζ : Fin p → ℂ} (hζ : Function.Injective ζ)
    {m : Fin p → ℕ} (hm : ∀ i, 1 ≤ m i) (H : ℂ[X]) (hH : ∀ i, H.eval (ζ i) ≠ 0) :
    ∃ (Pe : ℂ → ℂ) (β : Fin p → ℕ → ℂ),
      Differentiable ℂ Pe ∧ (∀ i, β i 0 = 0) ∧ (∀ i l, m i < l → β i l = 0) ∧
      (∀ i, β i (m i) ≠ 0) ∧
      ∀ z : ℂ, (∀ i, z ≠ ζ i) →
        H.eval z / (nodalPoly ζ m).eval z
          = Pe z + ∑ i, ∑ l ∈ Finset.range (m i + 1), β i l / (z - ζ i) ^ l := by
  classical
  set g : Fin p → ℂ[X] := fun i => X - Polynomial.C (ζ i) with hg
  have hgmonic : ∀ i ∈ (Finset.univ : Finset (Fin p)), (g i).Monic := fun i _ =>
    Polynomial.monic_X_sub_C (ζ i)
  have hgcop : Set.Pairwise (Finset.univ : Finset (Fin p)) fun i j => IsCoprime (g i) (g j) := by
    intro i _ j _ hij
    refine Polynomial.isCoprime_X_sub_C_of_isUnit_sub ?_
    exact isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr fun h => hij (hζ h))
  obtain ⟨q, r, hrdeg, hid⟩ :=
    Polynomial.eq_quo_mul_prod_pow_add_sum_rem_mul_prod_pow H hgmonic hgcop m
  -- the remainders have degree `< 1`, so they are constants
  have hrc : ∀ (i : Fin p) (j : Fin (m i)), r i j = Polynomial.C ((r i j).coeff 0) := by
    intro i j
    refine Polynomial.eq_C_of_degree_le_zero ?_
    have h := hrdeg i (Finset.mem_univ i) j
    rw [hg, Polynomial.degree_X_sub_C] at h
    exact Order.le_of_lt_succ h
  set bb : Fin p → ℕ → ℂ := fun i j => if h : j < m i then (r i ⟨j, h⟩).coeff 0 else 0 with hbb
  set bet : Fin p → ℕ → ℂ := fun i l =>
    if 1 ≤ l ∧ l ≤ m i then bb i (m i - l) else 0 with hbet
  have hbbv : ∀ (i : Fin p) (j : Fin (m i)), bb i (j : ℕ) = (r i j).coeff 0 := by
    intro i j
    simp only [hbb, dite_eq_left j.isLt]
  refine ⟨fun z => q.eval z, bet, q.differentiable, ?_, ?_, ?_, ?_⟩
  · intro i
    simp only [hbet]
    exact ite_eq_right (by omega)
  · intro i l hl
    simp only [hbet]
    exact ite_eq_right (by omega)
  · -- the top coefficient is `b i 0`, and it is nonzero
    intro i
    have hmi : 1 ≤ m i := hm i
    simp only [hbet, ite_eq_left (⟨hmi, le_rfl⟩ : 1 ≤ m i ∧ m i ≤ m i), Nat.sub_self]
    rw [hbbv i ⟨0, by omega⟩] at *
    intro hzero
    have hprodk : ∀ i' : Fin p, i' ≠ i →
        (∏ k ∈ Finset.univ.erase i', ((ζ i) - ζ k) ^ m k) = 0 := by
      intro i' hi'
      refine Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨fun h => hi' h.symm, Finset.mem_univ i⟩) ?_
      rw [sub_self, zero_pow (by omega : m i ≠ 0)]
    have hHval : H.eval (ζ i)
        = (r i ⟨0, by omega⟩).coeff 0 * ∏ k ∈ Finset.univ.erase i, ((ζ i) - ζ k) ^ m k := by
      conv_lhs => rw [hid]
      simp only [hg, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_finsetSum,
        Polynomial.eval_prod, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X,
        Polynomial.eval_C]
      have h1 : (∏ i' : Fin p, ((ζ i) - ζ i') ^ m i') = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i) (by rw [sub_self, zero_pow (by omega : m i ≠ 0)])
      rw [h1, mul_zero, zero_add, Finset.sum_eq_single i]
      · rw [Finset.sum_eq_single (⟨0, hmi⟩ : Fin (m i))]
        · conv_lhs => rw [hrc i (⟨0, hmi⟩ : Fin (m i))]
          simp
        · intro j _ hj
          have hjv : (j : ℕ) ≠ 0 := fun h => hj (Fin.ext h)
          rw [sub_self, zero_pow hjv, mul_zero, zero_mul]
        · intro h
          exact absurd (Finset.mem_univ _) h
      · intro i' _ hi'
        refine Finset.sum_eq_zero fun j _ => ?_
        rw [hprodk i' hi', mul_zero]
      · intro h
        exact absurd (Finset.mem_univ i) h
    rw [hzero, zero_mul] at hHval
    exact hH i hHval
  · -- the pointwise decomposition
    intro z hz
    have hzne : ∀ i : Fin p, (z - ζ i) ≠ 0 := fun i => sub_ne_zero.mpr (hz i)
    have hPzne : (∏ k : Fin p, (z - ζ k) ^ m k) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun k _ => pow_ne_zero _ (hzne k)
    have hsplit : ∀ i : Fin p,
        (∏ k : Fin p, (z - ζ k) ^ m k)
          = (z - ζ i) ^ m i * ∏ k ∈ Finset.univ.erase i, (z - ζ k) ^ m k := fun i =>
      (Finset.mul_prod_erase Finset.univ (fun k => (z - ζ k) ^ m k) (Finset.mem_univ i)).symm
    have hev : H.eval z = q.eval z * (∏ k : Fin p, (z - ζ k) ^ m k)
        + ∑ i : Fin p, ∑ j : Fin (m i),
            (r i j).coeff 0 * (z - ζ i) ^ (j : ℕ)
              * ∏ k ∈ Finset.univ.erase i, (z - ζ k) ^ m k := by
      conv_lhs => rw [hid]
      simp only [hg, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_finsetSum,
        Polynomial.eval_prod, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X,
        Polynomial.eval_C]
      congr 1
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      conv_lhs => rw [hrc i j]
      rw [Polynomial.eval_C]
    -- the inner sum is the principal part
    have hinner : ∀ i : Fin p,
        (∑ j : Fin (m i), (r i j).coeff 0 * (z - ζ i) ^ (j : ℕ)
            * ∏ k ∈ Finset.univ.erase i, (z - ζ k) ^ m k) / (∏ k : Fin p, (z - ζ k) ^ m k)
          = ∑ l ∈ Finset.range (m i + 1), bet i l / (z - ζ i) ^ l := by
      intro i
      have hstep : ∀ j : Fin (m i),
          ((r i j).coeff 0 * (z - ζ i) ^ (j : ℕ)
              * ∏ k ∈ Finset.univ.erase i, (z - ζ k) ^ m k) / (∏ k : Fin p, (z - ζ k) ^ m k)
            = bb i (j : ℕ) / (z - ζ i) ^ (m i - (j : ℕ)) := by
        intro j
        have hpow : (z - ζ i) ^ m i = (z - ζ i) ^ (j : ℕ) * (z - ζ i) ^ (m i - (j : ℕ)) := by
          rw [← pow_add]
          congr 1
          omega
        rw [hsplit i, hpow, hbbv i j]
        have h1 : (z - ζ i) ^ (j : ℕ) ≠ 0 := pow_ne_zero _ (hzne i)
        have h2 : (z - ζ i) ^ (m i - (j : ℕ)) ≠ 0 := pow_ne_zero _ (hzne i)
        have h3 : (∏ k ∈ Finset.univ.erase i, (z - ζ k) ^ m k) ≠ 0 :=
          Finset.prod_ne_zero_iff.mpr fun k _ => pow_ne_zero _ (hzne k)
        field_simp
      rw [Finset.sum_div, Finset.sum_congr rfl fun j (_ : j ∈ Finset.univ) => hstep j]
      -- reflect
      have hfin : (∑ j : Fin (m i), bb i (j : ℕ) / (z - ζ i) ^ (m i - (j : ℕ)))
          = ∑ j ∈ Finset.range (m i), bb i j / (z - ζ i) ^ (m i - j) :=
        Fin.sum_univ_eq_sum_range (fun j => bb i j / (z - ζ i) ^ (m i - j)) (m i)
      rw [hfin, ← Finset.sum_range_reflect (fun j => bb i j / (z - ζ i) ^ (m i - j)) (m i)]
      rw [Finset.sum_range_succ']
      have hzero0 : bet i 0 / (z - ζ i) ^ (0 : ℕ) = 0 := by
        simp only [hbet, ite_eq_right (by omega : ¬(1 ≤ 0 ∧ 0 ≤ m i))]
        simp
      rw [hzero0, add_zero]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjm : j < m i := Finset.mem_range.mp hj
      have hidx : m i - 1 - j = m i - (j + 1) := by omega
      have hexp : m i - (m i - (j + 1)) = j + 1 := by omega
      rw [hidx, hexp]
      simp only [hbet, ite_eq_left (⟨by omega, by omega⟩ : 1 ≤ j + 1 ∧ j + 1 ≤ m i)]
    rw [eval_nodalPoly, hev, add_div, mul_div_assoc, div_self hPzne, mul_one, Finset.sum_div]
    congr 1
    exact Finset.sum_congr rfl fun i _ => hinner i

/-! ### The converse from the reduced pair -/

/-- **The converse of `lem:appNF-effective-rank`, from `(H, P)` rather than from pole data.**
The denominator is presented as the paper presents it, `P = ∏_i(z-ζ_i)^{m_i}` with the `ζ_i`
distinct, and the numerator vanishes at no node — which is the reduced pair `(H_1, P_1)` the
proof works with, where `h_i = 0`, `e_i = m_i` and `r_{\mathrm{eff}} = \deg P_1 = ∑_im_i`.  Then
`k ≤ r_{\mathrm{eff}}` puts some point of the scaling orbit at `𝒥_k ≠ 0`. -/
theorem exists_scaled_Jk_ne_zero_of_factored {p : ℕ} {ζ : Fin p → ℂ} (hζ : Function.Injective ζ)
    {m : Fin p → ℕ} (hm : ∀ i, 1 ≤ m i) {H : ℂ[X]} (hH : ∀ i, H.eval (ζ i) ≠ 0)
    {k : ℕ} (hk : k ≤ ∑ i, m i)
    {ρ : ℝ} (hρ : 0 < ρ) (hζρ : ∀ i, ζ i ∈ Metric.ball (0 : ℂ) ρ)
    {Hf Pf : ℂ → ℂ[X]} {Afun : ℂ → ℂ}
    (hA : ∀ c : ℂ, c ≠ 0 → Afun c ≠ 0)
    (hroots : ∀ c : ℂ, c ≠ 0 → RootsInside (Pf c) (‖c‖ * ρ))
    (hfam : ∀ c : ℂ, c ≠ 0 → ∀ z ∈ Metric.sphere (0 : ℂ) (‖c‖ * ρ),
      (Hf c).eval z / (Pf c).eval z
        = Afun c * (H.eval (z / c) / (nodalPoly ζ m).eval (z / c))) :
    ∃ c : ℂ, c ≠ 0 ∧ Jk (Hf c) (Pf c) k (‖c‖ * ρ) ≠ 0 := by
  obtain ⟨Pe, β, hPe, -, hβhi, hβtop, hdec⟩ := exists_principal_parts hζ hm H hH
  refine exists_scaled_Jk_ne_zero hζ hm hβtop hβhi hk hρ hζρ hPe ?_ hA hroots hfam
  intro z hz
  refine hdec z fun i hzi => ?_
  rw [Metric.mem_sphere, dist_zero_right] at hz
  have hi := hζρ i
  rw [Metric.mem_ball, dist_zero_right, ← hzi, hz] at hi
  exact lt_irrefl ρ hi

end NewtonBoundary
