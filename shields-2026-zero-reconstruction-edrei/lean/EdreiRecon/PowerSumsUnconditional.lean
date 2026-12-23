/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
-/
import EdreiRecon.SturmPencil

/-!
# `thm:power-sums` with no root hypothesis

Formalizes `shields-2026-zero-reconstruction-edrei.tex`, §3.2 (`thm:power-sums`), removing the
last hypothesis that was taken on trust.

`ReversedPolynomial.exists_tendsto_empirical_of_reversed` proves the convergence half of
`thm:power-sums` from a factorization `R_n(w) = ∏_j (1 - ρ_{n,j}w)` of the reversed polynomial
together with `hroot`, the containment of every `ρ_{n,j}` in `[0,1]`.  That containment is
Brändén and Leite's real-rootedness theorem, which the paper quotes.  `SturmPencil` proves it
from the T-system instead, so both inputs can be *constructed* at a symbol satisfying the
minor-positivity hypotheses, and the quoted theorem drops out of the development entirely.

What has to be built to say that:

* `hSeriesQ` writes `h = 1 - f` as `X · hQ` with `hQ(0) = d₁`, which is the form
  `XiTransform` and `ReversedPolynomial` state their hypotheses in.  The compositional inverse
  `χ = X · chiQ` then exists by `XiTransform.exists_reconstruct`, and `chiQ` is invertible
  because `chiQ(0) = d₁^{-1}`.
* `eq_prod_X_sub_C_sturmQ` factors `Q_{m+1}` over its zeros.  `SturmPencil` gives `m` simple
  zeros and `monic_sturmQ` gives monicity, so the root multiset is exactly the listed zeros and
  `Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq` applies.
* `reflect_prod_X_sub_C` turns that into the factorization of `R_n = w^{n-1}Q_n(1/w)` of
  `eq:Rn`.  `Polynomial.reverse` is multiplicative over an integral domain, and at a product of
  `m` monic linears `reflect m` *is* `reverse`, so no degree bookkeeping is needed beyond
  `natDegree_prod`.

`exists_tendsto_empirical_of_symbol` is the result: the empirical measures of the zeros of the
`Q_n` converge weakly to a probability measure on `[0,1]` with moments `m_ℓ`, assuming only
total nonnegativity of the symbol's Toeplitz matrix and positivity of its rank-one and
rank-two minors.

Sorry-free.
-/

open MeasureTheory Filter Topology

namespace EdreiRecon

/-! ## Writing `h` as `X · hQ` -/

section Germ

variable {R : Type*} [CommRing R]

/-- The germ of `h = 1 - f` at the origin: `h = X · hQ` with `[t^j] hQ = (-1)^j d_{j+1}`. -/
noncomputable def hSeriesQ (d : ℕ → R) : PowerSeries R :=
  PowerSeries.mk fun j => (-1) ^ j * d (j + 1)

@[simp] theorem constantCoeff_hSeriesQ (d : ℕ → R) :
    PowerSeries.constantCoeff (hSeriesQ d) = d 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, hSeriesQ, PowerSeries.coeff_mk]
  norm_num

theorem X_mul_hSeriesQ (d : ℕ → R) : PowerSeries.X * hSeriesQ d = hSeries d := by
  refine PowerSeries.ext fun j => ?_
  rcases j with _ | j
  · rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul,
      PowerSeries.constantCoeff_X, zero_mul, coeff_hSeries, ite_eq_left rfl]
  · rw [PowerSeries.coeff_succ_X_mul, hSeriesQ, PowerSeries.coeff_mk, coeff_hSeries,
      ite_eq_right (by omega : ¬ j + 1 = 0)]
    ring

end Germ

/-! ## Reflecting a product of monic linears -/

section Reflect

private theorem reverse_prod {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℝ) :
    (∏ i ∈ s, f i).reverse = ∏ i ∈ s, (f i).reverse := by
  classical
  induction s using Finset.induction with
  | empty =>
    rw [Finset.prod_empty, Finset.prod_empty, ← Polynomial.C_1, Polynomial.reverse_C]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Polynomial.reverse_mul_of_domain, ih]

private theorem reverse_X_sub_C (a : ℝ) :
    (Polynomial.X - Polynomial.C a).reverse = 1 - Polynomial.C a * Polynomial.X := by
  have hsub : (Polynomial.X - Polynomial.C a : Polynomial ℝ)
      = Polynomial.X + Polynomial.C (-a) := by rw [map_neg]; ring
  rw [Polynomial.reverse, Polynomial.natDegree_X_sub_C, hsub, Polynomial.reflect_add,
    Polynomial.reflect_one_X, Polynomial.reflect_C, map_neg, pow_one]
  ring

/-- **`eq:Rn` on a factored `Q_n`.**  Reflecting a product of `m` monic linear factors in the
degree `m` turns each `X - x_i` into `1 - x_i X`.  `Polynomial.reverse` is multiplicative over
an integral domain, and at this product `reflect m` *is* `reverse`. -/
theorem reflect_prod_X_sub_C {ι : Type*} (s : Finset ι) (x : ι → ℝ) :
    Polynomial.reflect s.card (∏ i ∈ s, (Polynomial.X - Polynomial.C (x i)))
      = ∏ i ∈ s, (1 - Polynomial.C (x i) * Polynomial.X) := by
  have hdeg : (∏ i ∈ s, (Polynomial.X - Polynomial.C (x i))).natDegree = s.card := by
    rw [Polynomial.natDegree_prod _ _ fun i _ => Polynomial.X_sub_C_ne_zero (x i)]
    simp
  rw [← hdeg, ← Polynomial.reverse, reverse_prod]
  exact Finset.prod_congr rfl fun i _ => reverse_X_sub_C (x i)

theorem reflect_prod_X_sub_C_fin {m : ℕ} (x : Fin m → ℝ) :
    Polynomial.reflect m (∏ i : Fin m, (Polynomial.X - Polynomial.C (x i)))
      = ∏ i : Fin m, (1 - Polynomial.C (x i) * Polynomial.X) := by
  have h := reflect_prod_X_sub_C (Finset.univ : Finset (Fin m)) x
  rwa [Finset.card_univ, Fintype.card_fin] at h

end Reflect

/-! ## The factorization of `Q_n` over its zeros -/

section Factorization

/-- The zeros listed by a Sturm family are exactly the root multiset: each is a root, each is
simple, the list is exhaustive, and its length matches the degree. -/
private theorem roots_eq_map {Q : ℕ → Polynomial ℝ} {m : ℕ} {x : Fin m → ℝ}
    (hx : Shields.IsSturmRoots Q 0 1 m x) :
    (Q m).roots = Multiset.map x (Finset.univ : Finset (Fin m)).val := by
  classical
  refine (Multiset.eq_of_le_of_card_le ?_ ?_).symm
  · refine Multiset.le_iff_count.2 fun a => ?_
    rcases eq_or_ne (Multiset.count a (Multiset.map x (Finset.univ : Finset (Fin m)).val)) 0 with
      h0 | h0
    · rw [h0]; exact Nat.zero_le _
    · obtain ⟨i, -, rfl⟩ : ∃ i ∈ (Finset.univ : Finset (Fin m)), x i = a := by
        by_contra hc
        refine h0 (Multiset.count_eq_zero.2 fun hmem => ?_)
        obtain ⟨i, hi, hia⟩ := Multiset.mem_map.1 hmem
        exact hc ⟨i, hi, hia⟩
      have hfil : (Finset.univ : Finset (Fin m)).val.filter (fun b => x i = x b) = {i} := by
        refine (Multiset.Nodup.ext
          (Multiset.Nodup.filter _ (Finset.univ : Finset (Fin m)).nodup)
          (Multiset.nodup_singleton i)).2 fun b => ?_
        simp only [Multiset.mem_filter, Multiset.mem_singleton, Finset.mem_val,
          Finset.mem_univ, true_and]
        exact ⟨fun hb => (hx.mono.injective hb).symm, fun hb => by rw [hb]⟩
      have hcount : Multiset.count (x i) (Multiset.map x (Finset.univ : Finset (Fin m)).val)
          = 1 := by
        rw [Multiset.count_map, hfil, Multiset.card_singleton]
      rw [hcount, Polynomial.count_roots]
      exact (hx.simple i).ge
  · rw [hx.card, Multiset.card_map]
    simp

/-- **`Q_{m+1}` factors over its zeros.**  Monic, and with as many simple interior zeros as its
degree, so `eq:Rn` has an honest product to reflect. -/
theorem eq_prod_X_sub_C_of_sturmRoots {d : ℕ → ℝ} (hd1 : d 1 ≠ 0) {m : ℕ} {x : Fin m → ℝ}
    (hx : Shields.IsSturmRoots (sturmQ d) 0 1 m x) :
    sturmQ d m = ∏ i : Fin m, (Polynomial.X - Polynomial.C (x i)) := by
  have h := Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq (monic_sturmQ hd1 m)
    (by rw [hx.card, natDegree_sturmQ hd1])
  rw [← h, roots_eq_map hx, Multiset.map_map, Finset.prod_eq_multiset_prod]
  rfl

/-- **`eq:Rn` at a symbol.**  The reversed polynomial `R_{m+1}(w) = w^m Q_{m+1}(1/w)` factors as
`∏_i (1 - x_i w)` over the zeros the Sturm family supplies. -/
theorem revPoly_eq_prod_of_sturmRoots {d : ℕ → ℝ} (hd1 : d 1 ≠ 0) {m : ℕ} {x : Fin m → ℝ}
    (hx : Shields.IsSturmRoots (sturmQ d) 0 1 m x) :
    revPoly (hSeries d) (d 1)⁻¹ (m + 1)
      = ∏ i : Fin m, (1 - Polynomial.C (x i) * Polynomial.X) := by
  have h1 : revPoly (hSeries d) (d 1)⁻¹ (m + 1) = Polynomial.reflect m (sturmQ d m) := by
    rw [revPoly, Nat.add_sub_cancel, sturmQ]
  rw [h1, eq_prod_X_sub_C_of_sturmRoots hd1 hx, reflect_prod_X_sub_C_fin]

end Factorization

/-! ## `thm:power-sums` at a symbol -/

section Unconditional

variable {d : ℕ → ℝ}

/-- **`thm:power-sums`, convergence half, with no root hypothesis.**

The empirical measures of the zeros of the `Q_n` converge weakly to a probability measure on
`[0,1]` whose `ℓ`-th moment is `m_ℓ`, and the containment of the zeros in `[0,1]` is *derived*:
it is `SturmPencil.root_mem_Ioo_sturmQ`, the T-system route, rather than the quoted
Brändén--Leite theorem.  The hypotheses are the same minor-positivity conditions
`isSturmFamily_sturmQ` asks for.

The measure's moments are those of `eq:moments` computed from the germ `hQ = hSeriesQ d`; the
compositional inverse `chiQ` and its unit inverse are constructed, not assumed. -/
theorem exists_tendsto_empirical_of_symbol (hd0 : d 0 = 1)
    (hTN : IsTN (toeplitzMat (extendZ d)))
    (hd : ∀ n, 1 ≤ n → 0 < d n)
    (hΔ1 : ∀ n, 1 ≤ n → 0 < toeplitzMinor (extendZ d) n 1)
    (hΔ2 : ∀ n, 1 ≤ n → 0 < toeplitzMinor (extendZ d) n 2) :
    ∃ (chiQ : PowerSeries ℝ) (ρ : ∀ k : ℕ, Fin (k + 2 - 1) → ℝ)
      (μs : ℕ → ProbabilityMeasure ℝ) (μ : ProbabilityMeasure ℝ),
      (∀ k i, ρ k i ∈ Set.Ioo (0 : ℝ) 1) ∧
        (∀ k, (μs k : Measure ℝ) = empirical (ρ k)) ∧
        (μ : Measure ℝ) (Set.Icc 0 1)ᶜ = 0 ∧
        Tendsto μs atTop (𝓝 μ) ∧
        ∀ ℓ, 1 ≤ ℓ → ∫ p, p ^ ℓ ∂(μ : Measure ℝ) = scalarMoment (d 1) chiQ ℓ := by
  classical
  have hd1 : (0 : ℝ) < d 1 := hd 1 le_rfl
  have he : d 1 * (d 1)⁻¹ = 1 := mul_inv_cancel₀ hd1.ne'
  -- the germ, and its compositional inverse
  set hQ : PowerSeries ℝ := hSeriesQ d with hQdef
  have hd₁ : PowerSeries.constantCoeff hQ = d 1 := constantCoeff_hSeriesQ d
  obtain ⟨chiQ, -, hchi2⟩ :=
    exists_reconstruct (hQ := hQ) (by rw [hd₁]; exact hd1.ne'.isUnit)
  have hcc : PowerSeries.constantCoeff chiQ = (d 1)⁻¹ :=
    constantCoeff_chiQ hchi2 hd₁ he
  refine ⟨chiQ, ?_⟩
  -- the zeros, from the Sturm family
  have hfam := isSturmFamily_sturmQ hd0 hTN hd hΔ1 hΔ2
  choose ρ hρ using fun k : ℕ => Shields.exists_isSturmRoots hfam (k + 2 - 1)
  have hIoo : ∀ (k : ℕ) (i : Fin (k + 2 - 1)), ρ k i ∈ Set.Ioo (0 : ℝ) 1 :=
    fun k i => (hρ k).mem i
  -- the factorization of the reversed polynomial
  have hfac : ∀ k : ℕ, ((revPoly (PowerSeries.X * hQ) (d 1)⁻¹ (k + 2) : Polynomial ℝ) :
      PowerSeries ℝ) = ∏ i, (1 - PowerSeries.C (ρ k i) * PowerSeries.X) := by
    intro k
    have hpoly : revPoly (hSeries d) (d 1)⁻¹ (k + 2)
        = ∏ i : Fin (k + 2 - 1), (1 - Polynomial.C (ρ k i) * Polynomial.X) :=
      revPoly_eq_prod_of_sturmRoots hd1.ne' (hρ k)
    rw [hQdef, X_mul_hSeriesQ, hpoly, ← Polynomial.coeToPowerSeries.ringHom_apply, map_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Polynomial.coeToPowerSeries.ringHom_apply]
    simp [Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_mul, Polynomial.coe_C,
      Polynomial.coe_X]
  obtain ⟨μs, μ, hemp, hμ, hlim, hmom⟩ :=
    exists_tendsto_empirical_of_reversed
      (hQ := hQ) (chiQ := chiQ)
      (chiQinv := PowerSeries.invOfUnit chiQ (Units.mk0 _ (inv_ne_zero hd1.ne')))
      (d₁ := d 1) (e := (d 1)⁻¹)
      (PowerSeries.mul_invOfUnit chiQ _ (by rw [hcc]; rfl)) hchi2 hd₁ he ρ hfac
      (fun k i => Set.mem_Icc_of_Ioo (hIoo k i))
  exact ⟨ρ, μs, μ, hIoo, hemp, hμ, hlim, hmom⟩

end Unconditional

end EdreiRecon
