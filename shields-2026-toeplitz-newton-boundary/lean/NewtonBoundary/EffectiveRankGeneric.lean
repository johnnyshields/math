/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johnny Shields
-/
import NewtonBoundary.EffectiveRankForward
import NewtonBoundary.PolePartialFraction
import NewtonBoundary.GcdSemicontinuity

/-!
# `lem:appNF-effective-rank`, both directions, on the stratum

Formalizes `shields-2026-toeplitz-newton-boundary.tex`, appendix A (`app:Newton-proof`),
`lem:appNF-effective-rank` in full:

> `𝒥_k ≡ 0` on `Σ` `⟺` `r_{\mathrm{eff}}(λ) < k` generically on `Σ`.

`ExposedFamily` is the paper's hypothesis: an exposed pair `(P_λ, H_λ)` of constant degrees
`(r, ν)` with continuously varying coefficients, on a parameter stratum invariant under the
weighted scalings `eq:appNF-weighted-scaling`, recorded in the form the scalings take on the
pair,
`P_{λ(σ)}(z) = c^rP_λ(z/c)` and `H_{λ(σ)}(z) = c^νH_λ(z/c)` with `c = e^σ`.

`r_{\mathrm{eff}}(λ) ≥ k` is `REffGe`, stated as the absence of a common factor of degree
`r-k+1` — `\deg\gcd ≤ r-k` without naming a gcd.

The two halves are `Jk_eq_zero_of_not_rEffGe` (`EffectiveRankForward`, at the factorization
supplied by Bézout) and `exists_Jk_ne_zero_of_rEffGe` (`PolePartialFraction`, at the factored
form of `P_1` supplied by `exists_factored`).  Between them sits the step the paper states as
analytic geometry and this file discharges as topology: `\{r_{\mathrm{eff}} ≥ k\}` is **open**
(`GcdSemicontinuity`), so a set on which `r_{\mathrm{eff}} < k` holds *generically* misses
nothing — `Jk_eq_zero_iff_forall` is the same statement with "generically" deleted, and it is
equivalent.  The paper's "dense open subset on which the generic value is attained" is
therefore never produced: one point where `r_{\mathrm{eff}} ≥ k` is everything the converse
consumes, and openness supplies the rest.

The reduced pair the converse runs on is the Bézout one, `(H/g, P/g)` for `g` a generator of
`\mathrm{span}\{P,H\}`, and the relation `uP_1 + vH_1 = 1` is what gives `H_1(ζ_i) ≠ 0` at
every root of `P_1` — the "numerator vanishing at no node" that
`exists_scaled_Jk_ne_zero_of_factored` asks for.

Sorry-free.
-/

open Complex Finset Polynomial

open scoped Real

namespace NewtonBoundary

/-! ### Two facts about a single polynomial -/

/-- Every nonzero complex polynomial is a leading coefficient times a nodal polynomial on
distinct roots, with the multiplicities summing to the degree. -/
theorem exists_factored {Q : ℂ[X]} (_hQ : Q ≠ 0) :
    ∃ (p : ℕ) (ζ : Fin p → ℂ) (m : Fin p → ℕ), Function.Injective ζ ∧ (∀ i, 1 ≤ m i) ∧
      ∑ i, m i = Q.natDegree ∧ Q = C Q.leadingCoeff * nodalPoly ζ m := by
  classical
  have hcard : Multiset.card Q.roots = Q.natDegree :=
    (Polynomial.splits_iff_card_roots).mp (IsAlgClosed.splits Q)
  set s : Finset ℂ := Q.roots.toFinset with hs
  set e := s.equivFin with he
  refine ⟨s.card, fun i => (e.symm i : ℂ), fun i => Q.roots.count ((e.symm i : ℂ)), ?_, ?_, ?_, ?_⟩
  · intro i j hij
    exact e.symm.injective (Subtype.ext hij)
  · intro i
    rw [Multiset.one_le_count_iff_mem]
    exact Multiset.mem_toFinset.mp (e.symm i).2
  · rw [← hcard, ← Multiset.toFinset_sum_count_eq Q.roots]
    rw [← Finset.sum_coe_sort s (fun a => Q.roots.count a)]
    exact Equiv.sum_comp e.symm (fun x : s => Q.roots.count (x : ℂ))
  · rw [nodalPoly]
    conv_lhs => rw [← Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C hcard]
    congr 1
    rw [Finset.prod_multiset_map_count, ← hs,
      ← Finset.prod_coe_sort s (fun a => (X - C a) ^ Q.roots.count a)]
    exact (Equiv.prod_comp e.symm (fun x : s => (X - C (x : ℂ)) ^ Q.roots.count (x : ℂ))).symm

/-- A nonzero polynomial admits some contour: its roots are finitely many, hence bounded. -/
theorem exists_rootsInside {Q : ℂ[X]} (hQ : Q ≠ 0) : ∃ ρ : ℝ, 0 < ρ ∧ RootsInside Q ρ := by
  classical
  refine ⟨1 + ∑ a ∈ Q.roots.toFinset, ‖a‖, by positivity, fun z hz => ?_⟩
  have hmem : z ∈ Q.roots.toFinset :=
    Multiset.mem_toFinset.mpr (Polynomial.mem_roots'.mpr ⟨hQ, hz⟩)
  have hle := Finset.single_le_sum (f := fun a : ℂ => ‖a‖) (fun a _ => norm_nonneg a) hmem
  linarith

/-! ### The stratum -/

/-- An exposed pair on a parameter stratum invariant under the weighted scalings
`eq:appNF-weighted-scaling`.  The invariance is recorded by its effect on the pair: the roots
scale by `c` and the two polynomials pick up `c^r` and `c^ν`, which is exactly the weighted
homogeneity of `eq:appNF-P` and `eq:appNF-H`. -/
structure ExposedFamily (Λ : Type*) [TopologicalSpace Λ] where
  /-- The denominator face `eq:appNF-P`. -/
  P : Λ → ℂ[X]
  /-- The numerator face `eq:appNF-H`. -/
  H : Λ → ℂ[X]
  /-- The degree of the denominator face, constant on the stratum. -/
  r : ℕ
  /-- The degree of the numerator face, constant on the stratum. -/
  ν : ℕ
  degP : ∀ l, (P l).natDegree = r
  degH : ∀ l, (H l).natDegree = ν
  P_ne : ∀ l, P l ≠ 0
  H_ne : ∀ l, H l ≠ 0
  contP : ∀ i, Continuous fun l => (P l).coeff i
  contH : ∀ i, Continuous fun l => (H l).coeff i
  /-- The weighted scaling `λ ↦ λ(σ)`, indexed by `c = e^σ`. -/
  act : ℂ → Λ → Λ
  actP : ∀ {c : ℂ}, c ≠ 0 → ∀ (l : Λ) (z : ℂ), (P (act c l)).eval z = c ^ r * (P l).eval (z / c)
  actH : ∀ {c : ℂ}, c ≠ 0 → ∀ (l : Λ) (z : ℂ), (H (act c l)).eval z = c ^ ν * (H l).eval (z / c)

namespace ExposedFamily

variable {Λ : Type*} [TopologicalSpace Λ]

/-- `r_{\mathrm{eff}}(λ) ≥ k`, as the absence of a common factor of degree `r-k+1`. -/
def REffGe (F : ExposedFamily Λ) (l : Λ) (k : ℕ) : Prop :=
  ¬ HasCommonFactor (F.P l) (F.H l) (F.r - k + 1)

/-- **`\deg\gcd` is upper semicontinuous on the stratum**, so `\{r_{\mathrm{eff}} ≥ k\}` is
open.  This is the paper's "the generic value is attained on a dense open subset", with the
analytic set replaced by a closed one and analyticity by continuity. -/
theorem isOpen_rEffGe (F : ExposedFamily Λ) (k : ℕ) : IsOpen {l | F.REffGe l k} :=
  isOpen_not_hasCommonFactor F.contP F.contH F.degP F.degH F.P_ne F.H_ne

/-- On an open set, "generically" is free: if `r_{\mathrm{eff}} < k` on a dense subset of the
stratum then it holds at every point. -/
theorem not_rEffGe_of_dense (F : ExposedFamily Λ) {k : ℕ} (hd : Dense {l | ¬ F.REffGe l k})
    (l : Λ) : ¬ F.REffGe l k := by
  have hemp : {l | F.REffGe l k} = ∅ :=
    (F.isOpen_rEffGe k).interior_eq.symm.trans (interior_eq_empty_iff_dense_compl.2 hd)
  exact Set.eq_empty_iff_forall_notMem.mp hemp l

/-! ### The forward implication -/

/-- **`r_{\mathrm{eff}}(λ) < k` forces `𝒥_k(λ) = 0`.**  A common factor of degree `r-k+1`
leaves a cofactor of degree below `k`, which is what `EffectiveRankForward` consumes. -/
theorem Jk_eq_zero_of_not_rEffGe (F : ExposedFamily Λ) {l : Λ} {k : ℕ} (h : ¬ F.REffGe l k)
    {ρ : ℝ} (hρ : 0 < ρ) (hP : RootsInside (F.P l) ρ) : Jk (F.H l) (F.P l) k ρ = 0 := by
  rw [REffGe, not_not] at h
  obtain ⟨g, ⟨P₁, hP₁⟩, ⟨H₁, hH₁⟩, hdg⟩ := h
  have hP0 := F.P_ne l
  have hg : g ≠ 0 := fun hz => hP0 (by rw [hP₁, hz, zero_mul])
  have hP₁0 : P₁ ≠ 0 := fun hz => hP0 (by rw [hP₁, hz, mul_zero])
  have hdeg : (F.P l).natDegree = g.natDegree + P₁.natDegree := by
    rw [hP₁, Polynomial.natDegree_mul hg hP₁0]
  have hgle : g.natDegree ≤ F.r := by
    rw [← F.degP l]; exact Polynomial.natDegree_le_of_dvd ⟨P₁, hP₁⟩ hP0
  rw [F.degP l] at hdeg
  exact Jk_eq_zero_of_commonFactor hρ hP hP₁ hH₁ (by omega)

/-! ### The converse -/

/-- **`r_{\mathrm{eff}}(λ^0) ≥ k` puts some point of the scaling orbit at `𝒥_k ≠ 0`.**  The
reduced pair is the Bézout one: `g` generates `\mathrm{span}\{P,H\}`, so `uP_1 + vH_1 = 1` and
`H_1` vanishes at no root of `P_1`, and `\deg P_1 = r - \deg g ≥ k`.  Factoring `P_1` over `\C`
supplies the nodes and multiplicities, and the scaling relation supplies the family. -/
theorem exists_Jk_ne_zero_of_rEffGe (F : ExposedFamily Λ) {l₀ : Λ} {k : ℕ} (hk : k ≤ F.r)
    (h : F.REffGe l₀ k) :
    ∃ (c : ℂ) (ρ : ℝ), c ≠ 0 ∧ 0 < ρ ∧ RootsInside (F.P (F.act c l₀)) ρ ∧
      Jk (F.H (F.act c l₀)) (F.P (F.act c l₀)) k ρ ≠ 0 := by
  classical
  obtain ⟨g, u, v, ⟨P₁, hP₁⟩, ⟨H₁, hH₁⟩, huv⟩ := exists_bezout (F.P l₀) (F.H l₀)
  have hP0 := F.P_ne l₀
  have hH0 := F.H_ne l₀
  have hg : g ≠ 0 := fun hz => hP0 (by rw [hP₁, hz, zero_mul])
  have hP₁0 : P₁ ≠ 0 := fun hz => hP0 (by rw [hP₁, hz, mul_zero])
  have hH₁0 : H₁ ≠ 0 := fun hz => hH0 (by rw [hH₁, hz, mul_zero])
  have hone : u * P₁ + v * H₁ = 1 := by
    refine mul_left_cancel₀ hg ?_
    rw [mul_one]
    calc g * (u * P₁ + v * H₁) = u * (g * P₁) + v * (g * H₁) := by ring
      _ = u * F.P l₀ + v * F.H l₀ := by rw [← hP₁, ← hH₁]
      _ = g := huv
  -- the Bézout generator is small, so the cofactor is big
  have hgdeg : ¬ (F.r - k + 1 ≤ g.natDegree) := fun hle => h ⟨g, ⟨P₁, hP₁⟩, ⟨H₁, hH₁⟩, hle⟩
  have hdeg : (F.P l₀).natDegree = g.natDegree + P₁.natDegree := by
    rw [hP₁, Polynomial.natDegree_mul hg hP₁0]
  rw [F.degP l₀] at hdeg
  have hP₁deg : k ≤ P₁.natDegree := by omega
  -- factor the cofactor
  obtain ⟨p, ζ, m, hζ, hm, hsum, hfac⟩ := exists_factored hP₁0
  set lc := P₁.leadingCoeff with hlcdef
  have hlc : lc ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hP₁0
  have hkm : k ≤ ∑ i, m i := by rw [hsum]; exact hP₁deg
  -- the numerator vanishes at no node
  have hnode : ∀ i, P₁.eval (ζ i) = 0 := by
    intro i
    rw [hfac, Polynomial.eval_mul, eval_nodalPoly]
    refine mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ i) ?_)
    exact pow_eq_zero_iff (by have := hm i; omega) |>.mpr (sub_self (ζ i))
  have hHζ : ∀ i, (C lc⁻¹ * H₁).eval (ζ i) ≠ 0 := by
    intro i hzero
    rw [Polynomial.eval_mul, Polynomial.eval_C, mul_eq_zero] at hzero
    have hH₁z : H₁.eval (ζ i) = 0 := hzero.resolve_left (inv_ne_zero hlc)
    have := congrArg (fun q : ℂ[X] => q.eval (ζ i)) hone
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_one, hnode i,
      hH₁z, mul_zero, add_zero] at this
    exact zero_ne_one this
  -- a contour for the base parameter
  obtain ⟨ρ, hρ, hroots0⟩ := exists_rootsInside hP0
  have hζρ : ∀ i, ζ i ∈ Metric.ball (0 : ℂ) ρ := by
    intro i
    rw [Metric.mem_ball, dist_zero_right]
    refine hroots0 (ζ i) ?_
    rw [hP₁, Polynomial.eval_mul, hnode i, mul_zero]
  -- the scaled family
  have hrootsc : ∀ c : ℂ, c ≠ 0 → RootsInside (F.P (F.act c l₀)) (‖c‖ * ρ) := by
    intro c hc z hz
    rw [F.actP hc l₀ z] at hz
    have h0 : (F.P l₀).eval (z / c) = 0 := by
      rcases mul_eq_zero.mp hz with h | h
      · exact absurd h (pow_ne_zero _ hc)
      · exact h
    have := hroots0 _ h0
    rw [norm_div] at this
    have hcn : 0 < ‖c‖ := norm_pos_iff.mpr hc
    calc ‖z‖ = ‖c‖ * (‖z‖ / ‖c‖) := by field_simp
      _ < ‖c‖ * ρ := by exact mul_lt_mul_of_pos_left this hcn
  have hfam : ∀ c : ℂ, c ≠ 0 → ∀ z ∈ Metric.sphere (0 : ℂ) (‖c‖ * ρ),
      (F.H (F.act c l₀)).eval z / (F.P (F.act c l₀)).eval z
        = (c ^ F.ν * (c ^ F.r)⁻¹) *
          ((C lc⁻¹ * H₁).eval (z / c) / (nodalPoly ζ m).eval (z / c)) := by
    intro c hc z hz
    rw [Metric.mem_sphere, dist_zero_right] at hz
    have hcn : 0 < ‖c‖ := norm_pos_iff.mpr hc
    have hw : ‖z / c‖ = ρ := by rw [norm_div, hz]; field_simp
    have hPw : (F.P l₀).eval (z / c) ≠ 0 := eval_ne_zero_of_rootsInside hroots0 hw
    have hgw : g.eval (z / c) ≠ 0 := fun hzz =>
      hPw (by rw [hP₁, Polynomial.eval_mul, hzz, zero_mul])
    have hP₁w : P₁.eval (z / c) ≠ 0 := fun hzz =>
      hPw (by rw [hP₁, Polynomial.eval_mul, hzz, mul_zero])
    have hnodw : (nodalPoly ζ m).eval (z / c) ≠ 0 := by
      intro hzz
      apply hP₁w
      rw [hfac, Polynomial.eval_mul, hzz, mul_zero]
    have hfacw : P₁.eval (z / c) = lc * (nodalPoly ζ m).eval (z / c) := by
      conv_lhs => rw [hfac]
      rw [Polynomial.eval_mul, Polynomial.eval_C]
    rw [F.actP hc l₀ z, F.actH hc l₀ z, hP₁, hH₁, Polynomial.eval_mul, Polynomial.eval_mul,
      hfacw, Polynomial.eval_mul, Polynomial.eval_C]
    have hcr : (c : ℂ) ^ F.r ≠ 0 := pow_ne_zero _ hc
    field_simp
  obtain ⟨c, hc, hJ⟩ := exists_scaled_Jk_ne_zero_of_factored hζ hm hHζ hkm hρ hζρ
    (Afun := fun c => c ^ F.ν * (c ^ F.r)⁻¹)
    (fun c hc => mul_ne_zero (pow_ne_zero _ hc) (inv_ne_zero (pow_ne_zero _ hc)))
    hrootsc hfam
  exact ⟨c, ‖c‖ * ρ, hc, mul_pos (norm_pos_iff.mpr hc) hρ, hrootsc c hc, hJ⟩

/-! ### The lemma -/

/-- **`lem:appNF-effective-rank`.**  `𝒥_k ≡ 0` on the stratum exactly when
`r_{\mathrm{eff}} < k` at every point of it, with no hypothesis on the multiplicities.  This
is the paper's statement with "generically" deleted, which `Jk_eq_zero_iff` shows is the same
statement. -/
theorem Jk_eq_zero_iff_forall (F : ExposedFamily Λ) {k : ℕ} (hk : k ≤ F.r) :
    (∀ (l : Λ) (ρ : ℝ), 0 < ρ → RootsInside (F.P l) ρ → Jk (F.H l) (F.P l) k ρ = 0)
      ↔ ∀ l : Λ, ¬ F.REffGe l k := by
  constructor
  · intro hzero l hl
    obtain ⟨c, ρ, hc, hρ, hroots, hJ⟩ := F.exists_Jk_ne_zero_of_rEffGe hk hl
    exact hJ (hzero _ ρ hρ hroots)
  · intro hgen l ρ hρ hP
    exact F.Jk_eq_zero_of_not_rEffGe (hgen l) hρ hP

/-- **`lem:appNF-effective-rank` as the paper states it**: `𝒥_k ≡ 0` on `Σ` iff
`r_{\mathrm{eff}} < k` *generically* on `Σ`.  The generic form and the pointwise form of
`Jk_eq_zero_iff_forall` agree because `\{r_{\mathrm{eff}} ≥ k\}` is open. -/
theorem Jk_eq_zero_iff (F : ExposedFamily Λ) {k : ℕ} (hk : k ≤ F.r) :
    (∀ (l : Λ) (ρ : ℝ), 0 < ρ → RootsInside (F.P l) ρ → Jk (F.H l) (F.P l) k ρ = 0)
      ↔ Dense {l | ¬ F.REffGe l k} := by
  rw [F.Jk_eq_zero_iff_forall hk]
  refine ⟨fun hall => ?_, fun hd => F.not_rEffGe_of_dense hd⟩
  have : {l : Λ | ¬ F.REffGe l k} = Set.univ := Set.eq_univ_of_forall hall
  rw [this]
  exact dense_univ

/-! ### Non-vacuity -/

/-- The hypotheses of `ExposedFamily` are jointly satisfiable: the simple pencil
`P_λ = z - λ`, `H_λ = 1` on `Λ = \C`, with the scaling `λ(σ) = cλ` of weight `μ = 1`. -/
noncomputable def simplePencil : ExposedFamily ℂ where
  P := fun l => X - C l
  H := fun _ => 1
  r := 1
  ν := 0
  degP := fun l => Polynomial.natDegree_X_sub_C l
  degH := fun _ => Polynomial.natDegree_one
  P_ne := fun l => Polynomial.X_sub_C_ne_zero l
  H_ne := fun _ => one_ne_zero
  contP := by
    intro i
    by_cases hi : i = 0
    · subst hi
      simp only [Polynomial.coeff_sub, Polynomial.coeff_X_zero, Polynomial.coeff_C_zero]
      exact continuous_const.sub continuous_id
    · have hconst : ∀ l : ℂ, (X - C l).coeff i = (X : ℂ[X]).coeff i := fun l => by
        rw [Polynomial.coeff_sub, Polynomial.coeff_C, ite_eq_right hi, sub_zero]
      simp only [hconst]
      exact continuous_const
  contH := fun _ => continuous_const
  act := fun c l => c * l
  actP := by
    intro c hc l z
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, pow_one]
    field_simp
  actH := by
    intro c hc l z
    simp

/-- On the simple pencil the converse's hypothesis holds everywhere: `r_{\mathrm{eff}} ≡ 1`,
because the numerator is a unit and admits no common factor of positive degree.  So
`exists_Jk_ne_zero_of_rEffGe` is not vacuous. -/
theorem simplePencil_rEffGe (l : ℂ) : simplePencil.REffGe l 1 := by
  rintro ⟨g, -, hgH, hdg⟩
  have hle : g.natDegree ≤ (1 : ℂ[X]).natDegree :=
    Polynomial.natDegree_le_of_dvd hgH one_ne_zero
  rw [Polynomial.natDegree_one] at hle
  omega

end ExposedFamily

end NewtonBoundary
