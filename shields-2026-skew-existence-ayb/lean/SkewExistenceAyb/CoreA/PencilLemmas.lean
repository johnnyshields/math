/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.CoreA.Installation

/-!
# Pencils over `ℚ[t]`

The algebra of the pencil comparison in the proof of `lem:sign-installations`.

* `installW`: the installation matrix with arbitrary weights on the neutral rows.
* `irreducible_of_pencil`: a pencil with irreducible value at `t = 0` and one monomial
  independent of `t` is irreducible.
* `det_eq_linear_in_entry`: a determinant is linear in an entry occurring once.
-/

namespace SkewExistenceAyb

open Finset Matrix SkewGluing

/-- The matrix of the pencil: rows `B ⊔ S`, columns `A ⊔ S`, the neutral equations
`u_s + z_s (L u)_s = 0`, `L = T - 1`. -/
def installW {R α β σ ι : Type*} [CommRing R] [DecidableEq ι] (T : Matrix ι ι R) (rB : β → ι)
    (cA : α → ι) (p : σ → ι) (z : σ → R) : Matrix (β ⊕ σ) (α ⊕ σ) R :=
  Matrix.of fun r c =>
    match r with
    | Sum.inl b => (T - 1) (rB b) (Sum.elim cA p c)
    | Sum.inr s => (1 : Matrix ι ι R) (p s) (Sum.elim cA p c)
        + z s * (T - 1) (p s) (Sum.elim cA p c)

theorem installW_map {R R' α β σ ι : Type*} [CommRing R] [CommRing R'] [DecidableEq ι]
    (φ : R →+* R') (T : Matrix ι ι R) (rB : β → ι) (cA : α → ι) (p : σ → ι) (z : σ → R) :
    (installW T rB cA p z).map φ = installW (T.map φ) rB cA p (fun s => φ (z s)) := by
  have one : ∀ i j : ι, φ ((1 : Matrix ι ι R) i j) = (1 : Matrix ι ι R') i j := fun i j => by
    rw [one_apply, one_apply, apply_ite φ, map_one, map_zero]
  ext r c
  rcases r with b | s <;>
    simp only [installW, map_apply, of_apply, Matrix.sub_apply, map_add, map_mul, map_sub, one]

theorem installW_bool {R α β σ ι : Type*} [CommRing R] [DecidableEq ι] (T : Matrix ι ι R)
    (rB : β → ι) (cA : α → ι) (p : σ → ι) (f : σ → Bool) :
    installW T rB cA p (fun s => if f s then 1 else 0) = installMatrix T rB cA p f := rfl

/-- A determinant in which the entry `(r₀, c₀)` is changed by `x` changes linearly in `x`. -/
theorem det_eq_linear_in_entry {R n : Type*} [CommRing R] [Fintype n] [DecidableEq n]
    (M : Matrix n n R) (r₀ : n) (v w : n → R) (x : R) (h : M r₀ = v + x • w) :
    M.det = (M.updateRow r₀ v).det + x * (M.updateRow r₀ w).det := by
  conv_lhs => rw [← updateRow_eq_self M r₀, h]
  rw [det_updateRow_add, det_updateRow_smul]

/-- Coefficientwise, a polynomial over `ℚ[t]` whose value at `t = 0` is an irreducible `D₀` and
which has one monomial independent of `t` with nonzero coefficient is irreducible, provided it is
weighted homogeneous for positive weights. -/
theorem irreducible_of_pencil {σ : Type*} (wt : σ → ℕ) (hwt : ∀ k, 0 < wt k)
    {f : MvPolynomial σ (Polynomial ℚ)} {w : ℕ}
    (hf : MvPolynomial.IsWeightedHomogeneous wt f w)
    (h0 : Irreducible (MvPolynomial.map (Polynomial.evalRingHom (0 : ℚ)) f))
    {d : σ →₀ ℕ} {q : ℚ} (hq : q ≠ 0) (hd : f.coeff d = Polynomial.C q) : Irreducible f := by
  classical
  set ev := MvPolynomial.map (σ := σ) (Polynomial.evalRingHom (0 : ℚ)) with hev
  -- factors of a homogeneous polynomial are homogeneous: rescale the letters by powers of `λ`
  set sc : MvPolynomial σ (Polynomial ℚ) →+* Polynomial (MvPolynomial σ (Polynomial ℚ)) :=
    MvPolynomial.eval₂Hom (Polynomial.C.comp MvPolynomial.C)
      (fun k => Polynomial.C (MvPolynomial.X k) * Polynomial.X ^ wt k) with hsc
  have sc_mono : ∀ (e : σ →₀ ℕ) (a : Polynomial ℚ), sc (MvPolynomial.monomial e a)
      = Polynomial.monomial (Finsupp.weight wt e) (MvPolynomial.monomial e a) := by
    intro e a
    rw [hsc, MvPolynomial.eval₂Hom_monomial, ← Polynomial.C_mul_X_pow_eq_monomial,
      MvPolynomial.monomial_eq (s := e)]
    simp only [RingHom.coe_comp, Function.comp_apply, map_mul, map_finsuppProd, mul_pow, map_pow,
      Finsupp.prod_mul, Finsupp.weight_apply, mul_assoc]
    congr 2
    rw [Finsupp.sum, ← Finset.prod_pow_eq_pow_sum, Finsupp.prod]
    refine prod_congr rfl fun k _ => ?_
    rw [← pow_mul, smul_eq_mul, mul_comm]
  have sc_one : ∀ g, (sc g).eval 1 = g := by
    intro g
    induction g using MvPolynomial.induction_on' with
    | monomial e a => rw [sc_mono, Polynomial.eval_monomial, one_pow, mul_one]
    | add p r hp hr => rw [map_add, Polynomial.eval_add, hp, hr]
  have sc_hom : sc f = Polynomial.monomial w f := by
    have key : ∀ e ∈ f.support, sc (MvPolynomial.monomial e (f.coeff e))
        = Polynomial.monomial w (MvPolynomial.monomial e (f.coeff e)) := fun e he => by
      rw [sc_mono, hf (MvPolynomial.mem_support_iff.1 he)]
    conv_lhs => rw [f.as_sum, map_sum, sum_congr rfl key]
    rw [← map_sum, ← f.as_sum]
  have hf0 : f ≠ 0 := fun h => by
    rw [h] at hd
    change (0 : Polynomial ℚ) = _ at hd
    rw [eq_comm, Polynomial.C_eq_zero] at hd
    exact hq hd
  refine ⟨fun hu => ?_, fun g1 g2 e => ?_⟩
  · exact h0.not_isUnit (hu.map ev)
  have main : ∀ g1 g2, f = g1 * g2 → IsUnit (ev g1) → IsUnit g1 := by
    intro g1 g2 e hu
    have hg1 : g1 ≠ 0 := fun h => hf0 (by rw [e, h, zero_mul])
    have hg2 : g2 ≠ 0 := fun h => hf0 (by rw [e, h, mul_zero])
    have s1 : sc g1 ≠ 0 := fun h => hg1 (by rw [← sc_one g1, h, Polynomial.eval_zero])
    have s2 : sc g2 ≠ 0 := fun h => hg2 (by rw [← sc_one g2, h, Polynomial.eval_zero])
    have prod : sc g1 * sc g2 = Polynomial.monomial w f := by rw [← map_mul, ← e, sc_hom]
    have hdeg : (sc g1).natDegree + (sc g2).natDegree = w := by
      rw [← Polynomial.natDegree_mul s1 s2, prod, Polynomial.natDegree_monomial_eq w hf0]
    have htr : (sc g1).natTrailingDegree + (sc g2).natTrailingDegree = w := by
      rw [← Polynomial.natTrailingDegree_mul s1 s2, prod, Polynomial.natTrailingDegree_monomial hf0]
    have l1 := Polynomial.natTrailingDegree_le_natDegree (sc g1)
    have l2 := Polynomial.natTrailingDegree_le_natDegree (sc g2)
    have mono : sc g1 = Polynomial.monomial (sc g1).natDegree (sc g1).leadingCoeff := by
      refine Polynomial.ext fun k => ?_
      rw [Polynomial.coeff_monomial]
      split_ifs with hk
      · rw [← hk, Polynomial.coeff_natDegree]
      rcases lt_or_gt_of_ne hk with h | h
      · exact Polynomial.coeff_eq_zero_of_natDegree_lt h
      · exact Polynomial.coeff_eq_zero_of_lt_natTrailingDegree (by omega)
    have hlead : (sc g1).leadingCoeff = g1 := by
      have := sc_one g1
      rw [mono, Polynomial.eval_monomial, one_pow, mul_one] at this
      exact this
    -- every monomial of `g₁` has the same weight
    have hom : MvPolynomial.IsWeightedHomogeneous wt g1 (sc g1).natDegree := by
      intro e' he'
      set m := (sc g1).natDegree with hm
      have h1 : sc g1 = Polynomial.monomial m g1 := by rw [mono, hlead]
      have h2 : sc g1 = ∑ e'' ∈ g1.support,
          Polynomial.monomial (Finsupp.weight wt e'') (MvPolynomial.monomial e'' (g1.coeff e'')) := by
        conv_lhs => rw [g1.as_sum, map_sum]
        exact sum_congr rfl fun e'' _ => sc_mono _ _
      by_contra hne
      have h3 := congrArg (fun P : Polynomial (MvPolynomial σ (Polynomial ℚ)) =>
        (P.coeff (Finsupp.weight wt e')).coeff e') (h2.symm.trans h1)
      simp only [Polynomial.finset_sum_coeff, Polynomial.coeff_monomial, MvPolynomial.coeff_sum]
        at h3
      rw [ite_eq_right (Ne.symm hne), MvPolynomial.coeff_zero, sum_eq_single e'] at h3
      · rw [ite_eq_left rfl, MvPolynomial.coeff_monomial, ite_eq_left rfl] at h3
        exact he' h3
      · intro e'' _ hne'
        split_ifs
        · rw [MvPolynomial.coeff_monomial, ite_eq_right hne']
        · rfl
      · intro hns
        exact absurd (MvPolynomial.mem_support_iff.2 he') hns
    -- its value at `t = 0` is a nonzero constant, so the weight is zero
    obtain ⟨r, hr, hr'⟩ := (MvPolynomial.isUnit_iff_eq_C_of_isReduced.1 hu)
    have hc0 : g1.coeff 0 ≠ 0 := fun h => by
      have h1 := congrArg (fun P : MvPolynomial σ ℚ => P.coeff 0) hr'
      rw [hev, MvPolynomial.coeff_map, h, map_zero, MvPolynomial.coeff_zero_C] at h1
      exact hr.ne_zero h1.symm
    have hm0 : (sc g1).natDegree = 0 := by
      have := hom hc0
      rw [map_zero] at this
      exact this.symm
    have hC : g1 = MvPolynomial.C (g1.coeff 0) := by
      ext1 e'
      rw [MvPolynomial.coeff_C]
      split_ifs with h
      · rw [h]
      by_contra hne
      have h1 := hom hne
      rw [hm0] at h1
      refine h (Finsupp.ext fun k => ?_).symm
      rw [Finsupp.zero_apply]
      by_contra hk
      have h2 := Finsupp.le_weight wt (s := k) (hwt k).ne' e'
      have := hwt k
      omega
    have hdvd : g1.coeff 0 ∣ Polynomial.C q := by
      rw [← hd, e]
      conv_rhs => rw [hC]
      rw [MvPolynomial.coeff_C_mul]
      exact dvd_mul_right _ _
    rw [hC]
    exact (isUnit_of_dvd_unit hdvd (Polynomial.isUnit_C.2 hq.isUnit)).map MvPolynomial.C
  have h1 : ev f = ev g1 * ev g2 := by rw [e, map_mul]
  rcases h0.isUnit_or_isUnit h1 with h | h
  · exact Or.inl (main g1 g2 e h)
  · exact Or.inr (main g2 g1 (e.trans (mul_comm _ _)) h)

end SkewExistenceAyb
