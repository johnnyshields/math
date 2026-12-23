-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Aligned/IntegralContent.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Aligned/IntegralContent.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Aligned/IntegralContent.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Aligned.Statements
import SkewMarkedFactor.SchurPrimitive
import SkewClassInflation.TriangularSubstitution
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Data.ZMod.Basic

/-!
# Integer content, Gauss's lemma, and primitive pivot images

Supports `prop:full-image` in `shields-2026-skew-ribbon-period.tex` (`app:aligned`), the
primitivity clauses: "the same primitive pivot argument modulo each integer prime shows that
`Φ(P)` is primitive.  Gauss's lemma makes `L` primitive after absorbing the original rational
scalar."

An integral rational polynomial lifts to `ℤ[h]` (`liftZ`), and it is primitive exactly when no
`C p` with `p` prime divides the lift.  Since `C p` is prime in `ℤ[h]` (`MvPolynomial.prime_C_iff`),
a product of primitive integral polynomials is primitive, and a rational multiple of a primitive
integral polynomial that is again primitive integral is `±` it.  A triangular pivot substitution
`h_j ↦ c_j h_{jp+w} + d_j` with `c_j` primitive and `d_j` integral reduces modulo each prime to a
triangular substitution over the field `ZMod p` with nonzero diagonal, hence is injective there,
and so sends primitive integral polynomials to primitive integral polynomials.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing SkewMarkedFactor MvPolynomial

/-- The integer polynomial with the numerators of the coefficients. -/
noncomputable def liftZ (f : Lambda) : MvPolynomial ℕ+ ℤ :=
  ∑ m ∈ f.support, monomial m (f.coeff m).num

theorem coeff_liftZ (f : Lambda) (m : ℕ+ →₀ ℕ) : (liftZ f).coeff m = (f.coeff m).num := by
  classical
  simp only [liftZ, coeff_sum, coeff_monomial]
  rw [Finset.sum_eq_single m]
  · simp
  · intro b _ hb; simp [hb]
  · intro hm
    rw [notMem_support_iff.1 hm]
    simp

theorem map_liftZ {f : Lambda} (hf : IntegralPolynomial f) :
    map (Int.castRingHom ℚ) (liftZ f) = f := by
  ext m
  rw [coeff_map, coeff_liftZ]
  exact integral_coefficient_num hf m

theorem map_intCast_injective :
    Function.Injective (map (Int.castRingHom ℚ) : MvPolynomial ℕ+ ℤ → Lambda) :=
  map_injective _ Int.cast_injective

theorem integral_map (F : MvPolynomial ℕ+ ℤ) : IntegralPolynomial (map (Int.castRingHom ℚ) F) :=
  fun m => ⟨F.coeff m, by rw [coeff_map]; rfl⟩

theorem liftZ_map (F : MvPolynomial ℕ+ ℤ) : liftZ (map (Int.castRingHom ℚ) F) = F :=
  map_intCast_injective (map_liftZ (integral_map F))

theorem vars_liftZ {f : Lambda} (hf : IntegralPolynomial f) : (liftZ f).vars = f.vars := by
  conv_rhs => rw [← map_liftZ hf]
  exact (vars_map_of_injective _ Int.cast_injective).symm

/-- No prime constant divides the integer polynomial. -/
def IsZPrim {σ : Type*} (F : MvPolynomial σ ℤ) : Prop :=
  ∀ p : ℕ, p.Prime → ¬ C (p : ℤ) ∣ F

theorem isPrimitiveIntegral_iff {f : Lambda} :
    IsPrimitiveIntegral f ↔ IntegralPolynomial f ∧ f ≠ 0 ∧ IsZPrim (liftZ f) := by
  constructor
  · rintro ⟨hi, h0, hn⟩
    refine ⟨hi, h0, fun p hp hdvd => hn p hp.one_lt fun m => ?_⟩
    obtain ⟨z, hz⟩ := (C_dvd_iff_dvd_coeff _ _).1 hdvd m
    rw [coeff_liftZ] at hz
    refine ⟨z, ?_⟩
    rw [← integral_coefficient_num hi m, hz]
    push_cast; ring
  · rintro ⟨hi, h0, hp⟩
    refine ⟨hi, h0, fun n hn hall => ?_⟩
    have hmin := Nat.minFac_prime (show n ≠ 1 by omega)
    refine hp _ hmin ((C_dvd_iff_dvd_coeff _ _).2 fun m => ?_)
    obtain ⟨z, hz⟩ := hall m
    rw [coeff_liftZ, hz]
    have : ((n : ℚ) * z).num = (n : ℤ) * z := by
      rw [show ((n : ℚ) * z) = (((n : ℤ) * z : ℤ) : ℚ) by push_cast; ring, Rat.num_intCast]
    rw [this]
    exact Dvd.dvd.mul_right (Int.natCast_dvd_natCast.2 (Nat.minFac_dvd n)) _

theorem isZPrim_mul {σ : Type*} {F G : MvPolynomial σ ℤ} (hF : IsZPrim F) (hG : IsZPrim G) :
    IsZPrim (F * G) := by
  intro p hp hdvd
  have hpr : Prime (C (p : ℤ) : MvPolynomial σ ℤ) :=
    (MvPolynomial.prime_C_iff (σ := σ)).2 (Nat.prime_iff_prime_int.1 hp)
  rcases hpr.dvd_or_dvd hdvd with h | h
  · exact hF p hp h
  · exact hG p hp h

theorem liftZ_mul {f g : Lambda} (hf : IntegralPolynomial f) (hg : IntegralPolynomial g) :
    liftZ (f * g) = liftZ f * liftZ g :=
  map_intCast_injective (by
    rw [map_liftZ (integral_polynomial_mul hf hg), map_mul, map_liftZ hf, map_liftZ hg])

/-- **Gauss's lemma.**  A product of primitive integral polynomials is primitive integral. -/
theorem IsPrimitiveIntegral.mul {f g : Lambda} (hf : IsPrimitiveIntegral f)
    (hg : IsPrimitiveIntegral g) : IsPrimitiveIntegral (f * g) := by
  rw [isPrimitiveIntegral_iff] at hf hg ⊢
  refine ⟨integral_polynomial_mul hf.1 hg.1, mul_ne_zero hf.2.1 hg.2.1, ?_⟩
  rw [liftZ_mul hf.1 hg.1]
  exact isZPrim_mul hf.2.2 hg.2.2

theorem IsPrimitiveIntegral.neg {f : Lambda} (hf : IsPrimitiveIntegral f) :
    IsPrimitiveIntegral (-f) := by
  obtain ⟨hi, h0, hn⟩ := hf
  refine ⟨fun m => ?_, neg_ne_zero.2 h0, fun n hn' hall => hn n hn' fun m => ?_⟩
  · obtain ⟨z, hz⟩ := hi m
    exact ⟨-z, by rw [coeff_neg, hz]; push_cast; ring⟩
  · obtain ⟨z, hz⟩ := hall m
    exact ⟨-z, by rw [← neg_neg (f.coeff m), ← coeff_neg, hz]; push_cast; ring⟩

/-- An integral polynomial with a coefficient `±1` is primitive. -/
theorem isPrimitiveIntegral_of_coeff {f : Lambda} (hf : IntegralPolynomial f) {m : ℕ+ →₀ ℕ}
    (hm : f.coeff m = 1 ∨ f.coeff m = -1) : IsPrimitiveIntegral f := by
  refine ⟨hf, fun h0 => ?_, fun n hn hall => ?_⟩
  · rw [h0] at hm
    simp at hm
  · obtain ⟨z, hz⟩ := hall m
    have hz' : (n : ℤ) * z = 1 ∨ (n : ℤ) * z = -1 := by
      rcases hm with h | h
      · left; exact_mod_cast (h ▸ hz).symm
      · right; exact_mod_cast (h ▸ hz).symm
    have hd : (n : ℤ) ∣ 1 := by
      rcases hz' with h | h
      · exact ⟨z, h.symm⟩
      · exact ⟨-z, by linarith⟩
    have := Int.eq_one_of_dvd_one (by positivity) hd
    omega

/-- **A primitive integral multiple of a primitive integral polynomial is `±` it.** -/
theorem eq_one_or_neg_one_of_smul {f g : Lambda} {q : ℚ} (hf : IsPrimitiveIntegral f)
    (hg : IsPrimitiveIntegral g) (h : q • g = f) : q = 1 ∨ q = -1 := by
  rw [isPrimitiveIntegral_iff] at hf hg
  have key : ∀ m, (q.den : ℤ) * (f.coeff m).num = q.num * (g.coeff m).num := by
    intro m
    have hm : f.coeff m = q * g.coeff m := by rw [← h, coeff_smul, smul_eq_mul]
    have h1 : ((q.den : ℤ) * (f.coeff m).num : ℚ) = (q.num * (g.coeff m).num : ℤ) := by
      push_cast
      rw [integral_coefficient_num hf.1, integral_coefficient_num hg.1, hm]
      have := Rat.num_div_den q
      have hd : (q.den : ℚ) ≠ 0 := by positivity
      field_simp
      nth_rw 2 [← this]
      field_simp
    exact_mod_cast h1
  have hden : q.den = 1 := by
    by_contra hne
    have hmin := Nat.minFac_prime hne
    apply hg.2.2 _ hmin
    refine (C_dvd_iff_dvd_coeff _ _).2 fun m => ?_
    rw [coeff_liftZ]
    have h1 : ((q.den.minFac : ℕ) : ℤ) ∣ q.num * (g.coeff m).num := by
      rw [← key m]
      exact Dvd.dvd.mul_right (Int.natCast_dvd_natCast.2 (Nat.minFac_dvd _)) _
    have hpr := Nat.prime_iff_prime_int.1 hmin
    rcases hpr.dvd_or_dvd h1 with h2 | h2
    · exfalso
      have hc := q.reduced
      have h3 : q.den.minFac ∣ q.num.natAbs := by
        have := Int.natAbs_dvd_natAbs.2 h2
        simpa using this
      have h4 : q.den.minFac ∣ Nat.gcd q.num.natAbs q.den :=
        Nat.dvd_gcd h3 (Nat.minFac_dvd _)
      rw [hc] at h4
      exact hmin.one_lt.ne' (Nat.dvd_one.1 h4)
    · exact h2
  have hnum : q.num.natAbs = 1 := by
    by_contra hne
    have hmin := Nat.minFac_prime hne
    apply hf.2.2 _ hmin
    refine (C_dvd_iff_dvd_coeff _ _).2 fun m => ?_
    rw [coeff_liftZ]
    have h1 := key m
    rw [hden, Nat.cast_one, one_mul] at h1
    rw [h1]
    refine Dvd.dvd.mul_right ?_ _
    have : q.num.natAbs.minFac ∣ q.num.natAbs := Nat.minFac_dvd _
    exact Int.natCast_dvd.2 this
  have hq : q = q.num := by
    conv_lhs => rw [← Rat.num_div_den q]
    rw [hden]; simp
  rcases Int.natAbs_eq q.num with h1 | h1
  · left; rw [hq, h1, hnum]; simp
  · right; rw [hq, h1, hnum]; simp

/-- **Primitive rescaling.** -/
theorem exists_primitive_smul {f : Lambda} (hf : f ≠ 0) :
    ∃ μ : ℚ, μ ≠ 0 ∧ IsPrimitiveIntegral (μ • f) := by
  classical
  refine ⟨(coefficientGcd (coefficientRatios f) : ℚ)⁻¹ *
      (denominatorLcm (coefficientRatios f) : ℚ) * (f.coeff (leastMonomial f.support))⁻¹,
    ?_, ?_⟩
  · have h1 : (coefficientGcd (coefficientRatios f) : ℚ) ≠ 0 := by
      exact_mod_cast coefficient_gcd_ne_zero (coefficient_ratios_ne_zero hf)
    have h2 : (denominatorLcm (coefficientRatios f) : ℚ) ≠ 0 := by
      exact_mod_cast denominator_lcm_ne_zero _
    have h3 : f.coeff (leastMonomial f.support) ≠ 0 :=
      mem_support_iff.mp (least_monomial_spec (support_nonempty.mpr hf)).1
    exact mul_ne_zero (mul_ne_zero (inv_ne_zero h1) h2) (inv_ne_zero h3)
  · rw [← primitive_eq_smul]
    have hp0 : primitive f ≠ 0 := by
      intro h0
      have := primitive_coefficient_gcd_one hf
      rw [h0] at this
      simp at this
    refine ⟨primitive_integral f, hp0, fun n hn hall => ?_⟩
    have hg := primitive_coefficient_gcd_one hf
    have hdvd : n ∣ (primitive f).support.gcd (fun m => ((primitive f).coeff m).num.natAbs) := by
      refine Finset.dvd_gcd fun m _ => ?_
      obtain ⟨z, hz⟩ := hall m
      rw [hz, show ((n : ℚ) * z) = (((n : ℤ) * z : ℤ) : ℚ) by push_cast; ring, Rat.num_intCast,
        Int.natAbs_mul]
      exact Dvd.dvd.mul_right (by simp) _
    rw [hg] at hdvd
    have := Nat.le_of_dvd one_pos hdvd
    omega

/-- **Gauss's lemma for a quotient.**  If `L e = f` with `e` and `f` primitive integral, then `L`
is primitive integral. -/
theorem isPrimitiveIntegral_of_mul {L e f : Lambda} (he : IsPrimitiveIntegral e)
    (hf : IsPrimitiveIntegral f) (h : L * e = f) : IsPrimitiveIntegral L := by
  have hL0 : L ≠ 0 := by
    rintro rfl
    rw [zero_mul] at h
    exact hf.2.1 h.symm
  obtain ⟨μ, hμ, hprim⟩ := exists_primitive_smul hL0
  have hm := hprim.mul he
  have hsm : μ⁻¹ • ((μ • L) * e) = f := by
    rw [smul_mul_assoc, smul_smul, inv_mul_cancel₀ hμ, one_smul, h]
  rcases eq_one_or_neg_one_of_smul hf hm hsm with h1 | h1
  · have : μ = 1 := by simpa using congrArg (·⁻¹) h1
    rw [this, one_smul] at hprim
    exact hprim
  · have : μ = -1 := by
      have := congrArg (·⁻¹) h1
      simpa using this
    rw [this, neg_one_smul] at hprim
    simpa using hprim.neg

section Reduction

variable {K : Type*} [CommRing K]

/-- Reducing coefficients commutes with substitution. -/
theorem map_aeval_eq {σ : Type*} (φ : ℤ →+* K) (Y : σ → MvPolynomial σ ℤ)
    (F : MvPolynomial σ ℤ) :
    map φ (aeval Y F) = aeval (fun j => map φ (Y j)) (map φ F) := by
  induction F using MvPolynomial.induction_on with
  | C a => simp
  | add f g hf hg => simp only [map_add, hf, hg]
  | mul_X f n hf => simp only [map_mul, hf, aeval_X, map_X]

theorem map_zmod_ne_zero {σ : Type*} {F : MvPolynomial σ ℤ} {p : ℕ} (hF : ¬ C (p : ℤ) ∣ F) :
    map (Int.castRingHom (ZMod p)) F ≠ 0 := by
  intro h0
  apply hF
  rw [C_dvd_iff_map_hom_eq_zero (Int.castRingHom (ZMod p)) (p : ℤ)
    (fun r => ZMod.intCast_zmod_eq_zero_iff_dvd r p)]
  exact h0

end Reduction

theorem integral_polynomial_sub {f g : Lambda} (hf : IntegralPolynomial f)
    (hg : IntegralPolynomial g) : IntegralPolynomial (f - g) := by
  intro m
  obtain ⟨a, ha⟩ := hf m
  obtain ⟨b, hb⟩ := hg m
  exact ⟨a - b, by rw [coeff_sub, ha, hb]; push_cast; ring⟩

theorem integral_polynomial_X (k : ℕ+) : IntegralPolynomial (X k : Lambda) := by
  intro m
  classical
  by_cases h : Finsupp.single k 1 = m
  · exact ⟨1, by subst h; simp⟩
  · exact ⟨0, by rw [coeff_X, ite_eq_right_iff.2 (fun h' => absurd h' h)]; simp⟩

section Pivot

variable {p : ℕ+} {w : ℕ}

theorem degreeOf_eq_zero_of_notMem_vars' {σ R : Type*} [CommSemiring R] {f : MvPolynomial σ R}
    {k : σ} (h : k ∉ f.vars) : degreeOf k f = 0 := by
  by_contra hne
  exact h (mem_vars_iff_degreeOf_ne_zero.2 hne)

/-- **Triangular pivot substitutions preserve primitivity.** -/
theorem aeval_isPrimitiveIntegral (c d : ℕ+ → Lambda) (hc : ∀ j, IsPrimitiveIntegral (c j))
    (hd : ∀ j, IntegralPolynomial (d j))
    (hcl : ∀ j, c j ∈ supported ℚ {k : ℕ+ | (k : ℕ) < p})
    (hdl : ∀ j, d j ∈ supported ℚ {k : ℕ+ | k < pv p w j}) {F : Lambda}
    (hF : IsPrimitiveIntegral F) :
    IsPrimitiveIntegral (aeval (fun j => c j * X (pv p w j) + d j) F) := by
  set Y : ℕ+ → MvPolynomial ℕ+ ℤ := fun j => liftZ (c j) * X (pv p w j) + liftZ (d j) with hY
  have hYmap : ∀ j, map (Int.castRingHom ℚ) (Y j) = c j * X (pv p w j) + d j := by
    intro j
    simp only [hY, map_add, map_mul, map_X, map_liftZ (hc j).1, map_liftZ (hd j)]
  have hid : aeval (fun j => c j * X (pv p w j) + d j) F =
      map (Int.castRingHom ℚ) (aeval Y (liftZ F)) := by
    rw [map_aeval_eq, map_liftZ hF.1]
    simp only [hYmap]
  rw [hid]
  rw [isPrimitiveIntegral_iff] at hF
  have hprim : IsZPrim (aeval Y (liftZ F)) := by
    intro q hq hdvd
    have : Fact q.Prime := ⟨hq⟩
    -- the reduced substitution is triangular over the field `ZMod q`
    set ψ := Int.castRingHom (ZMod q)
    have hinj : Function.Injective
        (aeval (fun j => map ψ (Y j)) : MvPolynomial ℕ+ (ZMod q) →ₐ[ZMod q] _) := by
      refine SkewClassInflation.triangular_pnat_injective (K := ZMod q) _ (pv p w)
        (fun j => ?_) (fun i j hij => ?_)
      · have ha0 : map ψ (liftZ (c j)) ≠ 0 :=
          map_zmod_ne_zero ((isPrimitiveIntegral_iff.1 (hc j)).2.2 q hq)
        have hav : pv p w j ∉ (map ψ (liftZ (c j))).vars := by
          intro hm
          have hm' := vars_map _ _ hm
          rw [vars_liftZ (hc j).1] at hm'
          have := mem_supported.1 (hcl j) (Finset.mem_coe.2 hm')
          have h2 := le_pv p w j
          simp only [Set.mem_ofPred_eq] at this
          omega
        have hbv : pv p w j ∉ (map ψ (liftZ (d j))).vars := by
          intro hm
          have hm' := vars_map _ _ hm
          rw [vars_liftZ (hd j)] at hm'
          have := mem_supported.1 (hdl j) (Finset.mem_coe.2 hm')
          simp only [Set.mem_ofPred_eq] at this
          exact lt_irrefl _ this
        simp only [hY, map_add, map_mul, map_X]
        have h1 : degreeOf (pv p w j) (map ψ (liftZ (c j)) * X (pv p w j)) = 1 := by
          rw [degreeOf_mul_eq ha0 (X_ne_zero _), degreeOf_X_self,
            degreeOf_eq_zero_of_notMem_vars' hav]
        have h2 : degreeOf (pv p w j) (map ψ (liftZ (d j))) <
            degreeOf (pv p w j) (map ψ (liftZ (c j)) * X (pv p w j)) := by
          rw [h1, degreeOf_eq_zero_of_notMem_vars' hbv]; exact one_pos
        rw [degreeOf_add_eq_of_degreeOf_lt h2, h1]
      · simp only [hY, map_add, map_mul, map_X]
        have hlt : pv p w i < pv p w j := by
          change ((pv p w i : ℕ+) : ℕ) < ((pv p w j : ℕ+) : ℕ)
          simp only [pv_coe]
          have : (i : ℕ) < j := hij
          have := p.pos
          nlinarith
        have hav : pv p w j ∉ (map ψ (liftZ (c i))).vars := by
          intro hm
          have hm' := vars_map _ _ hm
          rw [vars_liftZ (hc i).1] at hm'
          have := mem_supported.1 (hcl i) (Finset.mem_coe.2 hm')
          have h2 := le_pv p w j
          simp only [Set.mem_ofPred_eq] at this
          omega
        have hbv : pv p w j ∉ (map ψ (liftZ (d i))).vars := by
          intro hm
          have hm' := vars_map _ _ hm
          rw [vars_liftZ (hd i)] at hm'
          have := mem_supported.1 (hdl i) (Finset.mem_coe.2 hm')
          simp only [Set.mem_ofPred_eq] at this
          exact lt_asymm this hlt
        refine Nat.le_zero.1 ((degreeOf_add_le _ _ _).trans (max_le ?_ ?_))
        · refine (degreeOf_mul_le _ _ _).trans ?_
          rw [degreeOf_eq_zero_of_notMem_vars' hav, degreeOf_X_of_ne hlt.ne']
        · rw [degreeOf_eq_zero_of_notMem_vars' hbv]
    apply map_zmod_ne_zero (hF.2.2 q hq)
    have h0 : map ψ (aeval Y (liftZ F)) = 0 := by
      obtain ⟨g, hg⟩ := hdvd
      rw [hg, map_mul, map_C]
      simp [ψ]
    rw [map_aeval_eq] at h0
    exact hinj (h0.trans (map_zero _).symm)
  rw [isPrimitiveIntegral_iff]
  refine ⟨integral_map _, ?_, ?_⟩
  · intro h0
    have : aeval Y (liftZ F) = 0 := map_intCast_injective (h0.trans (map_zero _).symm)
    exact hprim 2 Nat.prime_two (this ▸ dvd_zero _)
  · rw [liftZ_map]
    exact hprim

end Pivot

end SkewRibbonPeriod
