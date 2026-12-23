-- TODO-COPIED: skew-area-induction/lean/SkewPeriodComparison/ModularSaturation.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-period-comparison/lean/SkewPeriodComparison/ModularSaturation.lean
/-
Copyright (c) 2026 John Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: John Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewPeriodComparison/ModularSaturation.lean (dependency closure of the cell admission)
import SkewPeriodComparison.ExactHighIdentity
import SkewPeriodComparison.Arithmetic
import SkewClassInflation.TriangularSubstitution

/-!
# Modular saturation

Formalizes `shields-2026-skew-period-comparison.tex`, «Residue exclusions and smaller ribbon
probes» (`sec:older-cells`, `lem:modular-saturation`).

* `modular_saturation`: for a ribbon `V` of span `m`, primitive integral `R₀`, `T₀` of weights
  `b + 1`, `a + m`, a common content `g₀ > 0`, and the exact identity
  `χ_ω^b Φ_η(g₀ T₀) = ε 𝒩_V χ_η^a Φ_ω(g₀ R₀)`, `Φ_η(v_V) = 𝒩_V f`, and the finer-field ratio
  hypothesis (`FineFieldRatio`), the absolute top coefficient equals `g₀`.
* `modular_obstruction`: the reduction at a prime dividing the top coefficient of `R₀`, over the
  algebraic closure of `𝔽_ℓ`, which is infinite so evaluation separates polynomials.  The
  reduced source quotient is `c h_1^{b+1}` (`top_var_one`, using `pivot_mismatch`), and the
  weight `a - m b ≠ 0` (`weight_not_dvd`) forbids `T̄ = v^{b+1} H` with `H` a scalar
  (`modular_core`).
* Over a field, normalizers living below the period are scalars over the pivots
  (`scalar_of_normalizersK`); the triangular top-degree lemmas are restated over an arbitrary
  field.

**Differs from the paper's route.**  The paper expands `T̄ = Σ v^j H_j`, splits on the sign of
`a - m b`, and applies a fresh-pivot argument to a nonconstant `H`.  Here the ratio hypothesis is
used in cleared form `t χ_η^a = s (χ_ω^b 𝒩^b)` with `s`, `t` below the period, and the pivot
independence of the images (`scalar_of_normalizersK`) gives `T̄ = q v^{b+1}` at once; the weight
`a - m b ≠ 0` then contradicts homogeneity.  The two signs of `a - m b` are not separated.

Not covered: the individual deductions of the primitive triangular leading coefficients (they are
`compositionMap_primitive_form` and `compositionMap_isPrimitiveIntegral`); the equal-top
hypothesis on `T` is accepted but not consumed.

Sorry-free.
-/

namespace SkewPeriodComparison

open SkewGluing SkewMarkedFactor MvPolynomial SkewRibbonPeriod

section Triangular

variable {K : Type*} [Field K] {p : ℕ+} {w : ℕ} {y : ℕ+ → MvPolynomial ℕ+ K}

/-- The degree of an image in a variable `k` is bounded monomial by monomial. -/
theorem degreeOf_aeval_le_K (y : ℕ+ → MvPolynomial ℕ+ K) (k : ℕ+) (n : ℕ)
    (f : MvPolynomial ℕ+ K)
    (h : ∀ m ∈ f.support, ∑ j ∈ m.support, m j * degreeOf k (y j) ≤ n) :
    degreeOf k (aeval y f) ≤ n := by
  classical
  conv_lhs => rw [f.as_sum]
  rw [map_sum]
  refine le_trans (degreeOf_sum_le k _ _) (Finset.sup_le fun m hm => ?_)
  rw [aeval_monomial]
  refine le_trans (degreeOf_C_mul_le _ _ _) ?_
  refine le_trans (degreeOf_prod_le k _ _) (le_trans ?_ (h m hm))
  exact Finset.sum_le_sum fun j _ => degreeOf_pow_le k (y j) (m j)

/-- Variables strictly above the pivot of the top generator do not occur in the image. -/
theorem degreeOf_aeval_gt_K (hoff : ∀ j k, pv p w j < k → degreeOf k (y j) = 0) (R' : ℕ+)
    (f : MvPolynomial ℕ+ K) (hf : ∀ j, R' < j → degreeOf j f = 0) (k : ℕ+) (hk : pv p w R' < k) :
    degreeOf k (aeval y f) = 0 := by
  have := degreeOf_aeval_le_K y k 0 f fun m hm => ?_
  · exact Nat.le_zero.mp this
  · refine le_of_eq (Finset.sum_eq_zero fun j hj => ?_)
    have hjR : j ≤ R' := by
      by_contra hlt
      push Not at hlt
      have := monomial_le_degreeOf j hm
      rw [hf j hlt] at this
      exact absurd (Finsupp.mem_support_iff.mp hj) (by omega)
    have hpv : pv p w j ≤ pv p w R' := by
      have : ((pv p w j : ℕ+) : ℕ) ≤ ((pv p w R' : ℕ+) : ℕ) := by
        simp only [pv_coe]
        have := p.pos
        have h2 : (j : ℕ) ≤ R' := hjR
        nlinarith
      exact this
    rw [hoff j _ (lt_of_le_of_lt hpv hk)]; simp

theorem pv_lt_pv {p : ℕ+} {w : ℕ} {i j : ℕ+} (h : i < j) : pv p w i < pv p w j := by
  change ((pv p w i : ℕ+) : ℕ) < ((pv p w j : ℕ+) : ℕ)
  simp only [pv_coe]
  have := p.pos
  have h2 : (i : ℕ) < j := h
  nlinarith

/-- A substitution of triangular pivot images is injective over any domain. -/
theorem aeval_injective_K (hdiag : ∀ j, degreeOf (pv p w j) (y j) = 1)
    (hoff : ∀ j k, pv p w j < k → degreeOf k (y j) = 0) :
    Function.Injective (aeval y : MvPolynomial ℕ+ K →ₐ[K] MvPolynomial ℕ+ K) :=
  SkewClassInflation.triangular_pnat_injective y (pv p w) hdiag fun i _ hij =>
    hoff i _ (pv_lt_pv hij)

/-- **The top-pivot degree of the image** (upper bound): with `y_j` free of every pivot above
`pv j`, `deg_{pv R'} P(y) ≤ deg_{R'} P` when `P` involves no generator above `R'`. -/
theorem degreeOf_aeval_top_leK (hdiag : ∀ j, degreeOf (pv p w j) (y j) = 1)
    (hoff : ∀ j k, pv p w j < k → degreeOf k (y j) = 0) (R' : ℕ+) (f : MvPolynomial ℕ+ K)
    (hf : ∀ j, R' < j → degreeOf j f = 0) :
    degreeOf (pv p w R') (aeval y f) ≤ degreeOf R' f := by
  refine degreeOf_aeval_le_K y _ _ f fun m hm => ?_
  have hsum : ∀ j ∈ m.support, m j * degreeOf (pv p w R') (y j) ≤ if j = R' then m R' else 0 := by
    intro j hj
    have hj' : j ≤ R' := by
      by_contra hlt
      push Not at hlt
      have := monomial_le_degreeOf j hm
      rw [hf j hlt] at this
      exact absurd (Finsupp.mem_support_iff.mp hj) (by omega)
    by_cases he : j = R'
    · subst he; simp [hdiag]
    · simp only [he, ↓reduceIte]
      have hlt : j < R' := lt_of_le_of_ne hj' he
      have hpv : pv p w j < pv p w R' := by
        have : ((pv p w j : ℕ+) : ℕ) < ((pv p w R' : ℕ+) : ℕ) := by
          simp only [pv_coe]
          have := p.pos
          have h2 : (j : ℕ) < R' := hlt
          nlinarith
        exact this
      rw [hoff j _ hpv]; simp
  refine le_trans (Finset.sum_le_sum hsum) ?_
  rw [Finset.sum_ite_eq' m.support R']
  split_ifs
  · exact monomial_le_degreeOf R' hm
  · exact Nat.zero_le _


/-- The leading part of `P` in the variable `k`: the sum of the monomials of exponent `d` at `k`,
with that power of `k` removed. -/
noncomputable def leadPartK (P : MvPolynomial ℕ+ K) (k : ℕ+) (d : ℕ) : MvPolynomial ℕ+ K :=
  ∑ m ∈ P.support.filter (fun m => m k = d), monomial (m - Finsupp.single k d) (P.coeff m)

/-- The remainder of `P` in the variable `k`: the monomials whose exponent at `k` is not `d`. -/
noncomputable def lowPartK (P : MvPolynomial ℕ+ K) (k : ℕ+) (d : ℕ) : MvPolynomial ℕ+ K :=
  ∑ m ∈ P.support.filter (fun m => m k ≠ d), monomial m (P.coeff m)

theorem leadPart_add_lowPartK (P : MvPolynomial ℕ+ K) (k : ℕ+) (d : ℕ) :
    leadPartK P k d * X k ^ d + lowPartK P k d = P := by
  classical
  unfold leadPartK lowPartK
  rw [Finset.sum_mul]
  have h1 : ∀ m ∈ P.support.filter (fun m => m k = d),
      monomial (m - Finsupp.single k d) (P.coeff m) * (X k ^ d : MvPolynomial ℕ+ K) =
        monomial m (P.coeff m) := by
    intro m hm
    have hmk := (Finset.mem_filter.mp hm).2
    rw [X_pow_eq_monomial, monomial_mul_monomial, mul_one]
    have hle : Finsupp.single k d ≤ m := by rw [Finsupp.single_le_iff]; exact hmk.ge
    rw [tsub_add_cancel_of_le hle]
  rw [Finset.sum_congr rfl h1, Finset.sum_filter_add_sum_filter_not]
  exact P.as_sum.symm

theorem degreeOf_leadPart_selfK (P : MvPolynomial ℕ+ K) (k : ℕ+) (d : ℕ) :
    degreeOf k (leadPartK P k d) = 0 := by
  classical
  unfold leadPartK
  refine Nat.le_zero.mp (le_trans (degreeOf_sum_le k _ _) (Finset.sup_le fun m hm => ?_))
  have hmk := (Finset.mem_filter.mp hm).2
  have hc : P.coeff m ≠ 0 := by
    have := (Finset.mem_filter.mp hm).1
    exact mem_support_iff.mp this
  rw [degreeOf_monomial_eq _ _ hc]
  simp [hmk]

theorem degreeOf_leadPart_otherK (P : MvPolynomial ℕ+ K) (k : ℕ+) (d : ℕ) (j : ℕ+)
    (hj : degreeOf j P = 0) : degreeOf j (leadPartK P k d) = 0 := by
  classical
  unfold leadPartK
  refine Nat.le_zero.mp (le_trans (degreeOf_sum_le j _ _) (Finset.sup_le fun m hm => ?_))
  have hm' := (Finset.mem_filter.mp hm).1
  have hc : P.coeff m ≠ 0 := mem_support_iff.mp hm'
  rw [degreeOf_monomial_eq _ _ hc]
  have := monomial_le_degreeOf j hm'
  rw [hj] at this
  have h0 : m j = 0 := Nat.le_zero.mp this
  simp [h0]

theorem degreeOf_lowPart_ltK (P : MvPolynomial ℕ+ K) (k : ℕ+) {d : ℕ} (hd : degreeOf k P = d)
    (hd1 : 0 < d) :
    degreeOf k (lowPartK P k d) < d := by
  classical
  unfold lowPartK
  have hle : degreeOf k (∑ m ∈ P.support.filter (fun m => m k ≠ d), monomial m (P.coeff m)) ≤
      d - 1 := by
    refine le_trans (degreeOf_sum_le k _ _) (Finset.sup_le fun m hm => ?_)
    have hm' := (Finset.mem_filter.mp hm).1
    have hne := (Finset.mem_filter.mp hm).2
    have hc : P.coeff m ≠ 0 := mem_support_iff.mp hm'
    rw [degreeOf_monomial_eq _ _ hc]
    have := monomial_le_degreeOf k hm'
    rw [hd] at this
    omega
  omega

theorem degreeOf_lowPart_otherK (P : MvPolynomial ℕ+ K) (k : ℕ+) (d : ℕ) (j : ℕ+)
    (hj : degreeOf j P = 0) : degreeOf j (lowPartK P k d) = 0 := by
  classical
  unfold lowPartK
  refine Nat.le_zero.mp (le_trans (degreeOf_sum_le j _ _) (Finset.sup_le fun m hm => ?_))
  have hm' := (Finset.mem_filter.mp hm).1
  have hc : P.coeff m ≠ 0 := mem_support_iff.mp hm'
  rw [degreeOf_monomial_eq _ _ hc]
  have := monomial_le_degreeOf j hm'
  rw [hj] at this
  exact this

theorem leadPart_ne_zeroK (P : MvPolynomial ℕ+ K) (k : ℕ+) (hP : P ≠ 0) :
    leadPartK P k (degreeOf k P) ≠ 0 := by
  classical
  obtain ⟨m0, hm0, hmax⟩ : ∃ m ∈ P.support, m k = degreeOf k P := by
    have hne : P.support.Nonempty := support_nonempty.mpr hP
    obtain ⟨m, hm, h⟩ := Finset.exists_mem_eq_sup _ hne (fun m : ℕ+ →₀ ℕ => m k)
    exact ⟨m, hm, by rw [degreeOf_eq_sup, h]⟩
  intro h0
  have hcoef := congrArg (fun f => f.coeff (m0 - Finsupp.single k (degreeOf k P))) h0
  simp only [leadPartK, coeff_sum, coeff_monomial, AddMonoidAlgebra.coeff_zero] at hcoef
  rw [Finset.sum_eq_single m0] at hcoef
  · simp only [↓reduceIte] at hcoef
    exact mem_support_iff.mp hm0 hcoef
  · intro m hm hne
    refine ite_eq_right_iff.2 fun heq => ?_
    exfalso
    apply hne
    have hmk := (Finset.mem_filter.mp hm).2
    have h1 : m = m0 := by
      have e1 : m = (m - Finsupp.single k (degreeOf k P)) + Finsupp.single k (degreeOf k P) :=
        (tsub_add_cancel_of_le (by rw [Finsupp.single_le_iff]; exact hmk.ge)).symm
      have e2 : m0 = (m0 - Finsupp.single k (degreeOf k P)) + Finsupp.single k (degreeOf k P) :=
        (tsub_add_cancel_of_le (by rw [Finsupp.single_le_iff]; exact hmax.ge)).symm
      rw [e1, e2, heq]
    exact h1
  · intro hn
    exact absurd (Finset.mem_filter.mpr ⟨hm0, hmax⟩) hn


/-- **The top-pivot degree of a triangular image.**  If `y_j` has degree one in `h_{jp+w}` and
degree zero in every larger generator, and `P ≠ 0` has top generator `h_{R'}` (degree `d ≥ 1`, no
larger generator), then `P(y)` has degree `d` in the pivot `h_{R'p+w}`. -/
theorem degreeOf_aeval_topK (hdiag : ∀ j, degreeOf (pv p w j) (y j) = 1)
    (hoff : ∀ j k, pv p w j < k → degreeOf k (y j) = 0) {P : MvPolynomial ℕ+ K} (hP : P ≠ 0)
    {R' : ℕ+} (hd1 : 1 ≤ degreeOf R' P) (hab : ∀ j, R' < j → degreeOf j P = 0) :
    degreeOf (pv p w R') (aeval y P) = degreeOf R' P := by
  set d := degreeOf R' P with hd
  have hinj : Function.Injective (aeval y : MvPolynomial ℕ+ K → MvPolynomial ℕ+ K) :=
    aeval_injective_K hdiag hoff
  have hsplit := leadPart_add_lowPartK P R' d
  have hc0 := leadPart_ne_zeroK P R' hP
  have hcR := degreeOf_leadPart_selfK P R' d
  have hcab : ∀ j, R' < j → degreeOf j (leadPartK P R' d) = 0 := fun j hj =>
    degreeOf_leadPart_otherK P R' d j (hab j hj)
  have hrab : ∀ j, R' < j → degreeOf j (lowPartK P R' d) = 0 := fun j hj =>
    degreeOf_lowPart_otherK P R' d j (hab j hj)
  have hrlt := degreeOf_lowPart_ltK P R' hd.symm hd1
  have hAc : aeval y (leadPartK P R' d) ≠ 0 := by
    intro h
    exact hc0 (hinj (by rw [h, map_zero]))
  have hAc_deg : degreeOf (pv p w R') (aeval y (leadPartK P R' d)) = 0 := by
    have := degreeOf_aeval_top_leK hdiag hoff R' _ hcab
    rw [hcR] at this
    exact Nat.le_zero.mp this
  have hy0 : y R' ≠ 0 := by
    intro h
    have := hdiag R'
    rw [h, degreeOf_zero] at this
    exact absurd this (by omega)
  have hypow : degreeOf (pv p w R') (y R' ^ d) = d := by
    rw [degreeOf_pow_eq _ _ _ hy0, hdiag, mul_one]
  have hprod : degreeOf (pv p w R') (aeval y (leadPartK P R' d) * y R' ^ d) = d := by
    rw [degreeOf_mul_eq hAc (pow_ne_zero _ hy0), hAc_deg, hypow, zero_add]
  have hrle : degreeOf (pv p w R') (aeval y (lowPartK P R' d)) < d :=
    lt_of_le_of_lt (degreeOf_aeval_top_leK hdiag hoff R' _ hrab) hrlt
  have himg : aeval y P = aeval y (leadPartK P R' d) * y R' ^ d + aeval y (lowPartK P R' d) := by
    conv_lhs => rw [← hsplit]
    rw [map_add, map_mul, map_pow, aeval_X]
  rw [himg, degreeOf_add_eq_of_degreeOf_lt (by rw [hprod]; exact hrle), hprod]


end Triangular



section Reduction

variable {K : Type*} [CommRing K]

/-- The reduction of an integral rational polynomial through a ring map `φ : ℤ →+* K`. -/
noncomputable def redK (φ : ℤ →+* K) (f : Lambda) : MvPolynomial ℕ+ K := map φ (liftZ f)

theorem redK_coeff (φ : ℤ →+* K) (f : Lambda) (m : ℕ+ →₀ ℕ) :
    (redK φ f).coeff m = φ (f.coeff m).num := by
  rw [redK, coeff_map, coeff_liftZ]

theorem integral_polynomial_pow {f : Lambda} (hf : IntegralPolynomial f) (n : ℕ) :
    IntegralPolynomial (f ^ n) := by
  induction n with
  | zero => simpa using integral_polynomial_one
  | succ n ih => rw [pow_succ]; exact integral_polynomial_mul ih hf

theorem redK_mul (φ : ℤ →+* K) {f g : Lambda} (hf : IntegralPolynomial f)
    (hg : IntegralPolynomial g) : redK φ (f * g) = redK φ f * redK φ g := by
  rw [redK, liftZ_mul hf hg, map_mul]
  rfl

theorem redK_pow (φ : ℤ →+* K) {f : Lambda} (hf : IntegralPolynomial f) (n : ℕ) :
    redK φ (f ^ n) = redK φ f ^ n := by
  induction n with
  | zero =>
    have : liftZ (1 : Lambda) = 1 := by
      simpa using liftZ_map (1 : MvPolynomial ℕ+ ℤ)
    simp [redK, this]
  | succ n ih =>
    rw [pow_succ, redK_mul φ (integral_polynomial_pow hf n) hf, ih, pow_succ]

theorem redK_X (φ : ℤ →+* K) (k : ℕ+) : redK φ (X k) = X k := by
  have : liftZ (X k : Lambda) = X k := by
    simpa using liftZ_map (X k : MvPolynomial ℕ+ ℤ)
  simp [redK, this]

theorem redK_mem_supported (φ : ℤ →+* K) {f : Lambda} (hf : IntegralPolynomial f) {S : Set ℕ+}
    (hS : f ∈ supported ℚ S) : redK φ f ∈ supported K S := by
  rw [mem_supported] at hS ⊢
  intro k hk
  have h1 := vars_map (f := φ) (p := liftZ f) (Finset.mem_coe.1 hk)
  rw [vars_liftZ hf] at h1
  exact hS (Finset.mem_coe.2 h1)

theorem redK_ne_zero (φ : ℤ →+* K) {ℓ : ℕ} (hℓ : ℓ.Prime) (hφ : ∀ r : ℤ, φ r = 0 ↔ (ℓ : ℤ) ∣ r)
    {f : Lambda} (hf : IsPrimitiveIntegral f) : redK φ f ≠ 0 := by
  intro h0
  apply (isPrimitiveIntegral_iff.1 hf).2.2 ℓ hℓ
  rw [C_dvd_iff_map_hom_eq_zero φ (ℓ : ℤ) hφ]
  exact h0

theorem redK_homogeneous (φ : ℤ →+* K) {f : Lambda} {n : ℕ}
    (hf : IsWeightedHomogeneous degWeight f n) : IsWeightedHomogeneous degWeight (redK φ f) n := by
  intro d hd
  rw [redK_coeff] at hd
  apply hf
  intro h0
  apply hd
  rw [h0]
  simp

end Reduction


section Homogeneous

variable {K : Type*} [Field K]

theorem degreeOf_zero_of_supported {f : MvPolynomial ℕ+ K} {S : Set ℕ+} (hf : f ∈ supported K S)
    {k : ℕ+} (hk : k ∉ S) : degreeOf k f = 0 := by
  by_contra h
  exact hk ((mem_supported.mp hf) (Finset.mem_coe.mpr (mem_vars_iff_degreeOf_ne_zero.mpr h)))

theorem degreeOf_affine_K {c r : MvPolynomial ℕ+ K} {L : ℕ+} (hc : degreeOf L c = 0)
    (hr : degreeOf L r = 0) (hc0 : c ≠ 0) : degreeOf L (c * X L + r) = 1 := by
  have hprod : degreeOf L (c * X L) = 1 := by
    rw [degreeOf_mul_eq hc0 (X_ne_zero _), hc, degreeOf_X_self, zero_add]
  rw [degreeOf_add_eq_of_degreeOf_lt (by rw [hr, hprod]; decide), hprod]

/-- A monomial's weight bounds each of its generators. -/
theorem le_weight_degWeight (d : ℕ+ →₀ ℕ) (k : ℕ+) :
    d k * (k : ℕ) ≤ Finsupp.weight degWeight d := by
  rw [Finsupp.weight_apply, Finsupp.sum]
  by_cases hk : k ∈ d.support
  · calc d k * (k : ℕ) = d k • degWeight k := by simp [degWeight, smul_eq_mul]
      _ ≤ _ := Finset.single_le_sum (f := fun i => d i • degWeight i)
          (fun _ _ => Nat.zero_le _) hk
  · have : d k = 0 := by simpa using hk
    simp [this]

/-- A monomial of weight `n` involving `h_n` is `h_n`. -/
theorem eq_single_of_weight_eq {d : ℕ+ →₀ ℕ} {n : ℕ+} (hw : Finsupp.weight degWeight d = n)
    (h1 : 1 ≤ d n) : d = Finsupp.single n 1 := by
  have hs := Finsupp.single_add_erase n d
  have hwt : Finsupp.weight degWeight d =
      d n * (n : ℕ) + Finsupp.weight degWeight (d.erase n) := by
    conv_lhs => rw [← hs]
    rw [map_add]
    simp [Finsupp.weight_apply, Finsupp.sum_single_index, degWeight]
  have hn := le_weight_degWeight d n
  have hn1 : d n = 1 := by
    have : 0 < (n : ℕ) := n.pos
    nlinarith
  have hrest : Finsupp.weight degWeight (d.erase n) = 0 := by
    rw [hn1, one_mul] at hwt
    omega
  have hzero : d.erase n = 0 := by
    ext k
    have := le_weight_degWeight (d.erase n) k
    rw [hrest] at this
    have hk : 0 < (k : ℕ) := k.pos
    simp only [Finsupp.coe_zero, Pi.zero_apply]
    nlinarith
  rw [← hs, hzero, hn1]
  simp

/-- A weighted homogeneous polynomial of weight `n` with zero coefficient at `h_n` is free of
`h_n`. -/
theorem degreeOf_top_eq_zero {R : MvPolynomial ℕ+ K} {n : ℕ+}
    (hR : IsWeightedHomogeneous degWeight R (n : ℕ)) (hc : R.coeff (Finsupp.single n 1) = 0) :
    degreeOf n R = 0 := by
  by_contra h
  have hm : n ∈ R.vars := mem_vars_iff_degreeOf_ne_zero.2 h
  obtain ⟨d, hd, hnd⟩ := (mem_vars_iff_mem_support n).1 hm
  have h1 : 1 ≤ d n := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hnd)
  have := eq_single_of_weight_eq (hR (mem_support_iff.1 hd)) h1
  rw [this] at hd
  exact (mem_support_iff.1 hd) hc

/-- A nonconstant weighted homogeneous polynomial has a largest generator, of index at most
its weight. -/
theorem exists_top_var {R : MvPolynomial ℕ+ K} {n : ℕ} (hn : 0 < n)
    (hR : IsWeightedHomogeneous degWeight R n) (h0 : R ≠ 0) :
    ∃ R' : ℕ+, 1 ≤ degreeOf R' R ∧ (∀ j, R' < j → degreeOf j R = 0) ∧ (R' : ℕ) ≤ n := by
  have hne : R.vars.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hC := (vars_eq_empty_iff_eq_C).1 hemp
    have hc0 : R.coeff 0 ≠ 0 := fun h => h0 (by rw [hC, h]; simp)
    have := hR hc0
    simp at this
    omega
  obtain ⟨R', hR', hmax⟩ := Finset.exists_max_image R.vars (fun k => k) hne
  refine ⟨R', ?_, fun j hj => ?_, ?_⟩
  · exact Nat.one_le_iff_ne_zero.2 (mem_vars_iff_degreeOf_ne_zero.1 hR')
  · by_contra h
    exact absurd (hmax j (mem_vars_iff_degreeOf_ne_zero.2 h)) (not_le.2 hj)
  · obtain ⟨d, hd, hnd⟩ := (mem_vars_iff_mem_support R').1 hR'
    have h1 : 1 ≤ d R' := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hnd)
    have := le_weight_degWeight d R'
    rw [hR (mem_support_iff.1 hd)] at this
    nlinarith

end Homogeneous


section Substitution

variable {K : Type*} [CommRing K]

theorem redK_one (φ : ℤ →+* K) : redK φ 1 = 1 := by
  have : liftZ (1 : Lambda) = 1 := by simpa using liftZ_map (1 : MvPolynomial ℕ+ ℤ)
  simp [redK, this]

theorem redK_add (φ : ℤ →+* K) {f g : Lambda} (hf : IntegralPolynomial f)
    (hg : IntegralPolynomial g) : redK φ (f + g) = redK φ f + redK φ g := by
  have h : liftZ (f + g) = liftZ f + liftZ g := by
    apply map_intCast_injective
    rw [map_liftZ (fun m => by
        obtain ⟨z, hz⟩ := hf m
        obtain ⟨z', hz'⟩ := hg m
        exact ⟨z + z', by simp [hz, hz']⟩), map_add, map_liftZ hf,
      map_liftZ hg]
  simp [redK, h]

theorem redK_neg (φ : ℤ →+* K) {f : Lambda} (hf : IntegralPolynomial f) :
    redK φ (-f) = -redK φ f := by
  have h : liftZ (-f) = -liftZ f := by
    apply map_intCast_injective
    rw [map_liftZ (fun m => by
        obtain ⟨z, hz⟩ := hf m
        exact ⟨-z, by rw [coeff_neg, hz]; push_cast; ring⟩), map_neg, map_liftZ hf]
  simp [redK, h]

theorem redK_sign (φ : ℤ →+* K) {s : Lambda} (hs : IsSign s) : IsSign (redK φ s) := by
  rcases hs with rfl | rfl
  · left; exact redK_one φ
  · right; rw [redK_neg φ integral_polynomial_one, redK_one]

/-- Reduction commutes with a pivot substitution of integral polynomials. -/
theorem redK_aeval_pivot (φ : ℤ →+* K) (p : ℕ+) (w : ℕ) (c d : ℕ+ → Lambda)
    (hc : ∀ j, IntegralPolynomial (c j)) (hd : ∀ j, IntegralPolynomial (d j)) {F : Lambda}
    (hF : IntegralPolynomial F) :
    redK φ (aeval (fun j => c j * X (pv p w j) + d j) F) =
      aeval (fun j => redK φ (c j) * X (pv p w j) + redK φ (d j)) (redK φ F) := by
  set Y : ℕ+ → MvPolynomial ℕ+ ℤ := fun j => liftZ (c j) * X (pv p w j) + liftZ (d j) with hY
  have hYmap : ∀ j, map (Int.castRingHom ℚ) (Y j) = c j * X (pv p w j) + d j := by
    intro j
    simp only [hY, map_add, map_mul, map_X, map_liftZ (hc j), map_liftZ (hd j)]
  have hid : aeval (fun j => c j * X (pv p w j) + d j) F =
      map (Int.castRingHom ℚ) (aeval Y (liftZ F)) := by
    rw [map_aeval_eq, map_liftZ hF]
    simp only [hYmap]
  rw [hid, redK, liftZ_map, map_aeval_eq]
  simp only [hY, map_add, map_mul, map_X, redK]

end Substitution

section TopMatch

variable {K : Type*} [Field K]

theorem tri_diag_off {p : ℕ+} {w : ℕ} {c d : ℕ+ → MvPolynomial ℕ+ K} (hc0 : ∀ j, c j ≠ 0)
    (hcl : ∀ j, c j ∈ supported K {k : ℕ+ | (k : ℕ) < p})
    (hdl : ∀ j, d j ∈ supported K {k : ℕ+ | k < pv p w j}) :
    (∀ j, degreeOf (pv p w j) (c j * X (pv p w j) + d j) = 1) ∧
      ∀ j k, pv p w j < k → degreeOf k (c j * X (pv p w j) + d j) = 0 := by
  have hcz : ∀ (j k : ℕ+), (p : ℕ) ≤ (k : ℕ) → degreeOf k (c j) = 0 := fun j k hk =>
    degreeOf_zero_of_supported (hcl j) (by simp only [Set.mem_ofPred_eq, not_lt]; exact hk)
  have hdz : ∀ (j k : ℕ+), pv p w j ≤ k → degreeOf k (d j) = 0 := fun j k hk =>
    degreeOf_zero_of_supported (hdl j) (by simpa only [Set.mem_ofPred_eq, not_lt] using hk)
  refine ⟨fun j => degreeOf_affine_K (hcz j _ ?_) (hdz j _ le_rfl) (hc0 j), fun j k hjk => ?_⟩
  · have := le_pv p w j
    omega
  · refine Nat.le_zero.1 ((degreeOf_add_le _ _ _).trans (max_le ?_ ?_))
    · refine (degreeOf_mul_le _ _ _).trans ?_
      have h1 : (p : ℕ) ≤ k := by
        have := le_pv p w j
        have h2 : ((pv p w j : ℕ+) : ℕ) < k := hjk
        omega
      rw [hcz j k h1, degreeOf_X_of_ne hjk.ne']
    · rw [hdz j k hjk.le]

theorem degreeOf_low_mul {A P : MvPolynomial ℕ+ K} {s : ℕ}
    (hA : A ∈ supported K {k : ℕ+ | (k : ℕ) < s}) (hA0 : A ≠ 0) (hP : P ≠ 0) {g : ℕ+}
    (hg : s ≤ (g : ℕ)) : degreeOf g (A * P) = degreeOf g P := by
  rw [degreeOf_mul_eq hA0 hP,
    degreeOf_zero_of_supported hA (k := g) (by simp only [Set.mem_ofPred_eq, not_lt]; exact hg),
    zero_add]

theorem degreeOf_low_mul_zero {A P : MvPolynomial ℕ+ K} {s : ℕ}
    (hA : A ∈ supported K {k : ℕ+ | (k : ℕ) < s}) {g : ℕ+} (hg : s ≤ (g : ℕ))
    (hP : degreeOf g P = 0) : degreeOf g (A * P) = 0 := by
  refine Nat.le_zero.1 ((degreeOf_mul_le _ _ _).trans ?_)
  rw [degreeOf_zero_of_supported hA (k := g) (by simp only [Set.mem_ofPred_eq, not_lt]; exact hg),
    hP]

/-- The largest generators of the two sides of `A Φ_η(T) = B Φ_ω(R)` match as pivots when `A`
and `B` involve only generators below the top pivot. -/
theorem pivot_top_match {p q : ℕ+} {w u : ℕ} {yω yη : ℕ+ → MvPolynomial ℕ+ K}
    (hdω : ∀ j, degreeOf (pv p w j) (yω j) = 1)
    (hoω : ∀ j k, pv p w j < k → degreeOf k (yω j) = 0)
    (hdη : ∀ j, degreeOf (pv q u j) (yη j) = 1)
    (hoη : ∀ j k, pv q u j < k → degreeOf k (yη j) = 0)
    {A B R T : MvPolynomial ℕ+ K} {sA sB : ℕ}
    (hA : A ∈ supported K {k : ℕ+ | (k : ℕ) < sA}) (hB : B ∈ supported K {k : ℕ+ | (k : ℕ) < sB})
    (hA0 : A ≠ 0) (hB0 : B ≠ 0) (hR0 : R ≠ 0) (hT0 : T ≠ 0) {j k : ℕ+}
    (hj1 : 1 ≤ degreeOf j R) (hj : ∀ i, j < i → degreeOf i R = 0)
    (hk1 : 1 ≤ degreeOf k T) (hk : ∀ i, k < i → degreeOf i T = 0)
    (hsA : sA ≤ (pv p w j : ℕ)) (hsB : sB ≤ (pv p w j : ℕ))
    (h : A * aeval yη T = B * aeval yω R) : pv p w j = pv q u k := by
  have hRt := degreeOf_aeval_topK hdω hoω hR0 hj1 hj
  have hTt := degreeOf_aeval_topK hdη hoη hT0 hk1 hk
  have hRg := degreeOf_aeval_gt_K hoω j R hj
  have hTg := degreeOf_aeval_gt_K hoη k T hk
  have hΦR0 : aeval yω R ≠ 0 := by
    intro h0
    rw [h0, degreeOf_zero] at hRt
    omega
  have hΦT0 : aeval yη T ≠ 0 := by
    intro h0
    rw [h0, degreeOf_zero] at hTt
    omega
  rcases lt_trichotomy (pv p w j) (pv q u k) with hlt | heq | hgt
  · exfalso
    have hlt' : (pv p w j : ℕ) < (pv q u k : ℕ) := hlt
    have e1 : degreeOf (pv q u k) (A * aeval yη T) = degreeOf k T := by
      rw [degreeOf_low_mul hA hA0 hΦT0 (by omega), hTt]
    have e2 : degreeOf (pv q u k) (B * aeval yω R) = 0 :=
      degreeOf_low_mul_zero hB (by omega) (hRg _ hlt)
    rw [h, e2] at e1
    omega
  · exact heq
  · exfalso
    have hgt' : (pv q u k : ℕ) < (pv p w j : ℕ) := hgt
    have e1 : degreeOf (pv p w j) (A * aeval yη T) = 0 :=
      degreeOf_low_mul_zero hA hsA (hTg _ hgt)
    have e2 : degreeOf (pv p w j) (B * aeval yω R) = degreeOf j R := by
      rw [degreeOf_low_mul hB hB0 hΦR0 hsB, hRt]
    rw [h, e2] at e1
    omega

end TopMatch


section PivotScalar

variable {K : Type*} [Field K] {p : ℕ+} {w : ℕ} {y : ℕ+ → MvPolynomial ℕ+ K}

/-- The substitution family: the `j`-th pivot generator goes to `y j`, every other generator is
fixed. -/
noncomputable def pivotFamilyK (p : ℕ+) (w : ℕ) (y : ℕ+ → MvPolynomial ℕ+ K) :
    ℕ+ → MvPolynomial ℕ+ K := Function.extend (pv p w) y X

theorem pivotFamilyK_pv (j : ℕ+) : pivotFamilyK p w y (pv p w j) = y j :=
  (pv_injective p w).extend_apply y X j

theorem pivotFamilyK_of_not_pv {k : ℕ+} (hk : ¬ ∃ j, pv p w j = k) :
    pivotFamilyK p w y k = X k :=
  Function.extend_apply' _ _ _ hk

theorem pivotFamilyK_of_lt {k : ℕ+} (hk : (k : ℕ) < p) : pivotFamilyK p w y k = X k :=
  pivotFamilyK_of_not_pv (by
    rintro ⟨j, rfl⟩
    have := le_pv p w j
    omega)

/-- The pivot substitution fixing every non-pivot generator. -/
noncomputable def pivotSubK (p : ℕ+) (w : ℕ) (y : ℕ+ → MvPolynomial ℕ+ K) :
    MvPolynomial ℕ+ K →ₐ[K] MvPolynomial ℕ+ K := aeval (pivotFamilyK p w y)

/-- The pivot embedding, sending `h_j` to the pivot generator `h_{jp+w}`. -/
noncomputable def pivotEmbK (p : ℕ+) (w : ℕ) : MvPolynomial ℕ+ K →ₐ[K] MvPolynomial ℕ+ K :=
  rename (pv p w)

theorem pivotEmbK_injective : Function.Injective (pivotEmbK (K := K) p w) :=
  rename_injective _ (pv_injective p w)

theorem pivotSubK_comp_pivotEmbK : (pivotSubK p w y).comp (pivotEmbK p w) = aeval y := by
  apply MvPolynomial.algHom_ext
  intro j
  simp [pivotSubK, pivotEmbK, pivotFamilyK_pv]

theorem pivotSubK_injective (hdiag : ∀ j, degreeOf (pv p w j) (y j) = 1)
    (hoff : ∀ j k, pv p w j < k → degreeOf k (y j) = 0) :
    Function.Injective (pivotSubK p w y) := by
  refine SkewClassInflation.triangular_pnat_injective (K := K) (pivotFamilyK p w y) id ?_ ?_
  · intro i
    by_cases h : ∃ j, pv p w j = i
    · obtain ⟨j, rfl⟩ := h
      rw [pivotFamilyK_pv]
      exact hdiag j
    · rw [pivotFamilyK_of_not_pv h]
      simp
  · intro i j hij
    by_cases h : ∃ j', pv p w j' = i
    · obtain ⟨j', rfl⟩ := h
      rw [pivotFamilyK_pv]
      exact hoff j' j hij
    · rw [pivotFamilyK_of_not_pv h]
      simp [degreeOf_X, hij.ne']

theorem aeval_eq_self_of_mem_supportedK {g : ℕ+ → MvPolynomial ℕ+ K} {T : Set ℕ+}
    (hg : ∀ k ∈ T, g k = X k) {f : MvPolynomial ℕ+ K} (hf : f ∈ supported K T) :
    aeval g f = f := by
  have hle : Algebra.adjoin K (X '' T) ≤ AlgHom.equalizer (aeval g) (AlgHom.id K _) := by
    refine Algebra.adjoin_le ?_
    rintro _ ⟨k, hk, rfl⟩
    simp [hg k hk]
  have := hle (supported_eq_adjoin_X (R := K) (s := T) ▸ hf)
  simpa [AlgHom.mem_equalizer] using this

theorem aeval_eq_C_eval_of_mem_supportedK {g : ℕ+ → MvPolynomial ℕ+ K} {T : Set ℕ+}
    (x : ℕ+ → K) (hg : ∀ k ∈ T, g k = C (x k)) {f : MvPolynomial ℕ+ K} (hf : f ∈ supported K T) :
    aeval g f = C (eval x f) := by
  have hle : Algebra.adjoin K (X '' T) ≤ AlgHom.equalizer (aeval g)
      ((Algebra.ofId K (MvPolynomial ℕ+ K)).comp (aeval x)) := by
    refine Algebra.adjoin_le ?_
    rintro _ ⟨k, hk, rfl⟩
    simp [hg k hk, MvPolynomial.algebraMap_eq]
  have := hle (supported_eq_adjoin_X (R := K) (s := T) ▸ hf)
  simp only [AlgHom.mem_equalizer, AlgHom.comp_apply] at this
  rw [this]
  simp [MvPolynomial.algebraMap_eq]

/-- **Normalizers are scalars over the pivots**, over an infinite field.  If the images `y_j` are
triangular in the pivots and `n' · P(y) = n · Q(y)` with `n, n'` nonzero and involving only
generators of index below `p`, then `P = q Q` for a nonzero scalar `q`. -/
theorem scalar_of_normalizersK [Infinite K] (hdiag : ∀ j, degreeOf (pv p w j) (y j) = 1)
    (hoff : ∀ j k, pv p w j < k → degreeOf k (y j) = 0) {n n' : MvPolynomial ℕ+ K}
    (hn : n ∈ supported K {k : ℕ+ | (k : ℕ) < p}) (hn' : n' ∈ supported K {k : ℕ+ | (k : ℕ) < p})
    (hn0 : n ≠ 0) (hn0' : n' ≠ 0) {f g : MvPolynomial ℕ+ K}
    (h : n' * aeval y f = n * aeval y g) : ∃ q : K, q ≠ 0 ∧ f = C q * g := by
  have hΓ := pivotSubK_injective hdiag hoff
  have hfix : ∀ m ∈ supported K {k : ℕ+ | (k : ℕ) < p}, pivotSubK p w y m = m := fun m hm =>
    aeval_eq_self_of_mem_supportedK (fun k hk => pivotFamilyK_of_lt hk) hm
  have h1 : n' * pivotEmbK p w f = n * pivotEmbK p w g := by
    apply hΓ
    rw [map_mul, map_mul, hfix n hn, hfix n' hn', ← AlgHom.comp_apply, ← AlgHom.comp_apply,
      pivotSubK_comp_pivotEmbK]
    exact h
  obtain ⟨x, hx⟩ : ∃ x : ℕ+ → K, eval x (n * n') ≠ 0 := by
    by_contra hall
    push Not at hall
    exact mul_ne_zero hn0 hn0' (MvPolynomial.funext fun x => by simpa using hall x)
  rw [map_mul] at hx
  have hxn : eval x n ≠ 0 := left_ne_zero_of_mul hx
  have hxn' : eval x n' ≠ 0 := right_ne_zero_of_mul hx
  set e : MvPolynomial ℕ+ K →ₐ[K] MvPolynomial ℕ+ K :=
    aeval (fun k : ℕ+ => if (k : ℕ) < p then (C (x k) : MvPolynomial ℕ+ K) else X k) with he
  have hen : ∀ m ∈ supported K {k : ℕ+ | (k : ℕ) < p}, e m = C (eval x m) := fun m hm =>
    aeval_eq_C_eval_of_mem_supportedK x (fun k hk => by simp [hk.out]) hm
  have hemb : ∀ m : MvPolynomial ℕ+ K, e (pivotEmbK p w m) = pivotEmbK p w m := by
    intro m
    refine aeval_eq_self_of_mem_supportedK (T := {k : ℕ+ | p ≤ (k : ℕ)}) ?_ ?_
    · intro k hk
      have : ¬ (k : ℕ) < p := not_lt.mpr hk
      simp [this]
    · rw [mem_supported]
      intro k hk
      have hk' := vars_rename (pv p w) m |> fun hh => hh (Finset.mem_coe.mp hk)
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hk'
      have := le_pv p w j
      change p ≤ (pv p w j : ℕ+)
      exact (PNat.coe_le_coe _ _).mp (by omega)
  have h2 := congrArg e h1
  rw [map_mul, map_mul, hen n hn, hen n' hn', hemb, hemb] at h2
  refine ⟨eval x n / eval x n', div_ne_zero hxn hxn', ?_⟩
  apply pivotEmbK_injective (p := p) (w := w)
  rw [map_mul, ← MvPolynomial.algebraMap_eq, AlgHom.commutes]
  rw [MvPolynomial.algebraMap_eq] at *
  have hc : (C (eval x n') : MvPolynomial ℕ+ K) * pivotEmbK p w f =
      C (eval x n) * pivotEmbK p w g := h2
  have : pivotEmbK p w f = C (eval x n')⁻¹ * (C (eval x n) * pivotEmbK p w g) := by
    rw [← hc, ← mul_assoc, ← C_mul, inv_mul_cancel₀ hxn', C_1, one_mul]
  rw [this, ← mul_assoc, ← C_mul, div_eq_inv_mul]

end PivotScalar

section TopForm

variable {K : Type*} [Field K]

/-- **The source quotient reduces to a power of `h_1`.**  Over a field, let
`A Φ_η(T) = B Φ_ω(R)` with `A`, `B` low, `R`, `T` nonzero homogeneous, `R` of weight `b + 1`
with vanishing top coefficient, and no source index `2 ≤ j ≤ b` matching a candidate pivot.  Then
`R = c h_1^{b+1}`. -/
theorem top_var_one {p q : ℕ+} {w u b : ℕ} {yω yη : ℕ+ → MvPolynomial ℕ+ K}
    (hdω : ∀ j, degreeOf (pv p w j) (yω j) = 1)
    (hoω : ∀ j k, pv p w j < k → degreeOf k (yω j) = 0)
    (hdη : ∀ j, degreeOf (pv q u j) (yη j) = 1)
    (hoη : ∀ j k, pv q u j < k → degreeOf k (yη j) = 0)
    {A B R T : MvPolynomial ℕ+ K} {n : ℕ} (hn : 0 < n) {JR : ℕ+} (hJR : (JR : ℕ) = b + 1)
    (hA : A ∈ supported K {k : ℕ+ | (k : ℕ) < p}) (hB : B ∈ supported K {k : ℕ+ | (k : ℕ) < q})
    (hA0 : A ≠ 0) (hB0 : B ≠ 0) (hq : (q : ℕ) ≤ p + w) (hR0 : R ≠ 0) (hT0 : T ≠ 0)
    (hRh : IsWeightedHomogeneous degWeight R (JR : ℕ))
    (hTh : IsWeightedHomogeneous degWeight T n)
    (htop : R.coeff (Finsupp.single JR 1) = 0)
    (hmis : ∀ j k : ℕ+, 2 ≤ (j : ℕ) → (j : ℕ) ≤ b → pv p w j ≠ pv q u k)
    (h : A * aeval yη T = B * aeval yω R) :
    ∃ c : K, c ≠ 0 ∧ R = C c * X 1 ^ (b + 1) := by
  obtain ⟨j, hj1, hj, hjn⟩ := exists_top_var JR.pos hRh hR0
  obtain ⟨k, hk1, hk, -⟩ := exists_top_var hn hTh hT0
  have hdeg0 : degreeOf JR R = 0 := degreeOf_top_eq_zero hRh htop
  have hjJ : j ≠ JR := fun h' => by
    rw [h', hdeg0] at hj1
    omega
  have hjb : (j : ℕ) ≤ b := by
    have : (j : ℕ) ≠ JR := fun h' => hjJ (PNat.eq h')
    omega
  have hmatch := pivot_top_match hdω hoω hdη hoη hA hB hA0 hB0 hR0 hT0 hj1 hj hk1 hk
    (by have := le_pv p w j; omega) (by have := le_pv p w j; omega) h
  have hj1' : j = 1 := by
    by_contra hne
    have : 2 ≤ (j : ℕ) := by
      have := j.pos
      have : (j : ℕ) ≠ 1 := fun h' => hne (PNat.eq h')
      omega
    exact hmis j k this hjb hmatch
  subst hj1'
  have hsupp : R.support ⊆ {Finsupp.single 1 (b + 1)} := by
    intro d hd
    have hd1 : ∀ i : ℕ+, i ≠ 1 → d i = 0 := by
      intro i hi
      have h1i : 1 < i := lt_of_le_of_ne (one_le : 1 ≤ i) (Ne.symm hi)
      have := monomial_le_degreeOf i hd
      rw [hj i h1i] at this
      omega
    have hde : d = Finsupp.single 1 (d 1) := by
      ext i
      by_cases hi : i = 1
      · subst hi; simp
      · simp [hd1 i hi, Ne.symm hi]
    have hw := hRh (mem_support_iff.1 hd)
    rw [hde] at hw
    simp [Finsupp.weight_apply, Finsupp.sum_single_index, degWeight] at hw
    rw [Finset.mem_singleton, hde]
    congr 1
    omega
  have hmono := eq_monomial_of_support_subset_singleton
    (fun d hd => Finset.mem_singleton.1 (hsupp hd))
  refine ⟨R.coeff (Finsupp.single 1 (b + 1)), ?_, ?_⟩
  · intro h0
    rw [h0, monomial_zero] at hmono
    exact hR0 hmono
  · rw [C_mul_X_pow_eq_monomial]
    exact hmono

end TopForm


section Core

variable {K : Type*} [Field K]

theorem IsSign.ne_zero' {ε : MvPolynomial ℕ+ K} (hε : IsSign ε) : ε ≠ 0 := by
  rcases hε with rfl | rfl
  · exact one_ne_zero
  · exact neg_ne_zero.2 one_ne_zero

theorem IsSign.mem_supported' {ε : MvPolynomial ℕ+ K} (hε : IsSign ε) (S : Set ℕ+) :
    ε ∈ supported K S := by
  rcases hε with rfl | rfl
  · exact Subalgebra.one_mem _
  · exact Subalgebra.neg_mem _ (Subalgebra.one_mem _)

/-- **The reduced contradiction** (`lem:modular-saturation`).  Over an infinite field, suppose the
reduced identity `χ_ω^b Φ_η(T) = ε 𝒩 χ_η^a Φ_ω(R)` holds with `R` of weight `b + 1` and vanishing
top coefficient, no source pivot `jp + w`, `2 ≤ j ≤ b`, meeting a candidate pivot, and
`Φ_η(v) = 𝒩 f`, `Φ_ω(h_1) = f`.  If `χ_η^a/(χ_ω^b 𝒩^b)` lies in the fraction field of the
generators below `q`, then `T` is a scalar multiple of `v^{b+1}`, forcing `a = m b`. -/
theorem modular_core [Infinite K] {p q : ℕ+} {w u a b m : ℕ} {yω yη : ℕ+ → MvPolynomial ℕ+ K}
    (hdω : ∀ j, degreeOf (pv p w j) (yω j) = 1)
    (hoω : ∀ j k, pv p w j < k → degreeOf k (yω j) = 0)
    (hdη : ∀ j, degreeOf (pv q u j) (yη j) = 1)
    (hoη : ∀ j k, pv q u j < k → degreeOf k (yη j) = 0)
    {χω χη N ε f v : MvPolynomial ℕ+ K}
    (hχω : χω ∈ supported K {k : ℕ+ | (k : ℕ) < p})
    (hχη : χη ∈ supported K {k : ℕ+ | (k : ℕ) < q})
    (hN : N ∈ supported K {k : ℕ+ | (k : ℕ) < q}) (hε : IsSign ε)
    (hχω0 : χω ≠ 0) (hχη0 : χη ≠ 0) (hN0 : N ≠ 0) (hq : (q : ℕ) ≤ p + w)
    {R T : MvPolynomial ℕ+ K} {JR JT : ℕ+} (hJR : (JR : ℕ) = b + 1) (hJT : (JT : ℕ) = a + m)
    (hRh : IsWeightedHomogeneous degWeight R (JR : ℕ))
    (hTh : IsWeightedHomogeneous degWeight T (JT : ℕ))
    (hR0 : R ≠ 0) (hT0 : T ≠ 0) (htop : R.coeff (Finsupp.single JR 1) = 0)
    (hvh : IsWeightedHomogeneous degWeight v m)
    (hmis : ∀ j k : ℕ+, 2 ≤ (j : ℕ) → (j : ℕ) ≤ b → pv p w j ≠ pv q u k)
    (hfv : aeval yη v = N * f) (hf1 : yω 1 = f)
    (hfine : ∃ s t : MvPolynomial ℕ+ K, s ∈ supported K {k : ℕ+ | (k : ℕ) < q} ∧
      t ∈ supported K {k : ℕ+ | (k : ℕ) < q} ∧ t ≠ 0 ∧ t * χη ^ a = s * (χω ^ b * N ^ b))
    (hid : χω ^ b * aeval yη T = ε * N * χη ^ a * aeval yω R) (ha : a ≠ m * b) : False := by
  have hAm : χω ^ b ∈ supported K {k : ℕ+ | (k : ℕ) < p} := Subalgebra.pow_mem _ hχω _
  have hBm : ε * N * χη ^ a ∈ supported K {k : ℕ+ | (k : ℕ) < q} :=
    Subalgebra.mul_mem _ (Subalgebra.mul_mem _ (hε.mem_supported' _) hN)
      (Subalgebra.pow_mem _ hχη _)
  have hB0 : ε * N * χη ^ a ≠ 0 :=
    mul_ne_zero (mul_ne_zero hε.ne_zero' hN0) (pow_ne_zero _ hχη0)
  obtain ⟨c, hc0, hRC⟩ := top_var_one hdω hoω hdη hoη (n := (JT : ℕ)) JT.pos hJR hAm hBm
    (pow_ne_zero _ hχω0) hB0 hq hR0 hT0 hRh hTh htop hmis hid
  have hΦR : aeval yω R = C c * f ^ (b + 1) := by
    rw [hRC]
    simp [map_mul, map_pow, hf1, MvPolynomial.algebraMap_eq]
  have hΦv : aeval yη (v ^ (b + 1)) = (N * f) ^ (b + 1) := by rw [map_pow, hfv]
  have key : χω ^ b * N ^ b * aeval yη T = (ε * C c * χη ^ a) * aeval yη (v ^ (b + 1)) := by
    rw [hΦv]
    calc χω ^ b * N ^ b * aeval yη T = N ^ b * (χω ^ b * aeval yη T) := by ring
      _ = N ^ b * (ε * N * χη ^ a * (C c * f ^ (b + 1))) := by rw [hid, hΦR]
      _ = (ε * C c * χη ^ a) * (N * f) ^ (b + 1) := by ring
  obtain ⟨s, t, hs, ht, ht0, hst⟩ := hfine
  have hA0 : χω ^ b * N ^ b ≠ 0 := mul_ne_zero (pow_ne_zero _ hχω0) (pow_ne_zero _ hN0)
  have hs0 : s ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hst
    exact mul_ne_zero ht0 (pow_ne_zero _ hχη0) hst
  have hcore : (χω ^ b * N ^ b) * (t * aeval yη T) =
      (χω ^ b * N ^ b) * ((ε * C c * s) * aeval yη (v ^ (b + 1))) := by
    calc (χω ^ b * N ^ b) * (t * aeval yη T) = t * (χω ^ b * N ^ b * aeval yη T) := by ring
      _ = t * ((ε * C c * χη ^ a) * aeval yη (v ^ (b + 1))) := by rw [key]
      _ = ε * C c * (t * χη ^ a) * aeval yη (v ^ (b + 1)) := by ring
      _ = (χω ^ b * N ^ b) * ((ε * C c * s) * aeval yη (v ^ (b + 1))) := by rw [hst]; ring
  have h5 := mul_left_cancel₀ hA0 hcore
  have hn : ε * C c * s ∈ supported K {k : ℕ+ | (k : ℕ) < q} :=
    Subalgebra.mul_mem _ (Subalgebra.mul_mem _ (hε.mem_supported' _)
      ((supported K _).algebraMap_mem c)) hs
  have hn0 : ε * C c * s ≠ 0 := mul_ne_zero (mul_ne_zero hε.ne_zero' (C_ne_zero.2 hc0)) hs0
  obtain ⟨q', hq', hTq⟩ := scalar_of_normalizersK hdη hoη hn ht hn0 ht0 h5
  have hw : IsWeightedHomogeneous degWeight (C q' * v ^ (b + 1)) ((b + 1) • m) :=
    (hvh.pow (b + 1)).C_mul q'
  rw [← hTq] at hw
  have hwt := hTh.inj_right hT0 hw
  rw [smul_eq_mul] at hwt
  apply ha
  nlinarith

end Core


section Lift

variable {K K' : Type*} [CommRing K] [CommRing K']

theorem redK_map (ψ : K →+* K') (φ : ℤ →+* K) (f : Lambda) :
    map ψ (redK φ f) = redK (ψ.comp φ) f := by
  rw [redK, redK, map_map]

theorem map_mem_supported (ψ : K →+* K') {f : MvPolynomial ℕ+ K} {S : Set ℕ+}
    (hf : f ∈ supported K S) : map ψ f ∈ supported K' S := by
  rw [mem_supported] at hf ⊢
  exact (Finset.coe_subset.2 (vars_map _ _)).trans hf

end Lift

theorem isWeightedHomogeneous_of_smul {R₀ : Lambda} {g : ℚ} (hg : g ≠ 0) {n : ℕ}
    (h : IsWeightedHomogeneous degWeight (g • R₀) n) : IsWeightedHomogeneous degWeight R₀ n := by
  intro d hd
  apply h
  rw [coeff_smul, smul_eq_mul]
  exact mul_ne_zero hg hd

/-- The common-period decomposition: `b p = a q` with `a, b` coprime gives `p = a d`,
`q = b d`. -/
theorem period_decomp {a b p q : ℕ} (ha : 1 ≤ a) (hp : 0 < p) (hcop : IsCoprime (a : ℤ) b)
    (h : b * p = a * q) : ∃ d : ℤ, 0 < d ∧ (p : ℤ) = a * d ∧ (q : ℤ) = b * d := by
  have h1 : (a : ℤ) ∣ b * p := ⟨q, by exact_mod_cast h⟩
  obtain ⟨d, hd⟩ := hcop.dvd_of_dvd_mul_left h1
  refine ⟨d, ?_, hd, ?_⟩
  · have : (0 : ℤ) < p := by exact_mod_cast hp
    rw [hd] at this
    by_contra hneg
    push Not at hneg
    nlinarith [(by exact_mod_cast ha : (1 : ℤ) ≤ a)]
  · have h2 : (a : ℤ) * q = a * (b * d) := by
      have : (b : ℤ) * p = a * q := by exact_mod_cast h
      rw [← this, hd]; ring
    exact mul_left_cancel₀ (by exact_mod_cast (by omega : a ≠ 0)) h2


section Obstruction

theorem redK_mul_prim {K : Type*} [CommRing K] (φ : ℤ →+* K) {f g : Lambda}
    (hf : IsPrimitiveIntegral f) (hg : IsPrimitiveIntegral g) :
    redK φ (f * g) = redK φ f * redK φ g := redK_mul φ hf.1 hg.1

/-- The pivot generator image is the substituted affine form. -/
theorem redK_pivot_gen {K : Type*} [CommRing K] (φ : ℤ →+* K) (p : ℕ+) (w : ℕ) (c d : Lambda)
    (hc : IntegralPolynomial c) (hd : IntegralPolynomial d) :
    redK φ (c * X (pv p w 1) + d) = redK φ c * X (pv p w 1) + redK φ d := by
  rw [redK_add φ (integral_polynomial_mul hc (integral_polynomial_X _)) hd,
    redK_mul φ hc (integral_polynomial_X _), redK_X]

/-- **The ratio hypothesis of `lem:modular-saturation`.**  After reduction at every prime `ℓ`, the
ratio `num / den` lies in the fraction field of `𝔽_ℓ[h_k : k < d]`. -/
def FineFieldRatio (d : ℕ) (num den : Lambda) : Prop :=
  ∀ ℓ : ℕ, ℓ.Prime → ∃ s t : MvPolynomial ℕ+ (ZMod ℓ),
    s ∈ supported (ZMod ℓ) {k : ℕ+ | (k : ℕ) < d} ∧
    t ∈ supported (ZMod ℓ) {k : ℕ+ | (k : ℕ) < d} ∧ t ≠ 0 ∧
    t * redK (Int.castRingHom (ZMod ℓ)) num = s * redK (Int.castRingHom (ZMod ℓ)) den

/-- **The mod-`ℓ` obstruction** (`lem:modular-saturation`).  Suppose primitive integral `R₀`,
`T₀` of weights `b + 1`, `a + m` satisfy the exact identity and the top coefficient of `R₀` is
divisible by a prime `ℓ`.  Then the reduced ratio hypothesis is contradicted. -/
theorem modular_obstruction {ω η : MarkedInner} (hω : ω.IsLegal) (hη : η.IsLegal)
    {χω χη : Lambda} {ρω ρη : ℚ} (hcω : WeightedCov ω χω ρω) (hcη : WeightedCov η χη ρη)
    {V : Diagram} (hV : Plan.IsRibbon V) {a b : ℕ} (ha : 1 ≤ a) (hb : 2 ≤ b)
    (hcop : IsCoprime (a : ℤ) b) (hℓ : b * ω.period.toNat = a * η.period.toNat)
    (hL : span ω.E = span V * η.period.toNat + η.width)
    (hΦV : compositionMap η (cellSchur V) = fullNormalizer η V * cellSchur ω.E)
    {ε : Lambda} (hε : IsSign ε) {R₀ T₀ : Lambda} (hR₀ : IsPrimitiveIntegral R₀)
    (hT₀ : IsPrimitiveIntegral T₀)
    (hRh : IsWeightedHomogeneous degWeight R₀ (b + 1))
    (hTh : IsWeightedHomogeneous degWeight T₀ (a + span V))
    (hid : χω ^ b * compositionMap η T₀ =
      ε * fullNormalizer η V * χη ^ a * compositionMap ω R₀)
    (hfine : FineFieldRatio η.period.toNat (χη ^ a) (χω ^ b * fullNormalizer η V ^ b))
    {ℓ : ℕ} (hℓp : ℓ.Prime)
    (htop : (ℓ : ℤ) ∣ (R₀.coeff (Finsupp.single b.succPNat 1)).num) : False := by
  classical
  have : Fact ℓ.Prime := ⟨hℓp⟩
  let K := AlgebraicClosure (ZMod ℓ)
  let ψ : ZMod ℓ →+* K := algebraMap (ZMod ℓ) K
  let φ : ℤ →+* K := ψ.comp (Int.castRingHom (ZMod ℓ))
  have hφ : ∀ r : ℤ, φ r = 0 ↔ (ℓ : ℤ) ∣ r := by
    intro r
    simp only [φ, RingHom.comp_apply]
    rw [map_eq_zero ψ]
    exact ZMod.intCast_zmod_eq_zero_iff_dvd r ℓ
  have hVc : IsConnectedSkew V := hV.1
  have hspV : 1 ≤ span V := Finset.card_pos.2 (hVc.2.1.image content)
  have hχωP := hcω.isPrimitiveIntegral hω
  have hχηP := hcη.isPrimitiveIntegral hη
  have hNP := isPrimitiveIntegral_fullNormalizer hη V
  have hεP := hε.isPrimitiveIntegral
  have hΦT := compositionMap_isPrimitiveIntegral hη hT₀
  have hΦR := compositionMap_isPrimitiveIntegral hω hR₀
  obtain ⟨cω, dω, hcω0, hcωl, hdωl, hcωP, hdωI, hformω⟩ := compositionMap_primitive_form hω
  obtain ⟨cη, dη, hcη0, hcηl, hdηl, hcηP, hdηI, hformη⟩ := compositionMap_primitive_form hη
  set pω := periodPNat ω hω with hpω
  set qη := periodPNat η hη with hqη
  have himgω : ∀ {F : Lambda}, IntegralPolynomial F →
      redK φ (compositionMap ω F) = aeval (fun j => redK φ (cω j) * X (pv pω ω.width j) +
        redK φ (dω j)) (redK φ F) := fun {F} hF => by
    rw [hformω F]
    exact redK_aeval_pivot φ pω ω.width cω dω (fun j => (hcωP j).1) hdωI hF
  have himgη : ∀ {F : Lambda}, IntegralPolynomial F →
      redK φ (compositionMap η F) = aeval (fun j => redK φ (cη j) * X (pv qη η.width j) +
        redK φ (dη j)) (redK φ F) := fun {F} hF => by
    rw [hformη F]
    exact redK_aeval_pivot φ qη η.width cη dη (fun j => (hcηP j).1) hdηI hF
  have hbase : ∀ {c d : ℕ+ → Lambda} {p : ℕ+} {w : ℕ}, (∀ j, IsPrimitiveIntegral (c j)) →
      (∀ j, IntegralPolynomial (d j)) → (∀ j, c j ∈ supported ℚ {k : ℕ+ | (k : ℕ) < p}) →
      (∀ j, d j ∈ supported ℚ {k : ℕ+ | k < pv p w j}) →
      (∀ j, degreeOf (pv p w j) (redK φ (c j) * X (pv p w j) + redK φ (d j)) = 1) ∧
        ∀ j k, pv p w j < k → degreeOf k (redK φ (c j) * X (pv p w j) + redK φ (d j)) = 0 :=
    fun {c d p w} hcP hdI hcl hdl => tri_diag_off (fun j => redK_ne_zero φ hℓp hφ (hcP j))
      (fun j => redK_mem_supported φ (hcP j).1 (hcl j))
      (fun j => redK_mem_supported φ (hdI j) (hdl j))
  obtain ⟨hdω, hoω⟩ := hbase hcωP hdωI hcωl hdωl
  obtain ⟨hdη, hoη⟩ := hbase hcηP hdηI hcηl hdηl
  -- the identity over `K`
  have h1 := congrArg (redK φ) hid
  rw [redK_mul_prim φ (hχωP.pow b) hΦT, redK_pow φ hχωP.1, himgη hT₀.1,
    redK_mul_prim φ ((hεP.mul hNP).mul (hχηP.pow a)) hΦR,
    redK_mul_prim φ (hεP.mul hNP) (hχηP.pow a), redK_mul_prim φ hεP hNP, redK_pow φ hχηP.1,
    himgω hR₀.1] at h1
  have hVs := isPrimitiveIntegral_cellSchur hVc.1
  have hEs := isPrimitiveIntegral_cellSchur (hω.1.1).1
  have hfv := congrArg (redK φ) hΦV
  rw [himgη hVs.1, redK_mul_prim φ hNP hEs] at hfv
  have hf1 : redK φ (cellSchur ω.E) = redK φ (cω 1) * X (pv pω ω.width 1) + redK φ (dω 1) := by
    rw [← redK_pivot_gen φ pω ω.width _ _ (hcωP 1).1 (hdωI 1), ← compositionMap_X_one ω,
      hformω, aeval_X]
  have hLω : span ω.E = ω.period.toNat + ω.width := by
    have := hω.1.span_eq
    have := hω.period_pos
    omega
  have hpos : 0 < ω.period.toNat := by have := hω.period_pos; omega
  obtain ⟨d, hd, hpd, hqd⟩ := period_decomp ha hpos hcop hℓ
  have hLz : (a : ℤ) * d + ω.width = span V * (b * d) + η.width := by
    have h2 : (span ω.E : ℤ) = ω.period.toNat + ω.width := by exact_mod_cast hLω
    have h3 : (span ω.E : ℤ) = span V * η.period.toNat + η.width := by exact_mod_cast hL
    rw [← hpd, ← hqd]
    linarith
  have hmis : ∀ j k : ℕ+, 2 ≤ (j : ℕ) → (j : ℕ) ≤ b → pv pω ω.width j ≠ pv qη η.width k := by
    intro j k hj hjb heq
    have h1 : (j : ℕ) * ω.period.toNat + ω.width = k * η.period.toNat + η.width :=
      congrArg PNat.val heq
    have h2 : (j : ℤ) * (a * d) + ω.width = k * (b * d) + η.width := by
      rw [← hpd, ← hqd]; exact_mod_cast h1
    exact pivot_mismatch hcop hd hLz (by exact_mod_cast hj) (by exact_mod_cast hjb) h2
  have hq : (qη : ℕ) ≤ pω + ω.width := by
    have : η.period.toNat ≤ span V * η.period.toNat := Nat.le_mul_of_pos_left _ hspV
    change η.period.toNat ≤ ω.period.toNat + ω.width
    omega
  have hvh : IsWeightedHomogeneous degWeight (redK φ (cellSchur V)) (span V) := by
    have := isWeightedHomogeneous_cellSchur hVc.1
    rw [hV.2] at this
    exact redK_homogeneous φ this
  have hne : a ≠ span V * b := by
    intro h
    apply weight_not_dvd hcop (by exact_mod_cast hb) (x := -(span V : ℤ))
    exact ⟨0, by rw [h]; push_cast; ring⟩
  obtain ⟨s, t, hs, ht, ht0, hst⟩ := hfine ℓ hℓp
  have hmapst := congrArg (map ψ) hst
  rw [map_mul, map_mul, redK_map, redK_map] at hmapst
  rw [redK_pow φ hχηP.1, redK_mul_prim φ (hχωP.pow b) (hNP.pow b), redK_pow φ hχωP.1,
    redK_pow φ hNP.1] at hmapst
  have hJT : ((⟨a + span V, by omega⟩ : ℕ+) : ℕ) = a + span V := rfl
  refine modular_core (K := K) (p := pω) (q := qη) (w := ω.width) (u := η.width) (a := a)
    (b := b) (m := span V) (yω := fun j => redK φ (cω j) * X (pv pω ω.width j) +
      redK φ (dω j)) (yη := fun j => redK φ (cη j) * X (pv qη η.width j) + redK φ (dη j))
    hdω hoω hdη hoη (redK_mem_supported φ hχωP.1 (hcω.mem_supported hω))
    (redK_mem_supported φ hχηP.1 (hcη.mem_supported hη))
    (redK_mem_supported φ hNP.1 (fullNormalizer_mem_supported hη V))
    (redK_sign φ hε) (redK_ne_zero φ hℓp hφ hχωP) (redK_ne_zero φ hℓp hφ hχηP)
    (redK_ne_zero φ hℓp hφ hNP) hq (JR := b.succPNat) (JT := ⟨a + span V, by omega⟩)
    (Nat.succPNat_coe b) hJT (by rw [Nat.succPNat_coe]; exact redK_homogeneous φ hRh)
    (redK_homogeneous φ hTh) (redK_ne_zero φ hℓp hφ hR₀)
    (redK_ne_zero φ hℓp hφ hT₀) ?_ hvh hmis hfv.symm.symm hf1.symm ?_ h1 hne
  · rw [redK_coeff]
    exact (hφ _).2 htop
  · refine ⟨map ψ s, map ψ t, map_mem_supported ψ hs, map_mem_supported ψ ht, ?_, hmapst⟩
    exact fun h0 => ht0 (map_injective ψ ψ.injective (h0.trans (map_zero _).symm))

end Obstruction


/-- **`lem:modular-saturation`.**  Let `V` be a ribbon of span `m`, `R`, `T` integral high
quotients of weights `b + 1`, `a + m` with common content `g₀` (`R = g₀ R₀`, `T = g₀ T₀`,
`R₀`, `T₀` primitive integral) and equal absolute top coefficients `A₀`, and let them satisfy the
exact identity `χ_ω^b Φ_η(T) = ε 𝒩_V χ_η^a Φ_ω(R)`.  With `Φ_η(v_V) = 𝒩_V f` and the finer-field
hypothesis on `χ_η^a / (χ_ω^b 𝒩_V^b)` modulo every prime, `A₀ = g₀`.  The primitive nonzero
triangular leading coefficients of both modified maps are the theorems
`compositionMap_primitive_form` and `compositionMap_isPrimitiveIntegral`.  Equality of the two
top coefficients is not consumed: the conclusion reads off the top coefficient of `R`. -/
theorem modular_saturation {ω η : MarkedInner} (hω : ω.IsLegal) (hη : η.IsLegal)
    {χω χη : Lambda} {ρω ρη : ℚ} (hcω : WeightedCov ω χω ρω) (hcη : WeightedCov η χη ρη)
    {V : Diagram} (hV : Plan.IsRibbon V) {a b : ℕ} (ha : 1 ≤ a) (hb : 2 ≤ b)
    (hcop : IsCoprime (a : ℤ) b) (hℓ : b * ω.period.toNat = a * η.period.toNat)
    (hL : span ω.E = span V * η.period.toNat + η.width)
    (hΦV : compositionMap η (cellSchur V) = fullNormalizer η V * cellSchur ω.E)
    {ε : Lambda} (hε : IsSign ε) {R₀ T₀ : Lambda} (hR₀ : IsPrimitiveIntegral R₀)
    (hT₀ : IsPrimitiveIntegral T₀) {g₀ A₀ : ℚ} (hg₀ : 0 < g₀)
    (hRh : IsWeightedHomogeneous degWeight (g₀ • R₀) (b + 1))
    (hTh : IsWeightedHomogeneous degWeight (g₀ • T₀) (a + span V))
    (hAR : |(g₀ • R₀).coeff (Finsupp.single b.succPNat 1)| = A₀)
    (_hAT : |(g₀ • T₀).coeff (Finsupp.single (⟨a + span V, by omega⟩ : ℕ+) 1)| = A₀)
    (hid : χω ^ b * compositionMap η (g₀ • T₀) =
      ε * fullNormalizer η V * χη ^ a * compositionMap ω (g₀ • R₀))
    (hfine : FineFieldRatio η.period.toNat (χη ^ a) (χω ^ b * fullNormalizer η V ^ b)) :
    A₀ = g₀ := by
  have hg0 : g₀ ≠ 0 := hg₀.ne'
  have hid' : χω ^ b * compositionMap η T₀ =
      ε * fullNormalizer η V * χη ^ a * compositionMap ω R₀ := by
    rw [map_smul, map_smul, mul_smul_comm, mul_smul_comm] at hid
    exact smul_right_injective _ hg0 hid
  obtain ⟨z, hz⟩ := hR₀.1 (Finsupp.single b.succPNat 1)
  have hzn : (R₀.coeff (Finsupp.single b.succPNat 1)).num = z := by
    rw [hz, Rat.num_intCast]
  have habs : z.natAbs = 1 := by
    by_contra hne
    exact modular_obstruction hω hη hcω hcη hV ha hb hcop hℓ hL hΦV hε hR₀ hT₀
      (isWeightedHomogeneous_of_smul hg0 hRh) (isWeightedHomogeneous_of_smul hg0 hTh) hid' hfine
      (Nat.minFac_prime hne) (by
        rw [hzn]
        exact Int.natCast_dvd.2 (Nat.minFac_dvd _))
  rw [coeff_smul, smul_eq_mul, hz, abs_mul, abs_of_pos hg₀] at hAR
  have : |(z : ℚ)| = 1 := by
    rw [← Int.cast_abs, Int.abs_eq_natAbs, habs]
    simp
  rw [this, mul_one] at hAR
  exact hAR.symm

end SkewPeriodComparison
