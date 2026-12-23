-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Aligned/LeadingTools.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Aligned/LeadingTools.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Aligned/LeadingTools.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Aligned.DistinctRealization
import SkewRibbonPeriod.Aligned.DistinctLeading
import SkewRibbonPeriod.Aligned.CurrentTools

/-!
# Initial forms and fine-pivot independence

Supports `lem:distinct-leading` in `shields-2026-skew-ribbon-period.tex` (`app:aligned`).

* the initial form of a power, of a signed multiple and of a difference (`inOrd_sub_cases`);
* `ratio_zero_of_independent`: if `ℓ₁ Φ_{η₀}(ι_γ X) = ℓ₂ Φ_{η₀}(ι_γ W)` with `ℓ₁, ℓ₂` below the
  period and `X` not a rational multiple of `W`, then `ℓ₁ = ℓ₂ = 0` (independence in the fresh
  pivots).

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing SkewMarkedFactor MvPolynomial

section InitialForms

theorem homogeneousComponent_eq_zero_of_lt_ordLow {f : Lambda} {k : ℕ} (hk : k < ordLow f) :
    homogeneousComponent k f = 0 := by
  by_contra h
  exact absurd (Nat.sInf_le h) (not_le.2 hk)

theorem inOrd_of_isHomogeneous {g : Lambda} {n : ℕ} (hg : IsHomogeneous g n) (h0 : g ≠ 0) :
    inOrd g = g ∧ ordLow g = n := by
  have hc : ∀ k, homogeneousComponent k g = if k = n then g else 0 := fun k =>
    homogeneousComponent_of_mem hg
  have hord : ordLow g = n := by
    refine ordLow_eq_of_components (fun d hd => ?_) ?_
    · rw [hc, if_neg hd.ne]
    · rw [hc, if_pos rfl]; exact h0
  exact ⟨by unfold inOrd; rw [hord, hc, if_pos rfl], hord⟩

theorem inOrd_pow {f : Lambda} (hf : f ≠ 0) (n : ℕ) :
    inOrd (f ^ n) = inOrd f ^ n ∧ ordLow (f ^ n) = n * ordLow f := by
  induction n with
  | zero =>
    simpa using inOrd_of_isHomogeneous (isHomogeneous_one ℕ+ ℚ) one_ne_zero
  | succ n ih =>
    rw [pow_succ, (inOrd_mul (pow_ne_zero _ hf) hf).1, (inOrd_mul (pow_ne_zero _ hf) hf).2,
      ih.1, ih.2, pow_succ]
    exact ⟨rfl, by ring⟩

theorem inOrd_sign {ε : ℤ} (hε : ε = 1 ∨ ε = -1) :
    inOrd (ε : Lambda) = ε ∧ ordLow (ε : Lambda) = 0 := by
  have hh : IsHomogeneous (ε : Lambda) 0 := by
    rw [show (ε : Lambda) = C (ε : ℚ) by simp]; exact isHomogeneous_C _ _
  exact inOrd_of_isHomogeneous hh (sign_ne_zero hε)

theorem inOrd_sign_mul {ε : ℤ} (hε : ε = 1 ∨ ε = -1) {f : Lambda} (hf : f ≠ 0) :
    inOrd ((ε : Lambda) * f) = ε * inOrd f ∧ ordLow ((ε : Lambda) * f) = ordLow f := by
  rw [(inOrd_mul (sign_ne_zero hε) hf).1, (inOrd_mul (sign_ne_zero hε) hf).2,
    (inOrd_sign hε).1, (inOrd_sign hε).2, zero_add]
  exact ⟨rfl, rfl⟩

/-- **The initial form of a difference.** -/
theorem inOrd_sub_cases {f g : Lambda} (hf : f ≠ 0) (hg : g ≠ 0) (hfg : f - g ≠ 0) :
    (ordLow f < ordLow g ∧ inOrd (f - g) = inOrd f) ∨
    (ordLow g < ordLow f ∧ inOrd (f - g) = -inOrd g) ∨
    (ordLow f = ordLow g ∧ inOrd f = inOrd g) ∨
    (ordLow f = ordLow g ∧ inOrd (f - g) = inOrd f - inOrd g ∧ ordLow (f - g) = ordLow f) := by
  have hlow : ∀ k, k < ordLow f → k < ordLow g → homogeneousComponent k (f - g) = 0 := by
    intro k h1 h2
    rw [map_sub, homogeneousComponent_eq_zero_of_lt_ordLow h1,
      homogeneousComponent_eq_zero_of_lt_ordLow h2, sub_zero]
  rcases lt_trichotomy (ordLow f) (ordLow g) with h | h | h
  · left
    refine ⟨h, ?_⟩
    have hc : homogeneousComponent (ordLow f) (f - g) = inOrd f := by
      rw [map_sub, homogeneousComponent_eq_zero_of_lt_ordLow h, sub_zero]; rfl
    have ho : ordLow (f - g) = ordLow f :=
      ordLow_eq_of_components (fun d hd => hlow d hd (by omega))
        (by rw [hc]; exact inOrd_ne_zero hf)
    unfold inOrd at hc ⊢; rw [ho]; exact hc
  · by_cases hc : inOrd f = inOrd g
    · exact Or.inr (Or.inr (Or.inl ⟨h, hc⟩))
    · right; right; right
      have hcomp : homogeneousComponent (ordLow f) (f - g) = inOrd f - inOrd g := by
        rw [map_sub]; unfold inOrd; rw [h]
      have ho : ordLow (f - g) = ordLow f :=
        ordLow_eq_of_components (fun d hd => hlow d hd (by omega))
          (by rw [hcomp]; exact sub_ne_zero.2 hc)
      refine ⟨h, ?_, ho⟩
      unfold inOrd at hcomp ⊢; rw [ho]; exact hcomp
  · right; left
    refine ⟨h, ?_⟩
    have hc : homogeneousComponent (ordLow g) (f - g) = -inOrd g := by
      rw [map_sub, homogeneousComponent_eq_zero_of_lt_ordLow h, zero_sub]; rfl
    have ho : ordLow (f - g) = ordLow g :=
      ordLow_eq_of_components (fun d hd => hlow d (by omega) hd)
        (by rw [hc]; exact neg_ne_zero.2 (inOrd_ne_zero hg))
    unfold inOrd at hc ⊢; rw [ho]; exact hc

end InitialForms

section Independence

theorem carriedInvolution_involutive (γ : Bool) (f : Lambda) :
    carriedInvolution γ (carriedInvolution γ f) = f := by
  unfold carriedInvolution
  split_ifs
  · exact schurInvolution_involutive f
  · rfl

theorem carriedInvolution_C (γ : Bool) (r : ℚ) : carriedInvolution γ (C r) = C r := by
  rw [← MvPolynomial.algebraMap_eq]; exact AlgHom.commutes _ _

/-- **Independence in the fresh pivots**, through the carried involution. -/
theorem ratio_of_core_images {η₀ : MarkedInner} (hη₀ : η₀.IsLegal) (γ : Bool) {X W ℓ₁ ℓ₂ : Lambda}
    (hW : W ≠ 0) (hℓ₁ : ℓ₁ ≠ 0)
    (hl₁ : ℓ₁ ∈ supported ℚ {k : ℕ+ | (k : ℕ) < η₀.period.toNat})
    (hl₂ : ℓ₂ ∈ supported ℚ {k : ℕ+ | (k : ℕ) < η₀.period.toNat})
    (h : ℓ₁ * compositionMap η₀ (carriedInvolution γ X) =
      ℓ₂ * compositionMap η₀ (carriedInvolution γ W)) :
    ∃ r : ℚ, X = C r * W := by
  have hW' : carriedInvolution γ W ≠ 0 := fun h0 =>
    hW (carriedInvolution_injective γ (h0.trans (map_zero _).symm))
  obtain ⟨r, hr⟩ := eq_C_mul_of_image_ratio hη₀ hW' hℓ₁ hl₁ hl₂ h
  refine ⟨r, ?_⟩
  have := congrArg (carriedInvolution γ) hr
  rwa [carriedInvolution_involutive, map_mul, carriedInvolution_C,
    carriedInvolution_involutive] at this

/-- If `X` is not a rational multiple of `W`, a low relation between their images is trivial. -/
theorem ratio_zero_of_independent {η₀ : MarkedInner} (hη₀ : η₀.IsLegal) (γ : Bool)
    {X W ℓ₁ ℓ₂ : Lambda} (hW : W ≠ 0) (hind : ∀ r : ℚ, X ≠ C r * W)
    (hl₁ : ℓ₁ ∈ supported ℚ {k : ℕ+ | (k : ℕ) < η₀.period.toNat})
    (hl₂ : ℓ₂ ∈ supported ℚ {k : ℕ+ | (k : ℕ) < η₀.period.toNat})
    (h : ℓ₁ * compositionMap η₀ (carriedInvolution γ X) =
      ℓ₂ * compositionMap η₀ (carriedInvolution γ W)) :
    ℓ₁ = 0 ∧ ℓ₂ = 0 := by
  by_cases hℓ₁ : ℓ₁ = 0
  · refine ⟨hℓ₁, ?_⟩
    rw [hℓ₁, zero_mul] at h
    have hW' : compositionMap η₀ (carriedInvolution γ W) ≠ 0 := fun h0 =>
      hW (coreMap_injective hη₀ γ (h0.trans (by simp)))
    exact (mul_eq_zero.1 h.symm).resolve_right hW'
  · obtain ⟨r, hr⟩ := ratio_of_core_images hη₀ γ hW hℓ₁ hl₁ hl₂ h
    exact absurd hr (hind r)

/-- `Φ_{η₀} ∘ ι_γ` is a `ℚ`-linear injection: a rational relation between images is a relation
between the inputs. -/
theorem core_image_eq {η₀ : MarkedInner} (hη₀ : η₀.IsLegal) (γ : Bool) {X W : Lambda}
    (h : compositionMap η₀ (carriedInvolution γ X) = compositionMap η₀ (carriedInvolution γ W)) :
    X = W := coreMap_injective hη₀ γ h

theorem core_image_sub (η₀ : MarkedInner) (γ : Bool) (X W : Lambda) :
    compositionMap η₀ (carriedInvolution γ (X - W)) =
      compositionMap η₀ (carriedInvolution γ X) - compositionMap η₀ (carriedInvolution γ W) := by
  rw [map_sub, map_sub]

theorem core_image_mul (η₀ : MarkedInner) (γ : Bool) (X W : Lambda) :
    compositionMap η₀ (carriedInvolution γ (X * W)) =
      compositionMap η₀ (carriedInvolution γ X) * compositionMap η₀ (carriedInvolution γ W) := by
  rw [map_mul, map_mul]

theorem core_image_int (η₀ : MarkedInner) (γ : Bool) (z : ℤ) (X : Lambda) :
    compositionMap η₀ (carriedInvolution γ ((z : Lambda) * X)) =
      (z : Lambda) * compositionMap η₀ (carriedInvolution γ X) := by
  rw [map_mul, map_mul, map_intCast, map_intCast]

end Independence

section Monomials

/-- The coefficient of `h_a h_b` (`a ≠ b`, or the square when equal) and of `h_c`, `c ∉ {a, b}`,
separate them. -/
theorem coeff_X_mul_X (a b : ℕ+) :
    ((X a * X b : Lambda)).coeff (Finsupp.single a 1 + Finsupp.single b 1) = 1 := by
  rw [X, X, monomial_mul, MvPolynomial.coeff_monomial, if_pos rfl, one_mul]

theorem coeff_X_at_pair {a b c : ℕ+} (hc : c ≠ a ∧ c ≠ b) :
    ((X c : Lambda)).coeff (Finsupp.single a 1 + Finsupp.single b 1) = 0 := by
  rw [X, MvPolynomial.coeff_monomial, if_neg]
  intro h
  have := congrArg (fun m : ℕ+ →₀ ℕ => m c) h
  simp [Finsupp.single_apply, hc.1.symm, hc.2.symm] at this

theorem coeff_X_mul_X_at_single {a b c : ℕ+} :
    ((X a * X b : Lambda)).coeff (Finsupp.single c 1) = 0 := by
  rw [X, X, monomial_mul, MvPolynomial.coeff_monomial, if_neg]
  intro h
  have := congrArg (fun m : ℕ+ →₀ ℕ => m.sum fun _ e => e) h
  simp [Finsupp.sum_add_index'] at this

theorem coeff_X_self (c : ℕ+) : ((X c : Lambda)).coeff (Finsupp.single c 1) = 1 := by
  rw [X, MvPolynomial.coeff_monomial, if_pos rfl]

/-- **Independence of `h_a h_b` and `h_c`** (`c ∉ {a, b}`): `x h_a h_b + y h_c = 0` forces
`x = y = 0`. -/
theorem pair_single_independent {a b c : ℕ+} (hc : c ≠ a ∧ c ≠ b) {x y : ℚ}
    (h : C x * (X a * X b) + C y * X c = (0 : Lambda)) : x = 0 ∧ y = 0 := by
  have h1 := congrArg (fun f : Lambda => f.coeff (Finsupp.single a 1 + Finsupp.single b 1)) h
  have h2 := congrArg (fun f : Lambda => f.coeff (Finsupp.single c 1)) h
  rw [MvPolynomial.coeff_add, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_C_mul, coeff_X_mul_X,
    coeff_X_at_pair hc, MvPolynomial.coeff_zero] at h1
  rw [MvPolynomial.coeff_add, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_C_mul,
    coeff_X_mul_X_at_single, coeff_X_self, MvPolynomial.coeff_zero] at h2
  simp only [mul_one, mul_zero, add_zero, zero_add, Pi.zero_apply, Finsupp.coe_zero] at h1 h2
  exact ⟨h1, h2⟩

theorem pair_ne_mul_single {a b c : ℕ+} (hc : c ≠ a ∧ c ≠ b) (r : ℚ) :
    (X a * X b : Lambda) ≠ C r * X c := by
  intro h
  have := pair_single_independent hc (x := 1) (y := -r) (by rw [h]; simp)
  norm_num at this

theorem single_ne_mul_pair {a b c : ℕ+} (hc : c ≠ a ∧ c ≠ b) (r : ℚ) :
    (X c : Lambda) ≠ C r * (X a * X b) := by
  intro h
  have := pair_single_independent hc (x := -r) (y := 1) (by rw [h]; simp)
  norm_num at this

end Monomials

end SkewRibbonPeriod
