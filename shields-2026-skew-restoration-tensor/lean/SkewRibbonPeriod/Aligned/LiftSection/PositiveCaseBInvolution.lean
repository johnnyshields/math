-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Aligned/LiftSection/PositiveCaseBInvolution.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Aligned/LiftSection/PositiveCaseBInvolution.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Aligned/LiftSection/PositiveCaseBInvolution.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Aligned.FullImage
import SkewRibbonPeriod.Aligned.LinearDecomp
import SkewRibbonPeriod.Aligned.InvolutionWeight
import SkewRibbonPeriod.Aligned.IntegralContent
import SkewRibbonPeriod.Aligned.LiftSection.Reduction

/-!
# The Schur involution preserves the data of the full image

Formalizes `shields-2026-skew-ribbon-period.tex`, "A returned section realizes the whole
polynomial" (`prop:noncell-realization`): the involution `ι` (`h_j ↦ e_j`) carries a primitive
integral irreducible weighted-homogeneous polynomial, linear in `h_R` with generator span `R`, to
another one, and a polynomial below `d` to a polynomial below `d`.  These are the invariances
needed to transport the full-image data across a whole antitransposition of the comparison.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing MvPolynomial

theorem supp_le_mono {a b : ℕ} (h : a ≤ b) {f : Lambda}
    (hf : f ∈ supported ℚ {k : ℕ+ | (k : ℕ) ≤ a}) : f ∈ supported ℚ {k : ℕ+ | (k : ℕ) ≤ b} :=
  supported_mono (Set.setOf_subset_setOf.mpr fun _ hx => le_trans hx h) hf

theorem supp_lt_of_le {a d : ℕ} (h : a < d) {f : Lambda}
    (hf : f ∈ supported ℚ {k : ℕ+ | (k : ℕ) ≤ a}) : f ∈ supported ℚ {k : ℕ+ | (k : ℕ) < d} :=
  supported_mono (Set.setOf_subset_setOf.mpr fun _ hx => lt_of_le_of_lt hx h) hf

theorem hPos_mem_supported_le {i j : ℕ} (h : i ≤ j) :
    hPos i ∈ supported ℚ {k : ℕ+ | (k : ℕ) ≤ j} := by
  unfold hPos
  split_ifs with hi
  · exact X_mem_supported.mpr h
  · exact Subalgebra.one_mem _

theorem elem_mem_supported_le (j : ℕ) : elem j ∈ supported ℚ {k : ℕ+ | (k : ℕ) ≤ j} := by
  induction j using Nat.strong_induction_on with
  | _ j ih =>
  rcases j with _ | m
  · rw [elem]; exact Subalgebra.one_mem _
  · rw [elem_succ]
    refine Subalgebra.sum_mem _ fun k hk => ?_
    have hk' : k < m + 1 := Finset.mem_range.1 hk
    have h1 : ((-1 : Lambda) ^ (m + k)) ∈ supported ℚ {k : ℕ+ | (k : ℕ) ≤ m + 1} :=
      Subalgebra.pow_mem _ (Subalgebra.neg_mem _ (Subalgebra.one_mem _)) _
    have h2 : elem k ∈ supported ℚ {k : ℕ+ | (k : ℕ) ≤ m + 1} :=
      supp_le_mono (by omega) (ih k hk')
    exact Subalgebra.mul_mem _ (Subalgebra.mul_mem _ h1 h2) (hPos_mem_supported_le (by omega))

/-- **`ι` preserves the bound on the generators.** -/
theorem isBelow_schurInvolution {d : ℕ} {f : Lambda} (h : IsBelow d f) :
    IsBelow d (schurInvolution f) := by
  have h' : f ∈ Algebra.adjoin ℚ (X '' {k : ℕ+ | (k : ℕ) < d}) := by
    rw [← supported_eq_adjoin_X]; exact h
  clear h
  induction h' using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨k, hk, rfl⟩ := hx
    rw [schurInvolution_X]
    have hk2 : (k : ℕ) < d := hk
    exact supp_lt_of_le hk2 (elem_mem_supported_le k)
  | algebraMap r => rw [AlgHom.commutes]; exact Subalgebra.algebraMap_mem _ _
  | add x y _ _ hx hy => rw [map_add]; exact Subalgebra.add_mem _ hx hy
  | mul x y _ _ hx hy => rw [map_mul]; exact Subalgebra.mul_mem _ hx hy

theorem irreducible_schurInvolution {f : Lambda} (h : Irreducible f) :
    Irreducible (schurInvolution f) := by
  exact (MulEquiv.irreducible_iff (schurInvolutionEquiv : Lambda ≃ₐ[ℚ] Lambda).toRingEquiv.toMulEquiv).mpr h

/-! ### Integrality -/

/-- The integral polynomials form a subring. -/
noncomputable def integralSubring : Subring Lambda :=
  (map (Int.castRingHom ℚ) : MvPolynomial ℕ+ ℤ →+* Lambda).range

theorem mem_integralSubring {f : Lambda} :
    f ∈ integralSubring ↔ SkewMarkedFactor.IntegralPolynomial f := by
  constructor
  · rintro ⟨F, rfl⟩
    exact integral_map F
  · intro hf
    exact ⟨liftZ f, map_liftZ hf⟩

theorem elem_mem_integralSubring (j : ℕ) : elem j ∈ integralSubring := by
  induction j using Nat.strong_induction_on with
  | _ j ih =>
  rcases j with _ | m
  · rw [elem]; exact integralSubring.one_mem
  · rw [elem_succ]
    refine Subring.sum_mem _ fun k hk => ?_
    have hk' : k < m + 1 := Finset.mem_range.1 hk
    have h1 : ((-1 : Lambda) ^ (m + k)) ∈ integralSubring :=
      Subring.pow_mem _ (Subring.neg_mem _ (Subring.one_mem _)) _
    have h3 : hPos (m + 1 - k) ∈ integralSubring := by
      unfold hPos
      split_ifs with hi
      · exact mem_integralSubring.mpr (SkewRibbonPeriod.integral_polynomial_X _)
      · exact Subring.one_mem _
    exact Subring.mul_mem _ (Subring.mul_mem _ h1 (ih k hk')) h3

theorem integral_schurInvolution {f : Lambda} (hf : SkewMarkedFactor.IntegralPolynomial f) :
    SkewMarkedFactor.IntegralPolynomial (schurInvolution f) := by
  rw [← mem_integralSubring]
  rw [← map_liftZ hf]
  generalize liftZ f = F
  induction F using MvPolynomial.induction_on with
  | C a =>
    rw [map_C]
    have : schurInvolution (C ((Int.castRingHom ℚ) a) : Lambda) = C ((Int.castRingHom ℚ) a) :=
      schurInvolution.commutes _
    rw [this]
    exact mem_integralSubring.mpr (by simpa [map_C] using integral_map (C a))
  | add p q hp hq =>
    rw [map_add, map_add]
    exact Subring.add_mem _ hp hq
  | mul_X p k hp =>
    rw [map_mul, map_X, map_mul, schurInvolution_X]
    exact Subring.mul_mem _ hp (elem_mem_integralSubring _)

theorem schurInvolution_ne_zero' {f : Lambda} (hf : f ≠ 0) : schurInvolution f ≠ 0 := by
  intro h
  apply hf
  have := congrArg schurInvolution h
  rwa [schurInvolution_involutive, map_zero] at this

theorem isPrimitiveIntegral_schurInvolution {f : Lambda} (hf : IsPrimitiveIntegral f) :
    IsPrimitiveIntegral (schurInvolution f) := by
  obtain ⟨h1, h2, h3⟩ := hf
  refine ⟨integral_schurInvolution h1, schurInvolution_ne_zero' h2, fun n hn hall => ?_⟩
  refine h3 n hn fun m => ?_
  have hn0 : (n : ℚ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  set g : Lambda := (1 / (n : ℚ)) • schurInvolution f with hg
  have hgi : SkewMarkedFactor.IntegralPolynomial g := by
    intro m'
    obtain ⟨z, hz⟩ := hall m'
    refine ⟨z, ?_⟩
    rw [hg, coeff_smul, hz, smul_eq_mul]
    field_simp
  have hfg : f = (n : ℚ) • schurInvolution g := by
    have : schurInvolution g = (1 / (n : ℚ)) • f := by
      rw [hg, map_smul, schurInvolution_involutive]
    rw [this, smul_smul, mul_one_div_cancel hn0, one_smul]
  obtain ⟨z, hz⟩ := integral_schurInvolution hgi m
  exact ⟨z, by rw [hfg, coeff_smul, hz, smul_eq_mul]⟩

/-! ### The generator span and the linear degree -/

theorem degreeOf_elem_le {R : ℕ+} (j : ℕ) (hj : j ≤ (R : ℕ)) :
    degreeOf R (elem j) ≤ 1 := by
  induction j using Nat.strong_induction_on with
  | _ j ih =>
  rcases j with _ | m
  · rw [elem]; simp
  · rw [elem_succ]
    refine (degreeOf_sum_le _ _ _).trans (Finset.sup_le fun k hk => ?_)
    have hk' : k < m + 1 := Finset.mem_range.1 hk
    have h1 : degreeOf R ((-1 : Lambda) ^ (m + k)) = 0 := by
      apply degreeOf_eq_zero_of_notMem_supported (T := ∅)
      · rw [mem_supported]; intro x hx
        have := vars_pow (-1 : Lambda) (m + k) (Finset.mem_coe.mp hx)
        simp at this
      · simp
    have hpos : degreeOf R (hPos (m + 1 - k)) ≤ 1 := by
      unfold hPos
      split_ifs with hi
      · by_cases hR : (⟨m + 1 - k, hi⟩ : ℕ+) = R
        · rw [hR, degreeOf_X_self]
        · exact (degreeOf_X_of_ne (Ne.symm hR)).le.trans (by omega)
      · simp
    have h2 : degreeOf R (elem k) = 0 := by
      apply degreeOf_eq_zero_of_notMem_supported (elem_mem_supported_le k)
      intro hmem
      have : ((R : ℕ) ≤ k) := hmem
      omega
    have h3 := degreeOf_mul_le R ((-1 : Lambda) ^ (m + k)) (elem k)
    have h4 := degreeOf_mul_le R ((-1 : Lambda) ^ (m + k) * elem k) (hPos (m + 1 - k))
    omega

theorem supported_lt_of_degreeOf_zero {R : ℕ+} {f : Lambda}
    (hs : f ∈ supported ℚ {k : ℕ+ | (k : ℕ) ≤ R}) (h0 : degreeOf R f = 0) :
    f ∈ supported ℚ {k : ℕ+ | (k : ℕ) < R} := by
  rw [mem_supported]
  intro k hk
  have hk' := Finset.mem_coe.mp hk
  have hle : (k : ℕ) ≤ R := (mem_supported.mp hs) hk
  have hne : k ≠ R := by
    rintro rfl
    exact (mem_vars_iff_degreeOf_ne_zero.mp hk') h0
  have : (k : ℕ) ≠ R := fun h => hne (PNat.coe_injective h)
  show (k : ℕ) < R
  omega

/-- **Linear decomposition below the top generator.** -/
theorem exists_linear_decomp_below {P : Lambda} {R : ℕ+} (h : P.degreeOf R = 1)
    (hs : P ∈ supported ℚ {k : ℕ+ | (k : ℕ) ≤ R}) :
    ∃ a b : Lambda, a ∈ supported ℚ {k : ℕ+ | (k : ℕ) < R} ∧
      b ∈ supported ℚ {k : ℕ+ | (k : ℕ) < R} ∧ a ≠ 0 ∧ P = a * X R + b := by
  classical
  obtain ⟨a, b, ha, hb, ha0, hP⟩ := exists_linear_decomp h
  have hfree : ∀ (c : Lambda), c ∈ supported ℚ {k : ℕ+ | k ≠ R} → ∀ m ∈ c.support, m R = 0 := by
    intro c hc m hm
    by_contra hne
    have : R ∈ c.vars := (mem_vars_iff_mem_support _).mpr ⟨m, hm, Finsupp.mem_support_iff.mpr hne⟩
    exact (mem_supported.mp hc this : R ≠ R) rfl
  have hPle : ∀ j ∈ P.vars, (j : ℕ) ≤ R := fun j hj => (mem_supported.mp hs) hj
  refine ⟨a, b, ?_, ?_, ha0, hP⟩
  · rw [mem_supported]
    intro j hj
    have hj' := Finset.mem_coe.mp hj
    obtain ⟨m, hm, hmj⟩ := (mem_vars_iff_mem_support _).mp hj'
    have hjR : j ≠ R := mem_supported.mp ha hj
    have hcoef : P.coeff (m + Finsupp.single R 1) = a.coeff m := by
      rw [hP, MvPolynomial.coeff_add, coeff_mul_X']
      have h1 : R ∈ (m + Finsupp.single R 1).support := by simp
      rw [if_pos h1]
      have h2 : m + Finsupp.single R 1 - Finsupp.single R 1 = m := by simp
      rw [h2]
      have h3 : b.coeff (m + Finsupp.single R 1) = 0 := by
        by_contra hne
        have := hfree b hb _ (Finsupp.mem_support_iff.mpr hne)
        simp at this
      rw [h3, add_zero]
    have hmem : (m + Finsupp.single R 1) ∈ P.support := by
      rw [mem_support_iff, hcoef]; exact mem_support_iff.mp hm
    have hjv : j ∈ P.vars := (mem_vars_iff_mem_support _).mpr ⟨_, hmem, by
      simp only [Finsupp.mem_support_iff, Finsupp.add_apply, Finsupp.single_apply]
      rw [if_neg (Ne.symm hjR)]
      simpa using Finsupp.mem_support_iff.mp hmj⟩
    have := hPle j hjv
    have hne : (j : ℕ) ≠ R := fun h => hjR (PNat.coe_injective h)
    show (j : ℕ) < R
    omega
  · rw [mem_supported]
    intro j hj
    have hj' := Finset.mem_coe.mp hj
    obtain ⟨m, hm, hmj⟩ := (mem_vars_iff_mem_support _).mp hj'
    have hjR : j ≠ R := mem_supported.mp hb hj
    have hmR := hfree b hb m hm
    have hcoef : P.coeff m = b.coeff m := by
      rw [hP, MvPolynomial.coeff_add, coeff_mul_X']
      have h1 : R ∉ m.support := by simpa using hmR
      rw [if_neg h1, zero_add]
    have hmem : m ∈ P.support := by
      rw [mem_support_iff, hcoef]; exact mem_support_iff.mp hm
    have hjv : j ∈ P.vars := (mem_vars_iff_mem_support _).mpr ⟨_, hmem, hmj⟩
    have := hPle j hjv
    have hne : (j : ℕ) ≠ R := fun h => hjR (PNat.coe_injective h)
    show (j : ℕ) < R
    omega

theorem supported_le_of_genSpan {f : Lambda} {R : ℕ+} (h : genSpan f = R) :
    f ∈ supported ℚ {k : ℕ+ | (k : ℕ) ≤ R} := by
  rw [mem_supported]
  intro k hk
  have := le_genSpan (Finset.mem_coe.mp hk)
  show (k : ℕ) ≤ R
  omega

/-- **`ι` preserves linearity in the top generator.** -/
theorem degreeOf_schurInvolution {f : Lambda} {R : ℕ+} (h1 : degreeOf R f = 1)
    (hg : genSpan f = R) : degreeOf R (schurInvolution f) = 1 ∧ genSpan (schurInvolution f) = R := by
  have hs := supported_le_of_genSpan hg
  have hbelow : ∀ {g : Lambda}, g ∈ supported ℚ {k : ℕ+ | (k : ℕ) ≤ R} →
      schurInvolution g ∈ supported ℚ {k : ℕ+ | (k : ℕ) ≤ R} := fun {g} hgm => by
    have : IsBelow (R + 1) g := supported_mono (fun x hx => by
      show (x : ℕ) < R + 1
      have : (x : ℕ) ≤ R := hx
      omega) hgm
    have := isBelow_schurInvolution this
    exact supported_mono (fun x hx => by
      have : (x : ℕ) < R + 1 := hx
      show (x : ℕ) ≤ R
      omega) this
  have hsι := hbelow hs
  have hle : degreeOf R (schurInvolution f) ≤ 1 := by
    obtain ⟨a, b, ha, hb, ha0, hP⟩ := exists_linear_decomp_below h1 hs
    have hlt : ∀ {c : Lambda}, c ∈ supported ℚ {k : ℕ+ | (k : ℕ) < R} →
        degreeOf R (schurInvolution c) = 0 := fun {c} hc => by
      have := isBelow_schurInvolution (d := R) hc
      apply degreeOf_eq_zero_of_notMem_supported this
      intro hmem
      exact lt_irrefl _ (show (R : ℕ) < R from hmem)
    rw [hP, map_add, map_mul, schurInvolution_X]
    have hxe : degreeOf R (elem R) ≤ 1 := degreeOf_elem_le R le_rfl
    refine (degreeOf_add_le _ _ _).trans (max_le ((degreeOf_mul_le _ _ _).trans ?_) ?_)
    · rw [hlt ha]; omega
    · rw [hlt hb]; omega
  have hge : 1 ≤ degreeOf R (schurInvolution f) := by
    by_contra hlt
    have h0 : degreeOf R (schurInvolution f) = 0 := by omega
    have hsl := supported_lt_of_degreeOf_zero hsι h0
    have := isBelow_schurInvolution (d := R) hsl
    rw [schurInvolution_involutive] at this
    have h00 := degreeOf_eq_zero_of_notMem_supported this (k := R)
      (fun hmem => lt_irrefl _ (show (R : ℕ) < R from hmem))
    omega
  have hd : degreeOf R (schurInvolution f) = 1 := le_antisymm hle hge
  refine ⟨hd, genSpan_eq_of_top hd fun j hj => ?_⟩
  apply degreeOf_eq_zero_of_notMem_supported hsι
  intro hmem
  have : (j : ℕ) ≤ R := hmem
  have hj' : (R : ℕ) < j := hj
  omega

end SkewRibbonPeriod
