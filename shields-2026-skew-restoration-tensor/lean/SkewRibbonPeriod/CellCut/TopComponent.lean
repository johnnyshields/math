-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/CellCut/TopComponent.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/CellCut/TopComponent.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/CellCut/TopComponent.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.CellCut.Components
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.MvPolynomial.Nilpotent
import Mathlib.Algebra.MvPolynomial.Division

/-!
# The top component of a strip remainder

Formalizes `shields-2026-skew-ribbon-period.tex`, section "Integral cuts with a cell-only proper
interior" (`app:cell-cut`, `thm:cell-cut`), the final paragraph of "Two actual strips and the
connected predecessor": a product of connected Schur functions that is affine in the top variable
`h_R` with derivative a power of `h_1` has exactly one component involving `h_R`; every other
component divides `h_1^c`, hence is the cell `h_1`; and the exact `h_1`-valuation `r` counts the
cells.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewJacobiNegative SkewGluing MvPolynomial

abbrev Lam := SkewGluing.Lambda

theorem pderiv_list_prod_eq_zero (i : ℕ+) :
    ∀ l : List Lam, (∀ f ∈ l, pderiv i f = 0) → pderiv i l.prod = 0 := by
  intro l
  induction l with
  | nil => intro _; simp
  | cons a t ih =>
    intro h
    rw [List.prod_cons, Derivation.leibniz, h a (by simp), ih (fun f hf => h f (by simp [hf]))]
    simp

theorem degreeOf_list_prod (i : ℕ+) :
    ∀ l : List Lam, (∀ f ∈ l, f ≠ 0) →
      degreeOf i l.prod = (l.map (degreeOf i)).sum := by
  intro l
  induction l with
  | nil => intro _; simp [degreeOf_one]
  | cons a t ih =>
    intro h
    have ha : a ≠ 0 := h a (by simp)
    have ht : ∀ f ∈ t, f ≠ 0 := fun f hf => h f (by simp [hf])
    rw [List.prod_cons, degreeOf_mul_eq ha (List.prod_ne_zero (fun h0 => ht 0 h0 rfl)), ih ht]
    simp

theorem pderiv_eq_zero_of_degreeOf_eq_zero {i : ℕ+} {f : Lam} (h : degreeOf i f = 0) :
    pderiv i f = 0 :=
  pderiv_eq_zero_of_notMem_vars (by rw [mem_vars_iff_degreeOf_ne_zero]; simpa using h)

/-- A connected Schur function dividing a power of `h_1` is `h_1` itself. -/
theorem schur_eq_X_one_of_dvd_pow {n : ℕ} (P : Profile n) {c : ℕ} (h : P.schur ∣ (X 1 : Lam) ^ c) :
    P.schur = X 1 := by
  have hirr := irreducible_schur n P
  have hd : P.schur ∣ (X 1 : Lam) := hirr.prime.dvd_of_dvd_pow h
  obtain ⟨t, ht⟩ := hd
  have hX : Irreducible (X 1 : Lam) := (X_prime (R := ℚ) (i := (1 : ℕ+))).irreducible
  rcases hX.isUnit_or_isUnit ht with hu | hu
  · exact absurd hu hirr.not_isUnit
  obtain ⟨q, hq, rfl⟩ := (isUnit_iff_eq_C_of_isReduced).mp hu
  have hq0 : q ≠ 0 := hq.ne_zero
  have hs : P.schur = C q⁻¹ * X 1 := by
    have : P.schur = P.schur * C q * C q⁻¹ := by
      rw [mul_assoc, ← C_mul, mul_inv_cancel₀ hq0, C_1, mul_one]
    rw [this, ← ht]; ring
  have hext := (betaDet_extremal (ξ := P.xi) (ζ := P.zeta) P.xi_strictAnti P.zeta_strictAnti
    (fun i => by have := P.xi_sub_zeta i; have := P.r_pos i; omega)).1
  have hsb : P.schur = betaDet P.xi P.zeta := rfl
  rw [← hsb, hs, coeff_C_mul, coeff_X'] at hext
  by_cases hm : Finsupp.single (1 : ℕ+) 1 = betaMon P.xi P.zeta
  · rw [if_pos hm, mul_one] at hext
    rw [hs, hext, C_1, one_mul]
  · rw [if_neg hm, mul_zero] at hext
    exact absurd hext zero_ne_one

/-- A connected profile whose span is below `R` does not involve `h_R`. -/
theorem pderiv_schur_eq_zero_of_span_lt {n : ℕ} (P : Profile n) (R : ℕ+)
    (h : P.xi 0 - P.zeta (Fin.last n) < (R : ℕ)) : pderiv R P.schur = 0 := by
  apply pderiv_eq_zero_of_notMem_vars
  apply notMem_vars_of_mem_supported
  rw [schur_eq_det_jtMatrix]
  refine det_mem_subalgebra _ _ fun i j => ?_
  refine hh_mem_supported _ R ?_
  have h1 : P.xi i ≤ P.xi 0 := P.xi_strictAnti.antitone (Fin.zero_le i)
  have h2 : P.zeta (Fin.last n) ≤ P.zeta j := P.zeta_strictAnti.antitone (Fin.le_last j)
  omega

/-- A derivative free of `h_i` forces degree at most one in `h_i` (characteristic zero). -/
theorem degreeOf_le_one_of_pderiv {i : ℕ+} {f : Lam} (h : degreeOf i (pderiv i f) = 0) :
    degreeOf i f ≤ 1 := by
  rw [degreeOf_le_iff]
  intro m hm
  by_contra hlt
  push Not at hlt
  have hmi : 2 ≤ m i := by omega
  set m' : ℕ+ →₀ ℕ := m - Finsupp.single i 1 with hm'
  have hm'i : m' i = m i - 1 := by simp [hm']
  have hadd : m' + Finsupp.single i 1 = m := by
    ext k
    by_cases hk : k = i
    · subst hk; simp [hm']; omega
    · simp [hm', Finsupp.single_apply, Ne.symm hk]
  have hcoef : (pderiv i f).coeff m' ≠ 0 := by
    rw [coeff_pderiv, hadd]
    exact mul_ne_zero (mem_support_iff.mp hm) (by
      have : (0 : ℚ) < (m' i : ℚ) + 1 := by positivity
      exact this.ne')
  have hsupp : m' ∈ (pderiv i f).support := mem_support_iff.mpr hcoef
  have := (degreeOf_le_iff.mp (le_of_eq h)) m' hsupp
  omega

/-- The variable of largest index of a connected profile occurs in its Schur function. -/
theorem degreeOf_span_schur_ne_zero {n : ℕ} (P : Profile n) (L : ℕ+)
    (hL : ((L : ℕ) : ℤ) = P.xi 0 - P.zeta (Fin.last n)) : degreeOf L P.schur ≠ 0 := by
  rcases n with _ | m
  · have hs : P.schur = X L := by
      rw [schur_eq_det_jtMatrix, Matrix.det_fin_one]
      simp only [jtMatrix, Matrix.of_apply]
      have h0 : P.xi 0 - P.zeta 0 = ((L : ℕ) : ℤ) := by simpa using hL.symm
      rw [h0, hh_pnat]
    rw [hs, degreeOf_X]; simp
  · intro h0
    have hd := pderiv_eq_zero_of_degreeOf_eq_zero h0
    obtain ⟨r, hr, hdet⟩ := det_jtMatrix_decomp (m := m) (ξ := P.xi) (ζ := P.zeta)
      P.xi_strictAnti P.zeta_strictAnti L hL
    have hM : (jtMatrix (P.xi ∘ Fin.succ) (P.zeta ∘ Fin.castSucc)).det ∈
        supported ℚ {k : ℕ+ | k ≠ L} := by
      refine det_mem_subalgebra _ _ fun i j => ?_
      refine hh_mem_supported _ L ?_
      simp only [Function.comp_apply]
      have h1 : P.xi (Fin.succ i) < P.xi 0 := P.xi_strictAnti (Fin.succ_pos i)
      have h2 := P.zeta_strictAnti.antitone (Fin.le_last (Fin.castSucc j))
      omega
    have hA : ((-1 : Lam) ^ (m + 1) * (jtMatrix (P.xi ∘ Fin.succ) (P.zeta ∘ Fin.castSucc)).det) ∈
        supported ℚ {k : ℕ+ | k ≠ L} :=
      Subalgebra.mul_mem _ (Subalgebra.pow_mem _ (Subalgebra.neg_mem _ (Subalgebra.one_mem _)) _)
        hM
    rw [schur_eq_det_jtMatrix, hdet, map_add, Derivation.leibniz,
      pderiv_eq_zero_of_notMem_vars (notMem_vars_of_mem_supported hr),
      pderiv_eq_zero_of_notMem_vars (notMem_vars_of_mem_supported hA), pderiv_X_self] at hd
    simp only [smul_eq_mul, mul_one, mul_zero, add_zero, zero_add] at hd
    have hne := P.minor_ne_zero
    have hMeq : (jtMatrix (P.xi ∘ Fin.succ) (P.zeta ∘ Fin.castSucc)).det =
        betaDet (fun i : Fin (m + 1) => P.xi i.succ) (fun i : Fin (m + 1) => P.zeta i.castSucc) :=
      rfl
    rw [← hMeq] at hne
    have : ((-1 : Lam) ^ (m + 1)) ≠ 0 := pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)
    exact mul_ne_zero this hne hd

/-- **Top component.**  A product of connected Schur functions, affine in `h_R` (`R ≥ 2`, every
component of span at most `R`) with derivative `ε h_1^c` and exact `h_1`-valuation `r`, is `h_1^r`
times one connected Schur function `J` of span `R` with `∂_{h_R} J = ε h_1^{c-r}`. -/
theorem top_component (R : ℕ+) (hR2 : 2 ≤ (R : ℕ)) (c r : ℕ) (ε : ℚ) (hε : ε ≠ 0)
    (l : List (Σ n, Profile n))
    (hspan : ∀ p ∈ l, p.2.xi 0 - p.2.zeta (Fin.last p.1) ≤ (R : ℕ))
    (hdeg : degreeOf R (l.map fun p => p.2.schur).prod ≤ 1)
    (hder : pderiv R (l.map fun p => p.2.schur).prod = C ε * X 1 ^ c)
    (hval1 : (X 1 : Lam) ^ r ∣ (l.map fun p => p.2.schur).prod)
    (hval2 : ¬ (X 1 : Lam) ^ (r + 1) ∣ (l.map fun p => p.2.schur).prod) :
    ∃ (n : ℕ) (J : Profile n), (l.map fun p => p.2.schur).prod = X 1 ^ r * J.schur ∧
      pderiv R J.schur = C ε * X 1 ^ (c - r) ∧ r ≤ c ∧
      J.xi 0 - J.zeta (Fin.last n) = (R : ℕ) := by
  have hne : ∀ f ∈ l.map (fun p : Σ n, Profile n => p.2.schur), f ≠ 0 := by
    intro f hf
    obtain ⟨p, _, rfl⟩ := List.mem_map.mp hf
    exact (irreducible_schur p.1 p.2).ne_zero
  have hX1 : (X 1 : Lam) ≠ 0 := X_ne_zero 1
  have hrhs : (C ε * X 1 ^ c : Lam) ≠ 0 :=
    mul_ne_zero (by simpa using hε) (pow_ne_zero _ hX1)
  have hsum := degreeOf_list_prod R _ hne
  rw [List.map_map] at hsum
  -- some component involves `h_R`
  have hex : ∃ J ∈ l, degreeOf R J.2.schur ≠ 0 := by
    by_contra hcon
    push Not at hcon
    have h0 : pderiv R (l.map fun p => p.2.schur).prod = 0 := by
      apply pderiv_list_prod_eq_zero
      intro f hf
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hf
      exact pderiv_eq_zero_of_degreeOf_eq_zero (hcon p hp)
    rw [h0] at hder
    exact hrhs hder.symm
  obtain ⟨J, hJ, hJdeg⟩ := hex
  obtain ⟨l1, l2, hl⟩ := List.append_of_mem hJ
  have hsum' : degreeOf R (l.map fun p => p.2.schur).prod =
      ((l1 ++ l2).map (fun p : Σ n, Profile n => degreeOf R p.2.schur)).sum +
        degreeOf R J.2.schur := by
    rw [hsum, hl]
    simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons, Function.comp_def]
    omega
  have hrest : ∀ p ∈ l1 ++ l2, degreeOf R p.2.schur = 0 := by
    intro p hp
    have hle := List.single_le_sum (l := (l1 ++ l2).map (fun p : Σ n, Profile n =>
      degreeOf R p.2.schur)) (fun x _ => Nat.zero_le x) (degreeOf R p.2.schur)
      (List.mem_map_of_mem hp)
    omega
  have hderrest : ∀ p ∈ l1 ++ l2, pderiv R p.2.schur = 0 :=
    fun p hp => pderiv_eq_zero_of_degreeOf_eq_zero (hrest p hp)
  have hprod : (l.map fun p => p.2.schur).prod =
      ((l1 ++ l2).map fun p => p.2.schur).prod * J.2.schur := by
    rw [hl]
    simp only [List.map_append, List.map_cons, List.prod_append, List.prod_cons]
    ring
  have hG0 : pderiv R ((l1 ++ l2).map fun p => p.2.schur).prod = 0 := by
    apply pderiv_list_prod_eq_zero
    intro f hf
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hf
    exact hderrest p hp
  have hderF : pderiv R (l.map fun p => p.2.schur).prod =
      ((l1 ++ l2).map fun p => p.2.schur).prod * pderiv R J.2.schur := by
    rw [hprod, Derivation.leibniz, hG0]
    simp [smul_eq_mul]
  set G : Lam := ((l1 ++ l2).map fun p => p.2.schur).prod with hGdef
  have hGJ : G * pderiv R J.2.schur = C ε * X 1 ^ c := by rw [← hderF]; exact hder
  have hcell : ∀ p ∈ l1 ++ l2, p.2.schur = X 1 := by
    intro p hp
    apply schur_eq_X_one_of_dvd_pow p.2 (c := c)
    have h1 : p.2.schur ∣ G := List.dvd_prod (List.mem_map_of_mem hp)
    have h2 : p.2.schur ∣ C ε * X 1 ^ c := by rw [← hGJ]; exact h1.mul_right _
    exact (IsUnit.dvd_mul_left ((isUnit_iff_eq_C_of_isReduced).mpr ⟨ε, Ne.isUnit hε, rfl⟩)).mp h2
  have hGpow : G = X 1 ^ (l1 ++ l2).length := by
    rw [hGdef, show ((l1 ++ l2).map fun p => p.2.schur) =
      List.replicate (l1 ++ l2).length (X 1 : Lam) from
        List.eq_replicate_iff.mpr ⟨by simp, fun a ha => by
          obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ha; exact hcell p hp⟩]
    simp
  set m := (l1 ++ l2).length with hm
  clear_value m
  have hFeq : (l.map fun p => p.2.schur).prod = X 1 ^ m * J.2.schur := by rw [hprod, hGpow]
  have hJirr := irreducible_schur J.1 J.2
  have hXprime : Prime (X 1 : Lam) := X_prime (R := ℚ) (i := (1 : ℕ+))
  have hJder_ne : pderiv R J.2.schur ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hGJ; exact hrhs hGJ.symm
  have hnX : ¬ (X 1 : Lam) ∣ J.2.schur := by
    intro hd
    obtain ⟨u, hu⟩ := hd
    rcases hJirr.isUnit_or_isUnit hu with h | h
    · exact hXprime.not_isUnit h
    · obtain ⟨q, _, rfl⟩ := (isUnit_iff_eq_C_of_isReduced).mp h
      apply hJder_ne
      rw [hu, Derivation.leibniz, pderiv_X_of_ne (by
        intro h1; have := congrArg PNat.val h1; simp at this; omega)]
      simp
  have hrm : r = m := by
    apply le_antisymm
    · by_contra hlt
      push Not at hlt
      apply hnX
      rw [hFeq] at hval1
      have : (X 1 : Lam) ^ (m + 1) ∣ X 1 ^ m * J.2.schur := (pow_dvd_pow _ hlt).trans hval1
      rw [pow_succ] at this
      exact (mul_dvd_mul_iff_left (pow_ne_zero _ hX1)).mp this
    · by_contra hlt
      push Not at hlt
      apply hval2
      rw [hFeq]
      exact (pow_dvd_pow _ hlt).trans (dvd_mul_right _ _)
  subst hrm
  have hrc : r ≤ c := by
    by_contra hlt
    push Not at hlt
    rw [hGpow] at hGJ
    have h1 : (X 1 : Lam) ^ c * (X 1 ^ (r - c) * pderiv R J.2.schur) = X 1 ^ c * C ε := by
      rw [← mul_assoc, ← pow_add, show c + (r - c) = r by omega, hGJ, mul_comm]
    have h2 := mul_left_cancel₀ (pow_ne_zero c hX1) h1
    have h3 : (X 1 : Lam) ∣ C ε := by
      rw [← h2]
      exact Dvd.dvd.mul_right (dvd_pow_self _ (by omega)) _
    exact hXprime.not_isUnit ((isUnit_of_dvd_unit h3
      ((isUnit_iff_eq_C_of_isReduced).mpr ⟨ε, Ne.isUnit hε, rfl⟩)))
  refine ⟨J.1, J.2, hFeq, ?_, hrc, ?_⟩
  · rw [hGpow] at hGJ
    have h1 : (X 1 : Lam) ^ r * pderiv R J.2.schur = X 1 ^ r * (C ε * X 1 ^ (c - r)) := by
      rw [hGJ, show (X 1 : Lam) ^ c = X 1 ^ r * X 1 ^ (c - r) by
        rw [← pow_add]; congr 1; omega]
      ring
    exact mul_left_cancel₀ (pow_ne_zero r hX1) h1
  · apply le_antisymm
    · exact hspan J (by rw [hl]; simp)
    · by_contra hlt
      push Not at hlt
      exact hJder_ne (pderiv_schur_eq_zero_of_span_lt J.2 R hlt)

theorem degreeOf_eq_zero_of_mem_supported {f : Lam} {L : ℕ+}
    (hf : f ∈ supported ℚ {k : ℕ+ | k ≠ L}) : degreeOf L f = 0 := by
  by_contra h
  exact notMem_vars_of_mem_supported hf (by rw [mem_vars_iff_degreeOf_ne_zero]; exact h)

/-- The board determinant is affine in the variable `h_L` of largest index
`L = ξ_0 - ζ_last`. -/
theorem degreeOf_boardDet_le_one {m : ℕ} (ξ ζ : Fin (m + 1) → ℤ) (hξ : StrictAnti ξ)
    (hζ : StrictAnti ζ) (L : ℕ+) (hL : ((L : ℕ) : ℤ) = ξ 0 - ζ (Fin.last m)) :
    degreeOf L (boardDet ξ ζ) ≤ 1 := by
  rcases m with _ | m
  · have : boardDet ξ ζ = X L := by
      unfold boardDet boardMat
      rw [Matrix.det_fin_one]
      simp only [Matrix.of_apply]
      have h0 : ξ 0 - ζ 0 = ((L : ℕ) : ℤ) := by simpa using hL.symm
      rw [h0, complete_nat]
    rw [this, degreeOf_X]
    simp
  · have h := det_jtMatrix_decomp (m := m) (ξ := ξ) (ζ := ζ) hξ hζ L hL
    obtain ⟨r, hr, hdet⟩ := h
    have e : boardDet ξ ζ = (jtMatrix ξ ζ).det := by
      unfold boardDet boardMat jtMatrix
      simp only [hh_eq_complete]
    rw [e, hdet]
    refine (degreeOf_add_le _ _ _).trans ?_
    rw [degreeOf_eq_zero_of_mem_supported hr]
    refine (max_le_iff.mpr ⟨?_, Nat.zero_le _⟩)
    refine (degreeOf_mul_le _ _ _).trans ?_
    have h1 : degreeOf L ((-1 : Lam) ^ (m + 1) *
        (jtMatrix (ξ ∘ Fin.succ) (ζ ∘ Fin.castSucc)).det) = 0 := by
      apply degreeOf_eq_zero_of_mem_supported
      refine Subalgebra.mul_mem _ (Subalgebra.pow_mem _ (Subalgebra.neg_mem _
        (Subalgebra.one_mem _)) _) (det_mem_subalgebra _ _ fun i j => ?_)
      refine hh_mem_supported _ L ?_
      simp only [Function.comp_apply]
      have h1 : ξ (Fin.succ i) < ξ 0 := hξ (Fin.succ_pos i)
      have h2 : ξ (Fin.succ i) - ζ (Fin.castSucc j) < ξ 0 - ζ (Fin.last (m + 1)) := by
        have := hζ.antitone (Fin.le_last (Fin.castSucc j))
        omega
      omega
    rw [h1, degreeOf_X]
    simp

/-- **Top component, from the variable bound.**  As `top_component`, with the span and affineness
hypotheses replaced by the single assumption that no variable `h_k`, `k > R`, occurs. -/
theorem top_component_of_vars (R : ℕ+) (hR2 : 2 ≤ (R : ℕ)) (c r : ℕ) (ε : ℚ) (hε : ε ≠ 0)
    (l : List (Σ n, Profile n))
    (hvars : ∀ k : ℕ+, (R : ℕ) < (k : ℕ) → degreeOf k (l.map fun p => p.2.schur).prod = 0)
    (hder : pderiv R (l.map fun p => p.2.schur).prod = C ε * X 1 ^ c)
    (hval1 : (X 1 : Lam) ^ r ∣ (l.map fun p => p.2.schur).prod)
    (hval2 : ¬ (X 1 : Lam) ^ (r + 1) ∣ (l.map fun p => p.2.schur).prod) :
    ∃ (n : ℕ) (J : Profile n), (l.map fun p => p.2.schur).prod = X 1 ^ r * J.schur ∧
      pderiv R J.schur = C ε * X 1 ^ (c - r) ∧ r ≤ c ∧
      J.xi 0 - J.zeta (Fin.last n) = (R : ℕ) := by
  have hne : ∀ f ∈ l.map (fun p : Σ n, Profile n => p.2.schur), f ≠ 0 := by
    intro f hf
    obtain ⟨p, _, rfl⟩ := List.mem_map.mp hf
    exact (irreducible_schur p.1 p.2).ne_zero
  have hdeg : degreeOf R (l.map fun p => p.2.schur).prod ≤ 1 := by
    apply degreeOf_le_one_of_pderiv
    rw [hder]
    apply degreeOf_eq_zero_of_mem_supported
    have h1 : (1 : ℕ+) ≠ R := by
      intro h; have := congrArg PNat.val h; simp at this; omega
    refine Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ ε) (Subalgebra.pow_mem _ ?_ _)
    exact (X_mem_supported (R := ℚ)).2 h1
  have hspan : ∀ p ∈ l, p.2.xi 0 - p.2.zeta (Fin.last p.1) ≤ (R : ℕ) := by
    intro p hp
    by_contra hlt
    push Not at hlt
    obtain ⟨k, hk⟩ : ∃ k : ℕ+, ((k : ℕ) : ℤ) = p.2.xi 0 - p.2.zeta (Fin.last p.1) :=
      ⟨(p.2.xi 0 - p.2.zeta (Fin.last p.1)).toNat.toPNat', by
        have : 0 < (p.2.xi 0 - p.2.zeta (Fin.last p.1)).toNat := by omega
        simp [Nat.toPNat', this]; omega⟩
    have hgt : (R : ℕ) < (k : ℕ) := by omega
    have h0 := hvars k hgt
    rw [degreeOf_list_prod k _ hne, List.map_map] at h0
    have hle := List.single_le_sum (l := l.map (degreeOf k ∘ fun p : Σ n, Profile n => p.2.schur))
      (fun x _ => Nat.zero_le x) (degreeOf k p.2.schur) (by
        exact List.mem_map.mpr ⟨p, hp, rfl⟩)
    have := degreeOf_span_schur_ne_zero p.2 k hk
    omega
  exact top_component R hR2 c r ε hε l hspan hdeg hder hval1 hval2

end SkewRibbonPeriod
