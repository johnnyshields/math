-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Comparison/SplHNonzero.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Comparison/SplHNonzero.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Comparison/SplHNonzero.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Comparison.LandingStageC4Final
import SkewRibbonRecognition.Completion.LineDeckPPZero
import SkewRibbonRecognition.Completion.LineDeckHalfCut

/-!
# `LandingHNonzero` for a half-turn pair

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:gradient`.  For an array with
\(A(M-k, M-j) = -A(j,k)\), the weight of the cutoff-\(a\) equation is minus twice the unfurled
weight, \(C = -2 W\) (`cutoffWeight_eq_neg_two_unfW_aux`).  Hence \(H_2 \ne 0\) from the first
graded part gives `LandingHNonzero` at the cutoff \(2\).

* `cutoffWeight_eq_neg_two_unfW`: \(C_{a,n-a} = -2 W_n\) at a half-turn pair.
* `landingHNonzero_of_halfTurn`: `LandingHNonzero L s` from `LandingFirstSplice L μ`.

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open SkewGluing Endpoints

/-- **The cutoff weight is minus twice the unfurled weight** for an antisymmetric array. -/
theorem cutoffWeight_eq_neg_two_unfW_aux {K : Type*} [Field K] [CharZero K] (A : ℕ → ℕ → K)
    (M a n : ℕ) (hanti : ∀ j k, 1 ≤ j → j ≤ M → k < M → A (M - k) (M - j) = -A j k) :
    ∑ j ∈ Finset.Icc 1 M, ∑ k ∈ Finset.range M,
      (if (j : ℤ) + a - k = n then
        A j k * (((if k < a then 1 else 0) - (if M < j + a then 1 else 0))) else 0)
    = -2 * ∑ j ∈ Finset.Icc 1 M, ∑ k ∈ Finset.range M,
      (if a ≤ k ∧ (j : ℤ) + a - k = (n : ℤ) then A j k else 0) := by
  classical
  set S : Finset (ℕ × ℕ) := Finset.Icc 1 M ×ˢ Finset.range M with hS
  have hmem : ∀ p : ℕ × ℕ, p ∈ S ↔ 1 ≤ p.1 ∧ p.1 ≤ M ∧ p.2 < M := by
    intro p
    simp only [hS, Finset.mem_product, Finset.mem_Icc, Finset.mem_range]
    tauto
  have hι : ∀ g : ℕ × ℕ → K, ∑ p ∈ S, g (M - p.2, M - p.1) = ∑ p ∈ S, g p := by
    intro g
    refine Finset.sum_nbij' (fun p => (M - p.2, M - p.1)) (fun p => (M - p.2, M - p.1))
      ?_ ?_ ?_ ?_ ?_
    · intro p hp
      have := (hmem p).mp hp
      exact (hmem _).mpr (by simp only; omega)
    · intro p hp
      have := (hmem p).mp hp
      exact (hmem _).mpr (by simp only; omega)
    · intro p hp
      have := (hmem p).mp hp
      refine Prod.ext ?_ ?_ <;> simp only <;> omega
    · intro p hp
      have := (hmem p).mp hp
      refine Prod.ext ?_ ?_ <;> simp only <;> omega
    · intro p hp
      rfl
  rw [← Finset.sum_product' (f := fun (j k : ℕ) => (if (j : ℤ) + a - k = n then
        A j k * (((if k < a then 1 else 0) - (if M < j + a then 1 else 0))) else 0)),
    ← Finset.sum_product' (f := fun (j k : ℕ) => (if a ≤ k ∧ (j : ℤ) + a - k = (n : ℤ) then A j k
      else 0))]
  set P : ℕ × ℕ → K := fun p => if p.2 < a ∧ (p.1 : ℤ) + a - p.2 = n then A p.1 p.2 else 0
    with hP
  set Q : ℕ × ℕ → K := fun p => if M < p.1 + a ∧ (p.1 : ℤ) + a - p.2 = n then A p.1 p.2 else 0
    with hQ
  set T : ℕ × ℕ → K := fun p => if (p.1 : ℤ) + a - p.2 = n then A p.1 p.2 else 0 with hT
  have e1 : ∀ p : ℕ × ℕ, (if (p.1 : ℤ) + a - p.2 = n then
        A p.1 p.2 * (((if p.2 < a then 1 else 0) - (if M < p.1 + a then 1 else 0))) else 0)
      = P p - Q p := by
    intro p
    simp only [hP, hQ]
    split_ifs <;> first | (exfalso; omega) | (simp; done) | (ring; done)
  have e2 : ∀ p : ℕ × ℕ, (if a ≤ p.2 ∧ (p.1 : ℤ) + a - p.2 = (n : ℤ) then A p.1 p.2 else 0)
      = T p - P p := by
    intro p
    simp only [hP, hT]
    split_ifs <;> first | (exfalso; omega) | (simp; done) | (ring; done)
  simp only [e1, e2, Finset.sum_sub_distrib]
  have hPQ : ∑ p ∈ S, P p = -∑ p ∈ S, Q p := by
    conv_lhs => rw [← hι P]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun p hp => ?_
    have h := (hmem p).mp hp
    simp only [hP, hQ]
    rw [hanti p.1 p.2 h.1 h.2.1 h.2.2]
    split_ifs <;> first | (exfalso; omega) | (simp; done) | (ring; done)

  have hT0 : ∑ p ∈ S, T p = 0 := by
    have h2 : ∑ p ∈ S, T p = -∑ p ∈ S, T p := by
      conv_lhs => rw [← hι T]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun p hp => ?_
      have h := (hmem p).mp hp
      simp only [hT]
      rw [hanti p.1 p.2 h.1 h.2.1 h.2.2]
      split_ifs <;> first | (exfalso; omega) | (simp; done) | (ring; done)
    have : (2 : K) * ∑ p ∈ S, T p = 0 := by linear_combination h2
    exact (mul_eq_zero.mp this).resolve_left two_ne_zero
  rw [hT0, hPQ]
  ring

variable {L : LandingData}

/-- **The cutoff weight of a half-turn pair is minus twice the unfurled weight.** -/
theorem cutoffWeight_eq_neg_two_unfW (h : HalfTurnPair L) (s a n : ℕ) :
    cutoffWeight L s a n = -2 * unfW L s a n := by
  letI : Algebra ℚ (CoordField (LandingCoords L)) := OreLocalization.instAlgebra
  haveI : CharZero (CoordField (LandingCoords L)) :=
    charZero_of_injective_algebraMap (algebraMap ℚ (CoordField (LandingCoords L))).injective
  exact cutoffWeight_eq_neg_two_unfW_aux (landingArray L s) L.M a n
    (fun j k h1 h2 h3 => landingArray_halfTurn_neg h s j k h1 h2 h3)

/-- **`LandingHNonzero` at a half-turn pair** from the first graded part. -/
theorem landingHNonzero_of_halfTurn (h : HalfTurnPair L) (s : ℕ) :
    LandingHNonzero L s := by
  letI : Algebra ℚ (CoordField (LandingCoords L)) := OreLocalization.instAlgebra
  haveI : CharZero (CoordField (LandingCoords L)) :=
    charZero_of_injective_algebraMap (algebraMap ℚ (CoordField (LandingCoords L))).injective
  obtain ⟨μ, hμ⟩ := landingFirstSplice_of_halfTurn L h
  have hH2 := landing_H2_ne_zero_of_firstSplice s μ hμ
  have hM : 2 ≤ L.M := by have := L.span_ge; unfold LandingData.M; omega
  refine ⟨2, by norm_num, hM, mul_ne_zero (clockElt_ne_zero s) ?_⟩
  have hset : (Finset.range (L.M + 1)).filter (1 ≤ ·) = Finset.Icc 1 L.M := by
    ext n; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]; omega
  rw [hset]
  have hsub : ∑ n ∈ Finset.Icc 1 L.M, (-unfW L s 2 n) *
        PowerSeries.coeff (n - 1) (clockSeries L s)⁻¹
      = (1 / 2 : CoordField (LandingCoords L)) *
        ∑ n ∈ Finset.Icc 1 L.M, cutoffWeight L s 2 n *
          PowerSeries.coeff (n - 1) (clockSeries L s)⁻¹ := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [cutoffWeight_eq_neg_two_unfW h]
    field_simp
  have hdrop : ∑ n ∈ Finset.Icc 1 L.M, cutoffWeight L s 2 n *
        PowerSeries.coeff (n - 1) (clockSeries L s)⁻¹
      = ∑ n ∈ Finset.Icc 2 L.M, cutoffWeight L s 2 n *
        PowerSeries.coeff (n - 1) (clockSeries L s)⁻¹ := by
    symm
    refine Finset.sum_subset (fun n hn => ?_) (fun n hn hn2 => ?_)
    · rw [Finset.mem_Icc] at hn ⊢; omega
    · have hn1 : n = 1 := by rw [Finset.mem_Icc] at hn hn2; omega
      subst hn1
      have hz : cutoffWeight L s 2 1 = 0 := by
        unfold cutoffWeight
        refine Finset.sum_eq_zero fun j hj => Finset.sum_eq_zero fun k hk => ?_
        by_cases hc : (j : ℤ) + (2 : ℕ) - k = ((1 : ℕ) : ℤ)
        · rw [if_pos hc, cutoffTerm_eq_zero L.M 2 j k hj hk (by push_cast at hc ⊢; omega),
            mul_zero]
        · rw [if_neg hc]
      rw [hz, zero_mul]
  rw [hsub, hdrop]
  exact mul_ne_zero (by norm_num) hH2

end SkewRibbonRecognition.Comparison
