-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/SelfEmptyEndpoint.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/SelfEmptyEndpoint.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/SelfEmptyEndpoint.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.SelfEmptyInj

/-!
# The endpoint product from its coefficient sums

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `rt:endpoint-product`: for connected diagrams
of one span `M`, the coefficients of `P_L = ∑ 𝒜(x, 0) z^{M-x}` and `P_R = ∑ 𝒜(M, y) z^y` are
`𝒜(M - i, 0)` and `𝒜(M, j)` (zero off the beta lists), so equal antidiagonal sums of
`𝒜_V(M - i, 0) 𝒜_V(M, j) - 𝒜_{V'}(M - i, 0) 𝒜_{V'}(M, j)` give `EndpointProductEq`
(`endpointProductEq_of_sums`).

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewRibbonRecognition.Comparison Polynomial Finset

theorem coeff_endpointLeft {D : Diagram} (hD : IsConnectedSkew D) (i : ℕ) :
    (endpointLeft D).coeff i = diagramAdj D ((span D : ℤ) - i) 0 := by
  classical
  unfold endpointLeft
  rw [Polynomial.finset_sum_coeff]
  simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  by_cases hx : ((span D : ℤ) - i) ∈ betaX D
  · rw [Finset.sum_eq_single ((span D : ℤ) - i)]
    · have hmem := (mem_betaX_iff_Xw hD _).1 hx
      rw [if_pos (by omega), mul_one]
    · intro x hxD hne
      rw [if_neg, mul_zero]
      have hx1 := (mem_betaX_iff_Xw hD _).1 hxD
      omega
    · exact fun h => absurd hx h
  · rw [Finset.sum_eq_zero]
    · exact (keyedAdj_eq_zero_of_not_row _ (fun ⟨j, hj⟩ => hx (Finset.mem_image.mpr
        ⟨j, Finset.mem_univ _, hj⟩))).symm
    · intro x hxD
      rw [if_neg, mul_zero]
      intro h
      apply hx
      have hx1 := (mem_betaX_iff_Xw hD _).1 hxD
      have : x = (span D : ℤ) - i := by omega
      rw [← this]; exact hxD

theorem coeff_endpointRight {D : Diagram} (hD : IsConnectedSkew D) (j : ℕ) :
    (endpointRight D).coeff j = diagramAdj D (span D) j := by
  classical
  unfold endpointRight
  rw [Polynomial.finset_sum_coeff]
  simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  by_cases hy : (j : ℤ) ∈ betaY D
  · rw [Finset.sum_eq_single (j : ℤ)]
    · rw [if_pos (by simp), mul_one]
    · intro y hyD hne
      rw [if_neg, mul_zero]
      have hy1 := (mem_betaY_iff_Yw hD _).1 hyD
      omega
    · exact fun h => absurd hy h
  · rw [Finset.sum_eq_zero]
    · exact (keyedAdj_eq_zero_of_not_col _ (fun ⟨k, hk⟩ => hy (Finset.mem_image.mpr
        ⟨k, Finset.mem_univ _, hk⟩))).symm
    · intro y hyD
      rw [if_neg, mul_zero]
      intro h
      apply hy
      have hy1 := (mem_betaY_iff_Yw hD _).1 hyD
      have : y = (j : ℤ) := by omega
      rw [← this]; exact hyD

theorem sum_antidiagonal_box {G : Type*} [AddCommMonoid G] (f : ℕ → ℕ → G) {M : ℕ}
    (hf : ∀ i j, M ≤ i ∨ M ≤ j → f i j = 0) (K : ℕ) :
    ∑ p ∈ Finset.HasAntidiagonal.antidiagonal K, f p.1 p.2 =
      ∑ i ∈ range M, ∑ j ∈ range M, if i + j = K then f i j else 0 := by
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  have h2 : ∀ i ∈ range M, ∑ j ∈ range M, (if i + j = K then f i j else 0) =
      if i ≤ K then f i (K - i) else 0 := by
    intro i hi
    by_cases hik : i ≤ K
    · rw [if_pos hik]
      by_cases hj : K - i < M
      · rw [Finset.sum_eq_single (K - i)]
        · rw [if_pos (by omega)]
        · intro j _ hne; rw [if_neg (by omega)]
        · intro h; exact absurd (Finset.mem_range.mpr hj) h
      · rw [hf i (K - i) (Or.inr (by omega))]
        refine Finset.sum_eq_zero fun j hj' => ?_
        rw [if_neg]; have := Finset.mem_range.mp hj'; omega
    · rw [if_neg hik]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [if_neg (by omega)]
  rw [Finset.sum_congr rfl h2]
  set g : ℕ → G := fun i => if i ≤ K then f i (K - i) else 0 with hg
  have hL : ∑ i ∈ range (K + 1), f i (K - i) = ∑ i ∈ range (K + M + 1), g i := by
    rw [← Finset.sum_subset (Finset.range_subset_range.mpr (by omega : K + 1 ≤ K + M + 1))
      (f := g)]
    · refine Finset.sum_congr rfl fun i hi => ?_
      simp only [hg]; rw [if_pos (by have := Finset.mem_range.mp hi; omega)]
    · intro i _ hi'
      simp only [hg]; rw [if_neg (by intro h; exact hi' (Finset.mem_range.mpr (by omega)))]
  have hR : ∑ i ∈ range M, g i = ∑ i ∈ range (K + M + 1), g i := by
    refine Finset.sum_subset (Finset.range_subset_range.mpr (by omega)) fun i _ hi' => ?_
    simp only [hg]
    split_ifs
    · exact hf i (K - i) (Or.inl (by
        have := Finset.mem_range.mp ‹i ∈ range (K + M + 1)›
        by_contra hcon; exact hi' (Finset.mem_range.mpr (by omega))))
    · rfl
  rw [hL, ← hR]

theorem diagramAdj_row_zero {D : Diagram} (hD : IsConnectedSkew D) {x : ℤ} (hx : x ≤ 0) (y : ℤ) :
    diagramAdj D x y = 0 := by
  unfold diagramAdj
  refine keyedAdj_eq_zero_of_not_row _ (fun ⟨j, hj⟩ => ?_)
  have : x ∈ betaX D := Finset.mem_image.mpr ⟨j, Finset.mem_univ _, hj⟩
  have := ((mem_betaX_iff_Xw hD _).1 this).1
  omega

theorem diagramAdj_col_zero {D : Diagram} (hD : IsConnectedSkew D) (x : ℤ) {y : ℤ}
    (hy : (span D : ℤ) ≤ y) : diagramAdj D x y = 0 := by
  unfold diagramAdj
  refine keyedAdj_eq_zero_of_not_col _ (fun ⟨j, hj⟩ => ?_)
  have : y ∈ betaY D := Finset.mem_image.mpr ⟨j, Finset.mem_univ _, hj⟩
  have := ((mem_betaY_iff_Yw hD _).1 this).2.1
  omega

theorem coeff_endpoint_prod {D : Diagram} (hD : IsConnectedSkew D) (K : ℕ) :
    (endpointLeft D * endpointRight D).coeff K =
      ∑ i ∈ range (span D), ∑ j ∈ range (span D),
        if i + j = K then diagramAdj D ((span D : ℤ) - i) 0 * diagramAdj D (span D) j else 0 := by
  rw [Polynomial.coeff_mul]
  simp only [coeff_endpointLeft hD, coeff_endpointRight hD]
  refine sum_antidiagonal_box (fun i j => diagramAdj D ((span D : ℤ) - i) 0 *
    diagramAdj D (span D) j) (fun i j h => ?_) K
  rcases h with h | h
  · rw [diagramAdj_row_zero hD (by omega), zero_mul]
  · rw [diagramAdj_col_zero hD (span D : ℤ) (y := (j : ℤ)) (by omega), mul_zero]

/-- **`EndpointProductEq` from the antidiagonal sums.** -/
theorem endpointProductEq_of_sums {D D' : Diagram} (hD : IsConnectedSkew D)
    (hD' : IsConnectedSkew D') (hspan : span D = span D')
    (hs : ∀ K : ℕ, ∑ i ∈ range (span D), ∑ j ∈ range (span D), (if i + j = K then
      diagramAdj D ((span D : ℤ) - i) 0 * diagramAdj D (span D) j -
        diagramAdj D' ((span D : ℤ) - i) 0 * diagramAdj D' (span D) j else 0) = 0) :
    EndpointProductEq D D' := by
  have hprod : endpointLeft D * endpointRight D = endpointLeft D' * endpointRight D' := by
    refine Polynomial.ext fun K => ?_
    rw [coeff_endpoint_prod hD, coeff_endpoint_prod hD', ← hspan]
    have := hs K
    have h2 : ∑ i ∈ range (span D), ∑ j ∈ range (span D), (if i + j = K then
        diagramAdj D ((span D : ℤ) - i) 0 * diagramAdj D (span D) j -
          diagramAdj D' ((span D : ℤ) - i) 0 * diagramAdj D' (span D) j else 0) =
        (∑ i ∈ range (span D), ∑ j ∈ range (span D), if i + j = K then
          diagramAdj D ((span D : ℤ) - i) 0 * diagramAdj D (span D) j else 0) -
        ∑ i ∈ range (span D), ∑ j ∈ range (span D), if i + j = K then
          diagramAdj D' ((span D : ℤ) - i) 0 * diagramAdj D' (span D) j else 0 := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hc : i + j = K <;> simp [hc]
    rw [h2] at this
    exact sub_eq_zero.mp this
  have hcorner : endpointCorner D ^ 2 = endpointCorner D' ^ 2 := by
    have := congrArg (fun p => p.coeff 0) hprod
    simp only [Polynomial.mul_coeff_zero, coeff_endpointLeft hD, coeff_endpointRight hD,
      coeff_endpointLeft hD', coeff_endpointRight hD'] at this
    unfold endpointCorner
    rw [sq, sq, ← hspan]
    rw [← hspan] at this
    simpa using this
  unfold EndpointProductEq
  rw [hcorner, hprod]

end SkewRibbonRecognition
