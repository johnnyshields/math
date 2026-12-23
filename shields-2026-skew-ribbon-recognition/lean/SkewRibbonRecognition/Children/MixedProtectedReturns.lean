/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonRecognition.Children.MixedNegativeGate
import SkewRibbonRecognition.Comparison.OrdPinSchur

/-! # The protected mixed returns in `ph:intercept-exclusion`

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:intercept-exclusion`.

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open Matrix PowerSeries SkewGluing

/-- Reading a listed column in the full mixed inverse gives its exact distinguished value. -/
theorem mixedTheta_listed_column {K : Type*} [CommRing K] {k : ℕ} (h : ℤ → K) (r : ℕ)
    (B C : Fin k → ℤ) (hu : IsUnit (fixedBlock h r B C).det) (σ c : Fin k) :
    mixedTheta h r B C σ (C c) = if σ = c then 1 else 0 := by
  have e := congrArg (fun D : Matrix (Fin k) (Fin k) (PowerSeries K) => D σ c)
    (Matrix.nonsing_inv_mul (fixedBlock h r B C) hu)
  simpa only [mixedTheta, mixedEll, Matrix.mul_apply, Matrix.one_apply, fixedBlock,
    Matrix.of_apply] using e

private theorem coeff_one_mixedFG_wrap {K : Type*} [Field K] {k : ℕ} (h : ℤ → K)
    (hn : ∀ i < 0, h i = 0) (r : ℕ) (B C : Fin k → ℤ) (σ : Fin k) (δ d : ℤ)
    (hB : ∀ b, B b < r) (hd : 0 ≤ d) :
    coeff 1 (mixedFG h r B C σ δ ((r : ℤ) + d + δ)) = -coeff 0 (mixedTheta h r B C σ d) := by
  have e : mixedTheta h r B C σ ((r : ℤ) + d) = X * mixedTheta h r B C σ d := by
    simp only [mixedTheta, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [show B b - ((r : ℤ) + d) = (B b - d) - r by ring,
      respSeries_sub_period h r (B b - d) (hn _ (by have := hB b; omega))]
    ring
  rw [mixedFG, add_sub_cancel_right, e, map_neg,
    show (1 : ℕ) = 0 + 1 from rfl, coeff_succ_X_mul]

variable {L : LandingData} {s t : ℕ}

private theorem mixedTheta_contact_clock (hc : L.μ.case = .d)
    (hph : L.μ.HasPhases (s : ℤ) (t : ℤ)) (σ : Fin (landingRows L).card)
    (hσ : listOf (landingColsMix L s t) (landingRows L).card σ = s) :
    coeff 0 (mixedTheta (alphabet (fineH L t)) L.μ.period.toNat
      (listOf (landingRows L) (landingRows L).card)
      (listOf (landingColsMix L s t) (landingRows L).card) σ t) = -coordElt (clockG L s) := by
  classical
  obtain ⟨hs, _, hl, hD, -, -⟩ := mixed_private_hyps hc hph σ hσ
  obtain ⟨ht0, hts, hsv, _⟩ := mixed_phases L.legal hc hph
  obtain ⟨hrp, _⟩ := period_span L.legal
  have hvr : (L.μ.width : ℤ) < L.μ.period := by
    have := L.legal.2.2.1
    unfold MarkedInner.IsNarrow at this
    omega
  have hrz : (L.μ.period.toNat : ℤ) = L.μ.period := Int.toNat_of_nonneg (by omega)
  let r := L.μ.period.toNat
  let B := listOf (landingRows L) (landingRows L).card
  let C := listOf (landingColsMix L s t) (landingRows L).card
  let h := alphabet (fineH L t)
  let E := mixedTheta h r B C σ
  let G := (fineBaseG L t).coeff
  have hr : (r : ℤ) = L.μ.period := hrz
  have ht : t ∈ Finset.range r := Finset.mem_range.mpr (by omega)
  have hs' : s ∈ Finset.range r := Finset.mem_range.mpr (by omega)
  have hGsmall (i : ℕ) (hi : i ≤ L.μ.width) :
      G i = (if i = t then 1 else 0) + ∑ k ∈ lowGPositions L t,
        if i = k then coordElt (lowGC (L := L) k) else 0 := by
    dsimp only [G]
    rw [coeff_fineBaseG, Finset.sum_eq_zero (s := Finset.univ) (fun g _ => ?_), add_zero]
    have hg := outsidePosG_gt L g
    change (L.μ.width : ℤ) < g.val at hg
    rw [ite_eq_right (by omega)]
  have hGt : G t = 1 := by
    rw [hGsmall t (by omega), ite_eq_left rfl, Finset.sum_eq_zero, add_zero]
    intro k hk
    rw [ite_eq_right (Ne.symm (Finset.mem_filter.mp hk).2.1)]
  have hGs : G s = coordElt (clockG L s) := by
    rw [hGsmall s (by omega), ite_eq_right (by omega), zero_add, Finset.sum_ite_eq,
      ite_eq_left hs]
    rfl
  have hΘ (j : ℕ) : coeff 0 (E j) = ∑ b,
      coeff 0 (mixedEll h r B C σ b) * h (B b - j) := by
    simp [E, mixedTheta, PowerSeries.coeff_mul, respSeries]
  have hnull (b : Fin (landingRows L).card) : ∑ j ∈ Finset.range r, G j * h (B b - j) = 0 := by
    have hlt := hl.hB b
    change B b < (r : ℤ) at hlt
    have hx : B b ∈ betaX L.μ.E := by
      have hmem := (mem_image_listOf _ rfl _).1 (Finset.mem_image_of_mem B (Finset.mem_univ b))
      rw [landingRows_eq L] at hmem
      exact (Finset.mem_filter.mp hmem).1
    have h0 : 0 ≤ B b := (betaX_pos hx).le
    have hx0 : (fineNeutralP L).coeff (B b).toNat = 0 :=
      coeff_fineNeutralP_row (by rwa [Int.toNat_of_nonneg h0])
    have hconv := fine_HG_coeff (L := L) t (B b).toNat
    rw [hx0] at hconv
    simp only [Int.toNat_of_nonneg h0] at hconv
    rw [← Finset.sum_subset (show Finset.range ((B b).toNat + 1) ⊆ Finset.range r from
      fun j hj => Finset.mem_range.mpr (by have := Finset.mem_range.mp hj; omega))]
    · exact hconv
    · intro j _ hj
      have hj' := Finset.mem_range.not.mp hj
      rw [show h (B b - (j : ℤ)) = 0 from alphabet_neg _ (by omega), mul_zero]
  have hsum : ∑ j ∈ Finset.range r, G j * coeff 0 (E j) = 0 := by
    simp only [hΘ, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun b _ => ?_
    simp_rw [mul_left_comm (G _) (coeff 0 (mixedEll h r B C σ b)), ← Finset.mul_sum,
      hnull, mul_zero]
  have hread (j : ℕ) (hj : j ∈ Finset.range r) (hjt : j ≠ t) (hjs : j ≠ s) :
      G j * coeff 0 (E j) = 0 := by
    by_cases hG : G j = 0
    · rw [hG, zero_mul]
    have hY := fineBaseG_coeff_ne_zero hjt hG
    have hn := mixedListFacts hc hph
    obtain ⟨c, he⟩ := (hn.hκ j).1 (by
      unfold nativeCols
      exact Finset.mem_erase.mpr ⟨by exact_mod_cast hjt, Finset.mem_filter.mpr ⟨hY,
        by have := Finset.mem_range.mp hj; omega⟩⟩)
    have he' : C c = (j : ℤ) := (hn.hC c).symm.trans he
    have hsc : σ ≠ c := by
      rintro rfl
      exact hjs (by exact_mod_cast he'.symm.trans hσ)
    rw [show E j = mixedTheta h r B C σ (C c) by rw [he'],
      mixedTheta_listed_column h r B C hD σ c, ite_eq_right hsc, map_zero, mul_zero]
  rw [← Finset.sum_erase_add _ _ ht, ← Finset.sum_erase_add _ _
    (Finset.mem_erase.mpr ⟨by omega, hs'⟩), Finset.sum_eq_zero (fun j hj => ?_),
    zero_add, hGt, one_mul, hGs] at hsum
  · have e : E s = 1 := by
      change mixedTheta h r B C σ s = 1
      rw [← hσ, mixedTheta_listed_column h r B C hD, ite_eq_left rfl]
    rw [e, coeff_zero_eq_constantCoeff_apply, map_one, mul_one] at hsum
    exact eq_neg_of_add_eq_zero_right hsum
  · obtain ⟨hjs, hj⟩ := Finset.mem_erase.mp hj
    obtain ⟨hjt, hj⟩ := Finset.mem_erase.mp hj
    exact hread j hj hjt hjs

/-- At either sign of the shift the protected first denominator responses are `-1` and
`-ϑ`, respectively. These are values at the indicated slots, not assertions that either slot
is an available outside input. -/
theorem mixed_protected_first_returns (hc : L.μ.case = .d)
    (hph : L.μ.HasPhases (s : ℤ) (t : ℤ)) (σ : Fin (landingRows L).card)
    (hσ : listOf (landingColsMix L s t) (landingRows L).card σ = s) :
    let r := L.μ.period.toNat
    let B := listOf (landingRows L) (landingRows L).card
    let C := listOf (landingColsMix L s t) (landingRows L).card
    let h := alphabet (fineH L t)
    coeff 1 (mixedFG h r B C σ L.δ ((r : ℤ) + s + L.δ)) = -1 ∧
      coeff 1 (mixedFG h r B C σ L.δ ((r : ℤ) + t + L.δ)) = coordElt (clockG L s) := by
  intro r B C h
  obtain ⟨_, _, hl, hD, -, -⟩ := mixed_private_hyps hc hph σ hσ
  have hn : ∀ i < 0, h i = 0 := fun i hi => alphabet_neg _ hi
  refine ⟨?_, ?_⟩
  · rw [coeff_one_mixedFG_wrap h hn r B C σ L.δ s hl.hB (by positivity)]
    change -coeff 0 (mixedTheta h r B C σ s) = _
    rw [← hσ, mixedTheta_listed_column h r B C hD, ite_eq_left rfl,
      coeff_zero_eq_constantCoeff_apply, map_one]
  · rw [coeff_one_mixedFG_wrap h hn r B C σ L.δ t hl.hB (by positivity)]
    rw [mixedTheta_contact_clock hc hph σ hσ, neg_neg]

end SkewRibbonRecognition.Comparison
