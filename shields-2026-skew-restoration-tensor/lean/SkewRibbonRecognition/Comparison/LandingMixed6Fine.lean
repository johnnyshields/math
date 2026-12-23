-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Comparison/LandingMixed6Fine.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Comparison/LandingMixed6Fine.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Comparison/LandingMixed6Fine.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Comparison.LandingMixed6Alias
import SkewRibbonRecognition.Comparison.LandingMixed2Euler

/-!
# The numerator block of the mixed fine response vanishes

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:finite-block` (`ph:mixed-finite`,
`F_{n,P} = 0`), on the mixed fine series.

The mixed numerator response `F_{P_i} = ℓ_{i - δ}` has coherent degree `-1` for the scaling
`fineEuler` of the numerator coordinates.  A low numerator coordinate moves `F_1` as its high mate
moves `F_2`, which is outside constant, so `F_1` is stationary along the low coordinates; the
second outside derivatives of `F_1` vanish.  The coherent scaling then forces every `PP` entry of
the first matrix to satisfy `2 A_{PP} = 0`.

* `fineEuler_fineMixedF_P`: the degree `-1` of the numerator response.
* `partialField_lowP_fineMixedF`: the mate alias for a low numerator coordinate.
* `fineMixed_PP_vanish`: `∂_q F_{1, p} = 0` for every outside numerator pair.

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open PowerSeries Matrix

attribute [local instance] Classical.propDecidable

noncomputable local instance (priority := 2000) oreAlgM6F {ι : Type*} :
    Algebra ℚ (CoordField ι) :=
  OreLocalization.instAlgebra

section Degrees

variable {K : Type*} [Field K] [Algebra ℚ K] {k : ℕ}

theorem serDer_mixedEll_euler_gen (d : Derivation ℚ K K) (h : ℤ → K) (hE : ∀ m, d (h m) = h m)
    (r : ℕ) (B₀ C₀ : Fin k → ℤ) (hD : IsUnit (fixedBlock h r B₀ C₀).det) (σ b : Fin k) :
    serDer d (mixedEll h r B₀ C₀ σ b) = - mixedEll h r B₀ C₀ σ b := by
  set D := fixedBlock h r B₀ C₀
  have hDv : D.map (serDer d) = D := by
    refine Matrix.ext fun b c' => ?_
    have := serDer_respSeries_euler d h hE r (B₀ b - C₀ c')
    simpa [D, fixedBlock] using this
  have hinv : D⁻¹.map (serDer d) = -D⁻¹ := by
    have := derivation_inv (serDer d) D hD
    simp only [derMatrix, hDv] at this
    have h2 : D⁻¹ * D * D⁻¹ = D⁻¹ := by
      rw [Matrix.nonsing_inv_mul _ hD, Matrix.one_mul]
    rw [this, h2]
  have := congrFun (congrFun hinv σ) b
  simpa [mixedEll, D] using this

/-- **Coherent degree `-1` of the mixed numerator response**, over any coefficient field. -/
theorem serDer_mixedFP_euler_gen (d : Derivation ℚ K K) (h : ℤ → K) (hE : ∀ m, d (h m) = h m)
    (r : ℕ) (B₀ C₀ : Fin k → ℤ) (hD : IsUnit (fixedBlock h r B₀ C₀).det) (σ : Fin k) (δ i : ℤ) :
    serDer d (mixedFP h r B₀ C₀ σ δ i) = - mixedFP h r B₀ C₀ σ δ i := by
  unfold mixedFP
  by_cases hb : ∃ b, B₀ b = i - δ
  · rw [dite_eq_left hb]
    exact serDer_mixedEll_euler_gen d h hE r B₀ C₀ hD σ _
  · rw [dite_eq_right hb]; simp

end Degrees

variable {L : LandingData} {t : ℕ} {k : ℕ} {δ : ℤ} {B₀ C₀ : Fin k → ℤ}

/-- **The numerator response of the mixed fine series has coherent degree `-1`.** -/
theorem fineEuler_fineMixedF_P
    (hD : IsUnit (fixedBlock (alphabet (fineH L t)) L.μ.period.toNat B₀ C₀).det)
    (σ : Fin k) (n : ℤ) (p : OutsideP L.μ.E L.μ.width) :
    fineEuler L (fineMixedF L t L.μ.period.toNat δ B₀ C₀ σ n (.inl p))
      = - fineMixedF L t L.μ.period.toNat δ B₀ C₀ σ n (.inl p) := by
  unfold fineMixedF
  rw [der_coeffZ]
  have := serDer_mixedFP_euler_gen (fineEuler L) (alphabet (fineH L t))
    (fineEuler_alphabet_fineH t) L.μ.period.toNat B₀ C₀ hD σ δ (inPos L (.inl p))
  have hk : inKind L (.inl p) = true := rfl
  simp only [mixedKindF, hk, ite_true]
  rw [this]
  simp [coeffZ]
  split_ifs <;> simp

/-- **The mate alias for a low numerator coordinate of a mixed finer.** -/
theorem partialField_lowP_fineMixedF (hl : MixedWholeLists L B₀ C₀)
    (hD : IsUnit (fixedBlock (alphabet (fineH L t)) L.μ.period.toNat B₀ C₀).det)
    (hin : ∀ o, inKind L o = false → 0 ≤ (inPos L o : ℤ) - δ)
    (hmate : ∀ k ∈ lowPPositions L, ∃ p : OutsideP L.μ.E L.μ.width,
      p.val.toNat = L.μ.period.toNat + k)
    {k₀ : ℕ} (hk : k₀ ∈ lowPPositions L) (σ : Fin k) (n : ℤ) (o : OutIn L) :
    ∃ p : OutsideP L.μ.E L.μ.width,
      partialField (lowPC k₀ : FineCoords L) (fineMixedF L t L.μ.period.toNat δ B₀ C₀ σ n o)
        = partialField (inFine L (.inl p))
          (fineMixedF L t L.μ.period.toNat δ B₀ C₀ σ (n + 1) o) := by
  obtain ⟨p, hp⟩ := hmate k₀ hk
  refine ⟨p, ?_⟩
  have hP0 := serDer_partialField_fineH_P (t := t) (lowPC k₀ : FineCoords L) k₀
    (partial_P_lowP hk) (fun n => partial_G_of_not_mem t _
      (eulerSet_disjoint_gSet t (lowPC_mem_eulerSet hk)) n)
  have hP1 := serDer_partialField_fineH_P (t := t) (outPC p : FineCoords L) p.val.toNat
    (partial_P_outP p) (fun n => partial_G_of_not_mem t _
      (eulerSet_disjoint_gSet t (outPC_mem_eulerSet p)) n)
  rw [hp] at hP1
  exact (partialField_fineMixedF_alias hl hD hin (lowPC k₀ : FineCoords L) (outPC p) k₀ _ hP0 hP1
    σ n o).symm

/-- **The `PP` block of the first matrix of the mixed fine series vanishes.**  With the second
outside derivatives of `F_1` zero and `F_2` outside stationary, `F_{1, p}` is stationary along every
low numerator coordinate, and the coherent degree `-1` gives `2 ∂_q F_{1, p} = 0`. -/
theorem fineMixed_PP_vanish (hl : MixedWholeLists L B₀ C₀)
    (hD : IsUnit (fixedBlock (alphabet (fineH L t)) L.μ.period.toNat B₀ C₀).det)
    (hin : ∀ o, inKind L o = false → 0 ≤ (inPos L o : ℤ) - δ)
    (hmate : ∀ k ∈ lowPPositions L, ∃ p : OutsideP L.μ.E L.μ.width,
      p.val.toNat = L.μ.period.toNat + k)
    (σ : Fin k)
    (hF2 : ∀ o j, partialField (inFine L j)
      (fineMixedF L t L.μ.period.toNat δ B₀ C₀ σ 2 o) = 0)
    (hsec : ∀ i j k', partialField (inFine L k') (partialField (inFine L j)
      (fineMixedF L t L.μ.period.toNat δ B₀ C₀ σ 1 i)) = 0)
    (p q : OutsideP L.μ.E L.μ.width) :
    partialField (inFine L (.inl q))
      (fineMixedF L t L.μ.period.toNat δ B₀ C₀ σ 1 (.inl p)) = 0 := by
  set F := fineMixedF L t L.μ.period.toNat δ B₀ C₀ σ 1 (.inl p) with hF
  set j : FineCoords L := inFine L (.inl q) with hj
  have hjE : j ∈ eulerSet L := outPC_mem_eulerSet q
  have hstat : ∀ c ∈ eulerSet L, partialField c (partialField j F) = 0 := by
    intro c hc
    unfold eulerSet at hc
    rcases Finset.mem_union.mp hc with hc | hc
    · obtain ⟨k₀, hk₀, rfl⟩ := Finset.mem_image.mp hc
      obtain ⟨pm, hpm⟩ := partialField_lowP_fineMixedF hl hD hin hmate hk₀ σ 1 (.inl p)
      rw [partialField_comm, hF, hpm, show (1 : ℤ) + 1 = 2 by norm_num, hF2, map_zero]
    · obtain ⟨p', -, rfl⟩ := Finset.mem_image.mp hc
      exact hsec (.inl p) (.inl q) (.inl p')
  have h1 : fineEuler L (partialField j F) = 0 := by
    rw [fineEuler_apply]
    exact Finset.sum_eq_zero fun c hc => by rw [hstat c hc, mul_zero]
  have h2 := partialField_fineEuler j F
  rw [hF, fineEuler_fineMixedF_P hD, map_neg] at h2
  rw [← hF, h1, if_pos hjE] at h2
  have h3 : (2 : CoordField (FineCoords L)) * partialField j F = 0 := by
    linear_combination -h2
  exact (mul_eq_zero.mp h3).resolve_left two_ne_zero

end SkewRibbonRecognition.Comparison
