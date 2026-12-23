-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/ToepMixedClockRat.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/ToepMixedClockRat.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/ToepMixedClockRat.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.ToepMixedRat
import SkewRibbonRecognition.Cofaces.ToepClockDescent

/-!
# The second response and the clock derivative of the first are rational in the clock

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:vanishing`: "the complete aliases put
each response `f` in `ℚ(ϑ)`, where the clock has positive fine weight `ρ = s - t`".  With the
outside derivatives of `F₂` and `F₃` zero, every low coordinate other than the clock moves `F₂` as
its mate moves `F₃`, so `F₂` is stationary along every coordinate but the clock.  The same holds
for `∂_clock F₁` when the entries of the first row are clock-free.  The fine weight then gives the
Euler relation `ρ ϑ ∂_ϑ f = w f`, and the descent lemma a representation by two polynomials in `ϑ`.

* `partialField_fineMixedF_clock_free`, `partialField_clock_fineMixedF_clock_free`.
* `fineMixed_euler_clock`: `(s - t) ϑ ∂_ϑ f = w f` for `f` of weight `w`.
* `mixed_b2_clock_data`: the representation and the weights of `F₂` and of `∂_clock F₁`.

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open PowerSeries

attribute [local instance] Classical.propDecidable

noncomputable local instance (priority := 2000) oreAlgTCR {ι : Type*} :
    Algebra ℚ (CoordField ι) := OreLocalization.instAlgebra

variable {L : LandingData} {t : ℕ} {k : ℕ} {δ : ℤ} {B₀ C₀ : Fin k → ℤ} {s : ℕ}

/-- **`F_n` is stationary along every coordinate but the clock**, given that the outside
derivatives of `F_n` and `F_{n+1}` vanish. -/
theorem partialField_fineMixedF_clock_free (hl : MixedWholeLists L B₀ C₀)
    (hD : IsUnit (fixedBlock (alphabet (fineH L t)) L.μ.period.toNat B₀ C₀).det)
    (hin : ∀ o, inKind L o = false → 0 ≤ (inPos L o : ℤ) - δ)
    (hmateP : ∀ k ∈ lowPPositions L, ∃ p : OutsideP L.μ.E L.μ.width,
      p.val.toNat = L.μ.period.toNat + k)
    (hmateG : ∀ k ∈ lowGPositions L t, k ≠ s → ∃ g : OutsideG L.μ.E L.μ.width,
      g.val.toNat = L.μ.period.toNat + k)
    (σ : Fin k) (n : ℤ)
    (hFn : ∀ o j, partialField (inFine L j)
      (fineMixedF L t L.μ.period.toNat δ B₀ C₀ σ n o) = 0)
    (hFn1 : ∀ o j, partialField (inFine L j)
      (fineMixedF L t L.μ.period.toNat δ B₀ C₀ σ (n + 1) o) = 0)
    (c : FineCoords L) (hc : c ≠ clockG L s) (o : OutIn L) :
    partialField c (fineMixedF L t L.μ.period.toNat δ B₀ C₀ σ n o) = 0 := by
  by_cases hE : c ∈ eulerSet L
  · unfold eulerSet at hE
    rcases Finset.mem_union.mp hE with hE | hE
    · obtain ⟨k₀, hk₀, rfl⟩ := Finset.mem_image.mp hE
      obtain ⟨pm, hpm⟩ := partialField_lowP_fineMixedF hl hD hin hmateP hk₀ σ n o
      rw [hpm, hFn1]
    · obtain ⟨p, -, rfl⟩ := Finset.mem_image.mp hE
      exact hFn o (.inl p)
  · by_cases hG : c ∈ gSet L t
    · unfold gSet at hG
      rcases Finset.mem_union.mp hG with hG | hG
      · obtain ⟨k₀, hk₀, rfl⟩ := Finset.mem_image.mp hG
        have hk₀s : k₀ ≠ s := fun h => hc (by rw [h]; rfl)
        obtain ⟨gm, hgm⟩ := partialField_lowG_fineMixedF hl hD hin hk₀ (hmateG k₀ hk₀ hk₀s) σ n o
        rw [hgm, hFn1]
      · obtain ⟨g, -, rfl⟩ := Finset.mem_image.mp hG
        exact hFn o (.inr g)
    · exact partialField_fineMixedF_of_nonmoving hl hD hin c hE hG σ n o

/-- **`∂_clock F₁` is stationary along every coordinate but the clock**, given that the first row is
clock-free and the outside derivatives of `F₂` vanish. -/
theorem partialField_clock_fineMixedF_clock_free (hl : MixedWholeLists L B₀ C₀)
    (hD : IsUnit (fixedBlock (alphabet (fineH L t)) L.μ.period.toNat B₀ C₀).det)
    (hin : ∀ o, inKind L o = false → 0 ≤ (inPos L o : ℤ) - δ)
    (hmateP : ∀ k ∈ lowPPositions L, ∃ p : OutsideP L.μ.E L.μ.width,
      p.val.toNat = L.μ.period.toNat + k)
    (hmateG : ∀ k ∈ lowGPositions L t, k ≠ s → ∃ g : OutsideG L.μ.E L.μ.width,
      g.val.toNat = L.μ.period.toNat + k)
    (σ : Fin k)
    (hF2 : ∀ o j, partialField (inFine L j)
      (fineMixedF L t L.μ.period.toNat δ B₀ C₀ σ 2 o) = 0)
    (o : OutIn L)
    (hAconst : ∀ j, partialField (clockG L s) (partialField (inFine L j)
      (fineMixedF L t L.μ.period.toNat δ B₀ C₀ σ 1 o)) = 0)
    (c : FineCoords L) (hc : c ≠ clockG L s) :
    partialField c (partialField (clockG L s)
      (fineMixedF L t L.μ.period.toNat δ B₀ C₀ σ 1 o)) = 0 := by
  rw [partialField_comm]
  by_cases hE : c ∈ eulerSet L
  · unfold eulerSet at hE
    rcases Finset.mem_union.mp hE with hE | hE
    · obtain ⟨k₀, hk₀, rfl⟩ := Finset.mem_image.mp hE
      obtain ⟨pm, hpm⟩ := partialField_lowP_fineMixedF hl hD hin hmateP hk₀ σ 1 o
      rw [hpm, show (1 : ℤ) + 1 = 2 by norm_num, hF2, map_zero]
    · obtain ⟨p, -, rfl⟩ := Finset.mem_image.mp hE
      exact hAconst (.inl p)
  · by_cases hG : c ∈ gSet L t
    · unfold gSet at hG
      rcases Finset.mem_union.mp hG with hG | hG
      · obtain ⟨k₀, hk₀, rfl⟩ := Finset.mem_image.mp hG
        have hk₀s : k₀ ≠ s := fun h => hc (by rw [h]; rfl)
        obtain ⟨gm, hgm⟩ := partialField_lowG_fineMixedF hl hD hin hk₀ (hmateG k₀ hk₀ hk₀s) σ 1 o
        rw [hgm, show (1 : ℤ) + 1 = 2 by norm_num, hF2, map_zero]
      · obtain ⟨g, -, rfl⟩ := Finset.mem_image.mp hG
        exact hAconst (.inr g)
    · rw [partialField_fineMixedF_of_nonmoving hl hD hin c hE hG σ 1 o, map_zero]

/-- **The Euler relation along the clock.**  An element stationary along every other coordinate
and of fine weight `w` satisfies `(s - t) ϑ ∂_ϑ f = w f`. -/
theorem fineMixed_euler_clock (hs : s ∈ lowGPositions L t) (x : CoordField (FineCoords L)) (w : ℤ)
    (hx : ∀ c, c ≠ clockG L s → partialField c x = 0)
    (hw : fineWeight L t x = (w : CoordField (FineCoords L)) * x) :
    (((s : ℤ) - t : ℤ) : CoordField (FineCoords L)) *
        (coordElt (clockG L s) * partialField (clockG L s) x) =
      (w : CoordField (FineCoords L)) * x := by
  rw [fineWeight_apply, Finset.sum_eq_single (clockG L s)] at hw
  · have : fineCoordWeight L t (clockG L s) = (s : ℤ) - t := rfl
    rw [this] at hw
    exact hw
  · intro c _ hc; rw [hx c hc, mul_zero, mul_zero]
  · intro hn; exact absurd (lowGC_mem_weightSet hs) hn

/-- **The fine weight of the clock derivative of `F₁`.** -/
theorem fineWeight_clock_fineMixedF (hD : IsUnit (fixedBlock (alphabet (fineH L t))
      L.μ.period.toNat B₀ C₀).det) (σ : Fin k) (hσ : C₀ σ = s) (hs : s ∈ lowGPositions L t)
    (o : OutIn L) :
    fineWeight L t (partialField (clockG L s) (fineMixedF L t L.μ.period.toNat δ B₀ C₀ σ 1 o))
      = (((L.μ.period.toNat : ℤ) + t - (inPos L o : ℤ) + δ : ℤ) : CoordField (FineCoords L)) *
        partialField (clockG L s) (fineMixedF L t L.μ.period.toNat δ B₀ C₀ σ 1 o) := by
  generalize L.μ.period.toNat = r at *
  have h := partialField_fineWeight t (clockG L s) (fineMixedF L t r δ B₀ C₀ σ 1 o)
  rw [fineWeight_fineMixedF t r δ B₀ C₀ hD σ s hσ] at h
  have hm : clockG L s ∈ weightSet L t := lowGC_mem_weightSet hs
  have hw : fineCoordWeight L t (clockG L s) = (s : ℤ) - t := rfl
  rw [if_pos hm, hw] at h
  have hc : partialField (clockG L s) (((s - ((inPos L o : ℤ) - δ) + r * 1 : ℤ) :
      CoordField (FineCoords L)) * fineMixedF L t r δ B₀ C₀ σ 1 o)
      = ((s - ((inPos L o : ℤ) - δ) + r * 1 : ℤ) : CoordField (FineCoords L)) *
        partialField (clockG L s) (fineMixedF L t r δ B₀ C₀ σ 1 o) := by
    have : ((s - ((inPos L o : ℤ) - δ) + r * 1 : ℤ) : CoordField (FineCoords L))
        = algebraMap ℚ _ ((s - ((inPos L o : ℤ) - δ) + r * 1 : ℤ) : ℚ) := by simp
    rw [Derivation.leibniz, this, (partialField (clockG L s)).map_algebraMap]
    simp only [smul_eq_mul, mul_zero, add_zero]
  rw [hc] at h
  push_cast at h ⊢
  linear_combination (-1 : CoordField (FineCoords L)) * h

/-- **The clock data of the `ϑ`-remainder of the mixed second response.**  With the outside
derivatives of `F₂` and `F₃` zero and the first row clock-free, both `F₂` and `∂_clock F₁` are
quotients of polynomials in the clock `ϑ`, with the Euler relations
`(s - t) ϑ ∂_ϑ F₂ = (s - (i-δ) + 2r) F₂` and
`(s - t) ϑ ∂_ϑ (∂_ϑ F₁) = (r + t - i + δ) ∂_ϑ F₁`. -/
theorem mixed_b2_clock_data (hl : MixedWholeLists L B₀ C₀)
    (hD : IsUnit (fixedBlock (alphabet (fineH L t)) L.μ.period.toNat B₀ C₀).det)
    (hin : ∀ o, inKind L o = false → 0 ≤ (inPos L o : ℤ) - δ)
    (hmateP : ∀ k ∈ lowPPositions L, ∃ p : OutsideP L.μ.E L.μ.width,
      p.val.toNat = L.μ.period.toNat + k)
    (hmateG : ∀ k ∈ lowGPositions L t, k ≠ s → ∃ g : OutsideG L.μ.E L.μ.width,
      g.val.toNat = L.μ.period.toNat + k)
    (σ : Fin k) (hσ : C₀ σ = s) (hs : s ∈ lowGPositions L t)
    (hF2 : ∀ o j, partialField (inFine L j)
      (fineMixedF L t L.μ.period.toNat δ B₀ C₀ σ 2 o) = 0)
    (hF3 : ∀ o j, partialField (inFine L j)
      (fineMixedF L t L.μ.period.toNat δ B₀ C₀ σ 3 o) = 0)
    (o : OutIn L)
    (hAconst : ∀ j, partialField (clockG L s) (partialField (inFine L j)
      (fineMixedF L t L.μ.period.toNat δ B₀ C₀ σ 1 o)) = 0) :
    (∃ P Q : Polynomial ℚ, Q ≠ 0 ∧
      Q.eval₂ (Rat.castHom (CoordField (FineCoords L))) (coordElt (clockG L s)) ≠ 0 ∧
      fineMixedF L t L.μ.period.toNat δ B₀ C₀ σ 2 o *
          Q.eval₂ (Rat.castHom (CoordField (FineCoords L))) (coordElt (clockG L s)) =
        P.eval₂ (Rat.castHom (CoordField (FineCoords L))) (coordElt (clockG L s)) ∧
      (((s : ℤ) - t : ℤ) : CoordField (FineCoords L)) *
          (coordElt (clockG L s) * partialField (clockG L s)
            (fineMixedF L t L.μ.period.toNat δ B₀ C₀ σ 2 o)) =
        ((s - ((inPos L o : ℤ) - δ) + L.μ.period.toNat * 2 : ℤ) : CoordField (FineCoords L)) *
          fineMixedF L t L.μ.period.toNat δ B₀ C₀ σ 2 o) ∧
    (∃ P Q : Polynomial ℚ, Q ≠ 0 ∧
      Q.eval₂ (Rat.castHom (CoordField (FineCoords L))) (coordElt (clockG L s)) ≠ 0 ∧
      partialField (clockG L s) (fineMixedF L t L.μ.period.toNat δ B₀ C₀ σ 1 o) *
          Q.eval₂ (Rat.castHom (CoordField (FineCoords L))) (coordElt (clockG L s)) =
        P.eval₂ (Rat.castHom (CoordField (FineCoords L))) (coordElt (clockG L s)) ∧
      (((s : ℤ) - t : ℤ) : CoordField (FineCoords L)) *
          (coordElt (clockG L s) * partialField (clockG L s) (partialField (clockG L s)
            (fineMixedF L t L.μ.period.toNat δ B₀ C₀ σ 1 o))) =
        (((L.μ.period.toNat : ℤ) + t - (inPos L o : ℤ) + δ : ℤ) : CoordField (FineCoords L)) *
          partialField (clockG L s)
            (fineMixedF L t L.μ.period.toNat δ B₀ C₀ σ 1 o)) := by
  have hf2 : ∀ c, c ≠ clockG L s →
      partialField c (fineMixedF L t L.μ.period.toNat δ B₀ C₀ σ 2 o) = 0 := fun c hc =>
    partialField_fineMixedF_clock_free hl hD hin hmateP hmateG σ 2 hF2
      (fun o j => by simpa using hF3 o j) c hc o
  have hg : ∀ c, c ≠ clockG L s → partialField c (partialField (clockG L s)
      (fineMixedF L t L.μ.period.toNat δ B₀ C₀ σ 1 o)) = 0 := fun c hc =>
    partialField_clock_fineMixedF_clock_free hl hD hin hmateP hmateG σ hF2 o hAconst c hc
  refine ⟨?_, ?_⟩
  · obtain ⟨P, Q, hQ, hQe, hPQ⟩ := exists_ratfun_of_partialField_eq_zero _ (clockG L s) hf2
    exact ⟨P, Q, hQ, hQe, hPQ, fineMixed_euler_clock hs _ _ hf2
      (fineWeight_fineMixedF t L.μ.period.toNat δ B₀ C₀ hD σ s hσ 2 o)⟩
  · obtain ⟨P, Q, hQ, hQe, hPQ⟩ := exists_ratfun_of_partialField_eq_zero _ (clockG L s) hg
    exact ⟨P, Q, hQ, hQe, hPQ, fineMixed_euler_clock hs _ _ hg
      (fineWeight_clock_fineMixedF hD σ hσ hs o)⟩

end SkewRibbonRecognition.Comparison
