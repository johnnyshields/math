-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Children/SplB2F2.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Children/SplB2F2.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Children/SplB2F2.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.ToepMixedClockRat
import SkewRibbonRecognition.Cofaces.ToepMixedHhom
import SkewRibbonRecognition.Children.SplStationaryData

/-!
# The second response is rational in the clock with no hypothesis on the first matrix

The `F₂` half of `mixed_b2_clock_data` uses only the vanishing of the outside derivatives of
`F₂` and `F₃`; the hypothesis `hAconst` (the first row clock-free) enters only the `∂_ϑ F₁` half.
`stationary_vanishing` needs only the `F₂` data, so the stationary data of the second response
holds for an entry `c ϑ^m` with any integer `m`.

* `mixed_b2_clock_data_F2`, `mixed_stationary_data_F2`.

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open PowerSeries

attribute [local instance] Classical.propDecidable

noncomputable local instance (priority := 2000) oreAlgB2F2 {ι : Type*} :
    Algebra ℚ (CoordField ι) := OreLocalization.instAlgebra

variable {L : LandingData} {t : ℕ} {k : ℕ} {δ : ℤ} {B₀ C₀ : Fin k → ℤ} {s : ℕ}

theorem mixed_b2_clock_data_F2 (hl : MixedWholeLists L B₀ C₀)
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
    (o : OutIn L) :
    ∃ P Q : Polynomial ℚ, Q ≠ 0 ∧
      Q.eval₂ (Rat.castHom (CoordField (FineCoords L))) (coordElt (clockG L s)) ≠ 0 ∧
      fineMixedF L t L.μ.period.toNat δ B₀ C₀ σ 2 o *
          Q.eval₂ (Rat.castHom (CoordField (FineCoords L))) (coordElt (clockG L s)) =
        P.eval₂ (Rat.castHom (CoordField (FineCoords L))) (coordElt (clockG L s)) ∧
      (((s : ℤ) - t : ℤ) : CoordField (FineCoords L)) *
          (coordElt (clockG L s) * partialField (clockG L s)
            (fineMixedF L t L.μ.period.toNat δ B₀ C₀ σ 2 o)) =
        ((s - ((inPos L o : ℤ) - δ) + L.μ.period.toNat * 2 : ℤ) : CoordField (FineCoords L)) *
          fineMixedF L t L.μ.period.toNat δ B₀ C₀ σ 2 o := by
  have hf2 : ∀ c, c ≠ clockG L s →
      partialField c (fineMixedF L t L.μ.period.toNat δ B₀ C₀ σ 2 o) = 0 := fun c hc =>
    partialField_fineMixedF_clock_free hl hD hin hmateP hmateG σ 2 hF2
      (fun o j => by simpa using hF3 o j) c hc o
  obtain ⟨P, Q, hQ, hQe, hPQ⟩ := exists_ratfun_of_partialField_eq_zero _ (clockG L s) hf2
  exact ⟨P, Q, hQ, hQe, hPQ, fineMixed_euler_clock hs _ _ hf2
    (fineWeight_fineMixedF t L.μ.period.toNat δ B₀ C₀ hD σ s hσ 2 o)⟩

/-- **The stationary data of `F₂` with no `hAconst`.** -/
theorem mixed_stationary_data_F2 (hl : MixedWholeLists L B₀ C₀)
    (hD : IsUnit (fixedBlock (alphabet (fineH L t)) L.μ.period.toNat B₀ C₀).det)
    (hin : ∀ o, inKind L o = false → 0 ≤ (inPos L o : ℤ) - δ)
    (hmateP : ∀ k ∈ lowPPositions L, ∃ p : OutsideP L.μ.E L.μ.width,
      p.val.toNat = L.μ.period.toNat + k)
    (hmateG : ∀ k ∈ lowGPositions L t, k ≠ s → ∃ g : OutsideG L.μ.E L.μ.width,
      g.val.toNat = L.μ.period.toNat + k)
    (σ : Fin k) (hσ : C₀ σ = s) (hs : s ∈ lowGPositions L t) (hst : t < s)
    (hF2 : ∀ o j, partialField (inFine L j)
      (fineMixedF L t L.μ.period.toNat δ B₀ C₀ σ 2 o) = 0)
    (hF3 : ∀ o j, partialField (inFine L j)
      (fineMixedF L t L.μ.period.toNat δ B₀ C₀ σ 3 o) = 0)
    (o : OutIn L) (ρ w₂ : ℕ) (hρ : (ρ : ℤ) = (s : ℤ) - t)
    (hw₂ : (w₂ : ℤ) = s - ((inPos L o : ℤ) - δ) + L.μ.period.toNat * 2)
    (hw : 2 * ρ < w₂) :
    ∃ P Q : Polynomial ℚ, Q ≠ 0 ∧
      Q.eval₂ (Rat.castHom (CoordField (FineCoords L))) (coordElt (clockG L s)) ≠ 0 ∧
      fineMixedF L t L.μ.period.toNat δ B₀ C₀ σ 2 o *
          Q.eval₂ (Rat.castHom (CoordField (FineCoords L))) (coordElt (clockG L s)) =
        P.eval₂ (Rat.castHom (CoordField (FineCoords L))) (coordElt (clockG L s)) ∧
      2 * ρ < w₂ ∧
      P.comp (Polynomial.C ((2 : ℚ) ^ ρ) * Polynomial.X) * Q =
        Polynomial.C ((2 : ℚ) ^ w₂) * P * Q.comp (Polynomial.C ((2 : ℚ) ^ ρ) * Polynomial.X) := by
  obtain ⟨P, Q, hQ, hQe, hPQ, hE⟩ :=
    mixed_b2_clock_data_F2 hl hD hin hmateP hmateG σ hσ hs hF2 hF3 o
  have hρK : ((((s : ℤ) - t : ℤ)) : CoordField (FineCoords L)) = (ρ : CoordField (FineCoords L)) := by
    rw [← hρ]; simp
  have hρ0 : 0 < ρ := by omega
  refine ⟨P, Q, hQ, hQe, hPQ, hw, ?_⟩
  refine hhom_of_clock_euler (clockG L s) _ P Q hQ hQe hPQ hρ0 ?_
  rw [← hρK, hE, ← hw₂]; simp

end SkewRibbonRecognition.Comparison
