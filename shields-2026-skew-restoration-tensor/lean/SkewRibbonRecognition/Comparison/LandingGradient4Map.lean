-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Comparison/LandingGradient4Map.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Comparison/LandingGradient4Map.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Comparison/LandingGradient4Map.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Comparison.LandingGradient4Transport

/-!
# The coordinate map of the half-turn landing

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:gradient`, equation
`ph:ordinary-baseline` ("after summing the two coarse orientations").

Under `SelfData` the coordinate index sets of the half-turn landing and of the landing are in
bijection (`landingEquiv`), the bijection fixes the returned coordinates, and the induced field
map `landingPhi` carries the wave-free numerator and denominator of the half-turn landing to those
of the landing (`map_landingBaseP`, `map_landingBaseG`), hence the base alphabet
(`landingPhi_baseAlphabet`) and the row record (`landingPhi_record`).

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open Polynomial SkewGluing SkewRibbonRecognition.Endpoints

variable {L : LandingData}

theorem availableRows_rotate' (hX : betaX (SkewGluing.rotate L.μ.E) = betaX L.μ.E) :
    availableRows L.rotate.μ.E L.rotate.μ.width = availableRows L.μ.E L.μ.width := by
  rw [rotate_width]
  exact availableRows_rotate hX

theorem availableCols_rotate' (hY : betaY (SkewGluing.rotate L.μ.E) = betaY L.μ.E) :
    availableCols L.rotate.μ.E L.rotate.μ.width = availableCols L.μ.E L.μ.width := by
  rw [rotate_width]
  exact availableCols_rotate hY

/-- The bijection of the numerator outside indices. -/
noncomputable def outsideEquivP (hR : availableRows L.rotate.μ.E L.rotate.μ.width =
    availableRows L.μ.E L.μ.width) :
    OutsideP L.rotate.μ.E L.rotate.μ.width ≃ OutsideP L.μ.E L.μ.width :=
  Equiv.subtypeEquivRight fun x => by rw [hR]

/-- The bijection of the denominator outside indices. -/
noncomputable def outsideEquivG (hC : availableCols L.rotate.μ.E L.rotate.μ.width =
    availableCols L.μ.E L.μ.width) :
    OutsideG L.rotate.μ.E L.rotate.μ.width ≃ OutsideG L.μ.E L.μ.width :=
  Equiv.subtypeEquivRight fun x => by rw [hC]

/-- The bijection of the coordinate index sets of the half-turn landing and the landing. -/
noncomputable def landingEquiv (hR : availableRows L.rotate.μ.E L.rotate.μ.width =
    availableRows L.μ.E L.μ.width)
    (hC : availableCols L.rotate.μ.E L.rotate.μ.width = availableCols L.μ.E L.μ.width) :
    LandingCoords L.rotate ≃ LandingCoords L :=
  Equiv.sumCongr (Equiv.sumCongr (outsideEquivP hR) (outsideEquivG hC))
    (Equiv.sumCongr (Equiv.prodCongr (finCongr (rotate_M L))
      (Equiv.sumCongr (outsideEquivP hR) (outsideEquivG hC))) (Equiv.refl _))

/-- The field map from the coordinate field of the half-turn landing to that of the landing. -/
noncomputable def landingPhi (hR : availableRows L.rotate.μ.E L.rotate.μ.width =
    availableRows L.μ.E L.μ.width)
    (hC : availableCols L.rotate.μ.E L.rotate.μ.width = availableCols L.μ.E L.μ.width) :
    CoordField (LandingCoords L.rotate) →+* CoordField (LandingCoords L) :=
  (coordMap (landingEquiv hR hC) (landingEquiv hR hC).injective).toRingHom

theorem landingPhi_X (hR : availableRows L.rotate.μ.E L.rotate.μ.width =
    availableRows L.μ.E L.μ.width)
    (hC : availableCols L.rotate.μ.E L.rotate.μ.width = availableCols L.μ.E L.μ.width)
    (c : LandingCoords L.rotate) :
    landingPhi hR hC (landingX L.rotate c) = landingX L (landingEquiv hR hC c) :=
  coordMap_coordElt _ _ c

theorem landingPhi_R (hR : availableRows L.rotate.μ.E L.rotate.μ.width =
    availableRows L.μ.E L.μ.width)
    (hC : availableCols L.rotate.μ.E L.rotate.μ.width = availableCols L.μ.E L.μ.width)
    (m : ℕ) : landingPhi hR hC (landingR L.rotate m) = landingR L m :=
  landingPhi_X hR hC _

theorem landingPhi_rho (hR : availableRows L.rotate.μ.E L.rotate.μ.width =
    availableRows L.μ.E L.μ.width)
    (hC : availableCols L.rotate.μ.E L.rotate.μ.width = availableCols L.μ.E L.μ.width)
    (s : ℕ) : landingPhi hR hC (landingX L.rotate (.inr (.inr (.inl (.inl s))))) =
      landingX L (.inr (.inr (.inl (.inl s)))) :=
  landingPhi_X hR hC _

theorem isMixed_rotate : L.rotate.μ.case.IsMixed ↔ L.μ.case.IsMixed := by
  change L.μ.case.rotate.IsMixed ↔ _
  cases L.μ.case <;> simp [AttachCase.rotate, AttachCase.IsMixed]

section Base

variable (hX : betaX (SkewGluing.rotate L.μ.E) = betaX L.μ.E)
  (hY : betaY (SkewGluing.rotate L.μ.E) = betaY L.μ.E)
include hX hY

theorem map_returnedShift (s : ℕ) :
    (returnedShift L.rotate.M L.rotate.μ.period.toNat s (landingR L.rotate)).map
        (landingPhi (availableRows_rotate' hX) (availableCols_rotate' hY)) =
      returnedShift L.M L.μ.period.toNat s (landingR L) := by
  unfold returnedShift
  rw [rotate_M]
  simp only [Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow,
    Polynomial.map_X]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [landingPhi_R]
  rfl

theorem map_landingBaseP (s : ℕ) :
    (landingBaseP L.rotate s).map (landingPhi (availableRows_rotate' hX) (availableCols_rotate' hY))
      = landingBaseP L s := by
  have hl := lowPPositions_rotate hX
  have h1 : (∑ k ∈ lowPPositions L.rotate,
      C (landingX L.rotate (.inr (.inr (.inl (.inl k))))) * X ^ k).map
        (landingPhi (availableRows_rotate' hX) (availableCols_rotate' hY)) =
      ∑ k ∈ lowPPositions L, C (landingX L (.inr (.inr (.inl (.inl k))))) * X ^ k := by
    rw [Polynomial.map_sum, hl]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X,
      landingPhi_X]
    rfl
  have h2 : (∑ p : OutsideP L.rotate.μ.E L.rotate.μ.width,
      C (landingX L.rotate (landingPC L.rotate p)) * X ^ p.val.toNat).map
        (landingPhi (availableRows_rotate' hX) (availableCols_rotate' hY)) =
      ∑ p : OutsideP L.μ.E L.μ.width, C (landingX L (landingPC L p)) * X ^ p.val.toNat := by
    rw [Polynomial.map_sum]
    refine Fintype.sum_equiv (outsideEquivP (availableRows_rotate' hX)) _ _ fun p => ?_
    rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X,
      landingPhi_X]
    rfl
  have h3 : ((if L.rotate.μ.case.IsMixed then 0 else returnedShift L.rotate.M
      L.rotate.μ.period.toNat s (landingR L.rotate)).map
        (landingPhi (availableRows_rotate' hX) (availableCols_rotate' hY))) =
      if L.μ.case.IsMixed then 0 else returnedShift L.M L.μ.period.toNat s (landingR L) := by
    by_cases hm : L.μ.case.IsMixed
    · simp only [hm, isMixed_rotate.mpr hm, ↓reduceIte, Polynomial.map_zero]
    · have hm' : ¬ L.rotate.μ.case.IsMixed := fun h => hm (isMixed_rotate.mp h)
      simp only [hm, hm', ↓reduceIte]
      exact map_returnedShift hX hY s
  unfold landingBaseP
  rw [Polynomial.map_add, Polynomial.map_add, h1, h2, h3]

theorem map_landingBaseG (s t : ℕ) :
    (landingBaseG L.rotate s t).map
        (landingPhi (availableRows_rotate' hX) (availableCols_rotate' hY)) =
      landingBaseG L s t := by
  have hl := lowGPositions_rotate t hY
  have h1 : (∑ k ∈ lowGPositions L.rotate t,
      C (landingX L.rotate (.inr (.inr (.inl (.inr k))))) * X ^ k).map
        (landingPhi (availableRows_rotate' hX) (availableCols_rotate' hY)) =
      ∑ k ∈ lowGPositions L t, C (landingX L (.inr (.inr (.inl (.inr k))))) * X ^ k := by
    rw [Polynomial.map_sum, hl]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X,
      landingPhi_X]
    rfl
  have h2 : (∑ g : OutsideG L.rotate.μ.E L.rotate.μ.width,
      C (landingX L.rotate (landingGC L.rotate g)) * X ^ g.val.toNat).map
        (landingPhi (availableRows_rotate' hX) (availableCols_rotate' hY)) =
      ∑ g : OutsideG L.μ.E L.μ.width, C (landingX L (landingGC L g)) * X ^ g.val.toNat := by
    rw [Polynomial.map_sum]
    refine Fintype.sum_equiv (outsideEquivG (availableCols_rotate' hY)) _ _ fun p => ?_
    rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X,
      landingPhi_X]
    rfl
  have h3 : ((if L.rotate.μ.case.IsMixed then returnedShift L.rotate.M
      L.rotate.μ.period.toNat s (landingR L.rotate) else 0).map
        (landingPhi (availableRows_rotate' hX) (availableCols_rotate' hY))) =
      if L.μ.case.IsMixed then returnedShift L.M L.μ.period.toNat s (landingR L) else 0 := by
    by_cases hm : L.μ.case.IsMixed
    · simp only [hm, isMixed_rotate.mpr hm, ↓reduceIte]
      exact map_returnedShift hX hY s
    · have hm' : ¬ L.rotate.μ.case.IsMixed := fun h => hm (isMixed_rotate.mp h)
      simp only [hm, hm', ↓reduceIte, Polynomial.map_zero]
  unfold landingBaseG
  rw [Polynomial.map_sub, Polynomial.map_add, Polynomial.map_add, h1, h2, h3,
    Polynomial.map_pow, Polynomial.map_X]

end Base

end SkewRibbonRecognition.Comparison
