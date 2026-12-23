-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Children/HeqNu.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Children/HeqNu.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Children/HeqNu.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Children.HeqLetters
import SkewRibbonRecognition.Cofaces.MixedSpecialize

/-!
# The specialization of the returned letters to the neutral letters

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:stationary-packet`: the ring map
`nuMap t` from the polynomial ring of the returned letters over the fine field into the enlarged
chart field sends the fine constants by `fineBigMap` and the letter `R_ℓ` to `update (hL) M t ℓ`.
The letter sequence it induces (`specialize_arrPoly`) is `update (hL) M t`, and below `M` it is
`landingToBig (R_ℓ)`.

* `hL_zero`, `hL_pos`, `nuMap`, `hv_nuMap`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open MvPolynomial SkewGluing SkewRibbonRecognition.Comparison

variable {L : LandingData} (s : ℕ)

theorem hL_zero : hL L s 0 = -coordElt (Sum.inl (fineEmb L (clockG L s)) : BigCoords L) := by
  unfold hL
  rw [letterAlg_cohLetters]
  simp [letterSign, letterCoord]

theorem hL_pos (ℓ : ℕ) (h1 : 1 ≤ ℓ) (hM : ℓ ≤ L.M) :
    hL L s ℓ = landingToBig L (landingR L ℓ) := by
  unfold hL
  rw [letterAlg_cohLetters]
  have h0 : ℓ ≠ 0 := by omega
  simp only [letterSign, h0, if_false, Rat.cast_one, one_mul, letterCoord, hM, if_true]
  unfold landingR landingX
  rw [landingToBig_coordElt]

/-- The specialization of the returned letters. -/
noncomputable def nuMap (t : CoordField (BigCoords L)) :
    MvPolynomial ℕ+ (CoordField (FineCoords L)) →+* CoordField (BigCoords L) :=
  MvPolynomial.eval₂Hom (fineBigMap L) (fun ℓ => Function.update (hL L s) L.M t (ℓ : ℕ))

theorem nuMap_C (t : CoordField (BigCoords L)) (a : CoordField (FineCoords L)) :
    nuMap s t (MvPolynomial.C a) = fineBigMap L a := by
  simp [nuMap]

theorem nuMap_X (t : CoordField (BigCoords L)) (ℓ : ℕ+) :
    nuMap s t (MvPolynomial.X ℓ) = Function.update (hL L s) L.M t (ℓ : ℕ) := by
  simp [nuMap]

/-- **The letter sequence of `specialize_arrPoly` at `nuMap` is the neutral letter sequence.** -/
theorem hv_nuMap (hM : 1 ≤ L.M) (t : CoordField (BigCoords L)) (m : ℕ) :
    (if m = 0 then nuMap s t (MvPolynomial.C (-(coordElt (clockG L s))))
      else if h : 0 < m then nuMap s t (MvPolynomial.X ⟨m, h⟩) else 0) =
    Function.update (hL L s) L.M t m := by
  by_cases h0 : m = 0
  · subst h0
    rw [if_pos rfl, nuMap_C, Function.update_of_ne (by omega), hL_zero, map_neg]
    congr 1
    exact coordMap_coordElt (fineBig L) (fineBig_injective L) (clockG L s)
  · rw [if_neg h0, dif_pos (by omega)]
    exact nuMap_X (L := L) s t ⟨m, by omega⟩

end SkewRibbonRecognition
