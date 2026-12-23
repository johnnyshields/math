-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Children/BigTwistAgree.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Children/BigTwistAgree.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Children/BigTwistAgree.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Children.MovingDeriv
import SkewRibbonRecognition.Comparison.LandingMixed5Whole

/-!
# The two clock substitutions agree through `z^M`

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:stationary-packet`: the landing
carries the returned letters `R_1, …, R_M` only, whereas the whole moving substitution of the
enlarged chart field carries `H_1, …, H_{2M}`.  The two substitutions of the clock,
`mixedTwistMap` (landing field) and `bigTwist` (enlarged field), agree through `z^M` after the
field embedding `Φ = coordMap Sum.inl`; they can differ only from `z^{M+1}` on.

* `landingToBig`: the embedding `Φ`.
* `bigTwist_agree`: `[z^n] bigTwist x = Φ ([u^n] mixedTwistMap x)` for `n ≤ M`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open MvPolynomial SkewGluing SkewRibbonRecognition.Comparison SkewCoframeRigidity.Coframe
  PowerSeries

variable (L : LandingData) (s : ℕ)

/-- The embedding of the landing field into the enlarged chart field. -/
noncomputable def landingToBig : CoordField (LandingCoords L) →+* CoordField (BigCoords L) :=
  (coordMap (Sum.inl : LandingCoords L → BigCoords L) Sum.inl_injective).toRingHom

theorem landingToBig_coordElt (c : LandingCoords L) :
    landingToBig L (coordElt c) = coordElt (Sum.inl c : BigCoords L) :=
  coordMap_coordElt _ _ c

theorem landingToBig_fineMap (x : CoordField (FineCoords L)) :
    landingToBig L (fineMap L x) = fineBigMap L x := by
  have : (landingToBig L).comp (fineMap L) = fineBigMap L := by
    refine IsLocalization.ringHom_ext (nonZeroDivisors (MvPolynomial (FineCoords L) ℚ))
      (MvPolynomial.ringHom_ext (fun r => ?_) (fun c => ?_))
    · exact congrArg (fun g => g r) (RingHom.ext_rat
        (((landingToBig L).comp (fineMap L)).comp
          ((algebraMap (MvPolynomial (FineCoords L) ℚ) (CoordField (FineCoords L))).comp
            MvPolynomial.C))
        ((fineBigMap L).comp ((algebraMap (MvPolynomial (FineCoords L) ℚ)
          (CoordField (FineCoords L))).comp MvPolynomial.C)))
    · show landingToBig L (fineMap L (coordElt c)) = fineBigMap L (coordElt c)
      rw [fineMap_coordElt, landingToBig_coordElt]
      exact (coordMap_coordElt (fineBig L) (fineBig_injective L) c).symm
  exact congrArg (fun g => g x) this

theorem coeff_returnedTail_letterTail (n : ℕ) (hn : n ≤ L.M) :
    landingToBig L (PowerSeries.coeff n (returnedTail L)) =
      PowerSeries.coeff n (letterTail L s) := by
  classical
  unfold returnedTail letterTail
  rw [map_sum, map_sum, map_sum]
  simp only [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow, map_sum]
  by_cases h0 : n = 0
  · subst h0
    refine (Finset.sum_eq_zero fun i hi => ?_).trans (Finset.sum_eq_zero fun i hi => ?_).symm
    · have := (Finset.mem_Icc.mp hi).1
      simp [show (0 : ℕ) ≠ i by omega]
    · have := (Finset.mem_Icc.mp hi).1
      simp [show (0 : ℕ) ≠ i by omega]
  · have h1 : 1 ≤ n := Nat.pos_of_ne_zero h0
    rw [Finset.sum_eq_single n, Finset.sum_eq_single n]
    · simp only [if_true, mul_one]
      unfold letterCoord
      rw [if_neg h0, if_pos hn]
      show landingToBig L (landingX L _) = _
      exact landingToBig_coordElt L _
    · intro i _ hi; simp [Ne.symm hi]
    · intro hn'; exact absurd (Finset.mem_Icc.mpr ⟨h1, by omega⟩) hn'
    · intro i _ hi; simp [Ne.symm hi]
    · intro hn'; exact absurd (Finset.mem_Icc.mpr ⟨h1, hn⟩) hn'

open Classical in
theorem coeff_mixedCoord_bigCoord (c : FineCoords L) (n : ℕ) (hn : n ≤ L.M) :
    PowerSeries.coeff n (PowerSeries.map (landingToBig L) (mixedCoord L s c)) =
      PowerSeries.coeff n (bigCoord L s c) := by
  have hΦ : landingToBig L (coordElt (fineEmb L c)) = coordElt (fineBig L c) :=
    landingToBig_coordElt L _
  unfold mixedCoord bigCoord
  by_cases hc : c = clockG L s
  · subst hc
    simp only [if_true, map_sub, PowerSeries.coeff_map, PowerSeries.map_C, PowerSeries.coeff_C]
    rw [coeff_returnedTail_letterTail L s n hn, hΦ]
  · simp only [hc, if_false, map_zero, sub_zero, PowerSeries.coeff_map, PowerSeries.map_C,
      PowerSeries.coeff_C]
    split_ifs
    · exact hΦ
    · simp

/-- **The two clock substitutions agree through `z^M`.** -/
theorem bigTwist_agree (x : CoordField (FineCoords L)) (n : ℕ) (hn : n ≤ L.M) :
    landingToBig L (PowerSeries.coeff n (mixedTwistMap L s x)) =
      PowerSeries.coeff n (bigTwist L s x) := by
  classical
  set T1 : CoordField (FineCoords L) →+* TruncSeries (CoordField (BigCoords L)) (L.M + 1) :=
    (truncMk (CoordField (BigCoords L)) (L.M + 1)).comp
      ((PowerSeries.map (landingToBig L)).comp (mixedTwistMap L s)) with hT1
  set T2 : CoordField (FineCoords L) →+* TruncSeries (CoordField (BigCoords L)) (L.M + 1) :=
    (truncMk (CoordField (BigCoords L)) (L.M + 1)).comp (bigTwist L s) with hT2
  have hT : T1 = T2 := by
    refine IsLocalization.ringHom_ext (nonZeroDivisors (MvPolynomial (FineCoords L) ℚ))
      (MvPolynomial.ringHom_ext (fun r => ?_) (fun c => ?_))
    · exact congrArg (fun g => g r) (RingHom.ext_rat
        ((T1.comp (algebraMap (MvPolynomial (FineCoords L) ℚ) (CoordField (FineCoords L))) ).comp
          MvPolynomial.C)
        ((T2.comp (algebraMap (MvPolynomial (FineCoords L) ℚ) (CoordField (FineCoords L))) ).comp
          MvPolynomial.C))
    · show T1 (coordElt c) = T2 (coordElt c)
      simp only [hT1, hT2, RingHom.comp_apply, mixedTwistMap_coordElt, bigTwist_coordElt]
      rw [← sub_eq_zero, ← map_sub, truncMk_eq_zero_iff]
      intro k hk
      rw [map_sub, coeff_mixedCoord_bigCoord L s c k (by omega), sub_self]
  have := congrArg (fun g => g x) hT
  simp only [hT1, hT2, RingHom.comp_apply] at this
  rw [← sub_eq_zero, ← map_sub, truncMk_eq_zero_iff] at this
  have h2 := this n (by omega)
  rw [map_sub, sub_eq_zero, PowerSeries.coeff_map] at h2
  exact h2

end SkewRibbonRecognition
