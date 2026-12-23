-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Children/MixedMovingTheta.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Children/MixedMovingTheta.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Children/MixedMovingTheta.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Children.MixedMovingBig

/-!
# `ϑ` in the neutral field, `𝓡 ϑ = H`, and the independence of the letters

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:stationary-packet`: the hypotheses
`hϑ`, `hRϑ` and `hind` of the whole moving potential, for the mixed landing in the enlarged chart
field.

* `theta_mem`: the image of `cohLetters 0` lies in the neutral subfield.
* `bigMoving_theta`: `𝓡 ϑ = H` modulo `z^N`, `N ≤ 2M + 1`.
* `letters_independent`: the positive coarse letters `H_i`, `0 < i ≤ M`, are algebraically
  independent over the neutral subfield.

Sorry-free.
-/

namespace SkewRibbonRecognition

open MvPolynomial SkewGluing SkewRibbonRecognition.Comparison SkewCoframeRigidity.Coframe

variable (L : LandingData) (s : ℕ)

theorem letterAlg_theta : letterAlg L s (cohLetters 0) =
    fineBigMap L (-coordElt (clockG L s)) := by
  have h : fineBigMap L (coordElt (clockG L s)) = coordElt (fineBig L (clockG L s)) :=
    coordMap_coordElt _ _ _
  rw [letterAlg_cohLetters, map_neg, h]
  simp [letterSign, letterCoord, fineBig]

theorem theta_mem : letterAlg L s (cohLetters 0) ∈ neutralField (fineBigMap L) :=
  ⟨_, (letterAlg_theta L s).symm⟩

theorem coeff_letterTail (k : ℕ) : PowerSeries.coeff k (letterTail L s) =
    if 1 ≤ k ∧ k ≤ 2 * L.M then coordElt (letterCoord L s k) else 0 := by
  classical
  unfold letterTail
  rw [map_sum]
  simp only [PowerSeries.coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]
  simp [Finset.mem_Icc]

theorem bigMoving_theta (N : ℕ) (hN : N ≤ 2 * L.M + 1) :
    bigMoving L s N ⟨_, theta_mem L s⟩ =
      truncMk _ N (PowerSeries.map (letterAlg L s : CohField →+* _) letterSeries) := by
  classical
  have h := movingHom_of_eq (fineBigMap L) (bigTwist L s) N (-coordElt (clockG L s))
    (letterAlg L s (cohLetters 0)) (letterAlg_theta L s) (theta_mem L s)
    (-(bigCoord L s (clockG L s))) (by rw [map_neg, bigTwist_coordElt])
  unfold bigMoving
  rw [h]
  have h0 : truncMk (CoordField (BigCoords L)) N
      (-(bigCoord L s (clockG L s)) -
        PowerSeries.map (letterAlg L s : CohField →+* _) letterSeries) = 0 := by
    rw [truncMk_eq_zero_iff]
    intro k hk
    rw [map_sub, PowerSeries.coeff_map]
    simp only [letterSeries, seriesOf, PowerSeries.coeff_mk]
    change _ - (letterAlg L s) (cohLetters k) = 0
    rw [letterAlg_cohLetters]
    unfold bigCoord
    simp only [if_true, map_neg, map_sub, PowerSeries.coeff_C]
    rw [coeff_letterTail]
    by_cases hk0 : k = 0
    · subst hk0
      simp [letterSign, letterCoord, fineBig]
    · have : 1 ≤ k ∧ k ≤ 2 * L.M := ⟨by omega, by omega⟩
      simp [this, hk0, letterSign]
  exact sub_eq_zero.mp (by rw [← map_sub]; exact h0)

theorem letterCoord_not_mem_range (i : ℕ) (hi0 : 1 ≤ i) (hi : i ≤ L.M) :
    letterCoord L s i ∉ Set.range (fineBig L) := by
  rintro ⟨c, hc⟩
  have h1 : letterCoord L s i = .inl (.inr (.inr (.inr i))) := by
    unfold letterCoord; simp [show i ≠ 0 by omega, hi]
  rw [h1] at hc
  have h2 := Sum.inl_injective hc
  have := (mem_range_fineEmb L (.inr (.inr (.inr i)))).mp ⟨c, h2⟩ i
  exact this rfl

theorem letters_independent (K : ℕ) (hK : K ≤ L.M + 1) :
    AlgebraicIndependent (neutralField (fineBigMap L))
      (fun i : Set.Ioo 0 K => letterAlg L s (cohLetters i)) := by
  classical
  letI : Algebra (CoordField (FineCoords L)) (CoordField (BigCoords L)) :=
    (fineBigMap L).toAlgebra
  have hbase := algebraicIndependent_coordElt_compl (fineBig L)
    (fun i => (coordMap_coordElt _ (fineBig_injective L) i))
  have hcomp : AlgebraicIndependent (CoordField (FineCoords L))
      (fun i : Set.Ioo 0 K => (coordElt (letterCoord L s i) : CoordField (BigCoords L))) := by
    have := hbase.comp (fun i : Set.Ioo 0 K =>
      (⟨letterCoord L s i, letterCoord_not_mem_range L s i (by have := i.2.1; omega)
        (by have := i.2.2; omega)⟩ : ↥(Set.range (fineBig L))ᶜ)) (by
      intro a b h
      exact Subtype.ext (letterCoord_injective L s (congrArg Subtype.val h)))
    exact this
  have hfun : (fun i : Set.Ioo 0 K => letterAlg L s (cohLetters i)) =
      fun i : Set.Ioo 0 K => (coordElt (letterCoord L s i) : CoordField (BigCoords L)) := by
    funext i
    rw [letterAlg_cohLetters]
    have : letterSign i = 1 := by
      unfold letterSign; simp [show (i : ℕ) ≠ 0 by have := i.2.1; omega]
    rw [this]; simp
  rw [hfun]
  refine algebraicIndependent_of_equiv (neutralEquiv (fineBigMap L)).symm ?_ hcomp
  intro c
  change fineBigMap L ((neutralEquiv (fineBigMap L)).symm c) = (c : CoordField (BigCoords L))
  exact (neutralEquiv_apply (fineBigMap L) _).symm.trans (by simp)

end SkewRibbonRecognition
