/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Compensation/Comp2JointHigh.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Compensation.Comp2JointLow

/-!
# `lem:joint-transfer`: the lift independence at the non-low lifts is the remaining input

Formalizes `shields-2026-skew-restoration-clock.tex`, «Individual entries and the smaller pitch»
(`lem:joint-transfer`, `eq:joint-pair`): "For a fixed low pulse the term at the pulse involving the
red means is fixed and both nonpulse combinations are independent of lifts."

`JointBlueGriddedHigh`: `GriddedLift` at the lifts `y` of the class of `w` for which `y` modulo `p`
and `y + g` are not both pulses of `Aeq` (`y % p + g ≤ L + T` fails or `p ≤ y % p + g`), for the
`B₀` data with `h < g`, `T ≢ w`, `κ_0 ≠ 0` on the class of `T`.  The lifts with both ends pulses are
`JointBlue.griddedLift_step`.  `jointBlueGriddedHard_of_high`: the two together are
`JointBlueGriddedHard`.

Sorry-free.
-/

namespace SkewRestorationClock.Joint

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Domino
  SkewRestorationClock.Proper

variable {p q g D w h x : ℕ} {T : ℤ} {L U : ℕ} {F A : ℕ → ℤ → LambdaField}

/-- `GriddedLift` at the lifts that are not a pair of consecutive pulses. -/
def GriddedLiftHigh (p g w : ℕ) (T : ℤ) (L : ℕ) (F A : ℕ → ℤ → LambdaField) : Prop :=
  ∀ y u v : ℤ, y ≡ (w : ℤ) [ZMOD g] → u ≡ (w : ℤ) [ZMOD g] → v ≡ T [ZMOD g] →
    ¬ (y % (p : ℤ) + g ≤ L + T ∧ y % (p : ℤ) + g < p) →
    ∑ a ∈ Finset.range (L + 1), (mbar p g (F a) u + mbar p g (F a) v) * (A a (y + g) - A a y) = 0

/-- The `B₀` hard cases: lift independence at the non-low lifts. -/
def JointBlueGriddedHigh : Prop :=
  ∀ (p q g D w h x : ℕ) (T : ℤ) (L U : ℕ) (F A : ℕ → ℤ → LambdaField),
    JointBlue p q g D w h x T L U F A → ¬ T ≡ (w : ℤ) [ZMOD g] → h < g →
      ¬ (∀ v : ℤ, v ≡ T [ZMOD g] → mbar p g (F 0) v = 0) → GriddedLiftHigh p g w T L F A

theorem JointBlue.griddedLift_of_high [CharZero LambdaField]
    (d : JointBlue p q g D w h x T L U F A) (hg : 0 < g) (hhwg : (h : ℤ) ≡ w [ZMOD g])
    (hT : ¬ T ≡ (w : ℤ) [ZMOD g]) (hH : GriddedLiftHigh p g w T L F A) :
    GriddedLift p g w T L F A := by
  intro y u v hy hu hv
  by_cases hlow : y % (p : ℤ) + g ≤ L + T ∧ y % (p : ℤ) + g < p
  · have b := d.base
    have hgp : g ∣ p := b.hgD.trans b.hDp
    have hpZ : (0 : ℤ) < p := by exact_mod_cast b.hp
    set y0 : ℤ := y % (p : ℤ) with hy0
    have hy0nn : 0 ≤ y0 := Int.emod_nonneg _ hpZ.ne'
    have hyy : y ≡ y0 [ZMOD p] := (Int.mod_modEq y p).symm
    have hyg : y ≡ y0 [ZMOD g] := by
      refine Int.modEq_iff_dvd.2 ?_
      exact (Int.natCast_dvd_natCast.2 hgp).trans (Int.modEq_iff_dvd.1 hyy)
    have hy0w : y0 ≡ (w : ℤ) [ZMOD g] := hyg.symm.trans hy
    have key := JointBlue.griddedLift_step d hg hhwg hT hy0w hy0nn hlow.1 hlow.2 hu hv
    have hA : ∀ a, A a (y + g) - A a y = A a (y0 + g) - A a y0 := by
      intro a
      rw [per_eq_of_modEq (d.Aper a) hyy, per_eq_of_modEq (d.Aper a)
        (show y + g ≡ y0 + g [ZMOD p] from hyy.add_right _)]
    simpa only [hA] using key
  · exact hH y u v hy hu hv hlow

theorem jointBlueGriddedHard_of_high [CharZero LambdaField] (hH : JointBlueGriddedHigh) :
    JointBlueGriddedHard := by
  intro p q g D w h x T L U F A d hT hhg hκ
  have b := d.base
  have hg : 0 < g := Nat.pos_of_dvd_of_pos b.hgD (Nat.pos_of_dvd_of_pos b.hDp b.hp)
  have hhwg : (h : ℤ) ≡ w [ZMOD g] :=
    Int.modEq_iff_dvd.2 ((Int.natCast_dvd_natCast.2 b.hgD).trans b.dvd_w_sub_h)
  exact JointBlue.griddedLift_of_high d hg hhwg hT (hH p q g D w h x T L U F A d hT hhg hκ)

/-- **`lem:joint-transfer` from `ThmPitch`, lift independence at the non-low lifts and the `S` pair
shift of the hard cases.** -/
theorem lemJointTransfer_of_high [CharZero LambdaField] (hThm : ThmPitch)
    (hB : JointBlueGriddedHigh) (hM : JointMid0PairHard) : LemJointTransfer :=
  lemJointTransfer_of_gridded_hard hThm (jointBlueGriddedHard_of_high hB) hM

end SkewRestorationClock.Joint
