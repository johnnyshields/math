/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Joint/IncMid.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Joint.MidIncHighMain
import SkewRestorationClock.Joint.IncBlue
import SkewRestorationClock.Joint.Cores
import SkewRestorationClock.Proper.JointPrivate

/-!
# `lem:joint-transfer`: the increments proved, the cores from the pair constancy

* `jointIncrementVanishes_mid`: a `JointMid` datum with `2g ≤ L + T` and `2g < p` satisfies
  `JointIncrementVanishes` (`JointMid.increment_high`).  The two hypotheses give every residue class
  modulo `g` two consecutive low pulses `1 ≤ i_0 < i_0 + g`.
* `jointBlueCore_of_pair : JointBluePair → JointBlueCore`.
* `jointMidCore_of_pair`: the same for the `S` test, given the two inequalities for every datum.
* `jointOneEnded_of_pair`, `jointOneEndedMid_of_pair`: the one-ended classes `y ≡ w`, `y ≢ T` of
  `Proper.JointOneEnded` from the pair constancy.

Sorry-free.
-/

namespace SkewRestorationClock.Joint

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators PowerSeries
  SkewRestorationClock.Proper SkewRestorationClock.Domino

variable {p q g D w h x : ℕ} {T : ℤ} {L U : ℕ} {F A : ℕ → ℤ → LambdaField}
  {Rhs : ℤ → ℤ → LambdaField}

theorem jointIncrementVanishes_mid [CharZero LambdaField]
    (d : JointMid p q g D w h x T L U F A Rhs) (h2L : 2 * (g : ℤ) ≤ L + T) (h2p : 2 * g < p) :
    JointIncrementVanishes p g w h T L F A := by
  have b := d.base
  have hDpos : 0 < D := Nat.pos_of_dvd_of_pos b.hDp b.hp
  have hg : 0 < g := Nat.pos_of_dvd_of_pos b.hgD hDpos
  have hhwg : (h : ℤ) ≡ w [ZMOD g] :=
    Int.modEq_iff_dvd.2 ((Int.natCast_dvd_natCast.2 b.hgD).trans b.dvd_w_sub_h)
  intro i j hi hj
  have := JointMid.increment_high d hg h2L h2p hhwg hi hj.1 hj.2
  unfold incE at this
  refine Eq.trans (Finset.sum_congr rfl fun a ha => ?_) this
  have haL : a < L + 1 := Finset.mem_range.1 ha
  simp only [Nat.sub_sub_self haL.le]

theorem jointBlueCore_of_pair [CharZero LambdaField] (hP : JointBluePair) : JointBlueCore :=
  jointBlueCore_of_inputs (fun p q g D w h x T L U F A d => jointIncrementVanishes_blue d) hP

theorem jointMidCore_of_pair [CharZero LambdaField]
    (h2 : ∀ (p q g D w h x : ℕ) (T : ℤ) (L U : ℕ) (F A : ℕ → ℤ → LambdaField)
      (Rhs : ℤ → ℤ → LambdaField), JointMid p q g D w h x T L U F A Rhs →
        2 * (g : ℤ) ≤ L + T ∧ 2 * g < p) (hP : JointMidPair) : JointMidCore :=
  jointMidCore_of_inputs (fun p q g D w h x T L U F A Rhs d =>
    jointIncrementVanishes_mid d (h2 p q g D w h x T L U F A Rhs d).1
      (h2 p q g D w h x T L U F A Rhs d).2) hP

theorem jointOneEnded_of_pair (hP : JointBluePair) : Proper.JointOneEnded := by
  intro p q g D w h x T L U F A d _ _ y hyw hyT
  refine period_classW d.base d.Aper d.Ahigh 0 (by positivity) (fun h => hyT (hyw.trans h.symm))
    (hP p q g D w h x T L U F A d (fun h => hyT (hyw.trans h.symm))) y hyw

theorem jointOneEndedMid_of_pair (hP : JointMidPair) : Proper.JointOneEndedMid := by
  intro p q g D w h x T L U F A Rhs d _ _ y hyw hyT
  refine period_classW d.base d.Aper d.Ahigh (min 1 (h : ℤ)) (min_le_right _ _)
    (fun h => hyT (hyw.trans h.symm))
    (hP p q g D w h x T L U F A Rhs d (fun h => hyT (hyw.trans h.symm))) y hyw

end SkewRestorationClock.Joint
