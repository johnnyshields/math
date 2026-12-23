/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Compensation.Comp2JointDeltaMid
import SkewRestorationClock.Joint.KappaCounterexample

/-!
# `lem:joint-transfer`: instances of the lift-independence theorems

Formalizes `shields-2026-skew-restoration-clock.tex`, «Individual entries and the smaller pitch»
(`lem:joint-transfer`).  The datum `(p, q, g, D, w, h, x, T, L, U) = (24, 3, 3, 6, 0, 0, 6, -5, 17,
12)` of `Joint/KappaCounterexample` has `h < g`, `T ≢ w` and `κ_0 ≠ 0` on the class of `T`, so it
lies in the hard cases.  Every hypothesis of `JointBlue.delta_low`, `JointBlue.griddedLift_all`,
`JointMid0.delta_low` and `JointMid0.griddedLift_all` is met there with `A = 0`, the list that
`Joint/KappaCounterexample` exhibits.  The conclusions at `A = 0` are trivial; they show that the
hypotheses are consistent with the hard cases.  Nonzero lists at this datum: `B₀` test in
`Compensation/Comp2JointDeltaNonzero`, `S` test in `Compensation/Comp2JointDeltaNonzeroMid`.

Sorry-free.
-/

namespace SkewRestorationClock.Joint

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators PowerSeries
  SkewRestorationClock.Proper SkewRestorationClock.Domino

/-- `JointBlue.griddedLift_all` at the datum with `κ_0 ≠ 0`. -/
theorem kappa_griddedLift [CharZero LambdaField] :
    GriddedLift 24 3 0 (-5) 17 kappaF (fun _ _ => (0 : LambdaField)) :=
  JointBlue.griddedLift_all kappaBlue (by norm_num) (by simp [Int.ModEq])

/-- `JointMid0.griddedLift_all` at the datum with `κ_0 ≠ 0`. -/
theorem kappa_griddedLift_mid [CharZero LambdaField] :
    GriddedLift 24 3 0 (-5) 17 kappaF (fun _ _ => (0 : LambdaField)) :=
  JointMid0.griddedLift_all kappaMid0 (by norm_num) (by simp [Int.ModEq])

/-- `JointBlue.delta_low` at the pulse `j' = 2`, a class private at both ends, and the gridded
lifts `0` and `6`. -/
theorem kappa_delta_low [CharZero LambdaField] :
    ∑ a ∈ Finset.range (17 + 1), (mbar 24 3 (kappaF a) 2 +
      mbar 24 3 (kappaF a) (((0 : ℕ) : ℤ) + ((0 : ℕ) : ℤ) + (-5) - 0 - 2)) *
      ((fun _ _ => (0 : LambdaField)) a (0 : ℤ) - (fun _ _ => (0 : LambdaField)) a (6 : ℤ)) = 0 :=
  JointBlue.delta_low kappaBlue (by norm_num) (by simp [Int.ModEq]) (i := 0) (i' := 6)
    (by simp [Int.ModEq]) (by simp [Int.ModEq]) (by norm_num) (by norm_num) (by norm_num)
    (by simp [Int.ModEq]) (by simp [Int.ModEq])

/-- `JointMid0.delta_low` at the same pulse and lifts. -/
theorem kappa_delta_low_mid [CharZero LambdaField] :
    ∑ a ∈ Finset.range (17 + 1), (mbar 24 3 (kappaF a) 2 +
      mbar 24 3 (kappaF a) (((0 : ℕ) : ℤ) + ((0 : ℕ) : ℤ) + (-5) - 0 - 2)) *
      ((fun _ _ => (0 : LambdaField)) a (0 : ℤ) - (fun _ _ => (0 : LambdaField)) a (6 : ℤ)) = 0 :=
  JointMid0.delta_low kappaMid0 (by norm_num) (by simp [Int.ModEq]) (i := 0) (i' := 6)
    (by simp [Int.ModEq]) (by simp [Int.ModEq]) (by norm_num) (by norm_num) (by norm_num)
    (by simp [Int.ModEq]) (by simp [Int.ModEq])

end SkewRestorationClock.Joint
