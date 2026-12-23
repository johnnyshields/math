/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Joint/IncBlue.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Joint.IncHighMain
import SkewRestorationClock.Domino.JointBluePrivate

/-!
# `lem:joint-transfer`: `JointIncrementVanishes` for the `B₀` test

`jointIncrementVanishes_blue`: a `JointBlue` data satisfies `JointIncrementVanishes`
(`Proper.BlueIncrementVanishes` for the lists `F a`, `A a` with `q := g`, `R a = F a - F̄ a` and the
private ends `¬ j ≡ w`, `¬ j ≡ T`), by `JointBlue.increment_high`.

Sorry-free.
-/

namespace SkewRestorationClock.Joint

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators PowerSeries
  SkewRestorationClock.Proper SkewRestorationClock.Domino

variable {p q g D w h x : ℕ} {T : ℤ} {L U : ℕ} {F A : ℕ → ℤ → LambdaField}

theorem jointIncrementVanishes_blue [CharZero LambdaField]
    (d : JointBlue p q g D w h x T L U F A) : JointIncrementVanishes p g w h T L F A := by
  have b := d.base
  have hDpos : 0 < D := Nat.pos_of_dvd_of_pos b.hDp b.hp
  have hg : 0 < g := Nat.pos_of_dvd_of_pos b.hgD hDpos
  have hhwg : (h : ℤ) ≡ w [ZMOD g] :=
    Int.modEq_iff_dvd.2 ((Int.natCast_dvd_natCast.2 b.hgD).trans b.dvd_w_sub_h)
  intro i j hi hj
  have := JointBlue.increment_high d hg hhwg hi hj.1 hj.2
  unfold incE at this
  refine Eq.trans (Finset.sum_congr rfl fun a ha => ?_) this
  have haL : a < L + 1 := Finset.mem_range.1 ha
  simp only [Nat.sub_sub_self haL.le]

end SkewRestorationClock.Joint
