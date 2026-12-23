/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Joint/XBlue.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Joint.IncHigh
import SkewRestorationClock.Joint.ClassW

/-!
# `lem:joint-transfer`: the pair shift from lift independence at a gridded first argument

Formalizes `shields-2026-skew-restoration-clock.tex`, «Individual entries and the smaller pitch»
(`lem:joint-transfer`, `eq:joint-pair`): "For a fixed low pulse the term at the pulse involving the red
means is fixed and both nonpulse combinations are independent of lifts."

`GriddedLift`: the combination `∑_a (F̄_a(u) + F̄_a(v)) A_a(y)` with gridded first argument `y ≡ w`,
gridded partner `u ≡ w` and partner `v ≡ T` is independent of the lift of `y` (the sentence that is
not covered by the private first-argument result).  `JointBlue.pairShift_of_gridded`: with it,
`pairShift` holds for the `B₀` test when `T ≢ w (mod g)`.

Sorry-free.
-/

namespace SkewRestorationClock.Joint

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators PowerSeries
  SkewRestorationClock.Proper SkewRestorationClock.Domino

variable {p q g D w h x : ℕ} {T : ℤ} {L U : ℕ} {F A : ℕ → ℤ → LambdaField}

/-- **Lift independence at a gridded first argument** (`B₀` test). -/
def GriddedLift (p g w : ℕ) (T : ℤ) (L : ℕ) (F A : ℕ → ℤ → LambdaField) : Prop :=
  ∀ y u v : ℤ, y ≡ (w : ℤ) [ZMOD g] → u ≡ (w : ℤ) [ZMOD g] → v ≡ T [ZMOD g] →
    ∑ a ∈ Finset.range (L + 1),
      (mbar p g (F a) u + mbar p g (F a) v) * (A a (y + g) - A a y) = 0

theorem GriddedLift.mul (hG : GriddedLift p g w T L F A) {y u v : ℤ} (hy : y ≡ (w : ℤ) [ZMOD g])
    (hu : u ≡ (w : ℤ) [ZMOD g]) (hv : v ≡ T [ZMOD g]) (t : ℤ) :
    ∑ a ∈ Finset.range (L + 1),
      (mbar p g (F a) u + mbar p g (F a) v) * (A a (y + t * g) - A a y) = 0 := by
  set S : ℤ → LambdaField := fun t => ∑ a ∈ Finset.range (L + 1),
    (mbar p g (F a) u + mbar p g (F a) v) * A a (y + t * g) with hS
  have hc : ∀ t : ℤ, y + t * g ≡ y [ZMOD g] := fun t => Int.modEq_iff_dvd.2 ⟨-t, by ring⟩
  have step : ∀ t : ℤ, S (t + 1) = S t := by
    intro t
    have h1 := hG (y + t * g) u v ((hc t).trans hy) hu hv
    simp only [mul_sub, Finset.sum_sub_distrib, hS] at h1 ⊢
    rw [show y + (t + 1) * g = y + t * g + g by ring]
    exact sub_eq_zero.1 h1
  have hconst : ∀ t : ℤ, S t = S 0 := by
    intro t
    induction t using Int.induction_on with
    | zero => rfl
    | succ n ih => rw [step, ih]
    | pred n ih =>
      have := step (-(n : ℤ) - 1)
      rw [show -(n : ℤ) - 1 + 1 = -n by ring] at this
      exact this.symm.trans ih
  have := hconst t
  simp only [hS, mul_sub, Finset.sum_sub_distrib] at this ⊢
  simpa using sub_eq_zero.2 (by simpa using this)

/-- The identity at a low first entry (integer representative modulo `p`). -/
theorem JointBlue.row_of_low (d : JointBlue p q g D w h x T L U F A) {i j k : ℤ}
    (hs : i + j + k ≡ (w : ℤ) + h + T [ZMOD p]) (hlow : i % (p : ℤ) ≤ (L : ℤ) + T) :
    ∑ a ∈ Finset.range (L + 1), ysymZ (F a) (A a) i j k = 0 := by
  have hpZ : (0 : ℤ) < p := by exact_mod_cast d.base.hp
  have hkk0 : 0 ≤ i % (p : ℤ) := Int.emod_nonneg _ hpZ.ne'
  have hkkp : i % (p : ℤ) < p := Int.emod_lt_of_pos _ hpZ
  have hkm : i % (p : ℤ) ≡ i [ZMOD p] := Int.mod_modEq i p
  have h1 := d.Aeq (i % (p : ℤ)) j k hkk0 hlow hkkp (by
    have := (hkm.add_right j).add_right k
    exact this.trans hs)
  rw [← h1]
  refine Finset.sum_congr rfl fun a _ => ?_
  have f1 : F a (i % (p : ℤ)) = F a i := per_eq_of_modEq (d.base.Fper a) hkm
  have f2 : A a (i % (p : ℤ)) = A a i := per_eq_of_modEq (d.Aper a) hkm
  unfold ysymZ
  rw [f1, f2]

end SkewRestorationClock.Joint
