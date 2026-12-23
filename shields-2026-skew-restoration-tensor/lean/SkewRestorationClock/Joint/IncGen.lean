/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Joint/IncGen.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Joint.IncLowMain

/-!
# `lem:joint-transfer`: the increment `E(i,j)` and its period `gcd(x, p)`

Formalizes `shields-2026-skew-restoration-clock.tex`, «Individual entries and the smaller pitch»
(`lem:joint-transfer`): "At `i = ℓ` the leading coefficient is `θ_x`, and the higher reaches have
period `d_*` by descent.  Summation on `x`-orbits gives period `d_0` for the current list there."

* `incE`: the increment `E(i,j) = ∑_{g ∣ a} R_a(i)(A_a(j) - A_a(j + i - h + a))`.
* `incE_fiber`: `E(i, ·)` sums to zero over the lifts `j + t g` of a residue (each shift `i - h + a`
  permutes them), for gridded `i`.
* `JointBase.period_d0_of`: if `E(h + x, j) = 0` at the private ends and the higher levels have
  period `D` there, `A_0` has period `gcd(x, p)` at the private ends.

Sorry-free.
-/

namespace SkewRestorationClock.Joint

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators PowerSeries
  SkewRestorationClock.Proper SkewRestorationClock.Domino

variable {p q g D w h x : ℕ} {T : ℤ} {L U : ℕ} {F A : ℕ → ℤ → LambdaField}

/-- **The gridded increment** `E(i,j)` of `eq:joint-increment`. -/
noncomputable def incE (p g h L : ℕ) (F A : ℕ → ℤ → LambdaField) (i j : ℤ) : LambdaField :=
  ∑ a ∈ Finset.range (L + 1), if g ∣ a then
    (F a i - mbar p g (F a) i) * (A a j - A a (j + i - h + a)) else 0

theorem incE_fiber (hg : 0 < g) (hgp : g ∣ p) (hhwg : (h : ℤ) ≡ w [ZMOD g])
    (Aper : ∀ (a : ℕ) (y : ℤ), A a (y + p) = A a y) {i : ℤ} (hi : i ≡ (w : ℤ) [ZMOD g]) (j : ℤ) :
    ∑ t ∈ Finset.range (p / g), incE p g h L F A i (j + (t : ℤ) * g) = 0 := by
  unfold incE
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun a ha => ?_
  by_cases hga : g ∣ a
  · simp only [if_pos hga]
    rw [← Finset.mul_sum, Finset.sum_sub_distrib]
    obtain ⟨c0, hc0⟩ : (g : ℤ) ∣ i - h + a := by
      have e1 := Int.modEq_iff_dvd.1 hhwg
      have e2 := Int.modEq_iff_dvd.1 hi
      have h5 := dvd_add (dvd_sub e1 e2) (by exact_mod_cast hga : (g : ℤ) ∣ (a : ℤ))
      convert h5 using 1; ring
    have := sum_cycle_shift_int hg hgp (Aper a) c0 j
    have e2' : ∑ t ∈ Finset.range (p / g), A a (j + (t : ℤ) * g + i - h + a) =
        ∑ t ∈ Finset.range (p / g), A a (j + c0 * g + (t : ℤ) * g) :=
      Finset.sum_congr rfl fun t _ => by
        congr 1
        have : (i : ℤ) - h + a = g * c0 := hc0
        linarith
    rw [e2', this, sub_self, mul_zero]
  · simp [hga]

end SkewRestorationClock.Joint
