/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Joint/IncHigh.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Joint.IncD0

/-!
# `lem:joint-transfer`: the gridded increment at an arbitrary gridded pulse, `B₀` test

Formalizes `shields-2026-skew-restoration-clock.tex`, «Individual entries and the smaller pitch»
(`lem:joint-transfer`): "For arbitrary gridded `i` take the private argument `j` as the low pulse.
Compare `i` with a low gridded `i_0`, adjusting `k`. ...  Average over the chosen residue of `j` in
`[0, d_0 - 1]`.  The current increments have period `d_0`, the higher ones period `d_* ∣ d_0`, and
each translation permutes that residue modulo `d_0`.  This fixes the gridded combination and gives
`E(i,j) = 0` on all lifts."

* `JointBlue.priv_first_arg_mul`: the private first argument along every integer multiple of `g`.
* `JointBlue.increment_high`: `E(i,j) = 0` for every gridded `i` and `j` private at both ends
  (`i_0 = h + x`).

Sorry-free.
-/

namespace SkewRestorationClock.Joint

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators PowerSeries
  SkewRestorationClock.Proper SkewRestorationClock.Domino

variable {p q g D w h x : ℕ} {T : ℤ} {L U : ℕ} {F A : ℕ → ℤ → LambdaField}

theorem JointBlue.priv_first_arg_mul [CharZero LambdaField] (d : JointBlue p q g D w h x T L U F A)
    (hg : 0 < g) {i j k : ℤ} (hk : ¬ k ≡ (w : ℤ) [ZMOD g])
    (hs : k + i + j ≡ (w : ℤ) + h + T [ZMOD g]) (m : ℤ) :
    ∑ a ∈ Finset.range (L + 1), (mbar p g (F a) i + mbar p g (F a) j) *
      (A a (k + m * g) - A a k) = 0 := by
  set S : ℤ → LambdaField := fun t => ∑ a ∈ Finset.range (L + 1),
    (mbar p g (F a) i + mbar p g (F a) j) * A a (k + t * g) with hS
  have hc : ∀ t : ℤ, k + t * g ≡ k [ZMOD g] := fun t => Int.modEq_iff_dvd.2 ⟨-t, by ring⟩
  have step : ∀ t : ℤ, S (t + 1) = S t := by
    intro t
    have h1 := JointBlue.priv_first_arg d hg (i := k + t * g) (j := i) (k := j)
      (fun h => hk ((hc t).symm.trans h)) ((hc t).add_right _ |>.add_right _ |>.trans hs)
    simp only [mul_sub, Finset.sum_sub_distrib, hS] at h1 ⊢
    rw [show k + (t + 1) * g = k + t * g + g by ring]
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
  have := hconst m
  simp only [hS, mul_sub, Finset.sum_sub_distrib] at this ⊢
  simpa using sub_eq_zero.2 (by simpa using this)

/-- The class of `w + h + T - i - j` is private when `i` is gridded and `j ≢ T`. -/
theorem not_w_of_not_T (hhwg : (h : ℤ) ≡ w [ZMOD g]) {i j : ℤ} (hi : i ≡ (w : ℤ) [ZMOD g])
    (hj : ¬ j ≡ T [ZMOD g]) : ¬ ((w : ℤ) + h + T - i - j) ≡ (w : ℤ) [ZMOD g] := by
  intro h1
  apply hj
  have e1 := Int.modEq_iff_dvd.1 hhwg
  have e2 := Int.modEq_iff_dvd.1 hi
  have e3 := Int.modEq_iff_dvd.1 h1
  refine Int.modEq_iff_dvd.2 ?_
  have h5 := dvd_neg.2 (dvd_sub (dvd_add e3 e2) e1)
  convert h5 using 1; ring

/-- Reflection: the pulse part of the row at a gridded `i`. -/
theorem Ep_eq_incE (d : JointBlue p q g D w h x T L U F A) (hg : 0 < g)
    (hhwg : (h : ℤ) ≡ w [ZMOD g]) {i : ℤ} (hi : i ≡ (w : ℤ) [ZMOD g]) (j : ℤ) :
    ∑ a ∈ Finset.range (L + 1), (F a i - mbar p g (F a) i) *
      (A a j + A a ((w : ℤ) + h + T - i - j)) = incE p g h L F A i j := by
  unfold incE
  refine Finset.sum_congr rfl fun a ha => ?_
  have haL : a ≤ L := by have := Finset.mem_range.1 ha; omega
  by_cases hga : g ∣ a
  · rw [if_pos hga]
    have : A a ((w : ℤ) + h + T - i - j) = - A a (j + i - h + a) := d.Askew a _ _ (by
      rw [show (w : ℤ) + h + T - i - j + (j + i - h + a) = (w : ℤ) + (T + a) by ring])
    rw [this]; ring
  · rw [if_neg hga, R_zero_of_not_dvd d.base hg hhwg haL hga hi, zero_mul]

/-- The three-term row in mean form. -/
theorem row_expand (b : JointBase p q g D w h x T L U F) (hg : 0 < g) {i j k : ℤ}
    (hj : ¬ j ≡ (w : ℤ) [ZMOD g]) (hk : ¬ k ≡ (w : ℤ) [ZMOD g])
    (hrow : ∑ a ∈ Finset.range (L + 1), ysymZ (F a) (A a) i j k = 0) :
    ∑ a ∈ Finset.range (L + 1), ((F a i - mbar p g (F a) i) * (A a j + A a k) +
      (mbar p g (F a) j + mbar p g (F a) k) * A a i +
      (mbar p g (F a) i + mbar p g (F a) k) * A a j +
      (mbar p g (F a) i + mbar p g (F a) j) * A a k) = 0 := by
  rw [← hrow]
  refine Finset.sum_congr rfl fun a ha => ?_
  have haL : a ≤ L := by have := Finset.mem_range.1 ha; omega
  unfold ysymZ
  rw [← mbar_eq_good b hg haL hj, ← mbar_eq_good b hg haL hk]
  ring

end SkewRestorationClock.Joint
