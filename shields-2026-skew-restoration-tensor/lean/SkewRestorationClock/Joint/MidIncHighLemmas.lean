/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Joint/MidIncHighLemmas.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Joint.MidIncLow
import SkewRestorationClock.Joint.IncHigh

/-!
# `lem:joint-transfer`: lemmas for the increment at an arbitrary gridded pulse, `S` test

`JointMid.priv_first_arg_mul`: the private first argument along every integer multiple of `g`.
`Ep_eq_incE_mid`: reflection of the pulse part of the midpoint row (positive sign).
`row_expand_mid`: the midpoint row with the low private `j'` as pulse and a gridded partner, in
mean form.

Sorry-free.
-/

namespace SkewRestorationClock.Joint

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators PowerSeries
  SkewRestorationClock.Proper SkewRestorationClock.Domino

variable {p q g D w h x : ℕ} {T : ℤ} {L U : ℕ} {F A : ℕ → ℤ → LambdaField}
  {Rhs : ℤ → ℤ → LambdaField}

theorem JointMid.priv_first_arg_mul [CharZero LambdaField]
    (d : JointMid p q g D w h x T L U F A Rhs) (hg : 0 < g) (h2L : 2 * (g : ℤ) ≤ L + T)
    (h2p : 2 * g < p) {y u v : ℤ} (hy : ¬ y ≡ (w : ℤ) [ZMOD g])
    (hs : u + v + y ≡ (w : ℤ) + h + T [ZMOD g]) (m : ℤ) :
    ∑ a ∈ Finset.range (L + 1), (mbar p g (F a) u + mbar p g (F a) v) *
      (A a (y + m * g) - A a y) = 0 := by
  set S : ℤ → LambdaField := fun t => ∑ a ∈ Finset.range (L + 1),
    (mbar p g (F a) u + mbar p g (F a) v) * A a (y + t * g) with hS
  have hc : ∀ t : ℤ, y + t * g ≡ y [ZMOD g] := fun t => Int.modEq_iff_dvd.2 ⟨-t, by ring⟩
  have step : ∀ t : ℤ, S (t + 1) = S t := by
    intro t
    have h1 := JointMid.priv_first_arg d hg h2L h2p (y := y + t * g) (u := u) (v := v)
      (fun h => hy ((hc t).symm.trans h)) (((Int.ModEq.refl (u + v)).add (hc t)).trans hs)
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
  have := hconst m
  simp only [hS, mul_sub, Finset.sum_sub_distrib] at this ⊢
  simpa using sub_eq_zero.2 (by simpa using this)

theorem Ep_eq_incE_mid (d : JointMid p q g D w h x T L U F A Rhs) (hg : 0 < g)
    (hhwg : (h : ℤ) ≡ w [ZMOD g]) {i : ℤ} (hi : i ≡ (w : ℤ) [ZMOD g]) (j : ℤ) :
    ∑ a ∈ Finset.range (L + 1), (F a i - mbar p g (F a) i) *
      (A a j - A a ((w : ℤ) + h + T - i - j)) = incE p g h L F A i j := by
  unfold incE
  refine Finset.sum_congr rfl fun a ha => ?_
  have haL : a ≤ L := by have := Finset.mem_range.1 ha; omega
  by_cases hga : g ∣ a
  · rw [if_pos hga]
    have : A a ((w : ℤ) + h + T - i - j) = A a (j + i - h + a) := d.Asymm a _ _ (by
      rw [show (w : ℤ) + h + T - i - j + (j + i - h + a) = (w : ℤ) + (T + a) by ring])
    rw [this]
  · rw [if_neg hga, R_zero_of_not_dvd d.base hg hhwg haL hga hi, zero_mul]

/-- The midpoint row with pulse `P` (private) and the partners `i` (arbitrary) and `k` (private), in
mean form. -/
theorem row_expand_mid (b : JointBase p q g D w h x T L U F) (hg : 0 < g) {P i k : ℤ}
    (hP : ¬ P ≡ (w : ℤ) [ZMOD g]) (hk : ¬ k ≡ (w : ℤ) [ZMOD g])
    (hrow : ∑ a ∈ Finset.range (L + 1),
      (F a P * (A a i - A a k) + F a i * (A a P - A a k) - F a k * (A a P - A a i)) = Rhs P i) :
    ∑ a ∈ Finset.range (L + 1), ((F a i - mbar p g (F a) i) * (A a P - A a k) +
      (mbar p g (F a) P + mbar p g (F a) k) * A a i +
      (mbar p g (F a) i - mbar p g (F a) k) * A a P -
      (mbar p g (F a) P + mbar p g (F a) i) * A a k) = Rhs P i := by
  rw [← hrow]
  refine Finset.sum_congr rfl fun a ha => ?_
  have haL : a ≤ L := by have := Finset.mem_range.1 ha; omega
  rw [← mbar_eq_good b hg haL hP, ← mbar_eq_good b hg haL hk]
  ring

end SkewRestorationClock.Joint
