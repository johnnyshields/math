/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Domino/JointBlueStep.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Domino.JointCore

/-!
# The `B₀` test at a low pulse

Formalizes `shields-2026-skew-restoration-clock.tex`, «Individual entries and the smaller pitch»
(`lem:joint-transfer`): "Reflection of `k` gives the minus sign by `eq:midpoint` for `S` and by
skewness for `B₀`."

`JointBlue.pulse_eq`: for a low pulse `i` the coefficient identity, with `k` eliminated by the
reflections `A_a(k) = -A_a(j + i - h + a)` and `F_a(k) = -F_a(i + j - T - a)`, reads
`∑_a {F_a(i)(A_a(j) - A_a(j+i-h+a)) + F_a(j)(A_a(i) - A_a(j+i-h+a)) - F_a(i+j-T-a)(A_a(i)+A_a(j))} = 0`
for every `j`.  At `i = h + n` the term `a = 0` is `θ_n (A_0(j) - A_0(j + n))`.

Sorry-free.
-/

namespace SkewRestorationClock.Domino

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators PowerSeries

variable {p q g D w h x : ℕ} {T : ℤ} {L U : ℕ} {F A : ℕ → ℤ → LambdaField}

/-- **The pulse equation of the `B₀` test.** -/
theorem JointBlue.pulse_eq (d : JointBlue p q g D w h x T L U F A) (i j : ℤ) (hi0 : 0 ≤ i)
    (hiLT : i ≤ L + T) (hip : i < p) :
    ∑ a ∈ Finset.range (L + 1),
      (F a i * (A a j - A a (j + i - h + a)) + F a j * (A a i - A a (j + i - h + a)) -
        F a (i + j - T - a) * (A a i + A a j)) = 0 := by
  have h1 := d.Aeq i j ((w : ℤ) + h + T - i - j) hi0 hiLT hip (by
    rw [show i + j + ((w : ℤ) + h + T - i - j) = (w : ℤ) + h + T by ring])
  rw [← h1]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [Finset.mem_range] at ha
  have hA : A a ((w : ℤ) + h + T - i - j) = - A a (j + i - h + a) := by
    refine d.Askew a _ _ ?_
    rw [show (w : ℤ) + h + T - i - j + (j + i - h + a) = (w : ℤ) + (T + a) by ring]
  have hF : F a ((w : ℤ) + h + T - i - j) = - F a (i + j - T - a) := by
    refine d.base.Fskew a (by omega) _ _ ?_
    rw [show (w : ℤ) + h + T - i - j + (i + j - T - a) = (w : ℤ) + ((h : ℤ) - a) by ring]
  unfold ysymZ
  rw [hA, hF]
  ring

end SkewRestorationClock.Domino
