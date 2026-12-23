/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Domino/CeilBound.lean (spanning ribbon head inclusions (prop:spanning chain))
import SkewRestorationClock.Domino.CeilReach

/-!
# The reach bound `U ≤ max {w, p + w - 2 (k + 1) q}`

Formalizes `shields-2026-skew-restoration-clock.tex`, «A component enclosing the first active row»
(`lem:ceiling`): "The head cut bounds a head reach by `w`; a gridded private opening is at least
`(k+1) q`, and a gridded private close at most `(r-1) q + a`.  Thus `U ≤ max {w, p + w - 2(k+1)q}`."

With `p = r q`, `w = k q + a`, the greatest corner `(a₀, b₀)` of `top_corner` has `b₀ ≡ w`,
`a₀ ≡ 0 (mod q)`.  If `a₀ ≤ w` the cut after `w` forces `b₀ ≤ w` and `U ≤ w`; otherwise `a₀ ≥ (k+1) q`
and `b₀ ≤ (r - 1) q + a`, so `U + 2 (k + 1) q ≤ p + w`.

* `g1_arith`: the arithmetic of the two cases.
* `top_reach_bound`: given `OrderedStep` and `U ≥ q`, `U ≤ w` or `U + 2 (w / q + 1) q ≤ p + w`.

Sorry-free.
-/

namespace SkewRestorationClock.Domino

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators PowerSeries Finset Matrix

variable {p : ℕ}

/-- The arithmetic of the two cases of the reach bound. -/
theorem g1_arith {q w a b U : ℕ} (hq : 0 < q) (hqp : q ∣ p) (hbp : b < p) (hab : a + U = b)
    (hbw : (b : ℤ) ≡ w [ZMOD q]) (hbU : (b : ℤ) ≡ U [ZMOD q]) (hcut : a ≤ w → b ≤ w) :
    U ≤ w ∨ U + 2 * (w / q + 1) * q ≤ p + w := by
  by_cases ha : a ≤ w
  · left; have := hcut ha; omega
  · right
    push Not at ha
    have haZ : (a : ℤ) ≡ 0 [ZMOD q] := by
      have h1 : (a : ℤ) = b - U := by omega
      rw [h1]
      have := hbU.sub_right (U : ℤ)
      simpa using this
    have hqa : q ∣ a := by
      have := (Int.modEq_zero_iff_dvd.mp haZ)
      exact_mod_cast this
    obtain ⟨m, hm⟩ := hqa
    have hwm : w / q < m := by
      rw [Nat.div_lt_iff_lt_mul hq]
      nlinarith
    have hak : q * (w / q) + q ≤ a := by
      have : w / q + 1 ≤ m := hwm
      have := Nat.mul_le_mul_left q this
      rw [hm]; nlinarith
    have hbmod : b % q = w % q := by
      have := hbw
      unfold Int.ModEq at this
      have h2 : ((b % q : ℕ) : ℤ) = ((w % q : ℕ) : ℤ) := by
        push_cast; exact this
      exact_mod_cast h2
    obtain ⟨r, hr⟩ := hqp
    have hbj : b / q < r := by
      have h1 := Nat.div_add_mod b q
      have h2 : b % q < q := Nat.mod_lt _ hq
      by_contra hcon
      push Not at hcon
      have := Nat.mul_le_mul_left q hcon
      nlinarith [Nat.zero_le (b % q)]
    have hbq : q * (b / q) + q ≤ p := by
      have := Nat.mul_le_mul_left q hbj
      rw [hr]; nlinarith
    have e1 := Nat.div_add_mod b q
    have e2 := Nat.div_add_mod w q
    have e3 : 2 * (w / q + 1) * q = 2 * (q * (w / q)) + 2 * q := by ring
    rw [e3]
    omega

/-- **The reach bound** `U ≤ max {w, p + w - 2 (k + 1) q}`. -/
theorem top_reach_bound (hO : OrderedStep) {r w q h b x : ℕ} {PF PH : Profile (r + 1)}
    {χ χ' : Chart} {S₁ S₂ S₃ S₄ : AnyStrip LambdaField p jtSeries}
    (ctx : LiftContext p r w q h b x PF PH χ χ' S₁ S₂ S₃ S₄)
    (hUq : q ≤ indU S₁ S₂ S₃ S₄) :
    indU S₁ S₂ S₃ S₄ ≤ w ∨ indU S₁ S₂ S₃ S₄ + 2 * (w / q + 1) * q ≤ p + w := by
  have hq := ctx.setting.hq
  obtain ⟨S, hSm, -, a, c, hac, hne, hsim⟩ := top_corner hO ctx (by omega)
  obtain ⟨hbw, hbU⟩ := hsim hUq
  obtain ⟨h1, h2, h3, h4⟩ := strip_headData ctx
  have hHD : HeadData w S := by
    rcases hSm with rfl | rfl | rfl | rfl <;> assumption
  refine g1_arith (by omega) ctx.setting.hqd c.2 hac hbw hbU ?_
  intro hax
  by_contra hcon
  push Not at hcon
  exact hne (L0_cut_zero hHD hax hcon)

end SkewRestorationClock.Domino
