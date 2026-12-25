/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Changes.Basic

/-!
# Choosing the reading

The paragraph "Choosing the reading" of `subsec:lower-selector`, on the cycle of length `k`, the
least period of the new list `C`.  The averaged earlier list `F` is odd about `0`, the new list
`C` is odd about `-σ`, where `σ` is the excess of the failure over the earlier date, and the two
satisfy the coefficient equation on the triples of total `-σ`.  The blanks of `C` are
`eq:excess-blank`: `[-w, -σ-1]` and `[1, w-σ]`.

* `σ > 0` (`exchange_of_pos`, `reach_lt_of_pos`, `two_reach_le_of_dvd`): the average vanishes and
  the reading is exchanged.
* `σ = -γ ≤ 0`, zero average (`exchanged_blank`): `eq:exchanged-blank`.
* `σ = -γ ≤ 0`, nonzero average (`restart_of_nonpos`): a restart at a proper divisor.
-/

namespace SkewExistenceAyb.Changes

open Finset

variable {K : Type*} [Field K] [CharZero K] {k : ℕ} [NeZero k]

omit [Field K] [NeZero k] in
/-- Every list on `ZMod k` has the period `k`. -/
theorem periodic_self (f : ZMod k → K) : Function.Periodic f (k : ZMod k) := fun x => by
  rw [ZMod.natCast_self, add_zero]

omit [CharZero K] in
/-- The periods of the lists met in the choice: a list odd about `0` whose periods are the
multiples of `h`, vanishing on `[-w, -1]` with `h ≤ w`, vanishes. -/
private theorem avg_zero {h : ℕ} (h0 : 0 < h) {F : ZMod k → K}
    (per : Function.Periodic F (h : ZMod k)) {w : ℤ} (hw : (h : ℤ) ≤ w)
    (blank : Blank F (-w) (-1)) : F = 0 :=
  eq_zero_of_blank h0 per (a := -w) (by omega) blank

/-- **A failure after the earlier date.**  If `σ > 0` the average vanishes: the earlier layer is
on both `k`-axes and the reading is exchanged. -/
theorem exchange_of_pos (F C : ZMod k → K) (σ w : ℤ) (hF : ∀ x, F (-x) = -F x)
    (hC : ∀ x, C (-(σ : ZMod k) - x) = -C x)
    (cyc : ∀ i j l : ZMod k, i + j + l = -(σ : ZMod k) →
      F i * (C j + C l) + F j * (C l + C i) + F l * (C i + C j) = 0)
    (Cper : ∀ p, Function.Periodic C p → p = 0) (σ0 : 0 < σ) (σw : σ ≤ w)
    (Fblank : Blank F (-w) (-1)) : F = 0 := by
  by_contra F0
  obtain ⟨h, h1, -, hk, hq, per, -⟩ := cyclic_separation F C 0 (-(σ : ZMod k))
    (fun x => by rw [zero_sub]; exact hF x) hC F0
    (fun i j l s => cyc i j l (by rwa [zero_add] at s)) Cper
  have hσ : (h : ℤ) ∣ σ := (dvd_intCast_iff hk σ).1 (by rwa [dvd_neg] at hq)
  have := Int.le_of_dvd σ0 hσ
  exact F0 (avg_zero (by omega) ((per _).2 dvd_rfl) (by omega) Fblank)

omit [CharZero K] in
/-- After the exchange the reach `N - T = w - σ` of the new list is less than its period. -/
theorem reach_lt_of_pos (C : ZMod k → K) (σ w : ℤ) (C0 : C ≠ 0)
    (blank : Blank C (-w) (-σ - 1)) : w - σ < k := by
  by_contra h
  exact C0 (eq_zero_of_blank (NeZero.pos k) (periodic_self C) (a := -w) (by omega) blank)

/-- If `k ∣ σ` then `k ≥ 2 (N - T) + 3`, by skewness and `eq:excess-blank`. -/
theorem two_reach_le_of_dvd (C : ZMod k → K) (σ w : ℤ) (hd : (k : ℤ) ∣ σ) (σw : σ ≤ w)
    (hC : ∀ x, C (-(σ : ZMod k) - x) = -C x) (C0 : C ≠ 0)
    (blank : Blank C (-w) (-σ - 1)) : 2 * (w - σ) + 3 ≤ k := by
  have sz : (σ : ZMod k) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd σ k).2 hd
  have odd : ∀ x, C (((0 : ℤ) : ZMod k) - x) = -C x := fun x => by
    rw [Int.cast_zero, ← hC x, sz, neg_zero]
  have left : ∀ x : ℤ, -(w - σ) ≤ x → x ≤ -1 → C x = 0 := fun x x0 x1 => by
    have := blank (x - σ) (by omega) (by omega)
    rwa [Int.cast_sub, sz, sub_zero] at this
  have mid : Blank C (-(w - σ)) (w - σ) := by
    intro x x0 x1
    rcases lt_trichotomy x 0 with h | h | h
    · exact left x x0 (by omega)
    · subst h
      exact odd_self odd (by simp)
    · have := odd ((-x : ℤ) : ZMod k)
      rw [left (-x) (by omega) (by omega), neg_zero] at this
      rw [← this]
      congr 1
      push_cast
      ring
  have := period_ge_of_blank (c := 0) (NeZero.pos k) (periodic_self C) (by ring) (by omega) odd
    mid C0
  omega

/-- **`eq:exchanged-blank`.**  At `σ = -γ ≤ 0` the two translated blanks of `eq:excess-blank`
are joined, and the two distinct opposite levels give `k ≥ γ + 2 w + 3`. -/
theorem exchanged_blank (C : ZMod k → K) (γ w : ℤ) (_γ0 : 0 ≤ γ) (w0 : 0 ≤ w)
    (hC : ∀ x, C ((γ : ZMod k) - x) = -C x) (C0 : C ≠ 0)
    (left : Blank C (-w) (γ - 1)) (right : Blank C 1 (w + γ)) :
    Blank C (-w) (γ + w) ∧ γ + 2 * w + 3 ≤ k := by
  have full : Blank C (-w) (γ + w) := by
    intro x x0 x1
    by_cases h1 : x ≤ γ - 1
    · exact left x x0 h1
    by_cases h2 : 1 ≤ x
    · exact right x h2 (by omega)
    · have x2 : x = 0 := by omega
      have γ2 : γ = 0 := by omega
      subst x2 γ2
      exact odd_self hC (by simp)
  refine ⟨full, ?_⟩
  have := period_ge_of_blank (c := γ) (NeZero.pos k) (periodic_self C) (by ring) (by omega) hC
    full C0
  omega

/-- **A nonzero average at `σ = -γ ≤ 0`.**  There is a proper nonunit divisor `h` of `k` and `γ`
which is the least period of the average `F`; off its multiples `C` has the step `h`; and
`h ≥ 2 w + 3`.  If `γ > 0` the blank of `C` makes `C` vanish off the multiples of `h`, so the
whole new layer is on both `h`-axes and the test restarts on the same reading.

**Differs from the paper's route.**  At `γ = 0` the paper compares the two support minima and
applies `lem:lowest`; here the separation lemma with the roles exchanged covers `γ = 0` too, and
gives the proper divisor and the step of `C` off it.  The choice made after that at `γ = 0` is not
part of this statement. -/
theorem restart_of_nonpos (F C : ZMod k → K) (γ w : ℤ) (_γ0 : 0 ≤ γ) (w0 : 0 ≤ w)
    (hF : ∀ x, F (-x) = -F x) (hC : ∀ x, C ((γ : ZMod k) - x) = -C x)
    (cyc : ∀ i j l : ZMod k, i + j + l = (γ : ZMod k) →
      F i * (C j + C l) + F j * (C l + C i) + F l * (C i + C j) = 0)
    (Cper : ∀ p, Function.Periodic C p → p = 0) (F0 : F ≠ 0) (Fblank : Blank F (-w) (-1)) :
    ∃ h : ℕ, 1 < h ∧ h < k ∧ h ∣ k ∧ (h : ℤ) ∣ γ ∧
      (∀ p, Function.Periodic F p ↔ (h : ZMod k) ∣ p) ∧
      (∀ x, ¬(h : ZMod k) ∣ x → C (x + h) = C x) ∧
      2 * w + 3 ≤ h ∧
      (0 < γ → Blank C 1 (w + γ) → ∀ x, ¬(h : ZMod k) ∣ x → C x = 0) := by
  obtain ⟨h, h1, hlt, hk, hq, per, avg⟩ := cyclic_separation F C 0 (γ : ZMod k)
    (fun x => by rw [zero_sub]; exact hF x) hC F0
    (fun i j l s => cyc i j l (by rwa [zero_add] at s)) Cper
  have h0 : 0 < h := by omega
  have : NeZero h := ⟨h0.ne'⟩
  have hγ : (h : ℤ) ∣ γ := (dvd_intCast_iff hk γ).1 hq
  have m0 : ((k / h : ℕ) : K) ≠ 0 :=
    Nat.cast_ne_zero.2 (Nat.div_pos (Nat.le_of_dvd (NeZero.pos k) hk) h0).ne'
  have step : ∀ x, ¬(h : ZMod k) ∣ x → C (x + h) = C x := by
    intro x hx
    have hx' : ¬(h : ZMod k) ∣ x + h := fun c => hx ((dvd_add_left dvd_rfl).1 c)
    refine mul_left_cancel₀ m0 ?_
    rw [avg _ hx', avg _ hx]
    exact liftSum_periodic hk C x
  have Fper : Function.Periodic F (h : ZMod k) := (per _).2 dvd_rfl
  have odd : ∀ x, F (((0 : ℤ) : ZMod k) - x) = -F x := fun x => by
    rw [Int.cast_zero, zero_sub]
    exact hF x
  have Ffull : Blank F (-w) w := by
    intro x x0 x1
    rcases lt_trichotomy x 0 with s | s | s
    · exact Fblank x x0 (by omega)
    · subst s
      exact odd_self odd (by simp)
    · have := hF ((-x : ℤ) : ZMod k)
      rw [Fblank (-x) (by omega) (by omega), neg_zero] at this
      rw [← this]
      congr 1
      push_cast
      ring
  have reach := period_ge_of_blank (c := 0) h0 Fper (by ring) (by omega) odd Ffull F0
  refine ⟨h, h1, hlt, hk, hγ, per, step, by omega, fun γpos Cblank => ?_⟩
  have := Int.le_of_dvd γpos hγ
  exact eq_zero_off_of_blank h0 step (a := 1) (b := w + γ) (by omega) Cblank

end SkewExistenceAyb.Changes
