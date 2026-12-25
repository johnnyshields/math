/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Clocks.StripRows

/-!
# The period of the whole boundary on two coequal caps

The observation of `subsec:reverse-cap`: two coequal caps of span `M = j d < N` whose inputs agree
through `d - 1`, with boundary list of least period `d` and zero on `[-δ, 0]`, are literal or have
a common direct mark at a multiple of `d`.  It is `lem:cap-period` at `c₀ = 0`, `e = δ`.
-/

namespace SkewExistenceAyb.Depart2

open SkewGluing SkewRestorationClock.Words SkewExistenceAyb SkewExistenceAyb.ClosingColumn
  SkewExistenceAyb.Clocks SkewExistenceAyb.Clocks.StripRows

/-- The auxiliary observation of `subsec:reverse-cap`.  `FirstMarkBelow N` is `thm:first-mark` at
smaller spans; `lead` identifies the derivatives of the proper log rows with the cycle `b`. -/
theorem cap_whole_period {A B : Diagram} (hA : IsConnectedSkew A) (hB : IsConnectedSkew B)
    (co : cellSchur A = cellSchur B) {N d δ j : ℕ} {b : ZMod d → HField}
    (smaller : FirstMarkBelow N) (hj : 2 ≤ j) (hspan : span A = j * d) (hN : span A < N)
    (δd : δ < d) (agree : ∀ i < d, uA hA i = uA hB i) (nonzero : b ≠ 0)
    (odd : ∀ s, b (-(δ : ZMod d) - s) = -b s)
    (least : ∀ l : ℕ, (∀ s, b (s + l) = b s) → d ∣ l)
    (blank : ∀ i : ℕ, i ≤ δ → b (-(i : ZMod d)) = 0)
    (lead : ∀ i, 0 < i → i + δ < span A →
      dh (i + δ).toPNat' (logRow hA (isConnectedSkew_rotate hB) i) = b (i : ZMod d)) :
    IsTranslate A B ∨ ∃ f : ℕ, d ∣ f ∧ 2 ≤ f ∧ f ≤ span A / 2 ∧ CommonTemplate f A B ∧
      LagLt hA (isConnectedSkew_rotate hB) f := by
  refine cap_period_strip hA hB co (e := δ) (r₀ := -(δ : ℤ)) (b := b) hN
    ⟨δd, fun s => ?_, least, fun i _ hi => blank i hi⟩ ⟨smaller, agree, ?_, nonzero, ?_, lead⟩
  · rw [Int.cast_neg, Int.cast_natCast]; exact odd s
  · rw [hspan]; exact Nat.mul_le_mul_right _ hj
  · rw [hspan, sub_neg_eq_add, sub_add_cancel]
    exact_mod_cast dvd_mul_left d j

end SkewExistenceAyb.Depart2
