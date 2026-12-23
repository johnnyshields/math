/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.HeadEndWords

/-!
# The boundary offsets of a legal mark are monotone

For a legal nonempty marked inner, `dLo` is nondecreasing and `dHi` nonincreasing on the marked
diagonals `[0, w - 1]`.  In each attachment case the offsets take values in `{-1, 0, 1}` with a
fixed sign (`sides_a` to `sides_d`, `thin_lower`, `thin_upper`), and the tails are the final
segment `a ≥ s` and the initial segment `a < t`, so each offset is a step function in the
direction claimed.

Equivalently, `X_E(p + r) ≥ X_E(r)` and `Y_E(p + r) ≤ Y_E(r)` for `1 ≤ r ≤ w - 1`.

Sorry-free.
-/

namespace SkewRestorationBash

open SkewGluing SkewGluing.MarkedInner

/-- **Monotone offsets of a legal mark.** -/
theorem offsets_monotone {ω : MarkedInner} (hω : ω.IsLegalNonempty) {s t : ℤ}
    (hph : ω.IsPhases s t) {a b : ℤ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ ω.widthZ - 1) :
    ω.dLo a ≤ ω.dLo b ∧ ω.dHi b ≤ ω.dHi a := by
  obtain ⟨-, -, -, -, hL, hU⟩ := hph
  have hb0 : 0 ≤ b := by omega
  have ha1 : a ≤ ω.widthZ - 1 := by omega
  have tl1 := hω.thin_lower a ha ha1
  have tl2 := hω.thin_lower b hb0 hb
  have tu1 := hω.thin_upper ha ha1
  have tu2 := hω.thin_upper hb0 hb
  have La := hL a ha ha1
  have Lb := hL b hb0 hb
  have Ua := hU a ha ha1
  have Ub := hU b hb0 hb
  unfold TailLower at La Lb
  unfold TailUpper at Ua Ub
  cases hc : ω.case
  · have s1 := hω.sides_a hc ha ha1
    have s2 := hω.sides_a hc hb0 hb
    constructor <;> omega
  · have s1 := hω.sides_b hc ha ha1
    have s2 := hω.sides_b hc hb0 hb
    constructor <;> omega
  · have s1 := hω.sides_c hc ha ha1
    have s2 := hω.sides_c hc hb0 hb
    constructor <;> omega
  · have s1 := hω.sides_d hc ha ha1
    have s2 := hω.sides_d hc hb0 hb
    constructor <;> omega

end SkewRestorationBash
