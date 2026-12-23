/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Joint/Assemble.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Domino.JointBluePrivate

/-!
# `lem:joint-transfer`: the classes of an entry

Formalizes `shields-2026-skew-restoration-clock.tex`, «Individual entries and the smaller pitch»
(`lem:joint-transfer`): "Otherwise take ... Reflection supplies the opposite one-ended class."

An argument `y` of the tested list `A_{-T}` is one of four kinds modulo `g`: simultaneous
(`y ≡ w` and `y ≡ T`), private at both ends (`y ≢ w`, `y ≢ T`), output-gridded only (`y ≡ T`,
`y ≢ w`), input-gridded only (`y ≡ w`, `y ≢ T`).  The reflection `y ↦ w + T - y` of the tested list
exchanges the last two kinds, and a translation by `d_*` commutes with it.

`period_of_private_classW`: if the list has period `D` (a multiple of `g`) at the private ends,
and at the class `y ≡ w` when `T ≢ w`, and reflects (up to a constant factor `ε`) about `w + T`
modulo `p`, then it has period `D` outside the simultaneous `g`-ends.  When `T ≡ w` the class
hypothesis is vacuous: every non-simultaneous argument is private.

Sorry-free.
-/

namespace SkewRestorationClock.Joint

open SkewRestorationClock.Domino

/-- **The classes of an entry.**  Period at the private ends and at the class `y ≡ w` give period
outside the simultaneous ends, by reflection (the class `y ≡ T` is the reflection of `y ≡ w`). -/
theorem period_of_private_classW {K : Type*} [Mul K] {p g D w : ℕ} {T : ℤ} (A0 : ℤ → K) (ε : K)
    (hgD : (g : ℤ) ∣ D)
    (hrefl : ∀ y z : ℤ, y + z ≡ (w : ℤ) + T [ZMOD p] → A0 y = ε * A0 z)
    (hpriv : ∀ y : ℤ, ¬ y ≡ (w : ℤ) [ZMOD g] → ¬ y ≡ T [ZMOD g] → A0 (y + D) = A0 y)
    (hW : ¬ T ≡ (w : ℤ) [ZMOD g] → ∀ y : ℤ, y ≡ (w : ℤ) [ZMOD g] → A0 (y + D) = A0 y) :
    ∀ y : ℤ, ¬ SimEnd g w T y → A0 (y + D) = A0 y := by
  intro y hy
  by_cases hw : y ≡ (w : ℤ) [ZMOD g]
  · have hyT : ¬ y ≡ T [ZMOD g] := fun h => hy ⟨hw, h⟩
    exact hW (fun h => hyT (hw.trans h.symm)) y hw
  · by_cases hT' : y ≡ T [ZMOD g]
    · have hTw : ¬ T ≡ (w : ℤ) [ZMOD g] := fun h => hw (hT'.trans h)
      set z : ℤ := (w : ℤ) + T - y with hz
      have hzw : z - D ≡ (w : ℤ) [ZMOD g] := by
        refine Int.modEq_iff_dvd.2 ?_
        have h1 : (g : ℤ) ∣ T - y := Int.modEq_iff_dvd.1 hT'
        have h2 : (w : ℤ) - (z - D) = (y - T) + D := by rw [hz]; ring
        rw [h2]
        exact dvd_add (by simpa using dvd_neg.2 h1) hgD
      have hzper := hW hTw (z - D) hzw
      rw [sub_add_cancel] at hzper
      have e1 : y + z ≡ (w : ℤ) + T [ZMOD p] := by
        rw [show y + z = (w : ℤ) + T by rw [hz]; ring]
      have e2 : (y + D) + (z - D) ≡ (w : ℤ) + T [ZMOD p] := by
        rw [show (y + D) + (z - D) = (w : ℤ) + T by rw [hz]; ring]
      rw [hrefl _ _ e1, hrefl _ _ e2, hzper]
    · exact hpriv y hw hT'

end SkewRestorationClock.Joint
