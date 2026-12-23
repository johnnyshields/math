/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Domino/OrderedAssembly.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Domino.OrderedClassA2
import SkewRestorationClock.Domino.OrderedAvail

/-!
# `lem:ordered-step`: the regimes of the leading system

Formalizes `shields-2026-skew-restoration-clock.tex`, «Individual entries and the smaller pitch»
(`lem:ordered-step`).  The unknown list `c = C_{-T}` of `LeadData` is split by the residue of the
input `y` modulo `q`:

* `y ≡ w`, `T ≢ w` (the one-ended class): `LeadData.classA`.
* `y ≢ w`, `y ≢ T` (the two-private classes): `LeadClassB`.
* `y ≢ w`, `y ≡ T` (the diagonal class, equations at output `0 (mod q)`): `LeadClassC`.

Each of `LeadClassB`, `LeadClassC` is a statement about `LeadData` and is implied by
`LeadRegular`.  `leadRegular_of_classes` assembles `LeadRegular` from them and `LeadData.classA`;
`orderedStep_of_classes` gives `OrderedStep` from `ThmPitch`, `ScalarTermReading` and the two.

Sorry-free; conditional on the named statements.
-/

namespace SkewRestorationClock.Domino

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators PowerSeries Finset Matrix

/-- The two-private classes: given the one-ended class (when `T ≢ w`), `c` repeats at every
`y ≢ w`, `y ≢ T`. -/
def LeadClassB : Prop :=
  ∀ (p q w h T nmax : ℕ) (Θ z bl c : ℤ → LambdaField),
    LeadData LambdaField p q w h T nmax Θ z bl c →
    (¬ ((T : ZMod q) = w) → ∀ y : ℤ, y ≡ (w : ℤ) [ZMOD q] → c (y + q) = c y) →
      ∀ y : ℤ, ¬ y ≡ (w : ℤ) [ZMOD q] → ¬ y ≡ (T : ℤ) [ZMOD q] → c (y + q) = c y

/-- The diagonal class: given the one-ended and the two-private classes, `c` repeats at every
`y ≢ w`, `y ≡ T`. -/
def LeadClassC : Prop :=
  ∀ (p q w h T nmax : ℕ) (Θ z bl c : ℤ → LambdaField),
    LeadData LambdaField p q w h T nmax Θ z bl c →
    (¬ ((T : ZMod q) = w) → ∀ y : ℤ, y ≡ (w : ℤ) [ZMOD q] → c (y + q) = c y) →
    (∀ y : ℤ, ¬ y ≡ (w : ℤ) [ZMOD q] → ¬ y ≡ (T : ℤ) [ZMOD q] → c (y + q) = c y) →
      ∀ y : ℤ, ¬ y ≡ (w : ℤ) [ZMOD q] → y ≡ (T : ℤ) [ZMOD q] → c (y + q) = c y

/-- **`LeadRegular` from the three regimes.** -/
theorem leadRegular_of_classes (hB : LeadClassB) (hC : LeadClassC) : LeadRegular := by
  intro p q w h T nmax Θ z bl c D y hy
  have hA : ¬ ((T : ZMod q) = w) → ∀ y : ℤ, y ≡ (w : ℤ) [ZMOD q] → c (y + q) = c y := by
    intro hTw y' hy'
    exact D.classA hTw y' hy'
  have hBc := hB p q w h T nmax Θ z bl c D hA
  by_cases hyw : y ≡ (w : ℤ) [ZMOD q]
  · have hTw : ¬ ((T : ZMod q) = w) := by
      intro hT
      apply hy
      refine ⟨hyw, ?_⟩
      have h1 := (zmod_cast_eq (q := q) (T : ℤ) (w : ℤ)).mp (by simpa using hT)
      exact hyw.trans h1.symm
    exact hA hTw y hyw
  · by_cases hyT : y ≡ (T : ℤ) [ZMOD q]
    · exact hC p q w h T nmax Θ z bl c D hA hBc y hyw hyT
    · exact hBc y hyw hyT

/-- **`OrderedStep` from `ThmPitch`, the scalar term and the two private regimes.** -/
theorem orderedStep_of_classes (hThm : ThmPitch) (hZero : ScalarTermReading) (hB : LeadClassB)
    (hC : LeadClassC) : OrderedStep :=
  orderedStep_of_pitch hThm (leadRegular_of_classes hB hC) hZero

end SkewRestorationClock.Domino
