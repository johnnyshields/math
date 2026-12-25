/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.CyclicPass.Grades
import SkewExistenceAyb.Shifted.BoxProducts

/-!
# The box equation in the form used by the passage

`eq:minimum-products` of `Shifted.minimum_products` is the vanishing of `cycSum` on the carrier
list and the opposite list of the box, and a skew `Y` makes the opposite list reflected.
-/

namespace SkewExistenceAyb.CyclicPass

open SkewExistenceAyb.Shifted

variable {X Y : ℕ → ℕ → HField} {B : ℕ}

/-- **`eq:minimum-products`** as `cycSum = 0`. -/
theorem cycSum_eq_zero (skX : ∀ i j, X i j = -X j i)
    (pol : ∀ a ≤ B, ∀ b ≤ B, ∀ c ≤ B,
      polTerm X Y a b c + polTerm X Y b c a + polTerm X Y c a b = 0)
    (vY : ∀ i j, i + j < B → Y i j = 0) {n i j k : ℕ} (hs : i + j + k + n = B)
    (vi : Admissible X B i) (vj : Admissible X B j) (vk : Admissible X B k) :
    cycSum (carrierList X B) (oppositeList Y B) n i j k = 0 :=
  minimum_products skX pol vY hs vi vj vk

/-- A skew `Y` gives the reflected opposite list `W_z(c) = -W_z(B - c - z)`. -/
theorem reflect_of_skew (skY : ∀ i j, Y i j = -Y j i) : Reflect (oppositeList Y B) B := by
  intro z c h
  unfold oppositeList
  rw [show B - (B - c - z) = c + z by omega, show B - c - z + z = B - c by omega, skY (B - c)]

end SkewExistenceAyb.CyclicPass
