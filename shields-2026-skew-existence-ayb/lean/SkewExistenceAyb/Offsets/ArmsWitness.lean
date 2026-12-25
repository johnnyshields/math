/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Offsets.Arms
import SkewExistenceAyb.Placements.Witness

/-!
# A nonzero instance of `placementArms`

The abstract domain `witnessBoard` of span `59`, read at the two starts `16` and `24`, reach `3`,
with a nonzero profile and a nonzero difference.  The domain is not that of two diagrams.
-/

namespace SkewExistenceAyb.Offsets

open SkewExistenceAyb SkewExistenceAyb.Columns SkewExistenceAyb.Placements

private theorem h816 : 8 ∣ 16 := by norm_num

/-- **Non-vacuity of `placementArms`.** -/
theorem placementArms_witness :
    Nonempty (Placement h816 profile 1 61 exampleReach 3 0 1) ∧
      profile 1 0 ≠ 0 ∧ exampleReach 3 0 ≠ 0 := by
  refine ⟨⟨?_⟩, by simp [profile], by simp [exampleReach]⟩
  have hs : shift 1 (1 : ZMod 8) = 1 := by
    simpa using shift_natCast (b := 8) (h := 1) (s := 1) one_pos (by norm_num)
  have zero : ∀ u, 2 ≤ u → ∀ i, 1 ≤ i → i ≤ 58 → witnessBoard.arm u i = 0 :=
    fun u hu i h1 h2 => by rw [witness_arm u h1 h2, profile_high hu]
  have x0 : ZMod.castHom h816 (ZMod 8) (0 : ZMod 16) = 0 := map_zero _
  have start : ∀ i : ℕ, 1 ≤ i → i ≤ 58 → (i : ZMod 8) = 1 → ∀ u < 61,
      witnessBoard.arm u i = profile u (ZMod.castHom h816 (ZMod 8) 0 + 1) := by
    intro i h1 h2 e u _
    rw [witness_arm u h1 h2, e, x0, zero_add]
  have col : ∀ u < 61, witnessBoard.arm u (59 - 2) = -profile u (1 + u) := by
    intro u _
    by_cases hu : u < 2
    · rw [witness_arm u (by omega) (by omega)]
      interval_cases u <;> decide +kernel
    · rw [zero u (by omega) _ (by omega) (by omega), profile_high (by omega), neg_zero]
  have fin : ∀ i : ℕ, 1 ≤ i → i ≤ 58 → (i : ZMod 8) = 0 → ∀ u < 61,
      witnessBoard.arm u i
        = -profile u (ZMod.castHom h816 (ZMod 8) 0 + (3 : ℕ) - (1 : ℕ) + u) := by
    intro i h1 h2 e u _
    rw [witness_arm u h1 h2, e, x0,
      show (0 : ZMod 8) + (3 : ℕ) - (1 : ℕ) + u = 2 + u - 0 by push_cast; ring,
      profile_reflect, neg_neg]
  have first : ∀ u < 61,
      (profile u (ZMod.castHom h816 (ZMod 8) 0 + 1) - profile u (1 + u))
        * (witnessBoard.ent ((16 : ℤ) - u) (19 : ℕ) - witnessBoard.ent ((24 : ℤ) - u) (27 : ℕ)
          - exampleReach (3 + u) (0 - u)) = 0 := by
    intro u _
    by_cases hu : u < 2
    swap
    · rw [profile_high (by omega), profile_high (by omega), sub_self, zero_mul]
    have d := witness_diff (16 - u) (3 + u) (by omega)
    have e : ((16 - u : ℕ) : ZMod 16) = 0 - u := by
      rw [Nat.cast_sub (by omega), show ((16 : ℕ) : ZMod 16) = 0 by decide]
    rw [show (16 : ℤ) - u = ((16 - u : ℕ) : ℤ) by omega,
      show (24 : ℤ) - u = ((16 - u + 8 : ℕ) : ℤ) by omega,
      show (19 : ℕ) = 16 - u + (3 + u) by omega,
      show (27 : ℕ) = 16 - u + (3 + u) + 8 by omega, d, e, sub_self, mul_zero]
  have second : ∀ u < 61,
      (profile u (ZMod.castHom h816 (ZMod 8) 0 + (3 : ℕ) - (1 : ℕ) + u) + profile u (1 + u))
        * (witnessBoard.ent (17 : ℕ) (((19 : ℕ) : ℤ) + shift 1 (1 : ZMod 8) + u)
          - witnessBoard.ent (25 : ℕ) (((27 : ℕ) : ℤ) + shift 1 (1 : ZMod 8) + u)
          - exampleReach (3 + u) (0 + (shift 1 (1 : ZMod 8) : ZMod 16))) = 0 := by
    intro u _
    by_cases hu : u < 2
    swap
    · rw [profile_high (by omega), profile_high (by omega), add_zero, zero_mul]
    have d := witness_diff 17 (3 + u) (by omega)
    rw [hs, show ((19 : ℕ) : ℤ) + 1 + u = ((17 + (3 + u) : ℕ) : ℤ) by push_cast; ring,
      show ((27 : ℕ) : ℤ) + 1 + u = ((17 + (3 + u) + 8 : ℕ) : ℤ) by push_cast; ring,
      show (25 : ℕ) = 17 + 8 from rfl, d,
      show (0 : ZMod 16) + ((1 : ℤ) : ZMod 16) = ((17 : ℕ) : ZMod 16) by decide, sub_self,
      mul_zero]
  have quad : ∀ a b : ℕ, a + b ≤ 58 → quadPart witnessBoard.X a b (59 - 2) = 0 := fun a b h => by
    refine witnessBoard.quadPart_eq_zero ?_
    change a + b + (59 - 2) + 2 * 1 < 2 * 59
    omega
  have derivEq : witnessBoard.deriv 17 (59 - 19) (59 - 2)
      = witnessBoard.deriv 25 (59 - 27) (59 - 2) := by
    have O : ∀ (y : ℤ) (I J : ℕ), (I : ℤ) = y + (2 : ℕ) - (1 : ℕ) → (J : ℤ) = y + (3 : ℕ) →
        I ≤ 59 → J ≤ 59 → witnessBoard.deriv I (59 - J) (59 - 2)
          = ∑ u ∈ Finset.range 61, witnessBoard.arms y 3 2 I J u
            + quadPart witnessBoard.X I (59 - J) (59 - 2) := fun y I J hI hJ h1 h2 =>
      witnessBoard.ordered_arms hI hJ h1 h2 two_pos (show 2 ≤ 59 by omega)
        (show 1 + 59 < 61 by omega)
    rw [O 16 17 19 (by norm_num) (by norm_num) (by omega) (by omega),
      O 24 25 27 (by norm_num) (by norm_num) (by omega) (by omega), quad _ _ (by omega),
      quad _ _ (by omega)]
    congr 1
    refine sub_eq_zero.1 ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_eq_zero fun u hu => ?_
    have hu' := Finset.mem_range.1 hu
    have f := first u hu'
    have s := second u hu'
    have sh : ∀ J : ℕ, (J : ℤ) + (2 : ℕ) - (witnessBoard.e : ℕ) + u
        = J + shift 1 (1 : ZMod 8) + u := fun J => by
      rw [show witnessBoard.e = 1 from rfl, hs]; push_cast; ring
    have e1 : exampleReach (3 + u) (0 - u) * (profile u (ZMod.castHom h816 (ZMod 8) 0 + 1)
        - profile u (1 + u)) = 0 ∧ exampleReach (3 + u)
          (0 + (shift 1 (1 : ZMod 8) : ZMod 16))
        * (profile u (ZMod.castHom h816 (ZMod 8) 0 + (3 : ℕ) - (1 : ℕ) + u)
          + profile u (1 + u)) = 0 := by
      obtain ⟨z1, z2⟩ := example_terms 3 u 1 0 (1 : ZMod 8) Nat.cast_one
      rw [hs]
      rw [Int.cast_one]
      rw [Nat.cast_one] at z2
      exact ⟨by rw [mul_comm]; exact z1, by rw [mul_comm]; exact z2⟩
    simp only [Board.arms, show witnessBoard.l = 59 from rfl, sh,
      start 17 (by omega) (by omega) (by decide) u hu',
      start 25 (by omega) (by omega) (by decide) u hu', col u hu',
      fin (59 - 19) (by omega) (by omega) (by decide) u hu',
      fin (59 - 27) (by omega) (by omega) (by decide) u hu']
    linear_combination f + s + e1.1 + e1.2
  exact placementArms (x₁ := 16) (x₂ := 24) (I₁ := 17) (I₂ := 25) (J₁ := 19) (J₂ := 27) (t := 2)
    witnessBoard witnessBoard rfl rfl (show 1 + 59 < 61 by omega) (show 1 + 59 < 61 by omega)
    (by rw [hs]; norm_num) two_pos (by rw [hs]; norm_num) (by rw [hs]; norm_num) (by norm_num)
    (by norm_num) (show 17 ≤ 59 by omega) (show 25 ≤ 59 by omega) (show 19 ≤ 59 by omega)
    (show 27 ≤ 59 by omega) (show 2 ≤ 59 by omega) (show 2 ≤ 59 by omega) derivEq
    (start 17 (by omega) (by omega) (by decide)) (start 25 (by omega) (by omega) (by decide))
    col col (fin (59 - 19) (by omega) (by omega) (by decide))
    (fin (59 - 27) (by omega) (by omega) (by decide)) (fun u _ => by rw [sub_self, mul_zero])
    (fun u _ => by rw [sub_self, mul_zero]) first second

end SkewExistenceAyb.Offsets
