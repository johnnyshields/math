/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Offsets.Growth
import SkewExistenceAyb.Placements.Witness

/-!
# A nonzero instance of the comparison along the growth

`d = 4`, `b = 8`, `M = 16`, `c = 3`, `h = 1`, one growth step, and a nonzero difference at reach
`11`.  The lists and the difference are chosen; they are not those of two diagrams.
-/

namespace SkewExistenceAyb.Offsets

open SkewExistenceAyb SkewExistenceAyb.Columns SkewExistenceAyb.Placements

private theorem h88 : 8 ∣ 8 := dvd_rfl
private theorem h816 : 8 ∣ 16 := by norm_num

/-- `eq:shifted-upper` holds at the `8`-private starts for a difference of reach `11` supported on
the `8`-grid. -/
theorem orderedAt_supported (Δ : ℕ → ZMod 16 → ℚ)
    (supp : ∀ T y, Δ T y ≠ 0 → T = 11 ∧ ZMod.castHom h816 (ZMod 8) y = 0) :
    OrderedAt h88 h816 profile 1 61 Δ := by
  intro T x r _ _ _
  refine Finset.sum_eq_zero fun u _ => ?_
  have hsh : ((shift 1 r : ℤ) : ZMod 16) = (r.val : ZMod 16) := by
    simp [shift]
  have h1 : (profile u (ZMod.castHom h816 (ZMod 8) x + r) - profile u (r + u))
      * Δ (T + u) (x - u) = 0 := by
    by_cases h : Δ (T + u) (x - u) = 0
    · rw [h, mul_zero]
    have h2 := (supp _ _ h).2
    rw [map_sub, map_natCast, sub_eq_zero] at h2
    rw [h2, add_comm (u : ZMod 8), sub_self, zero_mul]
  have h2 : (profile u (ZMod.castHom h816 (ZMod 8) x + T - (1 : ℕ) + u) + profile u (r + u))
      * Δ (T + u) (x + (shift 1 r : ZMod 16)) = 0 := by
    by_cases h : Δ (T + u) (x + (shift 1 r : ZMod 16)) = 0
    · rw [h, mul_zero]
    obtain ⟨h1, h2⟩ := supp _ _ h
    rw [hsh, map_add, map_natCast, ZMod.natCast_zmod_val] at h2
    have hT : (T : ZMod 8) + u = 3 := by
      rw [← Nat.cast_add, h1]
      decide
    have e : ZMod.castHom h816 (ZMod 8) x + T - (1 : ℕ) + u = 2 + u - (r + u) := by
      push_cast at hT ⊢
      linear_combination h2 + hT
    rw [e, profile_reflect, neg_add_cancel, zero_mul]
  rw [h1, h2, add_zero]

/-- **Non-vacuity of `isolated`**: every hypothesis holds, with the growth `4 → 8` and a nonzero
difference. -/
theorem isolated_witness :
    ∃ (hdb : 4 ∣ 8) (hbM : 8 ∣ 16), Lists hdb exampleList profile 3 1 ∧
      ZMod.castHom hbM (ZMod 8) (3 : ZMod 16) = (3 : ℕ) ∧
      OrderedAt (dvd_refl 8) hbM profile 1 61 growthReach ∧
      OrderedAt (dvd_refl 8) hbM profile 1 61 (turned 3 growthReach) ∧
      (∀ i < 8, ∀ w : ZMod 8,
        profile i (((3 : ℕ) : ZMod 8) - (1 : ℕ) + i - w) = -profile i w) ∧
      (∃ Tm, ∀ T, Tm < T → ∀ x, growthReach T x = 0) ∧
      (4 < 8 ∧ ∃ E : ℕ → ZMod 16 → ℚ, ∀ T x,
        growthReach T x = E T (x + (8 : ℕ)) - E T x) ∧
      RestrictedGrowth profile 3 1 4 8 ∧ growthReach 11 0 ≠ 0 := by
  obtain ⟨hdb, hbM, L, -, -, -, -, -, -, -⟩ := witness_compared_hyps
  obtain ⟨hDb, hEb, _, -, -, -, hper, hgrow, hbig, -, hne⟩ := growth_witness
  obtain ⟨-, -, -, -, -, -, -, ⟨E, hE⟩, -⟩ := example_compared_hyps
  refine ⟨hdb, hbM, L, map_natCast (ZMod.castHom h816 (ZMod 8)) 3,
    orderedAt_supported _ (fun _ _ => growthReach_supp),
    orderedAt_supported _ turned_growthReach_supp,
    fun i _ w => ?_, hbig, ⟨by norm_num, fun T x => if T = 11 then E 3 x else 0, fun T x => ?_⟩,
    .step .base hDb hEb hper hgrow, hne⟩
  · rw [show ((3 : ℕ) : ZMod 8) - (1 : ℕ) + i - w = 2 + i - w by push_cast; ring]
    exact profile_reflect i w
  · unfold growthReach
    by_cases hT : T = 11
    · simp only [hT, ite_true]
      exact hE 3 x
    · simp [hT]

end SkewExistenceAyb.Offsets
