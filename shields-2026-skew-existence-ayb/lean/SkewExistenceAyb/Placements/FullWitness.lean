/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Placements.FullGrowth

/-!
# An instance of the full-diagonal reading

`d = 5`, `H = 4`, `g = M = 10`, `δ = 5`, `δ' = 10`, a nonzero list at grade `1` and a nonzero
difference at reach `g`.  All hypotheses of `base_contact`, `base_private`, `grow_contact` and
`grow_private` hold.
-/

namespace SkewExistenceAyb.Placements

open SkewExistenceAyb SkewExistenceAyb.Columns

private theorem h510 : 5 ∣ 10 := by norm_num

/-- The lists: the leading list at grade `0`, a list at grade `1` which is not `5`-periodic. -/
def fullList (u : ℕ) (r : ZMod 10) : ℚ :=
  if u = 0 then oddList (ZMod.castHom h510 (ZMod 5) r)
  else if u = 1 then (if r = 0 then 1 else if r = 7 then -1 else 0) else 0

/-- The difference `1` at reach `10` and start `0`. -/
def fullDiff (T : ℕ) (x : ZMod 10) : ℚ := if T = 10 ∧ x = 0 then 1 else 0

theorem fullDiff_supp {T : ℕ} {x : ZMod 10} (h : fullDiff T x ≠ 0) : T = 10 ∧ x = 0 := by
  unfold fullDiff at h
  split_ifs at h with h1
  · exact h1
  · exact absurd rfl h

private theorem self_cast (w : ZMod 10) : ZMod.castHom (dvd_refl 10) (ZMod 10) w = w := by
  rw [ZMod.castHom_self, RingHom.id_apply]

theorem full_leading : Leading h510 oddList fullList 4 := by
  refine ⟨by omega, fun r => rfl, ?_, rfl, shiftedLevel_instance.2.1⟩
  unfold oddList
  decide +kernel

private theorem first_zero (T u : ℕ) (x r : ZMod 10) :
    (fullList u (x + r) - fullList u (r + u)) * fullDiff (T + u) (x - u) = 0 := by
  by_cases h : fullDiff (T + u) (x - u) = 0
  · rw [h, mul_zero]
  have e := sub_eq_zero.1 (fullDiff_supp h).2
  rw [e, add_comm (u : ZMod 10), sub_self, zero_mul]

theorem full_contact : Contact (dvd_refl 10) fullList 4 fullDiff := by
  intro T x r _ _ _ _ _
  refine Finset.sum_eq_zero fun u _ => ?_
  rw [self_cast]
  exact first_zero T u x r

theorem full_transfer : Transfer (dvd_refl 10) fullList 4 fullDiff := by
  intro T x r _ _ _ hr _
  refine Finset.sum_eq_zero fun u _ => ?_
  rw [self_cast] at hr ⊢
  rw [first_zero, zero_add]
  have e : ((step 4 r : ℤ) : ZMod 10) = r := by
    unfold step
    push_cast [ZMod.natCast_zmod_val]
    ring
  have z : fullDiff (T + u) (x + ((step 4 r : ℤ) : ZMod 10)) = 0 := by
    by_contra h
    exact hr (e ▸ (fullDiff_supp h).2)
  rw [z, mul_zero]

theorem turned_fullDiff : turned (0 : ZMod 10) fullDiff = fullDiff := by
  funext T x
  unfold turned fullDiff
  refine if_congr (and_congr_right fun h => ?_) rfl rfl
  subst h
  rw [show (0 : ZMod 10) - x - (10 : ℕ) = -x by
    rw [ZMod.natCast_self, sub_zero, zero_sub], neg_eq_zero]

theorem full_next : NextGrid h510 (dvd_refl 10) fullList 4 := by
  refine ⟨by norm_num, by omega, fun i hi w => ?_, fun i _ _ w r hw _ => ?_, fun y hy g => ?_⟩
  · have z : ∀ w : ZMod 10, fullList 0 (((0 : ℕ) : ZMod 10) - (4 : ℕ) - w) = -fullList 0 w := by
      unfold fullList oddList
      decide +kernel
    have o : ∀ w : ZMod 10, fullList 1 (((1 : ℕ) : ZMod 10) - (4 : ℕ) - w) = -fullList 1 w := by
      unfold fullList
      decide +kernel
    match i, hi with
    | 0, _ => exact z w
    | 1, _ => exact o w
    | n + 2, _ => simp [fullList]
  · rw [self_cast] at hw
    rw [hw, add_zero]
  · rw [self_cast]
    have key := g 1 one_pos (by omega) 0 (Or.inr (by omega))
    clear g
    revert key hy
    revert y
    unfold fullList
    decide +kernel

/-- **Non-vacuity**: the hypotheses of the four statements of the reading, with a nonzero
difference and a list which forces the growth. -/
theorem full_witness :
    Leading h510 oddList fullList 4 ∧ Contact (dvd_refl 10) fullList 4 fullDiff ∧
      Transfer (dvd_refl 10) fullList 4 fullDiff ∧
      Transfer (dvd_refl 10) fullList 4 (turned 0 fullDiff) ∧
      ZeroShift h510 (dvd_refl 10) oddList 4 fullDiff ∧ Closed h510 (dvd_refl 10) fullDiff ∧
      NextGrid h510 (dvd_refl 10) fullList 4 ∧ fullDiff 10 0 ≠ 0 ∧ fullList 1 0 ≠ 0 := by
  refine ⟨full_leading, full_contact, full_transfer, ?_, fun h => by omega, ?_, full_next,
    by simp [fullDiff], by simp [fullList]⟩
  · rw [turned_fullDiff]
    exact full_transfer
  · intro T x _ _ _ hx
    by_contra h
    exact hx (by rw [(fullDiff_supp h).2]; simp [res])

end SkewExistenceAyb.Placements
