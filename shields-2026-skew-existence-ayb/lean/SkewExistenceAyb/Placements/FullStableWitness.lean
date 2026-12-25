/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Placements.FullStable
import SkewExistenceAyb.Placements.FullWitness

/-!
# An instance of `read_stable`

The lists of `FullWitness` on starts in `ℤ/20`, with a nonzero difference of two contacts.
-/

namespace SkewExistenceAyb.Placements

open SkewExistenceAyb SkewExistenceAyb.Columns

private theorem h510' : 5 ∣ 10 := by norm_num
private theorem h1020 : 10 ∣ 20 := by norm_num

/-- The contact `1` at reach `10` and start `a`. -/
def spike (a : ZMod 20) (T : ℕ) (x : ZMod 20) : ℚ := if T = 10 ∧ x = a then 1 else 0

theorem spike_supp {a : ZMod 20} {T : ℕ} {x : ZMod 20} (h : spike a T x ≠ 0) :
    T = 10 ∧ x = a := by
  unfold spike at h
  split_ifs at h with h1
  · exact h1
  · exact absurd rfl h

/-- The difference of the contacts at starts `0` and `10`. -/
def spikeDiff (T : ℕ) (x : ZMod 20) : ℚ := spike 0 T x - spike 10 T x

theorem spikeDiff_supp {T : ℕ} {x : ZMod 20} (h : spikeDiff T x ≠ 0) :
    T = 10 ∧ ZMod.castHom h1020 (ZMod 10) x = 0 := by
  by_cases h0 : spike 0 T x = 0
  · have h1 : spike 10 T x ≠ 0 := fun c => h (by rw [spikeDiff, h0, c, sub_zero])
    obtain ⟨a, b⟩ := spike_supp h1
    exact ⟨a, by rw [b, map_ofNat]; decide⟩
  · obtain ⟨a, b⟩ := spike_supp h0
    exact ⟨a, by rw [b, map_zero]⟩

private theorem coeff_zero (u : ℕ) (w r : ZMod 10) (h : w = u) :
    fullList u (w + r) - fullList u (r + u) = 0 := by
  rw [h, add_comm (u : ZMod 10), sub_self]

theorem spike_contact (a : ZMod 20) (ha : ZMod.castHom h1020 (ZMod 10) a = 0) :
    Contact h1020 fullList 4 (spike a) := by
  intro T x r _ _ _ _ _
  refine Finset.sum_eq_zero fun u _ => ?_
  by_cases h : spike a (T + u) (x - u) = 0
  · rw [h, mul_zero]
  have e := congrArg (ZMod.castHom h1020 (ZMod 10)) (spike_supp h).2
  rw [map_sub, map_natCast, ha, sub_eq_zero] at e
  rw [coeff_zero u _ r e, zero_mul]

theorem transfer_of_supp (D : ℕ → ZMod 20 → ℚ)
    (supp : ∀ T x, D T x ≠ 0 → T = 10 ∧ ZMod.castHom h1020 (ZMod 10) x = 0) :
    Transfer h1020 fullList 4 D := by
  intro T x r _ _ hT hr _
  refine Finset.sum_eq_zero fun u _ => ?_
  have e : ZMod.castHom h1020 (ZMod 10) ((step 4 r : ℤ) : ZMod 20) = r := by
    rw [map_intCast]
    unfold step
    push_cast [ZMod.natCast_zmod_val]
    ring
  have z1 : (fullList u (ZMod.castHom h1020 (ZMod 10) x + r) - fullList u (r + u))
      * D (T + u) (x - u) = 0 := by
    by_cases h : D (T + u) (x - u) = 0
    · rw [h, mul_zero]
    have e' := (supp _ _ h).2
    rw [map_sub, map_natCast, sub_eq_zero] at e'
    rw [coeff_zero u _ r e', zero_mul]
  have z2 : D (T + u) (x + ((step 4 r : ℤ) : ZMod 20)) = 0 := by
    by_contra h
    have e' := (supp _ _ h).2
    rw [map_add, e] at e'
    exact hr e'
  rw [z1, z2, mul_zero, add_zero]

theorem turned_spikeDiff :
    turned (0 : ZMod 20) spikeDiff = fun T x => spike 10 T x - spike 10 T (x + 10) := by
  funext T x
  unfold turned spikeDiff spike
  by_cases h : T = 10
  swap
  · simp [h]
  subst h
  simp only [true_and]
  revert x
  decide +kernel

/-- **Non-vacuity of `read_stable`**, with a nonzero difference. -/
theorem read_stable_witness :
    ∃ (δ : ℕ) (hδ : δ ∣ 10), 5 ∣ δ ∧ NextGrid hδ hδ fullList 4 ∧
      (∀ T, 1 ≤ T → T ≤ 10 → AtGrid hδ h1020 spikeDiff T) ∧ spikeDiff 10 0 ≠ 0 := by
  have hD : Transfer h1020 fullList 4 spikeDiff :=
    transfer_of_supp _ fun _ _ => spikeDiff_supp
  have hD' : Transfer h1020 fullList 4 (turned 0 spikeDiff) := by
    refine transfer_of_supp _ fun T x h => ?_
    obtain ⟨a, b⟩ := spikeDiff_supp h
    refine ⟨a, ?_⟩
    subst a
    rw [map_sub, map_sub, map_zero, map_natCast] at b
    have c : ((10 : ℕ) : ZMod 10) = 0 := by decide
    linear_combination -b - c
  have refl : ∀ i < 10, ∀ w : ZMod 10, fullList i ((i : ZMod 10) - (4 : ℕ) - w)
      = -fullList i w := by
    intro i hi w
    match i, hi with
    | 0, _ => exact full_next.refl 0 (by omega) w
    | 1, _ => exact full_next.refl 1 (by omega) w
    | n + 2, _ => simp [fullList]
  obtain ⟨δ, hδ, hd, N, P, -⟩ := read_stable (hgM := h1020) (E := spike 0) (E' := spike 10)
    (κ := 0) (s := 10) (s' := 10) full_leading refl (map_zero _) (by rw [map_ofNat]; decide)
    (by rw [map_ofNat]; decide) hD hD' (spike_contact 0 (map_zero _))
    (spike_contact 10 (by rw [map_ofNat]; decide))
    (fun T x _ => by
      unfold spikeDiff spike
      by_cases h : T = 10
      swap
      · simp [h]
      subst h
      simp only [true_and]
      revert x
      decide +kernel)
    (fun T x _ => by rw [turned_spikeDiff])
    (fun h => by omega) (fun h => by omega)
  exact ⟨δ, hδ, hd, N, P, by
    unfold spikeDiff spike
    rw [ite_eq_left ⟨rfl, rfl⟩, ite_eq_right (by decide), sub_zero]
    exact one_ne_zero⟩

end SkewExistenceAyb.Placements
