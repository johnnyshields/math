/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Compensation/Comp2SingleRise.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Compensation.Comp2D2mTemplate

/-!
# One permanent rise is a template

`prop:private-period`: "The sole rise gives excess one.  The template implication gives every signed
period test at `d` ..."  If the union walk of a strip at `d` has no permanent rise in `(0, d)`, its
excess per period is `1` (`rises_window_count`), that is `|A| + |B| = d + 1`: `StripTmpl S d`.

* `tmpl_of_no_second_rise`.

Sorry-free.
-/

namespace SkewRestorationClock.Compensation

open SkewRestorationClock.Domino SkewRestorationClock.Operators SkewGluing PowerSeries Finset

open Classical

theorem tmpl_of_no_second_rise {p : ℕ} (hp : 0 < p) (S : AnyStrip LambdaField p jtSeries) {d : ℕ}
    (hd : 0 < d) (hdp : d ∣ p)
    (hnone : ∀ r, 0 < r → r < d → ¬ IsRise (walkW d (StripMasks S d).1 (StripMasks S d).2) r) :
    StripTmpl S d := by
  set A := (StripMasks S d).1 with hA
  set B := (StripMasks S d).2 with hB
  have hfirst := walkW_first_pos_strip hp S hd (Nat.le_of_dvd hp hdp)
  obtain ⟨hAlt, hBlt⟩ := StripMasks_lt S hd
  have hwin := rises_window_count (walkW_step_le d A B) (walkW_add_period d A B hd)
    (walkW_zero d A B) (walkW_pos_of_first d A B hd hfirst) hd 0
  have h0 : IsRise (walkW d A B) 0 :=
    zero_isRise (walkW_zero d A B) (walkW_pos_of_first d A B hd hfirst)
  have hset : (Finset.range d).filter (fun i => IsRise (walkW d A B) (0 + i)) = {0} := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range, zero_add, Finset.mem_singleton]
    constructor
    · rintro ⟨hi, hr⟩
      by_contra hne
      exact hnone i (Nat.pos_of_ne_zero hne) hi hr
    · rintro rfl
      exact ⟨hd, h0⟩
  rw [hset, Finset.card_singleton] at hwin
  have hWd := hfirst d hd le_rfl
  have hW1 : walkW d A B d = 1 := by omega
  have hcnt : ∀ X : Finset ℕ, (∀ a ∈ X, a < d) →
      ((Finset.range d).filter fun j => j % d ∈ X) = X := by
    intro X hX
    ext j
    simp only [Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨hj, hjX⟩
      rwa [Nat.mod_eq_of_lt hj] at hjX
    · intro hj
      exact ⟨hX j hj, by rwa [Nat.mod_eq_of_lt (hX j hj)]⟩
  rw [walkW_eq, hcnt A hAlt, hcnt B hBlt] at hW1
  rw [StripTmpl_iff, ← hA, ← hB]
  omega

end SkewRestorationClock.Compensation
