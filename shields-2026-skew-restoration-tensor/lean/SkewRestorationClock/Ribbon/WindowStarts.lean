/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Ribbon/WindowStarts.lean (private-count and pole-threshold route for the ribbon private words)
import SkewRestorationClock.Ribbon.WindowShift
import SkewRestorationClock.Ribbon.PoleStarts

/-!
# Blocks of a color in a cut window are its starts

Formalizes `shields-2026-skew-restoration-clock.tex`, «Ribbon outers and stationary private
intervals» (`sec:ribbon-outer`, `lem:private-count`): the number of blocks of the color `s` meeting a
cut window (`winColorBlocks`, the quantity common to source and mate by `window_color_count_common`)
is the number of starts of the color `s` in the window (`card_winColorBlocks_eq`).

Sorry-free.
-/

namespace SkewRestorationClock.Ribbon

open SkewGluing SkewRestorationClock.Operators

variable {m : ℕ} {C I : Finset (Fin (m + 1))}

open Classical in
theorem card_winColorBlocks_eq (e : C ≃ I) {a ℓ : ℕ}
    (hb1 : ∀ c : C, ((c : Fin (m + 1)) : ℕ) < a → ((e c : Fin (m + 1)) : ℕ) < a)
    (s : Lambda) :
    (winColorBlocks e s a ℓ).card =
      ((startsColor e s).filter fun x => a ≤ x ∧ x < a + ℓ).card := by
  let f : ℕ → ℕ := fun x => if h : ∃ c : C, ((c : Fin (m + 1)) : ℕ) = x then
    compIdx e (Classical.choose h) else 0
  have hf : ∀ c : C, f ((c : Fin (m + 1)) : ℕ) = compIdx e c := by
    intro c
    have h : ∃ c' : C, ((c' : Fin (m + 1)) : ℕ) = ((c : Fin (m + 1)) : ℕ) := ⟨c, rfl⟩
    simp only [f, h, dite_true]
    have := Classical.choose_spec h
    have : Classical.choose h = c := Subtype.ext (Fin.ext this)
    rw [this]
  have hinj : Set.InjOn f ↑((startsColor e s).filter fun x => a ≤ x ∧ x < a + ℓ) := by
    intro x hx y hy hxy
    simp only [Finset.coe_filter, Set.mem_ofPred_eq, mem_startsColor] at hx hy
    obtain ⟨⟨cx, ⟨hsx, -⟩, rfl⟩, -⟩ := hx
    obtain ⟨⟨cy, ⟨hsy, -⟩, rfl⟩, -⟩ := hy
    rw [hf, hf] at hxy
    have h1 := (isStart_iff_min cx).mp hsx cy hxy.symm
    have h2 := (isStart_iff_min cy).mp hsy cx hxy
    exact congrArg (fun c : C => ((c : Fin (m + 1)) : ℕ)) (le_antisymm h1 h2)
  rw [← Finset.card_image_of_injOn hinj]
  congr 1
  ext k
  simp only [winColorBlocks, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and,
    mem_startsColor]
  constructor
  · rintro ⟨⟨c, ⟨hc1, hc2⟩, rfl⟩, hass⟩
    -- the least column of the block of `c`
    obtain ⟨t, ht, htmin⟩ := (Finset.univ.filter fun d : C => compIdx e d = compIdx e c).exists_min_image
      (fun d => ((d : Fin (m + 1)) : ℕ)) ⟨c, by simp⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht htmin
    have hmin : ∀ d : C, compIdx e d = compIdx e t → t ≤ d := fun d hd => by
      have := htmin d (by rw [hd, ht])
      exact this
    have hst : IsStart e t := (isStart_iff_min t).mpr hmin
    have hta : a ≤ ((t : Fin (m + 1)) : ℕ) := by
      by_contra hn
      have := compIdx_lt_of_cut (e := e) hb1 (c := t) (c₀ := c) (by omega) hc1
      omega
    have htc := htmin c rfl
    refine ⟨((t : Fin (m + 1)) : ℕ), ⟨⟨t, ⟨hst, by rw [ht]; exact hass⟩, rfl⟩, hta, by omega⟩, ?_⟩
    rw [hf, ht]
  · rintro ⟨x, ⟨⟨c, ⟨hst, hass⟩, rfl⟩, hxa, hxb⟩, rfl⟩
    rw [hf]
    exact ⟨⟨c, ⟨hxa, hxb⟩, rfl⟩, hass⟩

end SkewRestorationClock.Ribbon
