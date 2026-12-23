/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.MixedHeadWeight
import SkewRestorationBash.MixedFlagReturn

/-!
# The candidate zero of a live head from its two cap moves

When the mate's heads carry the flags of the mark itself (a live head `(U, Y)`), the cap that
deletes omits a row `a` of `U` and the column zero, and the cap that keeps the rows of the
reflection replaces column zero by a column `u` absent from the reflection.  The candidate zero is
`X' = insert (w - u) (U.erase a)`: its deleting cap is the same cap, its keeping cap is the same
cap, its heights are those of `U` lowered by one on `[w - u, a)`, and `U` is the mark
`insert a (X'.erase (w - u))` of `X'`.  The paired weight identity then gives
`a - (w - u) = s - t`, and `mixed_mark_flags_of_cap_moves` applies to `X'` verbatim.

Sorry-free.
-/

namespace SkewRestorationBash

open SkewRibbonPeriod (height)

private theorem live_weight_deficient {X Y : Finset ℤ} {t : ℤ} (ht : t ∈ X) (hz : 0 ∈ Y) :
    mixedFlagWeight (X.erase t) (Y.erase 0) = mixedFlagWeight X Y - t := by
  have hx := Finset.sum_erase_add X (fun i : ℤ => i) ht
  have hy := Finset.sum_erase_add Y (fun i : ℤ => i) hz
  unfold mixedFlagWeight
  omega

private theorem live_weight_replaced_column {X Y : Finset ℤ} {u : ℤ} (hu : u ∉ Y) (hz : 0 ∈ Y) :
    mixedFlagWeight X (insert u (Y.erase 0)) = mixedFlagWeight X Y - u := by
  have hy := Finset.sum_erase_add Y (fun i : ℤ => i) hz
  unfold mixedFlagWeight
  rw [Finset.sum_insert (fun h => hu (Finset.mem_of_mem_erase h))]
  omega

private theorem live_height_before_deficient {X Y : Finset ℤ} {t k : ℤ} (hz : 0 ∈ Y)
    (hk : 0 ≤ k) (hkt : k < t) :
    height (X.erase t) (Y.erase 0) k = height X Y k - 1 := by
  have hyz : 0 ∈ Y.filter (· ≤ k) := Finset.mem_filter.mpr ⟨hz, hk⟩
  have hxt : t ∉ X.filter (· ≤ k) := fun h => (not_le_of_gt hkt) (Finset.mem_filter.mp h).2
  have hyPos := Finset.card_pos.mpr ⟨0, hyz⟩
  unfold height
  rw [Finset.filter_erase, Finset.filter_erase, Finset.erase_eq_of_notMem hxt,
    Finset.card_erase_of_mem hyz]
  omega

/-- **The candidate zero of a live head.**  `U, Y` are the flags of the live head, `L, I` the cap
that deletes (omitting the row `a` and column zero), `R, C` the cap that keeps the rows of the
reflection.  Then `X' = insert (w - u) (U.erase a)` is a deleting head with the same caps, the
paired weight identity gives `a - (w - u) = s - t`, and `U` is its mark. -/
theorem mixed_live_candidate {U Y L I R C : Finset ℤ} {w t s : ℤ} (hsource : t < s)
    (hsq : U.card = Y.card)
    (hx : ∀ i ∈ U, 0 ≤ i ∧ i ≤ w) (hb : ∀ i ∈ C, 0 ≤ i ∧ i ≤ w)
    (hdel : MixedCapDeletes U Y L I)
    (hkeep : MixedCapKeepsRows (mixedReflectFlags w Y) (mixedReflectFlags w U) R C)
    (hZ : ∀ k, 0 ≤ height U Y k) (hL : ∀ k, 0 ≤ height L I k)
    (hweight : mixedFlagWeight L I + mixedFlagWeight R C =
      mixedFlagWeight U Y + mixedFlagWeight (mixedReflectFlags w Y) (mixedReflectFlags w U) -
        (s - t) - w) :
    ∃ a t' : ℤ, a ∈ U ∧ t' ∉ U ∧ L = U.erase a ∧ I = Y.erase 0 ∧
      0 ≤ t' ∧ t' < a ∧ a ≤ w ∧ a - t' = s - t ∧
      MixedCapDeletes (insert t' (U.erase a)) Y L I ∧
      MixedCapKeepsRows (mixedReflectFlags w Y) (mixedReflectFlags w (insert t' (U.erase a))) R C ∧
      (insert t' (U.erase a)).card = Y.card ∧
      (∀ i ∈ insert t' (U.erase a), 0 ≤ i ∧ i ≤ w) ∧
      (∀ k, 0 ≤ height (insert t' (U.erase a)) Y k) ∧
      (insert t' (U.erase a)).erase t' = U.erase a ∧
      insert a ((insert t' (U.erase a)).erase t') = U ∧
      mixedFlagWeight L I + mixedFlagWeight R C =
        mixedFlagWeight (insert t' (U.erase a)) Y +
          mixedFlagWeight (mixedReflectFlags w Y)
            (mixedReflectFlags w (insert t' (U.erase a))) + (s - t - w) := by
  classical
  obtain ⟨a, ha, hl⟩ := hdel.row_erased
  have hI := hdel.cols_eq
  have hr := hkeep.rows_eq
  have haw : 0 ≤ a ∧ a ≤ w := hx a ha
  obtain ⟨u, hu0, huw, hcontact⟩ : ∃ u : ℤ, 0 ≤ u ∧ u ≤ w ∧
      ((u = 0 ∧ 0 ∉ mixedReflectFlags w U ∧ C = mixedReflectFlags w U) ∨
       (0 < u ∧ 0 ∈ mixedReflectFlags w U ∧ u ∉ mixedReflectFlags w U ∧
         C = insert u ((mixedReflectFlags w U).erase 0))) := by
    rcases hkeep.cols_eq with ⟨hz, he⟩ | ⟨hz, u, hu, hpos, hn, he⟩
    · exact ⟨0, le_rfl, by
        have := hx a ha
        omega, Or.inl ⟨rfl, hz, he⟩⟩
    · exact ⟨u, hpos.le, (hb u hu).2, Or.inr ⟨hpos, hz, hn, he⟩⟩
  have hu0w : 0 ≤ w := by omega
  set t' : ℤ := w - u with ht'def
  have ht'U : t' ∉ U := by
    rcases hcontact with ⟨hu, hz, _⟩ | ⟨_, _, hu, _⟩
    · intro h
      exact hz (mem_mixedReflectFlags.mpr (by simpa [t', hu] using h))
    · intro h
      exact hu (mem_mixedReflectFlags.mpr (by simpa [t'] using h))
  have ht'range : 0 ≤ t' ∧ t' ≤ w := by omega
  have hat' : a ≠ t' := fun e => ht'U (e ▸ ha)
  have hnot : t' ∉ U.erase a := fun h => ht'U (Finset.mem_of_mem_erase h)
  have hcard : (insert t' (U.erase a)).card = U.card := by
    rw [Finset.card_insert_of_notMem hnot, Finset.card_erase_of_mem ha]
    have := Finset.card_pos.mpr ⟨a, ha⟩
    omega
  have hLw : mixedFlagWeight L I = mixedFlagWeight U Y - a := by
    rw [hl, hI, live_weight_deficient ha hdel.zero_mem]
  have hRw : mixedFlagWeight R C =
      mixedFlagWeight (mixedReflectFlags w Y) (mixedReflectFlags w U) - u := by
    rcases hcontact with ⟨hu, _, he⟩ | ⟨_, hz, hn, he⟩
    · rw [hu, hr, he, sub_zero]
    · rw [hr, he, live_weight_replaced_column hn hz]
  have hrefU := mixedFlagWeight_reflect hsq w
  have had : a - t' = s - t := by
    have := hweight
    rw [hLw, hRw, hrefU] at this
    omega
  have hta : t' < a := by omega
  have hXw : mixedFlagWeight (insert t' (U.erase a)) Y = mixedFlagWeight U Y - a + t' := by
    have h1 := Finset.sum_erase_add U (fun i : ℤ => i) ha
    unfold mixedFlagWeight
    rw [Finset.sum_insert hnot]
    omega
  have hsq' : (insert t' (U.erase a)).card = Y.card := hcard.trans hsq
  have hrefX := mixedFlagWeight_reflect hsq' w
  have hA : a ∉ insert t' (U.erase a) := by
    intro h
    rcases Finset.mem_insert.mp h with h | h
    · exact hat' h
    · exact (Finset.notMem_erase a U) h
  have herase : (insert t' (U.erase a)).erase t' = U.erase a := Finset.erase_insert hnot
  have hback : insert a ((insert t' (U.erase a)).erase t') = U := by
    rw [herase]; exact Finset.insert_erase ha
  have hbounds : ∀ i ∈ insert t' (U.erase a), 0 ≤ i ∧ i ≤ w := by
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl | hi
    · exact ht'range
    · exact hx i (Finset.mem_of_mem_erase hi)
  -- heights
  have hcharge := mixed_contact_charge (X := insert t' (U.erase a)) (Y := Y) (w := w) (t := t)
    (s := s) (t' := t') (s' := a) hsq' (Finset.mem_insert_self _ _) hA hbounds haw.2 hsource
    (by omega)
  have hhU : ∀ k, height U Y k =
      height (insert t' (U.erase a)) Y k + (if t' ≤ k ∧ k < a then 1 else 0) := by
    intro k
    have := hcharge.2.2.2.2 k
    rw [herase, Finset.insert_erase ha] at this
    exact this
  have hZ' : ∀ k, 0 ≤ height (insert t' (U.erase a)) Y k := by
    intro k
    have h1 := hhU k
    by_cases hk : t' ≤ k ∧ k < a
    · have h2 := hL k
      rw [hl, hI, live_height_before_deficient hdel.zero_mem (by omega) hk.2] at h2
      rw [ite_eq_left hk] at h1
      omega
    · rw [ite_eq_right hk] at h1
      have := hZ k
      omega
  refine ⟨a, t', ha, ht'U, hl, hI, ht'range.1, hta, haw.2, had,
    ⟨hdel.zero_mem, hI, ⟨t', Finset.mem_insert_self _ _, by rw [hl, herase]⟩⟩, ?_, hsq', hbounds,
    hZ', herase, hback, ?_⟩
  · refine ⟨hr, ?_⟩
    have hrefl : ∀ r : ℤ, r ∈ mixedReflectFlags w (insert t' (U.erase a)) ↔
        (w - r = t' ∨ (w - r ≠ a ∧ w - r ∈ U)) := by
      intro r
      simp only [mem_mixedReflectFlags, Finset.mem_insert, Finset.mem_erase]
    have hreflU : ∀ r : ℤ, r ∈ mixedReflectFlags w U ↔ w - r ∈ U := fun r => by
      simp only [mem_mixedReflectFlags]
    rcases hcontact with ⟨hu, hz, he⟩ | ⟨hpos, hz, hn, he⟩
    · -- u = 0: t' = w, w ∉ U
      have htw : t' = w := by omega
      have hwU : w ∉ U := by
        intro h; apply hz; rw [hreflU]; simpa using h
      have haw' : a < w := by
        rcases lt_or_eq_of_le haw.2 with h | h
        · exact h
        · exact absurd (h ▸ ha) hwU
      right
      refine ⟨?_, w - a, ?_, by omega, ?_, ?_⟩
      · rw [hrefl]; left; omega
      · rw [he, hreflU]; simpa using ha
      · rw [hrefl]; intro h; rcases h with h | h
        · omega
        · exact h.1 (by omega)
      · ext r
        rw [he, Finset.mem_insert, Finset.mem_erase, hrefl, hreflU]
        by_cases h1 : r = w - a
        · simp only [h1, true_or, iff_true]; simpa using ha
        · by_cases h2 : r = 0
          · subst h2
            refine iff_of_false (by simpa using hwU) ?_
            rintro (h | ⟨h, -⟩)
            · omega
            · exact h rfl
          · simp only [h1, false_or, ne_eq, h2, not_false_eq_true, true_and]
            constructor
            · intro h
              right
              refine ⟨fun e => h1 (by omega), h⟩
            · rintro (h | ⟨-, h⟩)
              · omega
              · exact h
    · by_cases haW : a = w
      · -- the deleted row is the top row
        left
        have hw0 : w ∈ U := by
          have := hz; rw [hreflU] at this; simpa using this
        have hut : 0 < u := hpos
        refine ⟨?_, ?_⟩
        · rw [hrefl]; rintro (h | ⟨h, -⟩)
          · omega
          · exact h (by omega)
        · ext r
          rw [he, Finset.mem_insert, Finset.mem_erase, hrefl, hreflU]
          by_cases h1 : r = u
          · rw [h1]
            exact iff_of_true (Or.inl rfl) (Or.inl (by omega))
          · by_cases h2 : r = 0
            · subst h2
              simp only [ne_eq, not_true_eq_false, false_and, or_false]
              constructor
              · intro h; omega
              · rintro (h | ⟨h, -⟩)
                · omega
                · exact absurd (by omega) h
            · simp only [h1, false_or, ne_eq, h2, not_false_eq_true, true_and]
              constructor
              · intro h
                right
                exact ⟨fun e => h2 (by omega), h⟩
              · rintro (h | ⟨-, h⟩)
                · omega
                · exact h
      · right
        have hw0 : w ∈ U := by
          have := hz; rw [hreflU] at this; simpa using this
        have haw' : a < w := lt_of_le_of_ne haw.2 haW
        refine ⟨?_, w - a, ?_, by omega, ?_, ?_⟩
        · rw [hrefl]; right; refine ⟨by omega, by simpa using hw0⟩
        · rw [he, Finset.mem_insert, Finset.mem_erase, hreflU]
          right; refine ⟨by omega, by simpa using ha⟩
        · rw [hrefl]; intro h; rcases h with h | h
          · omega
          · exact h.1 (by omega)
        · ext r
          rw [he, Finset.mem_insert, Finset.mem_erase, Finset.mem_insert, Finset.mem_erase,
            hrefl, hreflU]
          constructor
          · rintro (h | ⟨h0, h⟩)
            · right; exact ⟨by omega, Or.inl (by omega)⟩
            · by_cases h1 : r = w - a
              · left; exact h1
              · right; exact ⟨h0, Or.inr ⟨fun e => h1 (by omega), h⟩⟩
          · rintro (h | ⟨h0, h | ⟨h1, h⟩⟩)
            · right
              refine ⟨by omega, ?_⟩
              rw [show w - r = a by omega]; exact ha
            · left; omega
            · right; exact ⟨h0, h⟩

  · rw [hLw, hRw, hXw, hrefX, hXw]
    omega

end SkewRestorationBash
