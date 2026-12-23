/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.SingleBand

/-!
# The candidate terminal boards (`a12terminal:spectrum`)

For a weakly feasible board `T = (I, C)` with `I, C ⊆ {0, …, w-1}` of one size `t`, the terminal
spectrum consists of `T`, the row replacements `D_i(T) = ((I ∖ {i}) ∪ {w}, C)` for `i ∈ I`, and
the additions `A_c(T) = (I ∪ {w}, C ∪ {c})` for `c ∈ {0, …, w} ∖ C`.  Every candidate is weakly
feasible, there are `w + 2` of them, and the pair (rank, weak area) determines each.  Heights are
`PeriodBand.height` (columns minus rows up to a seat).
-/

namespace SkewRestorationBash

open PeriodBand Finset

/-- The row replacement `D_i(T)`. -/
def rowReplace (w : ℕ) (I : Finset ℕ) (i : ℕ) : Finset ℕ := insert w (I.erase i)

/-- The weak area `Σ I − Σ C`. -/
def weakArea (I C : Finset ℕ) : ℤ := (∑ a ∈ I, (a : ℤ)) - ∑ a ∈ C, (a : ℤ)

theorem card_filter_insert_le (S : Finset ℕ) {a : ℕ} (ha : a ∉ S) (x : ℕ) :
    ((insert a S).filter (· ≤ x)).card = (S.filter (· ≤ x)).card + if a ≤ x then 1 else 0 := by
  rw [Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem (by simp [ha])]
  · simp

/-- A row replacement of a feasible board is feasible. -/
theorem height_rowReplace {w : ℕ} {I C : Finset ℕ} (hI : I ⊆ Finset.range w) {i : ℕ}
    (hi : i ∈ I) (x : ℕ) : height I C x ≤ height (rowReplace w I i) C x := by
  have hwI : w ∉ I.erase i := fun h => by
    have := Finset.mem_range.mp (hI (Finset.mem_of_mem_erase h)); omega
  have hiw : i < w := Finset.mem_range.mp (hI hi)
  have e1 := card_filter_insert_le (I.erase i) (a := i) (by simp) x
  have e2 := card_filter_insert_le (I.erase i) hwI x
  rw [Finset.insert_erase hi] at e1
  unfold height rowReplace
  rw [e2, e1]
  by_cases hx : w ≤ x
  · have : i ≤ x := by omega
    simp [hx, this]
  · simp [hx]
    split_ifs <;> omega

/-- Adding row `w` and a column `c ≤ w` to a feasible board keeps it feasible. -/
theorem height_addBoard {w : ℕ} {I C : Finset ℕ} (hI : I ⊆ Finset.range w) {c : ℕ}
    (hc : c ∉ C) (hcw : c ≤ w) (x : ℕ) :
    height I C x ≤ height (insert w I) (insert c C) x := by
  have hwI : w ∉ I := fun h => by
    have := Finset.mem_range.mp (hI h); omega
  have e1 := card_filter_insert_le I hwI x
  have e2 := card_filter_insert_le C hc x
  unfold height
  rw [e1, e2]
  by_cases hx : w ≤ x
  · have : c ≤ x := by omega
    simp [hx, this]
  · simp [hx]
    split_ifs <;> omega

/-- Rank and weak area of the row replacement. -/
theorem rowReplace_card_area {w : ℕ} {I C : Finset ℕ} (hI : I ⊆ Finset.range w) {i : ℕ}
    (hi : i ∈ I) :
    (rowReplace w I i).card = I.card ∧
      weakArea (rowReplace w I i) C = weakArea I C + w - i := by
  have hwI : w ∉ I.erase i := fun h => by
    have := Finset.mem_range.mp (hI (Finset.mem_of_mem_erase h)); omega
  have h1 := Finset.sum_erase_add I (fun a : ℕ => (a : ℤ)) hi
  refine ⟨?_, ?_⟩
  · unfold rowReplace
    rw [Finset.card_insert_of_notMem hwI, Finset.card_erase_of_mem hi]
    have := Finset.card_pos.mpr ⟨i, hi⟩
    omega
  · unfold weakArea rowReplace
    rw [Finset.sum_insert hwI]
    linarith

/-- Rank and weak area of the addition. -/
theorem addBoard_card_area {w : ℕ} {I C : Finset ℕ} (hI : I ⊆ Finset.range w) {c : ℕ}
    (hc : c ∉ C) :
    (insert w I).card = I.card + 1 ∧ (insert c C).card = C.card + 1 ∧
      weakArea (insert w I) (insert c C) = weakArea I C + w - c := by
  have hwI : w ∉ I := fun h => by
    have := Finset.mem_range.mp (hI h); omega
  refine ⟨Finset.card_insert_of_notMem hwI, Finset.card_insert_of_notMem hc, ?_⟩
  unfold weakArea
  rw [Finset.sum_insert hwI, Finset.sum_insert hc]
  ring

/-- The `w + 2` candidate terminal boards. -/
def terminalCandidates (w : ℕ) (I C : Finset ℕ) : Finset (Finset ℕ × Finset ℕ) :=
  insert (I, C) ((I.image fun i => (rowReplace w I i, C)) ∪
    ((Finset.range (w + 1) \ C).image fun c => (insert w I, insert c C)))

theorem rowReplace_injOn {w : ℕ} {I : Finset ℕ} (hI : I ⊆ Finset.range w) :
    Set.InjOn (fun i => rowReplace w I i) (↑I : Set ℕ) := by
  intro i hi j hj h
  have hwi : w ∉ I.erase i := fun hh => by
    have := Finset.mem_range.mp (hI (Finset.mem_of_mem_erase hh)); omega
  have hwj : w ∉ I.erase j := fun hh => by
    have := Finset.mem_range.mp (hI (Finset.mem_of_mem_erase hh)); omega
  have h' : I.erase i = I.erase j := by
    have := congrArg (fun S => S.erase w) h
    simpa [rowReplace, Finset.erase_insert hwi, Finset.erase_insert hwj] using this
  by_contra hne
  have : i ∈ I.erase j := Finset.mem_erase.mpr ⟨hne, hi⟩
  rw [← h'] at this
  simp at this

/-- There are exactly `w + 2` candidates. -/
theorem terminalCandidates_card {w : ℕ} {I C : Finset ℕ} (hI : I ⊆ Finset.range w)
    (hC : C ⊆ Finset.range w) (hcard : I.card = C.card) :
    (terminalCandidates w I C).card = w + 2 := by
  have hwI : w ∉ I := fun h => by
    have := Finset.mem_range.mp (hI h); omega
  have hCle : C.card ≤ w := by
    have := Finset.card_le_card hC
    simpa using this
  have hD : (I.image fun i => (rowReplace w I i, C)).card = I.card := by
    apply Finset.card_image_of_injOn
    intro i hi j hj h
    exact rowReplace_injOn hI hi hj (congrArg Prod.fst h)
  have hAinj : Set.InjOn (fun c => ((insert w I : Finset ℕ), (insert c C : Finset ℕ)))
      (↑(Finset.range (w + 1) \ C) : Set ℕ) := by
    intro c hc c' hc' h
    have hc1 : c ∉ C := (Finset.mem_sdiff.mp hc).2
    have hc2 : c' ∉ C := (Finset.mem_sdiff.mp hc').2
    have h2 : insert c C = insert c' C := congrArg Prod.snd h
    have : c ∈ insert c' C := h2 ▸ Finset.mem_insert_self c C
    rcases Finset.mem_insert.mp this with h3 | h3
    · exact h3
    · exact absurd h3 hc1
  have hA : ((Finset.range (w + 1) \ C).image fun c => (insert w I, insert c C)).card =
      w + 1 - C.card := by
    rw [Finset.card_image_of_injOn hAinj, Finset.card_sdiff_of_subset
      (hC.trans (Finset.range_subset_range.mpr (Nat.le_succ w)))]
    simp
  have hdisj : Disjoint (I.image fun i => (rowReplace w I i, C))
      ((Finset.range (w + 1) \ C).image fun c => (insert w I, insert c C)) := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨c, hc, h⟩ := Finset.mem_image.mp hx'
    have h1 := congrArg (fun q => q.1.card) h
    have h2 := (rowReplace_card_area (C := C) hI hi).1
    have h3 := (addBoard_card_area (C := C) hI (Finset.mem_sdiff.mp hc).2).1
    simp only at h1
    omega
  have hnot : (I, C) ∉ (I.image fun i => (rowReplace w I i, C)) ∪
      ((Finset.range (w + 1) \ C).image fun c => (insert w I, insert c C)) := by
    intro h
    rcases Finset.mem_union.mp h with h | h
    · obtain ⟨i, hi, h⟩ := Finset.mem_image.mp h
      have h1 : rowReplace w I i = I := congrArg Prod.fst h
      have : w ∈ rowReplace w I i := Finset.mem_insert_self w _
      rw [h1] at this
      exact hwI this
    · obtain ⟨c, hc, h⟩ := Finset.mem_image.mp h
      have := congrArg (fun q => q.1.card) h
      have h3 := (addBoard_card_area (C := C) hI (Finset.mem_sdiff.mp hc).2).1
      simp only at this
      omega
  unfold terminalCandidates
  rw [Finset.card_insert_of_notMem hnot, Finset.card_union_of_disjoint hdisj, hD, hA]
  omega

/-- Every candidate is weakly feasible, given a feasible base board. -/
theorem terminalCandidates_feasible {w : ℕ} {I C : Finset ℕ} (hI : I ⊆ Finset.range w)
    (hT : ∀ x, 0 ≤ height I C x) (hcard : I.card = C.card) :
    ∀ B ∈ terminalCandidates w I C, B.1.card = B.2.card ∧ ∀ x, 0 ≤ height B.1 B.2 x := by
  intro B hB
  unfold terminalCandidates at hB
  rcases Finset.mem_insert.mp hB with rfl | hB
  · exact ⟨hcard, hT⟩
  rcases Finset.mem_union.mp hB with hB | hB
  · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hB
    exact ⟨by rw [(rowReplace_card_area (C := C) hI hi).1, hcard],
      fun x => (hT x).trans (height_rowReplace hI hi x)⟩
  · obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hB
    have hc1 := Finset.mem_sdiff.mp hc
    have hcw : c ≤ w := by have := Finset.mem_range.mp hc1.1; omega
    obtain ⟨a1, a2, -⟩ := addBoard_card_area (C := C) hI hc1.2
    exact ⟨by rw [a1, a2, hcard], fun x => (hT x).trans (height_addBoard hI hc1.2 hcw x)⟩

/-- The pair (rank, weak area) determines the candidate. -/
theorem terminalCandidates_determined {w : ℕ} {I C : Finset ℕ} (hI : I ⊆ Finset.range w)
    {B B' : Finset ℕ × Finset ℕ} (hB : B ∈ terminalCandidates w I C)
    (hB' : B' ∈ terminalCandidates w I C) (hr : B.1.card = B'.1.card)
    (ha : weakArea B.1 B.2 = weakArea B'.1 B'.2) : B = B' := by
  have key : ∀ x ∈ terminalCandidates w I C,
      x = (I, C) ∨ (∃ i ∈ I, x = (rowReplace w I i, C)) ∨
        ∃ c, c ∉ C ∧ c ≤ w ∧ x = (insert w I, insert c C) := by
    intro x hx
    unfold terminalCandidates at hx
    rcases Finset.mem_insert.mp hx with h | hx
    · exact Or.inl h
    rcases Finset.mem_union.mp hx with hx | hx
    · obtain ⟨i, hi, h⟩ := Finset.mem_image.mp hx
      exact Or.inr (Or.inl ⟨i, hi, h.symm⟩)
    · obtain ⟨c, hc, h⟩ := Finset.mem_image.mp hx
      have hc1 := Finset.mem_sdiff.mp hc
      exact Or.inr (Or.inr ⟨c, hc1.2, by have := Finset.mem_range.mp hc1.1; omega, h.symm⟩)
  have hwI : w ∉ I := fun h => by
    have := Finset.mem_range.mp (hI h); omega
  unfold weakArea at ha
  rcases key B hB with rfl | ⟨i, hi, rfl⟩ | ⟨c, hc, hcw, rfl⟩ <;>
    rcases key B' hB' with rfl | ⟨j, hj, rfl⟩ | ⟨c', hc', hcw', rfl⟩ <;>
    dsimp only at hr ha
  · rfl
  · have h1 := rowReplace_card_area (C := C) hI hj
    have h2 : j < w := Finset.mem_range.mp (hI hj)
    unfold weakArea at h1
    omega
  · have h1 := addBoard_card_area (C := C) hI hc'
    omega
  · have h1 := rowReplace_card_area (C := C) hI hi
    have h2 : i < w := Finset.mem_range.mp (hI hi)
    unfold weakArea at h1
    omega
  · have h1 := rowReplace_card_area (C := C) hI hi
    have h2 := rowReplace_card_area (C := C) hI hj
    unfold weakArea at h1 h2
    have hij : i = j := by
      have : (i : ℤ) = j := by omega
      exact_mod_cast this
    subst hij
    rfl
  · have h1 := addBoard_card_area (C := C) hI hc'
    have h2 := rowReplace_card_area (C := C) hI hi
    omega
  · have h1 := addBoard_card_area (C := C) hI hc
    omega
  · have h1 := addBoard_card_area (C := C) hI hc
    have h2 := rowReplace_card_area (C := C) hI hj
    omega
  · have h1 := addBoard_card_area (C := C) hI hc
    have h2 := addBoard_card_area (C := C) hI hc'
    unfold weakArea at h1 h2
    have hcc : c = c' := by
      have : (c : ℤ) = c' := by omega
      exact_mod_cast this
    subst hcc
    rfl

end SkewRestorationBash
