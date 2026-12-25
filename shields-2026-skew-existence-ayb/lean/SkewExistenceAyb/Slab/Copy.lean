/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Boundary.LocalBlock

/-!
# Copying an item

The individual entries inside a positive item depend only on its intrinsic word: the two gauges
of `eq:local-block` are ratios of the intrinsic inputs to those of the whole word, whatever the
position of the item.  So two items of one word with the same intrinsic word carry the same
entries, with no hypothesis on the gauges.
-/

namespace SkewExistenceAyb.Slab

open SkewGluing SkewRestorationClock.Words Finset

variable {N a a' l i j : ℕ} {A D : Diagram}

/-- **Two occurrences of one intrinsic word carry the same individual entries.** -/
theorem ent_eq_of_items (hA : IsConnectedSkew A) (hN : span A = N) (h : ItemOf A a l D)
    (h' : ItemOf A a' l D) (hi : i ≤ l) (hj : j ≤ l) :
    ent (cM hA hN) (a + i) (N - (a + j)) = ent (cM hA hN) (a' + i) (N - (a' + j)) := by
  have h1 := h.local_block hA hN (x := i) (y := l - j) hi (Nat.sub_le _ _)
  have h2 := h'.local_block hA hN (x := i) (y := l - j) hi (Nat.sub_le _ _)
  rw [show a + l - (l - j) = a + j by omega] at h1
  rw [show a' + l - (l - j) = a' + j by omega] at h2
  rw [h1, h2]
  rfl

/-! ### A word with two equal items -/

/-- Three overlapping rows of three cells: the second and fourth diagonals carry two cells. -/
def twoBumps : Diagram :=
  {(1, 1), (1, 2), (1, 3), (0, 2), (0, 3), (0, 4), (-1, 3), (-1, 4), (-1, 5)}

/-- A single cell. -/
def oneCell : Diagram := {(0, 0)}

private lemma connected_of_walk {m : ℕ} (f : Fin (m + 1) → ℤ × ℤ) (E : Diagram)
    (hE : E = univ.image f) (hs : IsSkew E)
    (adj : ∀ i : Fin m, CellAdj (f i.castSucc) (f i.succ) ∧ CellAdj (f i.succ) (f i.castSucc)) :
    IsConnectedSkew E := by
  refine ⟨hs, ⟨⟨f 0, hE ▸ mem_image_of_mem _ (mem_univ _)⟩, ?_⟩⟩
  set R := fun a b => a ∈ E ∧ b ∈ E ∧ CellAdj a b with hR
  have mem : ∀ i, f i ∈ E := fun i => hE ▸ mem_image_of_mem _ (mem_univ _)
  have both : ∀ i : Fin (m + 1),
      Relation.ReflTransGen R (f 0) (f i) ∧ Relation.ReflTransGen R (f i) (f 0) := by
    intro i
    induction i using Fin.induction with
    | zero => exact ⟨.refl, .refl⟩
    | succ i ih =>
      exact ⟨ih.1.tail ⟨mem _, mem _, (adj i).1⟩, .head ⟨mem _, mem _, (adj i).2⟩ ih.2⟩
  intro x hx y hy
  rw [hE] at hx hy
  obtain ⟨i, -, rfl⟩ := mem_image.1 hx
  obtain ⟨j, -, rfl⟩ := mem_image.1 hy
  exact (both i).2.trans (both j).1

/-- **The hypotheses of `ent_eq_of_items` hold at two different positions.** -/
theorem ent_eq_of_items_nonvacuous :
    ∃ (A D : Diagram), IsConnectedSkew A ∧ span A = 7 ∧ ItemOf A 2 1 D ∧ ItemOf A 4 1 D := by
  have hA : IsConnectedSkew twoBumps :=
    connected_of_walk (m := 10)
      ![(1, 1), (1, 2), (1, 3), (0, 3), (0, 2), (0, 3), (0, 4), (-1, 4), (-1, 3), (-1, 4),
        (-1, 5)] _ (by unfold twoBumps; decide) (by unfold twoBumps; decide)
      (by unfold CellAdj; decide)
  have hD : IsConnectedSkew oneCell :=
    connected_of_walk (m := 0) ![(0, 0)] _ (by unfold oneCell; decide)
      (by unfold oneCell; decide) (by unfold CellAdj; decide)
  have sA : span twoBumps = 7 := by unfold twoBumps; decide
  have sD : span oneCell = 1 := by unfold oneCell; decide
  have cut : ∀ c, c = 1 ∨ c = 3 ∨ c = 5 → IsCut twoBumps c := by
    intro c hc
    refine ⟨by omega, ?_⟩
    rcases hc with rfl | rfl | rfl <;>
    · unfold twoBumps heightB wordHeight
      decide
  have item : ∀ a, a = 2 ∨ a = 4 → ItemOf twoBumps a 1 oneCell := by
    intro a ha
    have words : ∀ k ≤ 1, wordX oneCell k = wordX twoBumps (a + k) ∧
        wordY oneCell k = wordY twoBumps (a + k) := by
      intro k hk
      rcases ha with rfl | rfl <;> interval_cases k <;>
      · unfold oneCell twoBumps
        decide
    exact ⟨hD, sD, by omega, cut _ (by omega), cut _ (by omega), fun k hk => (words k hk).1,
      fun k hk => (words k hk).2⟩
  exact ⟨twoBumps, oneCell, hA, sA, item 2 (Or.inl rfl), item 4 (Or.inr rfl)⟩

end SkewExistenceAyb.Slab
