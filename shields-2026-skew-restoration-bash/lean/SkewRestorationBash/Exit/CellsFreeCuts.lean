/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.CellsThreeBandProof
import SkewRestorationBash.PureCellFreeGrid

/-!
# Free grids carry the cuts of the three-band equation

A read is free at the grid `g` when no full child starts at the slot `g - 1` or `g` and both
boundary returns at the two slots hold.  Then the head board of grid `g` has a square cut at
`g p` and at `g p + w + 1`.
-/

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction

/-- A read is free at the positive grid `g`, with the boundary returns of the two slots. -/
def FreeAt (D : Diagram) (p w g : ℕ) : Prop :=
  IsFreeGridHead D ((g - 1) * p) p (p + w) ∧ GridBoundaryReturn D ((g - 1) * p) (p + w) p ∧
    GridBoundaryReturn D ((g - 1) * p + p) (p + w) (w + 1)

theorem freeAt_cuts {D : Diagram} {p w g : ℕ} (hg : 1 ≤ g) (h : FreeAt D p w g) :
    HasPhysicalSquareCutBefore D (g * p) ∧ HasPhysicalSquareCutBefore D (g * p + w + 1) := by
  obtain ⟨hfree, hl, hr⟩ := h
  obtain ⟨c1, c2, -⟩ := free_head_both_true_cuts (w := w) hfree hl hr
  have e : (g - 1) * p + p = g * p := by
    obtain ⟨k, rfl⟩ : ∃ k, g = k + 1 := ⟨g - 1, by omega⟩
    simp [Nat.succ_mul]
  rw [e] at c1 c2
  exact ⟨c1, c2⟩

/-- The three cuts of the three-band entrance at free grids `s`, `t`, `s + t` of one read. -/
theorem freeAt_cutSet {D : Diagram} {p w s t : ℕ} (hs1 : 1 ≤ s) (ht1 : 1 ≤ t)
    (hD : ∀ g ∈ [s, t, s + t], FreeAt D p w g) :
    ∀ c ∈ ({s * p, t * p, (s + t) * p + w + 1} : Finset ℕ), HasPhysicalSquareCutBefore D c := by
  intro c hc
  simp only [Finset.mem_insert, Finset.mem_singleton] at hc
  rcases hc with rfl | rfl | rfl
  · exact (freeAt_cuts hs1 (hD s (by simp))).1
  · exact (freeAt_cuts ht1 (hD t (by simp))).1
  · exact (freeAt_cuts (by omega) (hD (s + t) (by simp))).2

/-- The three-band equation at free grids `s`, `t`, `s + t` of all four reads.

**Differs from the paper's route.**  The cuts come from freeness of each grid in each read
(`freeAt_cutSet`).  The paper's entrance derives its cuts per directed reading from the target being
bad and the preceding-head case analysis, and does not cite the three-band equation there. -/
theorem cells_three_band_of_free {F H : Diagram} {n p w s t : ℕ}
    (hF : IsConnectedSkew F) (hH : IsConnectedSkew H) (hwhole : cellSchur F = cellSchur H)
    (hFT : (cellProfile F).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hFrT : (cellProfile (rotate F)).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hHT : (cellProfile H).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hHrT : (cellProfile (rotate H)).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (a : Fin (w + 1)) (hp : 0 < p) (hs1 : 1 ≤ s) (ht1 : 1 ≤ t)
    (hs : s * p + 0 + (w + 1) ≤ n + 1) (ht : t * p + 0 + (w + 1) ≤ n + 1)
    (hm : (s + t) * p + 0 + (w + 1) ≤ n + 1)
    (hfree : ∀ g ∈ [s, t, s + t],
      FreeAt H p w g ∧ FreeAt (rotate H) p w g ∧ FreeAt F p w g ∧ FreeAt (rotate F) p w g) :
    ThreeBandEquation hFT hFrT hHT hHrT p w s t a := by
  have cuts : ∀ D : Diagram, (∀ g ∈ [s, t, s + t], FreeAt D p w g) →
      ∀ c ∈ ({s * p, t * p, (s + t) * p + w + 1} : Finset ℕ), HasPhysicalSquareCutBefore D c := by
    intro D hD c hc
    simp only [Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with rfl | rfl | rfl
    · exact (freeAt_cuts hs1 (hD s (by simp))).1
    · exact (freeAt_cuts ht1 (hD t (by simp))).1
    · exact (freeAt_cuts (by omega) (hD (s + t) (by simp))).2
  exact cells_three_band hF hH hwhole hFT hFrT hHT hHrT a (Nat.mul_pos (by omega) hp) hs ht hm
    (cuts H fun g hg => (hfree g hg).1) (cuts (rotate H) fun g hg => (hfree g hg).2.1)
    (cuts F fun g hg => (hfree g hg).2.2.1) (cuts (rotate F) fun g hg => (hfree g hg).2.2.2)

end SkewRestorationBash
