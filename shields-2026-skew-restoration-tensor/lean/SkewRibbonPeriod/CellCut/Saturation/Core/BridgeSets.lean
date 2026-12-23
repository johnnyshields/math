-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/CellCut/Saturation/Core/BridgeSets.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/CellCut/Saturation/Core/BridgeSets.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/CellCut/Saturation/Core/BridgeSets.lean (dependency closure of the cell admission)
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto
import Mathlib.Data.Int.Notation

/-!
# Bead-set periodicity from the retained-column matching

Formalizes `shields-2026-skew-ribbon-period.tex`, section "Integral cuts with a cell-only proper
interior" (`app:cell-cut`, `thm:cell-cut`), `eq:cell-mask-matching` and the strip records of the
subsection "The original unit records and simultaneous cut signs".

With last column label `0` and top row label `L + d + 1`, the column labels of a gap-0/1 board
are the retained labels `Yr` (the gap-one edges and the last column) together with the common
betas `Z`, and the row labels are the top label, the common betas, and the retained labels plus
one (except the last column's).  This module proves, on these predicates alone, that
`e ∈ Y ↔ e + L ∈ Y` and `L + e ∈ X ↔ e ∈ X` at every `e ≤ d + 1` other than the endpoints
`f = [L ∈ Yr]` and `g = d + 1 - [d ∈ Yr]`, from the retained-label matching on `0 < u < d`, the
gate `L - 1 ∉ Yr`, `d + 1 ∉ Yr`, the unit transport on `f < e < g`, and the disjointness of
labels.

Sorry-free.
-/

namespace SkewRibbonPeriod

open Classical in
/-- The live window `f = [L ∈ Yr]`, `g = d + 1 - [d ∈ Yr]`. -/
noncomputable def endF (Yr : ℤ → Prop) (L : ℕ) : ℕ := if Yr L then 1 else 0

open Classical in
/-- The upper endpoint `g`. -/
noncomputable def endG (Yr : ℤ → Prop) (d : ℕ) : ℕ := d + 1 - (if Yr d then 1 else 0)

/-- **Bead-set periodicity off the two strip positions.** -/
theorem bridge_sets {L d : ℕ} (hL : 2 ≤ L) (hd : 1 ≤ d) (Yr Z : ℤ → Prop)
    (hY0 : Yr 0) (hZpos : ∀ v, Z v → 1 ≤ v) (hYrR : ∀ v, Yr v → 0 ≤ v ∧ v ≤ (L : ℤ) + d - 1)
    (hZR : ∀ v, Z v → v ≤ (L : ℤ) + d)
    (hint : ∀ u : ℤ, 0 < u → u < d → (Yr u ↔ Yr (u + L)))
    (hgate0 : ¬ Yr ((L : ℤ) - 1)) (hgate1 : ¬ Yr ((d : ℤ) + 1))
    (hdisjY : ∀ v, Yr v → Z v → False)
    (hdisjX : ∀ v, Z v → Yr (v - 1) → v ≠ 1 → False)
    (e : ℤ) (he0 : 0 ≤ e) (he : e ≤ d + 1) (hef : e ≠ endF Yr L) (heg : e ≠ endG Yr d)
    (hZtr : (endF Yr L : ℤ) < e → e < (endG Yr d : ℤ) → (Z e ↔ Z (e + L))) :
    ((Yr e ∨ Z e) ↔ (Yr (e + L) ∨ Z (e + L))) ∧
      (((e + L = (L : ℤ) + d + 1) ∨ Z (e + L) ∨ (Yr (e + L - 1) ∧ e + L ≠ 1)) ↔
        ((e = (L : ℤ) + d + 1) ∨ Z e ∨ (Yr (e - 1) ∧ e ≠ 1))) := by
  classical
  unfold endF at hef hZtr
  unfold endG at heg hZtr
  have hL2 : (2 : ℤ) ≤ L := by exact_mod_cast hL
  have hd1 : (1 : ℤ) ≤ d := by exact_mod_cast hd
  rcases (by omega : e = 0 ∨ (0 < e ∧ e < d) ∨ e = d ∨ e = d + 1) with h | h | h | h
  · -- e = 0: the lower endpoint is not f, so f = 1
    subst h
    have hfL : Yr L := by
      by_contra hn; simp only [hn, ite_false] at hef; omega
    have hnX : ¬ Z (0 + L) := fun hz => hdisjY _ hfL (by simpa using hz)
    have h0 : ¬ Z 0 := fun hz => by have := hZpos _ hz; omega
    have hm1 : ¬ Yr (0 - 1) := fun hy => by have := (hYrR _ hy).1; omega
    have hg0 : ¬ Yr (0 + (L : ℤ) - 1) := by simpa using hgate0
    constructor
    · simp only [zero_add]; exact ⟨fun _ => Or.inl hfL, fun _ => Or.inl hY0⟩
    · constructor
      · rintro (h | h | ⟨h, _⟩)
        · omega
        · exact absurd h hnX
        · exact absurd h hg0
      · rintro (h | h | ⟨h, _⟩)
        · omega
        · exact absurd h h0
        · exact absurd h hm1
  · -- interior `0 < e < d`
    obtain ⟨h1, h2⟩ := h
    have hZe : Z e ↔ Z (e + L) := by
      apply hZtr
      · by_cases hfL : Yr L
        · simp only [hfL, ite_true] at hef ⊢; omega
        · simp only [hfL, ite_false]; omega
      · by_cases hdd : Yr d <;> simp only [hdd, ite_true, ite_false] <;> omega
    clear hZtr
    have hYe : Yr e ↔ Yr (e + L) := hint e h1 h2
    have hxY : (Yr (e + L - 1) ∧ e + L ≠ 1) ↔ (Yr (e - 1) ∧ e ≠ 1) := by
      by_cases he1 : e = 1
      · subst he1
        have hfL : ¬ Yr L := by
          intro hy; simp only [hy, ite_true] at hef; omega
        have : (1 : ℤ) + L - 1 = L := by ring
        rw [this]
        constructor
        · rintro ⟨h, _⟩; exact absurd h hfL
        · rintro ⟨_, h⟩; exact absurd rfl h
      · have := hint (e - 1) (by omega) (by omega)
        rw [show e - 1 + L = e + L - 1 by ring] at this
        constructor
        · rintro ⟨h, _⟩; exact ⟨this.mpr h, he1⟩
        · rintro ⟨h, _⟩; exact ⟨this.mp h, by omega⟩
    have n1 : ¬ (e + L = (L : ℤ) + d + 1) := by omega
    have n2 : ¬ (e = (L : ℤ) + d + 1) := by omega
    refine ⟨?_, ?_⟩
    · rw [hZe, hYe]
    · tauto
  · -- e = d
    subst h
    have hnd : ¬ Yr d := by
      intro hy; simp only [hy, ite_true] at heg; omega
    have hZe : Z d ↔ Z (d + L) := by
      apply hZtr
      · by_cases hfL : Yr L
        · simp only [hfL, ite_true] at hef ⊢; omega
        · simp only [hfL, ite_false]; omega
      · simp only [hnd, ite_false]; omega
    clear hZtr
    have hnr : ¬ Yr ((d : ℤ) + L) := fun hy => by have := (hYrR _ hy).2; omega
    have hxY : (Yr (d + L - 1) ∧ (d : ℤ) + L ≠ 1) ↔ (Yr (d - 1) ∧ (d : ℤ) ≠ 1) := by
      by_cases hd1' : (d : ℤ) = 1
      · rw [hd1']
        have hfL : ¬ Yr L := by
          intro hy; simp only [hy, ite_true] at hef; omega
        have : (1 : ℤ) + L - 1 = L := by ring
        rw [this]
        constructor
        · rintro ⟨h, _⟩; exact absurd h hfL
        · rintro ⟨_, h⟩; exact absurd rfl h
      · have := hint ((d : ℤ) - 1) (by omega) (by omega)
        rw [show (d : ℤ) - 1 + L = d + L - 1 by ring] at this
        constructor
        · rintro ⟨h, _⟩; exact ⟨this.mpr h, hd1'⟩
        · rintro ⟨h, _⟩; exact ⟨this.mp h, by omega⟩
    have n1 : ¬ ((d : ℤ) + L = (L : ℤ) + d + 1) := by omega
    have n2 : ¬ ((d : ℤ) = (L : ℤ) + d + 1) := by omega
    refine ⟨?_, ?_⟩
    · tauto
    · tauto
  · -- e = d + 1: the upper endpoint is not g, so g = d
    subst h
    have hdd : Yr d := by
      by_contra hn; simp only [hn, ite_false] at heg; omega
    have hnZ : ¬ Z ((d : ℤ) + 1) := fun hz =>
      hdisjX _ hz (by simpa using hdd) (by omega)
    have hn1 : ¬ Yr ((d : ℤ) + 1) := hgate1
    have hn2 : ¬ Yr ((d : ℤ) + 1 + L) := fun hy => by have := (hYrR _ hy).2; omega
    have hn3 : ¬ Z ((d : ℤ) + 1 + L) := fun hz => by have := hZR _ hz; omega
    refine ⟨?_, ?_⟩
    · constructor
      · rintro (h | h)
        · exact absurd h hn1
        · exact absurd h hnZ
      · rintro (h | h)
        · exact absurd h hn2
        · exact absurd h hn3
    · constructor
      · intro _
        right; right
        exact ⟨by simpa using hdd, by omega⟩
      · intro _; left; omega

end SkewRibbonPeriod
