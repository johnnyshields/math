-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Reduction/Classification/RibbonEdges.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Reduction/Classification/RibbonEdges.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Reduction/Classification/RibbonEdges.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Reduction.Classification.AugmentedReach

/-!
# Edges between ribbons of compositions

Formalizes `shields-2026-skew-ribbon-period.tex`, section "Strict descent and actual realization"
(`sec:descent`: "for ribbon parents, the classification of ribbon Schur equality by
composition-factor reversal, together with source-minimal domination ...").

The ribbon of a composition of positive weight is a connected diagram of Schur function
`ribbonWord` with as many cells as the weight (`cellSchur_ribbonCells`, `card_ribbonCells`).
`outer_edge`: replacing the outer of a composition product by a Schur-equal outer is one step
of `Γ⁺`.  `inner_reverse_edge`: reversing the inner is one step.  `reverse_reach`: reversing the
whole composition is one step.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing SkewClassInflation

theorem cellSchur_ribbonCells {M : ℕ} (α : Composition M) (hM : 0 < M) :
    cellSchur (ribbonCells α hM) = ribbonWord α.blocks := by
  unfold ribbonCells profileCells
  rw [cellSchur_cells, gluingProfile_schur]
  exact outerRibbon_schur α hM

theorem connectedClass_ribbonCells {M : ℕ} (α : Composition M) (hM : 0 < M) {P : Lambda}
    (h : ribbonWord α.blocks = P) : connectedClass P (ribbonCells α hM) :=
  ⟨profileCells_connected _, (cellSchur_ribbonCells α hM).trans h⟩

theorem card_ribbonCells {M : ℕ} (α : Composition M) (hM : 0 < M) :
    (ribbonCells α hM).card = M := by
  have hS := ribbonShape_ribbonCells α hM
  obtain ⟨h1, h2, h3, -⟩ := hS
  have himg : (ribbonCells α hM).image content = (Finset.range M).image (fun k : ℕ => (k : ℤ)) := by
    ext z
    simp only [Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨a, b⟩ := x
      have := h1 _ hx
      simp only [content] at this ⊢
      exact ⟨(b - a).toNat, by omega, by omega⟩
    · rintro ⟨k, hk, rfl⟩
      obtain ⟨a, ha⟩ := h2 k hk
      exact ⟨_, ha, by simp [content]⟩
  have hinj : Set.InjOn content (ribbonCells α hM : Set (ℤ × ℤ)) := by
    rintro ⟨a, b⟩ hx ⟨a', b'⟩ hy he
    have hc := h1 _ hx
    simp only [content] at he hc
    obtain ⟨k, hk⟩ : ∃ k : ℕ, (k : ℤ) = b - a := ⟨(b - a).toNat, by omega⟩
    have hb : b = a + k := by omega
    have hb' : b' = a' + k := by omega
    subst hb hb'
    have e := h3 a a' k hx hy
    rw [e]
  rw [← Finset.card_image_of_injOn hinj, himg, Finset.card_image_of_injective _ Nat.cast_injective]
  simp

theorem two_le_card_ribbonCells {M : ℕ} (α : Composition M) (hM : 2 ≤ M) :
    2 ≤ (ribbonCells α (by omega)).card := by
  rw [card_ribbonCells]
  exact hM

theorem properCuts_eq_empty_of_one {α : Composition 1} : properCuts α = ∅ := by
  ext x
  simp only [Finset.notMem_empty, iff_false]
  intro hx
  have := properCuts_bounds _ x hx
  omega

/-- Replacing the outer of a composition product by a Schur-equal outer is one step of `Γ⁺`. -/
theorem outer_reach {M n : ℕ} (X X' : Composition M) (β : Composition n) (hM : 0 < M)
    (hn : 2 ≤ n) (he : ribbonWord X.blocks = ribbonWord X'.blocks)
    (h : 0 < M * n) :
    AugReach (ribbonWord (compositionProduct X β).blocks)
      (ribbonCells (compositionProduct X β) h) (ribbonCells (compositionProduct X' β) h) := by
  have hP : ribbonWord (compositionProduct X' β).blocks =
      ribbonWord (compositionProduct X β).blocks :=
    (compositionProduct_ribbon_eq_of_outer_eq X X' β (by omega) he).symm
  have hcX := connectedClass_ribbonCells (compositionProduct X β) h rfl
  have hcX' := connectedClass_ribbonCells (compositionProduct X' β) h hP
  by_cases hM1 : M = 1
  · subst hM1
    have hc : properCuts (compositionProduct X β) = properCuts (compositionProduct X' β) := by
      rw [properCuts_compositionProduct, properCuts_compositionProduct,
        properCuts_eq_empty_of_one (α := X), properCuts_eq_empty_of_one (α := X')]
    obtain ⟨t, ht⟩ := ribbonCells_translate_of_cuts _ _ h h rfl hc
    exact AugReach.of_translate hcX (t, t) ht
  · have hM2 : 2 ≤ M := by omega
    have hn0 : 0 < n := by omega
    obtain ⟨t1, ht1⟩ := ribbonCells_compositionProduct X β hM hn0
    obtain ⟨t2, ht2⟩ := ribbonCells_compositionProduct X' β hM hn0
    set ω := emptyMark (ribbonCells β hn0) with hω
    have hleg : ω.IsLegal := emptyMarkH_isLegal (profileCells_connected _)
    have p1 : (Chart.mk (ribbonCells X hM) ω).IsProperLegal :=
      ⟨profileCells_connected _, two_le_card_ribbonCells X hM2,
        two_le_card_ribbonCells β hn, hleg⟩
    have p2 : (Chart.mk (ribbonCells X' hM) ω).IsProperLegal :=
      ⟨profileCells_connected _, two_le_card_ribbonCells X' hM2,
        two_le_card_ribbonCells β hn, hleg⟩
    refine AugReach.of_charts hcX hcX' ⟨ribbonCells X hM, ω⟩ ⟨ribbonCells X' hM, ω⟩ p1 p2
      ⟨(t1, t1), ht1⟩ ⟨(t2, t2), ht2⟩ (Or.inl ⟨0, ?_⟩) ?_
    · exact (MarkedInner.translate_zero ω).symm
    · change cellSchur (ribbonCells X hM) = cellSchur (ribbonCells X' hM)
      rw [cellSchur_ribbonCells, cellSchur_ribbonCells]
      exact he

/-- Reversing a composition is one step of `Γ⁺`. -/
theorem reverse_reach {M : ℕ} (α : Composition M) (hM : 0 < M) :
    AugReach (ribbonWord α.blocks) (ribbonCells α hM) (ribbonCells α.reverse hM) := by
  have hcα := connectedClass_ribbonCells α hM rfl
  have hr := ribbonWord_reverse α hM
  have hcr := connectedClass_ribbonCells α.reverse (by simpa using hM) hr
  obtain ⟨s, hs⟩ := ribbonCells_reverse α hM
  exact (AugReach.rotate hcα).trans (AugReach.of_translate (connectedClass_rotate hcα) s hs)

end SkewRibbonPeriod
