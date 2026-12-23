-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Reduction/Classification/RibbonComposition.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Reduction/Classification/RibbonComposition.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Reduction/Classification/RibbonComposition.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Reduction.RibbonProfile
import SkewClassInflation.FactorGeneration
import SkewClassInflation.RibbonCellChains

/-!
# A ribbon diagram is the ribbon of a composition

Formalizes `shields-2026-skew-ribbon-period.tex`, section "Strict descent and actual realization"
(`sec:descent`: "for ribbon parents, the classification of ribbon Schur equality by
composition-factor reversal ...").

`ribbon_eq_outerRibbon`: a connected skew diagram with empty interior is a translate of the cell
diagram of `outerRibbon α` for a composition `α` of positive weight, and its Schur function is
`ribbonWord α.blocks`.  This is the bridge from the diagram layer of the period tree to the
composition layer of the class-inflation tree.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing SkewClassInflation

theorem outerRibbon_gaps {M : ℕ} (α : Composition M) (hM : 0 < M) :
    ∀ j, (outerRibbon α hM).2.g j = 0 := by
  have hne : α.blocks ≠ [] := by
    intro e
    have := α.blocks_sum
    rw [e] at this
    simp at this
    omega
  obtain ⟨a, l, he⟩ := List.exists_cons_of_ne_nil hne
  rw [outerRibbon_eq_chain α hM a (α.blocks_pos (by rw [he]; exact List.mem_cons_self)) l
    (fun b hb => α.blocks_pos (by rw [he]; exact List.mem_cons_of_mem _ hb)) he]
  exact ribbonChain_gaps _ _ _ _

theorem ribbon_eq_outerRibbon {D : Diagram} (hD : IsConnectedSkew D) (hI : interior D = ∅) :
    ∃ (M : ℕ) (α : Composition M) (hM : 0 < M) (t : ℤ × ℤ),
      D = translate t (profileCells (outerRibbon α hM).2) ∧
        cellSchur D = ribbonWord α.blocks := by
  obtain ⟨n, P, hP, hg⟩ := ribbon_profile hD hI
  obtain ⟨t, ht⟩ := hD.exists_translate_cells
  rw [hP] at ht
  simp only at ht
  let P' : SkewClassInflation.Profile n := ofGluingProfile P
  let α : Composition (List.ofFn P'.r).sum :=
    { blocks := List.ofFn P'.r
      blocks_pos := by
        intro a ha
        obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ha
        exact P'.r_pos i
      blocks_sum := rfl }
  have hM : 0 < (List.ofFn P'.r).sum := by
    rw [List.sum_ofFn]
    exact lt_of_lt_of_le (P'.r_pos 0) (Finset.single_le_sum (f := fun i => P'.r i)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ 0))
  have hsig : (⟨n, P'⟩ : ConnectedProfile) = outerRibbon α hM := by
    apply profileSigma_eq_of_words
    · exact (outerRibbon_word α hM).symm
    · have h1 : List.ofFn P'.g = List.ofFn (outerRibbon α hM).2.g := by
        have hn : (outerRibbon α hM).1 + 1 = n + 1 := by
          have := congrArg List.length (outerRibbon_word α hM)
          simpa only [List.length_ofFn, α] using this
        apply List.ext_getElem
        · simp only [List.length_ofFn]
          omega
        · intro i hi hj
          simp only [List.getElem_ofFn]
          rw [outerRibbon_gaps]
          exact hg _
      exact h1
  refine ⟨_, α, hM, t, ?_, ?_⟩
  · rw [← hsig]
    exact ht
  · rw [cellSchur_of_isConnectedSkew hD, hP]
    have := outerRibbon_schur α hM
    rw [← hsig] at this
    simp only at this ⊢
    rw [← this, ← gluingProfile_schur]
    rfl

end SkewRibbonPeriod
