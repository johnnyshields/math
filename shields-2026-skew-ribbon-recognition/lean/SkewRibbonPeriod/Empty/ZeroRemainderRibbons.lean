-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Empty/ZeroRemainderRibbons.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonPeriod.Empty.Windows
import SkewGluing.RowInvariants

/-!
# Schur-equal ribbons have the same parts

Formalizes `shields-2026-skew-ribbon-period.tex`, section "Empty overlaps and zero span remainder"
(`app:empty`, `prop:zero-remainder`): the Schur-equal pair of selected-grid ribbons.

Two ribbons of compositions with positive parts and equal skew Schur functions have the same number
of rows, the same area and the same multiset of row lengths.  The ribbon of the reversed
composition has the same skew Schur function.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing

theorem rowMultiset_of_getD {n : ℕ} (P : Profile n) (c : List ℕ) (hn : n + 1 = c.length)
    (hr : ∀ i : Fin (n + 1), (P.r i : ℕ) = c.getD i 0) : P.rowMultiset = (c : Multiset ℕ) := by
  unfold Profile.rowMultiset
  rw [Fin.univ_val_map]
  have : List.ofFn P.r = c := by
    apply List.ext_getElem
    · simp [hn]
    · intro i h1 h2
      have := hr ⟨i, by simp at h1; omega⟩
      simp only [List.getElem_ofFn]
      rw [this, List.getD_eq_getElem _ _ h2]
  rw [this]

/-- **Schur-equal ribbons** of compositions with positive parts have equal length, area and
multiset of parts. -/
theorem ribbon_schur_eq (c c' : List ℕ) (hc : ∀ x ∈ c, 1 ≤ x) (hc' : ∀ x ∈ c', 1 ≤ x)
    (hne : c ≠ []) (hne' : c' ≠ [])
    (h : cellSchur (ribbonOf c) = cellSchur (ribbonOf c')) :
    c.length = c'.length ∧ c.sum = c'.sum ∧ (c : Multiset ℕ) = (c' : Multiset ℕ) := by
  obtain ⟨n, P, hP, hn, hr, _⟩ := cellSchur_ribbonOf c hc hne
  obtain ⟨m, Q, hQ, hm, hr', _⟩ := cellSchur_ribbonOf c' hc' hne'
  rw [hP, hQ] at h
  obtain ⟨hmn, hrows⟩ := Profile.rows_eq_of_schur_eq h
  have e1 := rowMultiset_of_getD P c hn hr
  have e2 := rowMultiset_of_getD Q c' hm hr'
  have hms : (c : Multiset ℕ) = (c' : Multiset ℕ) := by rw [← e1, ← e2, hrows]
  refine ⟨by omega, ?_, hms⟩
  have := congrArg Multiset.sum hms
  simpa using this

/-- **Reversal.**  The ribbon of the reversed composition has the same skew Schur function. -/
theorem cellSchur_ribbonOf_reverse (c : List ℕ) (hc : ∀ x ∈ c, 1 ≤ x) (hne : c ≠ []) :
    cellSchur (ribbonOf c.reverse) = cellSchur (ribbonOf c) := by
  have hcr : ∀ x ∈ c.reverse, 1 ≤ x := fun x hx => hc x (List.mem_reverse.mp hx)
  have hner : c.reverse ≠ [] := by simpa using hne
  obtain ⟨n, P, hP, hn, hr, hg⟩ := cellSchur_ribbonOf c hc hne
  obtain ⟨m, Q, hQ, hm, hr', hg'⟩ := cellSchur_ribbonOf c.reverse hcr hner
  have hmn : m = n := by simp at hm; omega
  subst hmn
  have hQP : Q = P.rotate := by
    apply Profile.ext
    · funext i
      have h1 := hr' i
      have h2 := hr i.rev
      simp only [Profile.rotate]
      have hlen : (i : ℕ) < c.length := by omega
      have hlen2 : (Fin.rev i).val < c.length := by simp only [Fin.val_rev]; omega
      rw [h1, h2, List.getD_eq_getElem _ _ (by simpa using hlen),
        List.getD_eq_getElem _ _ hlen2, List.getElem_reverse]
      congr 1
      simp only [Fin.val_rev]
      omega
    · funext j
      rw [hg' j]
      simp only [Profile.rotate]
      rw [hg j.rev]
  rw [hP, hQ, hQP, Profile.schur_rotate]

end SkewRibbonPeriod
