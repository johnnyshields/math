/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Operators/Tied2SigDerive.lean (nonspanning ribbon head inclusions (ribbonSelInclNonspanning))
import SkewRestorationClock.Operators.Tied2Hsep
import SkewRestorationClock.Operators.Tied2ColsInitC

/-!
# The tied signature of the mate from the signature of the source

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`sec:heads`, nonspanning heads and `lem:tied`): "Call the span and color of a component at local position
zero its initial signature ... the paired first row fixes `d` and all signatures of span `d` with
multiplicity on the mate".

A component `[0, d]` at the local position zero of the source in one reading is a cut at `t p + d + 1` of
the source board together with a nonzero corner of the window block `[t p, t p + d]` (`spanning_of_corner_ne_zero`:
a nonzero corner of a window block is a spanning component with no start inside).  The corners of the
mate blocks are, as an unordered pair, those of the source blocks (`source_mate_corner_pair`), so:

* `mate_cuts_of_source_heights`: the cut of both mate readings at `t p + d + 1` (`hcutM`);
* `tied_mate_corners`: both mate corners are nonzero when both source corners are, and equal when the two
  source corners are (the same color: the paired corner is `2/χ`);
* `tied_hspan_of_corner`: a nonzero mate corner at the window gives the spanning statement `hspanp`
  (and `hspanm` for the other reading).

Sorry-free.
-/

namespace SkewRestorationClock.Operators

open Matrix HahnSeries PowerSeries SkewGluing SkewRestorationClock.Ribbon SkewRestorationClock.Words

/-- **A nonzero corner of a window block is a spanning component with no start inside.** -/
theorem spanning_of_corner_ne_zero {w : ℕ} (hw0 : 0 < w)
    {B : Matrix (Fin (w + 1)) (Fin (w + 1)) LambdaField} {C I : Finset (Fin (w + 1))}
    (hB : IsPaddedInverse (mulMat w jtSeries) B C I) (hz : B 0 (Fin.last w) ≠ 0) :
    (0 : Fin (w + 1)) ∈ C ∧ Fin.last w ∈ I ∧ NoStart C I := by
  classical
  obtain ⟨e0, he0⟩ := exists_sorted_pairing (padded_card_eq hB)
  obtain ⟨h0, hl, -⟩ := entry_ne_zero_same_comp hB e0 (Fin.zero_le _) hz
  refine ⟨h0, hl, ?_⟩
  intro e he s hs hst
  obtain ⟨hi0, hjl, hsame⟩ := entry_ne_zero_same_comp hB e (Fin.zero_le _) hz
  set c : C := ⟨0, h0⟩ with hc
  set c' : C := e.symm ⟨Fin.last w, hl⟩ with hc'
  have hec' : ((e c' : Fin (w + 1)) : ℕ) = w := by
    rw [hc', Equiv.apply_symm_apply]; simp
  have hsc' : ((s : Fin (w + 1)) : ℕ) ≤ ((c' : Fin (w + 1)) : ℕ) := by
    by_contra hn
    have := he c' s (by omega)
    have h2 := (e s : Fin (w + 1)).2
    omega
  have hcs : ((c : Fin (w + 1)) : ℕ) < ((s : Fin (w + 1)) : ℕ) := by simpa [hc] using hs
  have hcstart : IsStart e c := fun d hd => by simp [hc] at hd
  have h1 : compIdx e c = 1 := by
    unfold compIdx
    rw [Finset.card_eq_one]
    refine ⟨c, ?_⟩
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · rintro ⟨hx, -⟩
      exact Subtype.ext (Fin.ext (by simpa [hc] using hx))
    · rintro rfl
      exact ⟨le_rfl, hcstart⟩
  have h2 : 2 ≤ compIdx e c' := by
    unfold compIdx
    have hsub : ({c, s} : Finset C) ⊆ Finset.univ.filter
        (fun x : C => ((x : Fin (w + 1)) : ℕ) ≤ ((c' : Fin (w + 1)) : ℕ) ∧ IsStart e x) := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rcases hx with rfl | rfl
      · exact ⟨by omega, hcstart⟩
      · exact ⟨hsc', hst⟩
    have hne : c ≠ s := fun h => by rw [h] at hcs; exact lt_irrefl _ hcs
    have := Finset.card_le_card hsub
    rwa [Finset.card_pair hne] at this
  have : compIdx e c = compIdx e c' := hsame
  omega

/-- **The cuts of both mate readings after the leading component, from the source heights.** -/
theorem mate_cuts_of_source_heights {r r' : ℕ} (PF : Profile (r + 1)) (PH : Profile (r' + 1))
    (hS : PF.schur = PH.schur) (hm : Prof.span PH = Prof.span PF) {p d t : ℕ}
    (hq : t * p + (d + 1) ≤ Prof.span PF)
    (h1 : heightB PF.cells (t * p + d) = 1)
    (h2 : heightB PF.cells (Prof.span PF - (t * p + (d + 1))) = 1) :
    IsCut (hm ▸ Prof.properPaddedInverse PH) (t * p + (d + 1)) ∧
      IsCut (antiT (hm ▸ Prof.properPaddedInverse PH)) (t * p + (d + 1)) :=
  (four_cuts_of_heights PF PH hS hm (q := t * p + (d + 1)) (by omega) hq
    (by rw [show t * p + (d + 1) - 1 = t * p + d by omega]; exact h1) h2).2

/-- **The mate corners at a tied window from the source corners.** -/
theorem tied_mate_corners {r r' : ℕ} (PF : Profile (r + 1)) (PH : Profile (r' + 1))
    (hS : PF.schur = PH.schur) (hm : Prof.span PH = Prof.span PF) {p d t : ℕ} (hd0 : 0 < d)
    (hbound : t * p + (d + 1) ≤ Prof.span PF + 1)
    (wct : WinCuts PF PH hm (t * p) (t * p + (d + 1)))
    (hsa : blk (Prof.properPaddedInverse PF) (t * p) (t * p) (d + 1) 0 (Fin.last d) ≠ 0)
    (hsb : blk (antiT (Prof.properPaddedInverse PF)) (t * p) (t * p) (d + 1) 0 (Fin.last d) ≠ 0)
    (hcolor : blk (Prof.properPaddedInverse PF) (t * p) (t * p) (d + 1) 0 (Fin.last d) =
      blk (antiT (Prof.properPaddedInverse PF)) (t * p) (t * p) (d + 1) 0 (Fin.last d)) :
    blk (hm ▸ Prof.properPaddedInverse PH) (t * p) (t * p) (d + 1) 0 (Fin.last d) ≠ 0 ∧
      blk (antiT (hm ▸ Prof.properPaddedInverse PH)) (t * p) (t * p) (d + 1) 0 (Fin.last d) ≠ 0 ∧
      blk (hm ▸ Prof.properPaddedInverse PH) (t * p) (t * p) (d + 1) 0 (Fin.last d) =
        blk (antiT (hm ▸ Prof.properPaddedInverse PH)) (t * p) (t * p) (d + 1) 0 (Fin.last d) := by
  rcases source_mate_corner_pair p PF PH hS t hm wct hd0 hbound with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨by rw [← h1]; exact hsa, by rw [← h2]; exact hsb, by rw [← h1, ← h2]; exact hcolor⟩
  · exact ⟨by rw [← h2]; exact hsb, by rw [← h1]; exact hsa, by rw [← h1, ← h2]; exact hcolor.symm⟩

/-- **The spanning statement of the plus reading from a nonzero corner.** -/
theorem tied_hspan_of_corner {r r' : ℕ} (PF : Profile (r + 1)) (PH : Profile (r' + 1))
    (hm : Prof.span PH = Prof.span PF) {p d t : ℕ} (hd0 : 0 < d)
    (hw : t * p + (d + 1) ≤ Prof.span PF + 1)
    (hc1 : IsCut (hm ▸ Prof.properPaddedInverse PH) (t * p))
    (hc2 : IsCut (hm ▸ Prof.properPaddedInverse PH) (t * p + (d + 1)))
    (hcor : blk (hm ▸ Prof.properPaddedInverse PH) (t * p) (t * p) (d + 1) 0 (Fin.last d) ≠ 0) :
    ∀ CH IH : Finset (Fin (Prof.span PF + 1)),
      IsPaddedInverse (mulMat (Prof.span PF) jtSeries) (hm ▸ Prof.properPaddedInverse PH) CH IH →
      (0 : Fin (d + 1)) ∈ winSel (t * p) d hw CH ∧ Fin.last d ∈ winSel (t * p) d hw IH ∧
        NoStart (winSel (t * p) d hw CH) (winSel (t * p) d hw IH) := by
  intro CH IH hH
  exact spanning_of_corner_ne_zero hd0 (isPaddedInverse_blk hH hw hc1 hc2) hcor

/-- **The spanning statement of the minus reading from a nonzero corner.** -/
theorem tied_hspan_of_corner_minus {r r' : ℕ} (PF : Profile (r + 1)) (PH : Profile (r' + 1))
    (hm : Prof.span PH = Prof.span PF) {p d t : ℕ} (hd0 : 0 < d)
    (hw : t * p + (d + 1) ≤ Prof.span PF + 1)
    (hc1 : IsCut (antiT (hm ▸ Prof.properPaddedInverse PH)) (t * p))
    (hc2 : IsCut (antiT (hm ▸ Prof.properPaddedInverse PH)) (t * p + (d + 1)))
    (hcor : blk (antiT (hm ▸ Prof.properPaddedInverse PH)) (t * p) (t * p) (d + 1) 0
      (Fin.last d) ≠ 0) :
    ∀ CH' IH' : Finset (Fin (Prof.span PF + 1)),
      IsPaddedInverse (mulMat (Prof.span PF) jtSeries) (antiT (hm ▸ Prof.properPaddedInverse PH))
        CH' IH' →
      (0 : Fin (d + 1)) ∈ winSel (t * p) d hw CH' ∧ Fin.last d ∈ winSel (t * p) d hw IH' ∧
        NoStart (winSel (t * p) d hw CH') (winSel (t * p) d hw IH') := by
  intro CH IH hH
  exact spanning_of_corner_ne_zero hd0 (isPaddedInverse_blk hH hw hc1 hc2) hcor

end SkewRestorationClock.Operators
