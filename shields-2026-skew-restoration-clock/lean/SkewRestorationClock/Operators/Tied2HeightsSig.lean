/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Operators.Tied2Facts
import SkewRestorationClock.Operators.TiedMateCuts
import SkewRestorationClock.Operators.TiedWords

/-!
# The heights of the source word at the tied windows

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`sec:heads`, `lem:tied`): "Thus the two cuts separating the middle `[d + 1, w - d - 1]` hold through
both ends and transfer."

`tied_heights_of_signature`: a source `PF` of span `M p + w` whose internal heads all have the same row
and column lists, with the cuts `(j + 1) p - 1` of the word, and a mate `PH` having a cut after the
leading component `[t p, t p + d]` at one internal head `t` in both readings.  Then at every internal
head `i` the source word has height `1` at `i p + d` and at `i p + (w - d - 1)`: the two cuts that
separate the middle of the head.  The source plays no chart role here.

Sorry-free.
-/

namespace SkewRestorationClock.Operators

open Matrix HahnSeries PowerSeries SkewGluing SkewRestorationClock.Ribbon SkewRestorationClock.Words

/-- **The cuts separating the middle hold at every internal head.** -/
theorem tied_heights_of_signature {r r' : ℕ} (PF : Profile (r + 1)) (PH : Profile (r' + 1))
    (hS : PF.schur = PH.schur) (hm : Prof.span PH = Prof.span PF) {M p w d t : ℕ} (hp : 1 ≤ p)
    (hspan : Prof.span PF = M * p + w) (hdw : d + 1 ≤ w) (ht1 : 1 ≤ t) (htM : t < M)
    (hneutral : ∀ j, 1 ≤ j → j < M →
      headLists (wordX PF.cells) (wordY PF.cells) p w j =
        headLists (wordX PF.cells) (wordY PF.cells) p w 1)
    (h2 : ∀ j, j < M → heightB PF.cells ((j + 1) * p - 1) = 1)
    (hcutM : IsCut (hm ▸ Prof.properPaddedInverse PH) (t * p + (d + 1)) ∧
      IsCut (antiT (hm ▸ Prof.properPaddedInverse PH)) (t * p + (d + 1))) :
    ∀ i, 1 ≤ i → i < M →
      heightB PF.cells (i * p + d) = 1 ∧ heightB PF.cells (i * p + (w - d - 1)) = 1 := by
  have hB := PF.isConnectedSkew_cells
  have hcw := closedWord_wordX_wordY hB
  have hN' : SkewGluing.span PF.cells = M * p + w := by
    rw [Prof.span_cells]; exact hspan
  have hbin : ∀ k, k ≤ M * p + w →
      (wordX PF.cells k = 0 ∨ wordX PF.cells k = 1) ∧ (wordY PF.cells k = 0 ∨ wordY PF.cells k = 1) :=
    fun k hk => hcw.binary_le (by rw [hN']; exact hk)
  have htp : t * p ≤ M * p := Nat.mul_le_mul_right p htM.le
  have hMt : (t + 1) * p ≤ M * p := Nat.mul_le_mul_right p htM
  have hMt1 : (t + 1) * p = t * p + p := by ring
  obtain ⟨htd1, htd2⟩ := source_heights_of_mate_cuts PF PH hS hm
    (q := t * p + (d + 1)) (by omega) (by omega) hcutM.1 hcutM.2
  rw [show t * p + (d + 1) - 1 = t * p + d by omega] at htd1
  rw [show Prof.span PF - (t * p + (d + 1)) = M * p + w - (t * p + d + 1) by rw [hspan]; omega]
    at htd2
  obtain ⟨hlead, htrail⟩ := heights_head_one_of_internal (wordX PF.cells) (wordY PF.cells)
    (M := M) (p := p) (w := w) (d := d) (t := t) hp hdw ht1 htM hbin hneutral h2 htd1 htd2
  intro i hi1 hiM
  obtain ⟨a1, -⟩ := tied_heights_internal (wordX PF.cells) (wordY PF.cells)
    (M := M) (p := p) (w := w) (d := d) (t := i) hp hdw hi1 hiM hbin hneutral h2 hlead htrail
  obtain ⟨-, a2⟩ := tied_heights_internal (wordX PF.cells) (wordY PF.cells)
    (M := M) (p := p) (w := w) (d := d) (t := M - i) hp hdw (by omega) (by omega) hbin hneutral
    h2 hlead htrail
  refine ⟨a1, ?_⟩
  have e : M * p + w - ((M - i) * p + d + 1) = i * p + (w - d - 1) := by
    have : (M - i) * p + i * p = M * p := by rw [← Nat.add_mul]; congr 1; omega
    omega
  rwa [e] at a2

end SkewRestorationClock.Operators
