/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Probes/WindowWords.lean (spanning ribbon head inclusions)
import SkewRestorationClock.Probes.PrivateRuns
import SkewRestorationClock.Domino.WordCut

/-!
# From equal window selections to equal words

Formalizes `shields-2026-skew-restoration-clock.tex`, «Calibration on the pitch grid»
(`lem:private-return`, proof): "On a whole large interval the bare inverse is that of `T_K`" and
"The covered words were already known."

`Grid.lem_private_return` takes the equality of the window selections of the mate and of the trial
on a whole large interval (`hsel`).  The selections of a padded inverse are the words of the board
(`BoardWords`): the selected columns are the positions where the word `Y` is `1`, the selected rows
those where `X` is `1`.  `words_eq_of_boardWords` turns an equality of window selections of two boards
into an equality of their words on the window, and `coveredWindowWords` gives the words of the
mate on the private windows inside a whole large interval from those of the trial.  No transport
of a matrix between index types is used: the boards are given by their selections.
-/

namespace SkewRestorationClock.Grid

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Words

/-- The selections `C`, `I` of a board of span `m` are the words of the diagram `A`: columns where
`Y = 1` (not column `0`) and rows where `X = 1` (not row `m`). -/
def BoardWords {m : ℕ} (A : Diagram) (C I : Finset (Fin (m + 1))) : Prop :=
  (∀ i : Fin (m + 1), i ∈ C ↔ wordY A i = 1 ∧ i ≠ 0) ∧
    ∀ i : Fin (m + 1), i ∈ I ↔ wordX A i = 1 ∧ i ≠ Fin.last m

/-- The selections of the proper padded inverse of a profile are its words. -/
theorem boardWords_proper {n : ℕ} (P : Profile n) :
    BoardWords (m := Prof.span P) P.cells (Finset.univ.image (Prof.properCol P))
      (Finset.univ.image (Prof.properRow P)) :=
  ⟨fun i => Domino.mem_properCol_iff P i, fun i => Domino.mem_properRow_iff P i⟩

/-- **Equal window selections give equal words on the window.** -/
theorem words_eq_of_boardWords {m : ℕ} {A B : Diagram} {CA IA CB IB : Finset (Fin (m + 1))}
    (hA : BoardWords A CA IA) (hB : BoardWords B CB IB)
    (hbA : ∀ k, (wordX A k = 0 ∨ wordX A k = 1) ∧ (wordY A k = 0 ∨ wordY A k = 1))
    (hbB : ∀ k, (wordX B k = 0 ∨ wordX B k = 1) ∧ (wordY B k = 0 ∨ wordY B k = 1))
    {a w : ℕ} (hw : a + (w + 1) ≤ m + 1)
    (hC : winSel a w hw CA = winSel a w hw CB) (hI : winSel a w hw IA = winSel a w hw IB)
    (y : ℕ) (hy : y ≤ w) (ha : 0 < a + y) (hs : a + y < m) :
    wordY A (a + y) = wordY B (a + y) ∧ wordX A (a + y) = wordX B (a + y) := by
  have hy' : y < w + 1 := Nat.lt_succ_of_le hy
  have eY : (⟨y, hy'⟩ : Fin (w + 1)) ∈ winSel a w hw CA ↔ (⟨y, hy'⟩ : Fin (w + 1)) ∈ winSel a w hw CB := by
    rw [hC]
  have eX : (⟨y, hy'⟩ : Fin (w + 1)) ∈ winSel a w hw IA ↔ (⟨y, hy'⟩ : Fin (w + 1)) ∈ winSel a w hw IB := by
    rw [hI]
  simp only [winSel, Finset.mem_filter, Finset.mem_univ, true_and] at eY eX
  rw [hA.1, hB.1] at eY
  rw [hA.2, hB.2] at eX
  have hv : ((winEmb a w hw ⟨y, hy'⟩ : Fin (m + 1)) : ℕ) = a + y := rfl
  have n0 : winEmb a w hw ⟨y, hy'⟩ ≠ 0 := fun h => by
    have := congrArg Fin.val h; rw [hv] at this; simp at this; omega
  have nl : winEmb a w hw ⟨y, hy'⟩ ≠ Fin.last m := fun h => by
    have := congrArg Fin.val h; rw [hv] at this; simp at this; omega
  simp only [hv, n0, nl, ne_eq, not_false_eq_true, and_true] at eY eX
  refine ⟨?_, ?_⟩
  · rcases (hbA (a + y)).2 with h1 | h1 <;> rcases (hbB (a + y)).2 with h2 | h2 <;> simp_all
  · rcases (hbA (a + y)).1 with h1 | h1 <;> rcases (hbB (a + y)).1 with h2 | h2 <;> simp_all

/-- **The covered private windows of the mate.**  On a whole large interval `[a p, a p + l p + w]`
the window selections of the mate board `A` and of the trial board `T` agree (`hsel`, as in
`Grid.lem_private_return`).  Then every private window `I_i`, `a ≤ i < a + l`, of the mate carries
the words of `K` as soon as that of the trial does. -/
theorem coveredWindowWords {m : ℕ} {A T K : Diagram} {CA IA CT IT : Finset (Fin (m + 1))}
    (hA : BoardWords A CA IA) (hT : BoardWords T CT IT)
    (hbA : ∀ k, (wordX A k = 0 ∨ wordX A k = 1) ∧ (wordY A k = 0 ∨ wordY A k = 1))
    (hbT : ∀ k, (wordX T k = 0 ∨ wordX T k = 1) ∧ (wordY T k = 0 ∨ wordY T k = 1))
    {p w a l : ℕ} (hw : a * p + (l * p + w + 1) ≤ m + 1)
    (hC : winSel (a * p) (l * p + w) (by omega) CA = winSel (a * p) (l * p + w) (by omega) CT)
    (hI : winSel (a * p) (l * p + w) (by omega) IA = winSel (a * p) (l * p + w) (by omega) IT)
    (ha : w < p) (hs : a * p + (l * p + w) < m)
    (hK : ∀ i, a ≤ i → i < a + l → PrivateWindowWords T K p w i) :
    ∀ i, a ≤ i → i < a + l → PrivateWindowWords A K p w i := by
  intro i hi1 hi2 r hr1 hr2
  have hpos : 0 < p := by omega
  have h1 : a * p ≤ i * p := Nat.mul_le_mul_right p hi1
  have h2 : (i + 1) * p ≤ (a + l) * p := Nat.mul_le_mul_right p hi2
  rw [Nat.add_mul, one_mul] at h2
  rw [Nat.add_mul] at h2
  have hy : i * p + r - a * p ≤ l * p + w := by omega
  have e : a * p + (i * p + r - a * p) = i * p + r := by omega
  have := words_eq_of_boardWords hA hT hbA hbT (by omega) hC hI _ hy (by omega) (by omega)
  rw [e] at this
  obtain ⟨hx, hy'⟩ := hK i hi1 hi2 r hr1 hr2
  exact ⟨this.2.trans hx, this.1.trans hy'⟩

end SkewRestorationClock.Grid
