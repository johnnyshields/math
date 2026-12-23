/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewParityWord.Criterion
import SkewParityWord.Example.Residuals

/-!
# The slot-8 paragraph of the eight-cell example

Formalizes `shields-2026-skew-parity-word.tex`, «Cutting at the last even letter»
(`sec:reduction`), the final paragraph of the example: just before the last hop of any history
ending in `E`, physical slot `8 = 2 · 4` is occupied on `cellF` and vacant on `cellZ`; an
appended word has positive multiplicity on `cellF` and, by `thm:parity`, the same multiplicity on
`cellZ`; and requiring slot `8` to be occupied at that cut keeps every such history on `cellF` and
none on `cellZ`.

The determinant claims of the example (`eq:four-residuals`, the cuts, the signs) are in
`SkewParityWord.Example.Residuals`.  Here a history ending in a hop is counted together with a
condition on the state just before it: `histCountLast P w S T` counts the histories from `S` to `T`
with word `w` whose state before the last hop satisfies `P`.  The statement `slot8` is the
conjunction of the paper's three claims for a word `v ++ [E]`; its transfer of the multiplicity from
`cellF` to `cellZ` uses `parity_criterion` (`thm:parity`) from `SkewParityWord.Criterion`.
`exists_word_cellF_j2` and `exists_word_cellF_j6` witness the hypothesis for the two predecessors
of `cellF` by explicit histories, so the statement is not vacuous.

The paper's phrase "occupied on `F` and vacant on `Z`, by the four residual row flags" is
`pre_cellF` and `pre_cellZ`: the slot is `2 · 4`, so its occupancy in the pre-state is read from
whether `4` lies in the row ends, and neither the last hop's departure nor its destination is
slot `8`.

Sorry-free.
-/

namespace SkewParityWord.Example

open Finset

/-- Histories with word `w`, counted by a condition `P` on the state just before the last hop. -/
def histCountLast (P : Finset ℕ → Prop) [DecidablePred P] :
    List Letter → Finset ℕ → Finset ℕ → ℕ
  | [], _, _ => 0
  | [c], S, T =>
    ∑ s ∈ (movable S).filter (fun s ↦ letterOf s = c), if P S ∧ hop S s = T then 1 else 0
  | c :: d :: w, S, T =>
    ∑ s ∈ (movable S).filter (fun s ↦ letterOf s = c), histCountLast P (d :: w) (hop S s) T

/-- If every last hop into `T` leaves a state satisfying `P`, the condition removes nothing. -/
theorem histCountLast_eq (P : Finset ℕ → Prop) [DecidablePred P] (T : Finset ℕ)
    (hP : ∀ U s, s ∈ movable U → hop U s = T → P U) :
    ∀ (w : List Letter) (S : Finset ℕ), w ≠ [] → histCountLast P w S T = histCount w S T
  | [], _, h => absurd rfl h
  | [c], S, _ => by
    simp only [histCountLast, histCount]
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    have hs' := (Finset.mem_filter.mp hs).1
    by_cases h : hop S s = T
    · simp [h, hP S s hs' h]
    · simp [h]
  | c :: d :: w, S, _ => by
    simp only [histCountLast, histCount]
    exact Finset.sum_congr rfl fun s _ ↦
      histCountLast_eq P T hP (d :: w) (hop S s) (by simp)

/-- If no last hop into `T` leaves a state satisfying `P`, the conditioned count is zero. -/
theorem histCountLast_eq_zero (P : Finset ℕ → Prop) [DecidablePred P] (T : Finset ℕ)
    (hP : ∀ U s, s ∈ movable U → hop U s = T → ¬ P U) :
    ∀ (w : List Letter) (S : Finset ℕ), histCountLast P w S T = 0
  | [], _ => rfl
  | [c], S => by
    simp only [histCountLast]
    refine Finset.sum_eq_zero fun s hs ↦ ?_
    have hs' := (Finset.mem_filter.mp hs).1
    by_cases h : hop S s = T
    · simp [h, hP S s hs' h]
    · simp [h]
  | c :: d :: w, S => by
    simp only [histCountLast]
    exact Finset.sum_eq_zero fun s _ ↦ histCountLast_eq_zero P T hP (d :: w) (hop S s)

/-- Slot `8` is occupied just before any last hop into the target of `cellF`. -/
theorem pre_cellF (U : Finset ℕ) (s : ℕ) (hs : s ∈ movable U) (hT : hop U s = cellF.target) :
    8 ∈ U := by
  have h8 : 8 ∈ cellF.target := by decide
  have h7 : 7 ∈ cellF.target := by decide
  rw [← hT] at h8 h7
  simp only [hop, Finset.mem_insert, Finset.mem_erase] at h8 h7
  rcases h8 with h8 | ⟨_, h8⟩
  · have : s = 7 := by omega
    subst this
    rcases h7 with h7 | ⟨h7, _⟩ <;> simp at h7
  · exact h8

/-- Slot `8` is vacant just before any last hop into the target of `cellZ`. -/
theorem pre_cellZ (U : Finset ℕ) (s : ℕ) (hs : s ∈ movable U) (hT : hop U s = cellZ.target) :
    8 ∉ U := by
  have h8 : 8 ∉ cellZ.target := by decide
  have h9 : 9 ∉ cellZ.target := by decide
  rw [← hT] at h8 h9
  simp only [hop, Finset.mem_insert, Finset.mem_erase, not_or, not_and] at h8 h9
  intro hU
  have hs8 : s = 8 := by
    by_contra hne
    exact h8.2 (Ne.symm hne) hU
  subst hs8
  exact h9.1 rfl

/-- **The slot-8 paragraph.**  For a word `v ++ [E]` with positive multiplicity on `cellF`: it has
the same, positive, multiplicity on `cellZ` (by `thm:parity`, since `s_F = s_Z`); and requiring slot
`8` to be occupied just before the last hop keeps every history on `cellF` and none on `cellZ`.

**No consumer here:** states the closing paragraph of the example of `sec:reduction`, which no later
declaration builds on. -/
theorem slot8 (v : List Letter) (hpos : 0 < cellF.C (v ++ [Letter.E])) :
    0 < cellZ.C (v ++ [Letter.E]) ∧ cellZ.C (v ++ [Letter.E]) = cellF.C (v ++ [Letter.E]) ∧
    histCountLast (8 ∈ ·) (v ++ [Letter.E]) (ground 7) cellF.target = cellF.C (v ++ [Letter.E]) ∧
    histCountLast (8 ∈ ·) (v ++ [Letter.E]) (ground 7) cellZ.target = 0 := by
  have hFZ : ∀ w, cellF.C w = cellZ.C w := (parity_criterion cellF cellZ).mp cellF_s_eq_cellZ_s
  have h1 : cellZ.C (v ++ [Letter.E]) = cellF.C (v ++ [Letter.E]) := (hFZ _).symm
  refine ⟨h1 ▸ hpos, h1, ?_, ?_⟩
  · exact histCountLast_eq _ _ (fun U s hs hT ↦ pre_cellF U s hs hT) _ _ (by simp)
  · exact histCountLast_eq_zero _ _ (fun U s hs hT ↦ pre_cellZ U s hs hT) _ _

/-! ## Witnesses for the hypothesis -/

/-- A history, as its list of departure slots, checked step by step. -/
def checkHist : Finset ℕ → List ℕ → Finset ℕ → Bool
  | S, [], T => decide (S = T)
  | S, s :: hs, T => decide (s ∈ movable S) && checkHist (hop S s) hs T

/-- A checked history has positive multiplicity for its own word. -/
theorem histCount_pos_of_checkHist :
    ∀ (hs : List ℕ) (S T : Finset ℕ), checkHist S hs T = true →
      0 < histCount (hs.map letterOf) S T
  | [], S, T, h => by
    simp only [checkHist, decide_eq_true_eq] at h
    simp [histCount, h]
  | s :: hs, S, T, h => by
    simp only [checkHist, Bool.and_eq_true, decide_eq_true_eq] at h
    simp only [List.map_cons, histCount]
    refine Finset.sum_pos' (fun _ _ ↦ Nat.zero_le _) ⟨s, ?_, ?_⟩
    · exact Finset.mem_filter.mpr ⟨h.1, rfl⟩
    · exact histCount_pos_of_checkHist hs _ T h.2

/-- A history to the predecessor of `cellF` at the cut `j = 2`, followed by its final hop `5 → 6`.

**No consumer here:** a non-vacuity witness for the positivity hypothesis of `slot8`. -/
theorem exists_word_cellF_j2 : ∃ v, 0 < cellF.C (v ++ [Letter.E]) := by
  refine ⟨([0, 2, 1, 4, 3, 2, 6, 5, 4, 8, 7, 6, 10, 9, 12, 11, 10, 14, 13] : List ℕ).map letterOf,
    ?_⟩
  have h : checkHist (ground 7)
      ([0, 2, 1, 4, 3, 2, 6, 5, 4, 8, 7, 6, 10, 9, 12, 11, 10, 14, 13, 5] : List ℕ) cellF.target =
        true := by decide
  have := histCount_pos_of_checkHist _ _ _ h
  simpa [FlagPair.C, letterOf] using this

/-- A history to the predecessor of `cellF` at the cut `j = 6`, followed by its final hop `13 → 14`.

**No consumer here:** a companion form of `exists_word_cellF_j2`, a non-vacuity witness for the
positivity hypothesis of `slot8`. -/
theorem exists_word_cellF_j6 : ∃ v, 0 < cellF.C (v ++ [Letter.E]) := by
  refine ⟨([0, 2, 1, 4, 3, 2, 6, 5, 4, 8, 7, 6, 5, 10, 9, 12, 11, 10, 14] : List ℕ).map letterOf,
    ?_⟩
  have h : checkHist (ground 7)
      ([0, 2, 1, 4, 3, 2, 6, 5, 4, 8, 7, 6, 5, 10, 9, 12, 11, 10, 14, 13] : List ℕ) cellF.target =
        true := by decide
  have := histCount_pos_of_checkHist _ _ _ h
  simpa [FlagPair.C, letterOf] using this

end SkewParityWord.Example
