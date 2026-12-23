/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Grid/PrivateBitsChain.lean (nonspanning ribbon head inclusions (ribbonSelInclNonspanning))
import SkewRestorationClock.Grid.PrivateReturn
import SkewRestorationClock.Operators.WindowProfile
import SkewRestorationClock.Domino.WordCut

/-!
# The private words of the mate from stationary private windows

Formalizes `shields-2026-skew-restoration-clock.tex`, «Calibration on the pitch grid»
(`lem:private-return`, proof): "For each private interval `I_i`, ... The two end private blocks on
the mate agree separately in each read by `lem:windows`: they are the same private word of `K` with
the same gauges.  Thus the greatest-displacement trace in `lem:stationary` telescopes again ...
On free private squares undo the common gauges and read both flags."

`PrivateBitsFromK p w M B K` (`Grid.PrivateReturn`) says that the words of the mate `B` on every
private interval `I_i`, `i < M`, are those of the inner `K`.  The proof has two parts:

* stationarity of the selected rows and columns of consecutive private windows
  (`Ribbon.mate_flags_stationary`, conditional on the chain data of the mate: cuts, stationary
  source blocks, equal end traces);
* the first private interval of the mate carries the words of `K` (the first window of the mate
  agrees with that of `K` by `lem:windows`).

`word_iff_mem_properCol`, `word_iff_mem_properRow` turn the selections of the proper padded inverse
of a profile into the words.  `privateBits_of_stationary` derives `PrivateBitsFromK` from
`PrivateWindowsStationary` (the conclusion of `Ribbon.mate_flags_stationary` for the proper padded
inverse of the mate profile) and the first private interval `FirstPrivateIsK`.

Sorry-free.
-/

namespace SkewRestorationClock.Grid

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Ribbon
  SkewRestorationClock.Words SkewRestorationClock.Domino

variable {n : ℕ}

/-- The word `Y` at a position `k ≠ 0` is the membership of `k` in the proper columns. -/
theorem word_iff_mem_properCol (P : Profile n) {a w : ℕ} (hw : a + (w + 1) ≤ Prof.span P + 1)
    (j : Fin (w + 1)) (hj : a + (j : ℕ) ≠ 0) :
    winEmb a w hw j ∈ Finset.univ.image (Prof.properCol P) ↔ wordY P.cells (a + (j : ℕ)) = 1 := by
  rw [mem_properCol_iff]
  simp only [winEmb]
  constructor
  · exact fun h => h.1
  · intro h
    exact ⟨h, fun e => hj (by simpa using congrArg Fin.val e)⟩

/-- The word `X` at a position `k ≠ span` is the membership of `k` in the proper rows. -/
theorem word_iff_mem_properRow (P : Profile n) {a w : ℕ} (hw : a + (w + 1) ≤ Prof.span P + 1)
    (j : Fin (w + 1)) (hj : a + (j : ℕ) ≠ Prof.span P) :
    winEmb a w hw j ∈ Finset.univ.image (Prof.properRow P) ↔ wordX P.cells (a + (j : ℕ)) = 1 := by
  rw [mem_properRow_iff]
  simp only [winEmb]
  constructor
  · exact fun h => h.1
  · intro h
    exact ⟨h, fun e => hj (by simpa using congrArg Fin.val e)⟩

/-- The words of two windows are equal when the selections of the proper padded inverse are. -/
theorem words_eq_of_winSel (P : Profile n) {a a' w : ℕ} (hw : a + (w + 1) ≤ Prof.span P + 1)
    (hw' : a' + (w + 1) ≤ Prof.span P + 1)
    (hC : winSel a w hw (Finset.univ.image (Prof.properCol P)) =
      winSel a' w hw' (Finset.univ.image (Prof.properCol P)))
    (hI : winSel a w hw (Finset.univ.image (Prof.properRow P)) =
      winSel a' w hw' (Finset.univ.image (Prof.properRow P)))
    (ha : 0 < a) (ha' : 0 < a') (hs : a + w < Prof.span P) (hs' : a' + w < Prof.span P)
    (y : ℕ) (hy : y ≤ w) :
    wordY P.cells (a + y) = wordY P.cells (a' + y) ∧
      wordX P.cells (a + y) = wordX P.cells (a' + y) := by
  have hy' : y < w + 1 := Nat.lt_succ_of_le hy
  have hbin : ∀ k, (wordX P.cells k = 0 ∨ wordX P.cells k = 1) ∧
      (wordY P.cells k = 0 ∨ wordY P.cells k = 1) := fun k => by
    constructor
    · rw [Prof.wordX_cells]; split_ifs <;> simp
    · rw [Prof.wordY_cells]; split_ifs <;> simp
  have eY : (⟨y, hy'⟩ : Fin (w + 1)) ∈ winSel a w hw (Finset.univ.image (Prof.properCol P)) ↔
      (⟨y, hy'⟩ : Fin (w + 1)) ∈ winSel a' w hw' (Finset.univ.image (Prof.properCol P)) := by
    rw [hC]
  have eX : (⟨y, hy'⟩ : Fin (w + 1)) ∈ winSel a w hw (Finset.univ.image (Prof.properRow P)) ↔
      (⟨y, hy'⟩ : Fin (w + 1)) ∈ winSel a' w hw' (Finset.univ.image (Prof.properRow P)) := by
    rw [hI]
  simp only [winSel, Finset.mem_filter, Finset.mem_univ, true_and] at eY eX
  rw [word_iff_mem_properCol P hw ⟨y, hy'⟩ (by simp; omega),
    word_iff_mem_properCol P hw' ⟨y, hy'⟩ (by simp; omega)] at eY
  rw [word_iff_mem_properRow P hw ⟨y, hy'⟩ (by simp; omega),
    word_iff_mem_properRow P hw' ⟨y, hy'⟩ (by simp; omega)] at eX
  simp only at eY eX
  refine ⟨?_, ?_⟩
  · rcases (hbin (a + y)).2 with h1 | h1 <;> rcases (hbin (a' + y)).2 with h2 | h2 <;>
      simp_all
  · rcases (hbin (a + y)).1 with h1 | h1 <;> rcases (hbin (a' + y)).1 with h2 | h2 <;>
      simp_all

/-- **Stationarity of the private windows** (the conclusion of `Ribbon.mate_flags_stationary` for
the proper padded inverse of the mate profile `P`): consecutive private windows
`[i p + w + 1, (i + 1) p - 1]`, `i + 1 < M`, have equal selected columns and rows. -/
def PrivateWindowsStationary (P : Profile n) (p w M : ℕ) : Prop :=
  ∀ i, i + 1 < M → ∀ (hw1 : (w + 1) + i * p + (p - w - 2 + 1) ≤ Prof.span P + 1)
    (hw2 : (w + 1) + (i + 1) * p + (p - w - 2 + 1) ≤ Prof.span P + 1),
    winSel ((w + 1) + (i + 1) * p) (p - w - 2) hw2 (Finset.univ.image (Prof.properCol P)) =
        winSel ((w + 1) + i * p) (p - w - 2) hw1 (Finset.univ.image (Prof.properCol P)) ∧
      winSel ((w + 1) + (i + 1) * p) (p - w - 2) hw2 (Finset.univ.image (Prof.properRow P)) =
        winSel ((w + 1) + i * p) (p - w - 2) hw1 (Finset.univ.image (Prof.properRow P))

/-- **The first private interval of the mate carries the words of `K`** (the first window of the
mate agrees with that of `K` by `lem:windows`). -/
def FirstPrivateIsK (P : Profile n) (p w : ℕ) (K : Diagram) : Prop :=
  ∀ r, w < r → r < p → wordX P.cells r = wordX K r ∧ wordY P.cells r = wordY K r

/-- **`PrivateBitsFromK` from stationary private windows and the first interval.** -/
theorem privateBits_of_stationary (P : Profile n) {p w M : ℕ} (hw : w + 2 ≤ p)
    (hspan : Prof.span P = M * p + w) (hstat : PrivateWindowsStationary P p w M) (K : Diagram)
    (hfirst : FirstPrivateIsK P p w K) : PrivateBitsFromK p w M P.cells K := by
  intro i hi r hr1 hr2
  have hpos : 0 < p := by omega
  have hMp : (i + 1) * p ≤ M * p := Nat.mul_le_mul_right p hi
  rw [Nat.add_mul, one_mul] at hMp
  have hwin : ∀ j, j < M → (w + 1) + j * p + (p - w - 2 + 1) ≤ Prof.span P + 1 := fun j hj => by
    have : (j + 1) * p ≤ M * p := Nat.mul_le_mul_right p hj
    rw [Nat.add_mul, one_mul] at this
    omega
  -- all windows `j < M` have the words of window `0`
  have key : ∀ j, j < M → ∀ y, y ≤ p - w - 2 →
      wordY P.cells ((w + 1) + j * p + y) = wordY P.cells ((w + 1) + y) ∧
        wordX P.cells ((w + 1) + j * p + y) = wordX P.cells ((w + 1) + y) := by
    intro j
    induction j with
    | zero => intro _ y _; simp
    | succ j ih =>
      intro hj y hy
      obtain ⟨hC, hI⟩ := hstat j hj (hwin j (by omega)) (hwin (j + 1) hj)
      have hj1 : (j + 1) * p ≤ M * p := Nat.mul_le_mul_right p hj.le
      have hj0 : j * p + p = (j + 1) * p := by ring
      have hj2 : (j + 1) * p + p = (j + 2) * p := by ring
      have hj3 : (j + 2) * p ≤ M * p := Nat.mul_le_mul_right p hj
      have h1 := words_eq_of_winSel P (hwin (j + 1) hj) (hwin j (by omega)) hC hI (by omega)
        (by omega) (by omega) (by omega) y hy
      rw [h1.1, h1.2]
      exact ih (by omega) y hy
  have hy : r - (w + 1) ≤ p - w - 2 := by omega
  have e1 := key i hi (r - (w + 1)) hy
  have e : (w + 1) + i * p + (r - (w + 1)) = i * p + r := by omega
  have e0 : (w + 1) + (r - (w + 1)) = r := by omega
  rw [e, e0] at e1
  have h0 := hfirst r hr1 hr2
  rw [e1.2, e1.1]
  exact h0

end SkewRestorationClock.Grid
