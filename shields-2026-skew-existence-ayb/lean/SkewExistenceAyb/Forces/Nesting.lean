/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Forces.Turn
import SkewExistenceAyb.Forces.Excess

/-!
# Containments of the successive endings, and the cut after `R_i`

A mask `(S, P)` is contained in `(S', P')` when `S ⊆ S'` and `P' ⊆ P`: it has no more labels
`Y` and no more labels `X`.

* `Contains.window`, `Contains.turn`: windows preserve containment, the turn reverses it.
* `window_turn`: the window of a turn is the turn of the reflected window.
* `z_le_c`: `Z_i ⊆ C_i` from `Z_{i+1} ⊆ E_{i+1}`.
* `z_le_b`: `Z_i ⊆ B_i` from the facing board, `(B_i)^* ⊆ P'_i` and `Z_i = (P'_i)^*`.
* `cut_after`: the deletions of `Z_{i+1}` in `E_{i+1}` give the cut after `R_i`.

That `Z_i` and `P_i` are the stated windows of the successive endings (the window identities
themselves) is what these lemmas take as hypotheses.
-/

namespace SkewExistenceAyb.Forces

open Finset

variable {n m : ℕ}

/-- Containment of masks. -/
def Contains (S P S' P' : Finset (Fin (n + 1))) : Prop := S ⊆ S' ∧ P' ⊆ P

/-- Windows preserve containment. -/
theorem Contains.window {S P S' P' : Finset (Fin (n + 1))} (h : Contains S P S' P') (a m : ℕ) :
    Contains (Forces.window S a m) (Forces.window P a m) (Forces.window S' a m)
      (Forces.window P' a m) := by
  constructor
  all_goals
    intro k hk
    obtain ⟨x, hx, e⟩ := mem_window.1 hk
    refine mem_window.2 ⟨x, ?_, e⟩
  · exact h.1 hx
  · exact h.2 hx

/-- The turn reverses containment. -/
theorem Contains.turn {S P S' P' : Finset (Fin (n + 1))} (h : Contains S P S' P') :
    Contains (turnSet P') (turnSet S') (turnSet P) (turnSet S) :=
  ⟨fun _ hx => mem_turnSet.2 (h.2 (mem_turnSet.1 hx)),
    fun _ hx => mem_turnSet.2 (h.1 (mem_turnSet.1 hx))⟩

/-- **The window of a turn** is the turn of the reflected window. -/
theorem window_turn (s : Finset (Fin (n + 1))) (a : ℕ) (fit : a + m ≤ n) :
    window (turnSet s) a m = turnSet (window s (n - a - m) m) := by
  ext k
  have km := k.isLt
  rw [mem_turnSet, mem_window, mem_window]
  have rv : k.rev.val = m - k.val := by rw [Fin.val_rev]; omega
  constructor
  · rintro ⟨x, hx, e⟩
    refine ⟨x.rev, mem_turnSet.1 hx, ?_⟩
    have := x.isLt
    rw [rv, Fin.val_rev]
    omega
  · rintro ⟨y, hy, e⟩
    have yn := y.isLt
    rw [rv] at e
    refine ⟨y.rev, mem_turnSet.2 (by rwa [Fin.rev_rev]), ?_⟩
    rw [Fin.val_rev]
    omega

/-- **`Z_i ⊆ C_i`**: `C_i` is the window of `E_{i+1}` and `Z_i` that of `Z_{i+1}` at the same
positions. -/
theorem z_le_c {SZ PZ SE PE : Finset (Fin (n + 1))} (h : Contains SZ PZ SE PE) (a m : ℕ)
    {S P : Finset (Fin (m + 1))} (hS : S = window SZ a m) (hP : P = window PZ a m) :
    Contains S P (window SE a m) (window PE a m) := by
  rw [hS, hP]
  exact h.window a m

/-- **`Z_i ⊆ B_i`**, through the facing board.  `(B_i)^*` is contained in `P'_i` and
`Z_i = (P'_i)^*`. -/
theorem z_le_b {SZ PZ SB PB SP PP : Finset (Fin (m + 1))}
    (facing : Contains (turnSet PB) (turnSet SB) SP PP) (hS : SZ = turnSet PP)
    (hP : PZ = turnSet SP) : Contains SZ PZ SB PB := by
  have t := facing.turn
  rw [turn_turn, turn_turn] at t
  rw [hS, hP]
  exact t

/-- **The cut after `R_i`.**  `Z ⊆ E` and `Z` of deficiency one.  Split at
`R < s`: `Z` is balanced on `[0, R]` and has deficiency at least one from `s` on; `E` is positive
on `[0, R]` and has excess one before `s` (the cut before `s`).  Then `E` has excess exactly one
on `[0, R]`, the excesses agree on `(R, s)`, and `Z` has deficiency exactly one from `s` on. -/
theorem cut_after {SZ PZ SE PE : Finset (Fin (n + 1))} (sub : Contains SZ PZ SE PE)
    (deficiency : PZ.card = SZ.card + 1) (R s : ℕ) (Rs : R < s)
    (balZ : (SZ.filter fun x => x.val ≤ R).card = (PZ.filter fun x => x.val ≤ R).card)
    (sufZ : (SZ.filter fun x => s ≤ x.val).card + 1 ≤ (PZ.filter fun x => s ≤ x.val).card)
    (posE : (PE.filter fun x => x.val ≤ R).card < (SE.filter fun x => x.val ≤ R).card)
    (cutE : (SE.filter fun x => x.val < s).card = (PE.filter fun x => x.val < s).card + 1) :
    (SE.filter fun x => x.val ≤ R).card = (PE.filter fun x => x.val ≤ R).card + 1 ∧
      (SZ.filter fun x => s ≤ x.val).card + 1 = (PZ.filter fun x => s ≤ x.val).card := by
  -- the three segments
  have split : ∀ T : Finset (Fin (n + 1)), T.card
      = (T.filter fun x => x.val ≤ R).card + (T.filter fun x => R < x.val ∧ x.val < s).card
        + (T.filter fun x => s ≤ x.val).card := by
    intro T
    have a := card_filter_add_card_filter_not (s := T) (fun x => x.val < s)
    have b := card_filter_add_card_filter_not (s := T.filter fun x => x.val < s)
      (fun x => x.val ≤ R)
    rw [filter_filter, filter_filter] at b
    have e1 : (T.filter fun x => x.val < s ∧ x.val ≤ R) = T.filter fun x => x.val ≤ R :=
      filter_congr fun x _ => ⟨fun h => h.2, fun h => ⟨by omega, h⟩⟩
    have e2 : (T.filter fun x => x.val < s ∧ ¬x.val ≤ R)
        = T.filter fun x => R < x.val ∧ x.val < s :=
      filter_congr fun x _ => ⟨fun h => ⟨by omega, h.1⟩, fun h => ⟨h.2, by omega⟩⟩
    have e3 : (T.filter fun x => ¬x.val < s) = T.filter fun x => s ≤ x.val :=
      filter_congr fun x _ => not_lt
    rw [e1, e2] at b
    rw [e3] at a
    omega
  have below : ∀ T : Finset (Fin (n + 1)), (T.filter fun x => x.val < s).card
      = (T.filter fun x => x.val ≤ R).card
        + (T.filter fun x => R < x.val ∧ x.val < s).card := by
    intro T
    have a := card_filter_add_card_filter_not (s := T) (fun x => x.val < s)
    have e3 : (T.filter fun x => ¬x.val < s) = T.filter fun x => s ≤ x.val :=
      filter_congr fun x _ => not_lt
    rw [e3] at a
    have := split T
    omega
  have midS := card_le_card (filter_subset_filter (fun x : Fin (n + 1) => R < x.val ∧ x.val < s)
    sub.1)
  have midP := card_le_card (filter_subset_filter (fun x : Fin (n + 1) => R < x.val ∧ x.val < s)
    sub.2)
  have a := split SE
  have b := split PE
  have c := split SZ
  have d := split PZ
  rw [below, below] at cutE
  omega

end SkewExistenceAyb.Forces
