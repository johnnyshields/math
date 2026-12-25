/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Forces.Lines

/-!
# The turn of a mask, and the windows `P_i`, `Z_i`

A mask on `[0, n]` has inputs `S` (label `Y`) and tests `P` (label `X`).  Its turn reverses the
positions and exchanges the labels.

* `turnSet`, `turn_turn`, `turn_excess`: the turn and the sign change of the excess.
* `WeakMask.turn`: a weak mask turns into a weak mask, with inverse the anti-transpose
  (`turn_inverse`).
* `window`: the labels of a mask on `[a, a + m]`; `initialWindow`, `terminalWindow` are
  `P_i = U[0, R_i]` and `Z_i = L[c - R_i, c]`.

The identity `Z_i = (P'_i)^*` relates the two facing boards and is not proved.
-/

namespace SkewExistenceAyb.Forces

open Finset Matrix SkewGluing SkewExistenceAyb.LastColumn SkewExistenceAyb.LastColumn.WeakMask

variable {n : ℕ}

/-- The turned position set. -/
def turnSet (s : Finset (Fin (n + 1))) : Finset (Fin (n + 1)) := s.image Fin.rev

theorem mem_turnSet {s : Finset (Fin (n + 1))} {x : Fin (n + 1)} :
    x ∈ turnSet s ↔ x.rev ∈ s := by
  unfold turnSet
  rw [mem_image]
  exact ⟨fun ⟨y, hy, e⟩ => by rw [← e, Fin.rev_rev]; exact hy,
    fun h => ⟨x.rev, h, Fin.rev_rev x⟩⟩

/-- Turning twice is the identity. -/
theorem turn_turn (s : Finset (Fin (n + 1))) : turnSet (turnSet s) = s := by
  ext x
  rw [mem_turnSet, mem_turnSet, Fin.rev_rev]

theorem card_turnSet (s : Finset (Fin (n + 1))) : (turnSet s).card = s.card :=
  card_image_of_injective _ Fin.rev_injective

/-- **The turn changes the sign of the excess**: the turned mask has inputs `turnSet P` and tests
`turnSet S`. -/
theorem turn_excess {S P : Finset (Fin (n + 1))} (h : S.card = P.card + 1) :
    (turnSet S).card = (turnSet P).card + 1 := by
  rwa [card_turnSet, card_turnSet]

/-- The number of turned positions up to `k` is the number of positions from `n - k` on. -/
private theorem card_turn_le (s : Finset (Fin (n + 1))) (k : Fin (n + 1)) :
    ((turnSet s).filter (· ≤ k)).card + (s.filter (· < k.rev)).card = s.card := by
  have e : (turnSet s).filter (· ≤ k) = turnSet (s.filter fun x => ¬x < k.rev) := by
    ext x
    have iff : x ≤ k ↔ ¬x.rev < k.rev := by
      rw [Fin.rev_lt_rev, not_lt]
    rw [mem_filter, mem_turnSet, mem_turnSet, mem_filter, iff]
  rw [e, card_turnSet, add_comm]
  exact card_filter_add_card_filter_not (s := s) (fun x => x < k.rev)

/-- **The turn of a weak mask.** -/
def _root_.SkewExistenceAyb.LastColumn.WeakMask.turn (W : WeakMask n) : WeakMask n where
  S := turnSet W.P
  P := turnSet W.S
  card_eq := by rw [card_turnSet, card_turnSet, W.card_eq]
  weak k := by
    have a := card_turn_le W.S k
    have b := card_turn_le W.P k
    have c := W.card_eq
    have d : (W.P.filter (· < k.rev)).card ≤ (W.S.filter (· < k.rev)).card := by
      rcases Nat.eq_zero_or_pos k.rev.val with z | z
      · have e : W.P.filter (· < k.rev) = ∅ := filter_false_of_mem fun x _ h => by
          have : x.val < k.rev.val := h
          omega
        rw [e, card_empty]
        exact Nat.zero_le _
      · set j : Fin (n + 1) := ⟨k.rev.val - 1, by have := k.rev.isLt; omega⟩ with hj
        have e : ∀ s : Finset (Fin (n + 1)), s.filter (· < k.rev) = s.filter (· ≤ j) := by
          intro s
          refine filter_congr fun x _ => ?_
          rw [Fin.lt_def, Fin.le_def]
          change x.val < k.rev.val ↔ x.val ≤ k.rev.val - 1
          omega
        rw [e, e]
        exact W.weak j
    omega

/-- **The turned weak inverse** is the anti-transpose. -/
theorem turn_inverse (W : WeakMask n) (x y : Fin (n + 1)) :
    W.turn.inverse x y = W.inverse y.rev x.rev := by
  have h := W.isPaddedInverse
  have toeplitz : ∀ p s : Fin (n + 1), heatSquare n p s = heatSquare n s.rev p.rev := by
    intro p s
    rw [heatSquare_apply, heatSquare_apply, Fin.val_rev, Fin.val_rev]
    congr 2
    have := p.isLt
    have := s.isLt
    omega
  have sum : ∀ f : Fin (n + 1) → HField, ∑ z : Fin (n + 1), f z.rev = ∑ z, f z := fun f =>
    Equiv.sum_comp Fin.revPerm f
  have anti : IsPaddedInverse (heatSquare n) W.turn.S W.turn.P
      (Matrix.of fun x y => W.inverse y.rev x.rev) := by
    refine ⟨fun x y hxy => ?_, fun x hx x' hx' => ?_, fun y hy y' hy' => ?_⟩
    · obtain ⟨a, b⟩ := h.support _ _ hxy
      exact ⟨mem_turnSet.2 b, mem_turnSet.2 a⟩
    · have r' := h.right x'.rev (mem_turnSet.1 hx') x.rev (mem_turnSet.1 hx)
      rw [mul_apply] at r' ⊢
      have e : ∑ z, (Matrix.of fun x y => W.inverse y.rev x.rev) x z * heatSquare n z x'
          = ∑ z, heatSquare n x'.rev z * W.inverse z x.rev := by
        rw [← sum fun z => heatSquare n x'.rev z * W.inverse z x.rev]
        refine sum_congr rfl fun z _ => ?_
        rw [of_apply, toeplitz z x', mul_comm]
      rw [e, r']
      exact if_congr (by rw [Fin.rev_inj]; exact eq_comm) rfl rfl
    · have l' := h.left y'.rev (mem_turnSet.1 hy') y.rev (mem_turnSet.1 hy)
      rw [mul_apply] at l' ⊢
      have e : ∑ z, heatSquare n y z * (Matrix.of fun x y => W.inverse y.rev x.rev) z y'
          = ∑ z, W.inverse y'.rev z * heatSquare n z y.rev := by
        rw [← sum fun z => W.inverse y'.rev z * heatSquare n z y.rev]
        refine sum_congr rfl fun z _ => ?_
        rw [of_apply, toeplitz y z, mul_comm]
      rw [e, l']
      exact if_congr (by rw [Fin.rev_inj]; exact eq_comm) rfl rfl
  rw [← W.turn.eq_inverse anti]
  rfl

/-- **The labels on `[a, a + m]`.** -/
def window (s : Finset (Fin (n + 1))) (a m : ℕ) : Finset (Fin (m + 1)) :=
  univ.filter fun k => ∃ x ∈ s, x.val = a + k.val

theorem mem_window {s : Finset (Fin (n + 1))} {a m : ℕ} {k : Fin (m + 1)} :
    k ∈ window s a m ↔ ∃ x ∈ s, x.val = a + k.val := by
  unfold window
  rw [mem_filter]
  exact and_iff_right (mem_univ _)

/-- `P_i = U[0, R]`, the initial window of an initial mask. -/
def initialWindow {c : ℕ} (U : InitialMask c) (R : ℕ) :
    Finset (Fin (R + 1)) × Finset (Fin (R + 1)) := (window U.S 0 R, window U.P 0 R)

/-- `Z_i = L[c - R, c]`, the terminal window of a terminal mask. -/
def terminalWindow {c : ℕ} (L : TerminalMask c) (R : ℕ) :
    Finset (Fin (R + 1)) × Finset (Fin (R + 1)) :=
  (window L.S (c - R) R, window L.P (c - R) R)

/-- A prefix of a window: what lies below `a` and what the window adds. -/
theorem card_window_split (s : Finset (Fin (n + 1))) (a m : ℕ) (a0 : 0 < a) (fit : a + m = n)
    (k : Fin (m + 1)) :
    (s.filter (· ≤ ⟨a + k.val, by have := k.isLt; omega⟩)).card
      = (s.filter (· ≤ ⟨a - 1, by omega⟩)).card + ((window s a m).filter (· ≤ k)).card := by
  have km := k.isLt
  set G := (window s a m).filter (· ≤ k) with hG
  set f : Fin (m + 1) → Fin (n + 1) := fun j => ⟨a + j.val, by have := j.isLt; omega⟩ with hf
  have inj : Function.Injective f := fun x y h => by
    have := congrArg Fin.val h
    exact Fin.ext (by simpa [hf] using this)
  rw [← card_image_of_injective G inj, ← card_union_of_disjoint]
  · congr 1
    ext x
    simp only [mem_filter, mem_union, mem_image, hG, mem_window, hf, Fin.le_def, Fin.ext_iff]
    constructor
    · rintro ⟨hx, le⟩
      by_cases h : x.val ≤ a - 1
      · exact Or.inl ⟨hx, h⟩
      refine Or.inr ⟨⟨x.val - a, by omega⟩, ⟨⟨x, hx, ?_⟩, ?_⟩, ?_⟩
      · change x.val = a + (x.val - a)
        omega
      · change x.val - a ≤ k.val
        omega
      · change a + (x.val - a) = x.val
        omega
    · rintro (⟨hx, h⟩ | ⟨j, ⟨⟨y, hy, ey⟩, jk⟩, e⟩)
      · exact ⟨hx, by omega⟩
      · have : y = x := Fin.ext (by omega)
        exact ⟨this ▸ hy, by omega⟩
  · refine disjoint_left.2 fun x h1 h2 => ?_
    have l1 : x.val ≤ a - 1 := (mem_filter.1 h1).2
    obtain ⟨j, _, e⟩ := mem_image.1 h2
    have := congrArg Fin.val e
    change a + j.val = x.val at this
    omega

end SkewExistenceAyb.Forces
