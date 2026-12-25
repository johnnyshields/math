/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Placements.TwoOffsetsStatement
import SkewExistenceAyb.Placements.Domains
import SkewExistenceAyb.Boundary.LocalBlock
import SkewExistenceAyb.Placements.CellCross

/-!
# Relocation on the two end strips

`lem:two-offsets`, the natural heads.  The individual entry of reach `T > c` at a start of an end
strip is the entry at that start moved by `Q`: `c_T(X) = c_T(X + Q)` on the initial strip
`X < b`, and `c_T(X) = c_T(X - Q)` on the final strip `X + T > N - b`.

**Differs from the paper's route**: an interval leaving the head crosses a cut and is zero at
both places; an interval after the head lies between two cuts, where the whole window square is
determined by the letters between them and the units of the word.  No forced solve on the head is
used.
-/

namespace SkewExistenceAyb.Placements

open Matrix

open SkewExistenceAyb SkewExistenceAyb.Induction SkewExistenceAyb.FullDiagonal
  SkewExistenceAyb.Slab SkewGluing SkewRestorationClock SkewRestorationClock.Words Finset

variable {A : Diagram} {N Q c b T X : ℕ}

/-- **Relocation on the initial strip.** -/
theorem relocate_open (hA : IsConnectedSkew A) (hN : SkewGluing.span A = N)
    (H : NaturalHead A N Q c b) (Xb : X < b) (cT : c < T) (fit : Q + X + T ≤ N) :
    SkewExistenceAyb.ent (cM hA hN) X (N - (X + T))
      = SkewExistenceAyb.ent (cM hA hN) (Q + X) (N - (Q + X + T)) := by
  obtain ⟨L, cL, bL, LN, cutL, words, -⟩ := H.continuation
  have cutc : IsCut A c := ⟨by omega, H.initial_cut⟩
  have cutQc : IsCut A (Q + c) := ⟨by omega, H.cut_after⟩
  -- heights repeat from the head on
  have height : ∀ k, c ≤ k → k < L → heightB A (Q + k) = heightB A k := by
    intro k ck
    induction k, ck using Nat.le_induction with
    | base => intro _; rw [H.cut_after, H.initial_cut]
    | succ k ck ih =>
      intro kL
      have step := wordHeight_succ (wordX A) (wordY A)
      have w := words (k + 1) (by omega) kL
      change wordHeight (wordX A) (wordY A) (Q + k + 1) = wordHeight (wordX A) (wordY A) (k + 1)
      rw [step, step k, show Q + k + 1 = Q + (k + 1) by omega, w.1, w.2]
      have := ih (by omega)
      change wordHeight (wordX A) (wordY A) (Q + k) = wordHeight (wordX A) (wordY A) k at this
      rw [this]
  have cutQL : IsCut A (Q + (L - 1)) :=
    ⟨by rw [hN]; omega, by rw [height (L - 1) (by omega) (by omega)]; exact cutL.2⟩
  by_cases head : X ≤ c
  · rw [cM_eq_zero_of_cut hA hN cutc head (by omega) (by omega),
      cM_eq_zero_of_cut hA hN cutQc (by omega) (by omega) fit]
  by_cases leave : L ≤ X + T
  · rw [cM_eq_zero_of_cut hA hN cutL (by omega) (by omega) (by omega),
      cM_eq_zero_of_cut hA hN cutQL (by omega) (by omega) fit]
  -- the two windows between the cuts carry the same letters
  set n := L - 1 - c with hn
  have w : Window hA hN c n := by
    refine ⟨by omega, sep_of_isCut _ _ cutc, ?_⟩
    rw [show c + n = L - 1 by omega]
    exact sep_of_isCut _ _ cutL
  have w' : Window hA hN (Q + c) n := by
    refine ⟨by omega, sep_of_isCut _ _ cutQc, ?_⟩
    rw [show Q + c + n = Q + (L - 1) by omega]
    exact sep_of_isCut _ _ cutQL
  have mem : ∀ {s : ℕ} (v : Window hA hN s n) (i : Fin n), s + 1 + i.val < N →
      (i ∈ Slab.wS v ↔ wordY A (s + 1 + i.val) = 1) ∧
      (i ∈ Slab.wP v ↔ wordX A (s + 1 + i.val) = 1) := by
    intro s v i lt
    constructor
    · unfold Slab.wS boundaryY
      rw [mem_filter, mem_filter, mem_range, pos_val, hN]
      exact ⟨fun h => h.2.2, fun h => ⟨mem_univ _, by omega, h⟩⟩
    · unfold Slab.wP boundaryX
      rw [mem_filter, mem_filter, mem_range, pos_val, hN]
      exact ⟨fun h => h.2.1.2, fun h => ⟨mem_univ _, ⟨by omega, h⟩, by omega⟩⟩
  have ker : wK w = wK w' := by
    refine wK_congr w w' (Finset.ext fun i => ?_) (Finset.ext fun i => ?_)
      ⟨fun _ _ => rfl, fun _ _ => rfl⟩
    · have hi := i.isLt
      have e := words (c + 1 + i.val) (by omega) (by omega)
      rw [(mem w i (by omega)).1, (mem w' i (by omega)).1,
        show Q + c + 1 + i.val = Q + (c + 1 + i.val) by omega, e.2]
    · have hi := i.isLt
      have e := words (c + 1 + i.val) (by omega) (by omega)
      rw [(mem w i (by omega)).2, (mem w' i (by omega)).2,
        show Q + c + 1 + i.val = Q + (c + 1 + i.val) by omega, e.1]
  have e := congrFun (congrFun ker ⟨X - c - 1, by omega⟩) ⟨X + T - c - 1, by omega⟩
  change SkewExistenceAyb.ent (cM hA hN) (c + 1 + (X - c - 1)) (N - (c + 1 + (X + T - c - 1)))
    = SkewExistenceAyb.ent (cM hA hN) (Q + c + 1 + (X - c - 1))
      (N - (Q + c + 1 + (X + T - c - 1))) at e
  rwa [show c + 1 + (X - c - 1) = X by omega, show c + 1 + (X + T - c - 1) = X + T by omega,
    show Q + c + 1 + (X - c - 1) = Q + X by omega,
    show Q + c + 1 + (X + T - c - 1) = Q + X + T by omega] at e

/-- **Relocation on the final strip**, from the natural head of the turned word. -/
theorem relocate_close (hA : IsConnectedSkew A) (hN : SkewGluing.span A = N)
    (H : NaturalHead (rotate A) N Q c b) (strip : N - b < X + T) (cT : c < T) (QX : Q ≤ X)
    (fit : X + T ≤ N) :
    SkewExistenceAyb.ent (cM hA hN) X (N - (X + T))
      = SkewExistenceAyb.ent (cM hA hN) (X - Q) (N - (X - Q + T)) := by
  have hA' := isConnectedSkew_rotate hA
  have hN' : SkewGluing.span (rotate A) = N := span_rotate.trans hN
  have turn : ∀ i j : ℕ, SkewExistenceAyb.ent (cM hA' hN') i j
      = SkewExistenceAyb.ent (cM hA hN) j i := fun i j => by
    rw [show cM hA' hN' = (cM hA hN)ᵀ from cM_rotate hA hN hN', Placements.ent_transpose]
  have key := relocate_open hA' hN' H (X := N - (X + T)) (T := T) (by omega) cT (by omega)
  rw [turn, turn] at key
  rw [show N - (N - (X + T) + T) = X by omega,
    show N - (Q + (N - (X + T)) + T) = X - Q by omega,
    show Q + (N - (X + T)) = N - (X - Q + T) by omega] at key
  exact key

end SkewExistenceAyb.Placements
