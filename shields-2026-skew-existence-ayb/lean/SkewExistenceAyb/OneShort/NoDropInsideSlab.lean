/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.OneShort.NoDropNextSlab
import SkewExistenceAyb.Placements.Domains

/-! The two ordered tests at the first private row of the actual stopped slab. -/

namespace SkewExistenceAyb.OneShort

open SkewExistenceAyb SkewExistenceAyb.Induction SkewExistenceAyb.Layers
  SkewExistenceAyb.Placements SkewGluing SkewRestorationClock SkewRestorationClock.Words

/-- The initial and translated ordered tests at the first post-head row, on the actual fitted
interval through the first stopped cut. Both derivatives vanish, but their complete arm sums and
quadratic terms are retained. -/
theorem tied_first_inside_ordered_tests {F B : Diagram} {N m Q H : ℕ} {h : Coequal F B N}
    {φ : PowerSeries HField} (S : StopData h φ m Q Q H (H + 1))
    (headF : IsCut F (Q + H)) (headB : IsCut B (Q + H)) :
    ∃ e, H + 1 ≤ e ∧ e < Q + H ∧ IsCut F (Q + e) ∧ IsCut B (Q + e) ∧
      (∀ r, H < r → r < e → ¬IsCut F (Q + r)) ∧
      ∀ j, Q + (H + 1) ≤ j → j ≤ Q + e →
        ∃ (R : ∀ i k, i + k + H < N → ent h.xM i k = 0),
        let D := h.board H R
        D.deriv (H + 1) (N - (j - Q)) (N - (H + 1)) = 0 ∧
        D.deriv (Q + (H + 1)) (N - j) (N - (H + 1)) = 0 ∧
        (∑ u ∈ Finset.range (N + H + 1),
          D.arms H (j - Q - H) (H + 1) (H + 1) (j - Q) u) +
            quadPart D.X (H + 1) (N - (j - Q)) (N - (H + 1)) = 0 ∧
        (∑ u ∈ Finset.range (N + H + 1),
          D.arms (Q + H) (j - Q - H) (H + 1) (Q + (H + 1)) j u) +
            quadPart D.X (Q + (H + 1)) (N - j) (N - (H + 1)) = 0 ∧
        (Q + 2 * H < j →
          (∑ u ∈ Finset.range (N + H + 1),
            D.arms H (j - Q - H) (H + 1) (H + 1) (j - Q) u) = 0 ∧
          (∑ u ∈ Finset.range (N + H + 1),
            D.arms (Q + H) (j - Q - H) (H + 1) (Q + (H + 1)) j u) = 0) := by
  obtain ⟨e, he, eQ, f, b, first, words, gain, labels, priv, delta⟩ :=
    tied_first_next_slab S headF headB
  have sp := S.span
  have room := S.room
  have tQ := S.tP
  have stopN : Q + e < N := h.span_left ▸ f.1
  have R : ∀ i k, i + k + H < N → ent h.xM i k = 0 :=
    fun i k hik => S.below i k (by omega) (by omega) (by omega)
  let D := h.board H R
  have zderiv : ∀ a b k, ent h.xM a b = 0 → D.deriv a b k = 0 := by
    intro a b k z
    change ∑ n ∈ Finset.Ico 1 N, ent (hankelInv N (wS h.left)) n k *
      dh n.toPNat' (ent h.xM a b) = 0
    simp [z, dh_zero]
  refine ⟨e, he, eQ, f, b, first, ?_⟩
  intro j jlo jhi
  have jN : j < N := by omega
  have init := rows_below_lag h (D := Q) (by omega) S.lag (show H + 1 < Q from tQ)
    (N - (j - Q))
  have layer : LeadingLayer h φ m Q := ⟨S.lead, S.period⟩
  have trans := row_vanishes layer S.zero S.one sp dvd_rfl (x := Q + (H + 1))
    (j := j) (by omega) (by omega) (by omega) (by omega)
  have d0 := zderiv (H + 1) (N - (j - Q)) (N - (H + 1)) init
  have d1 := zderiv (Q + (H + 1)) (N - j) (N - (H + 1)) trans
  have firstEq := D.ordered_arms (x := (H : ℤ)) (T := j - Q - H) (t := H + 1)
    (I := H + 1) (J := j - Q) (U := N + H + 1)
    (by change ((H + 1 : ℕ) : ℤ) = (H : ℤ) + (H + 1 : ℕ) - H; push_cast; omega)
    (by omega) (by change H + 1 ≤ N; omega)
    (by change j - Q ≤ N; omega) (by omega) (by change H + 1 ≤ N; omega)
    (by change H + N < N + H + 1; omega)
  have secondEq := D.ordered_arms (x := ((Q + H : ℕ) : ℤ)) (T := j - Q - H) (t := H + 1)
    (I := Q + (H + 1)) (J := j) (U := N + H + 1)
    (by change ((Q + (H + 1) : ℕ) : ℤ) =
      ((Q + H : ℕ) : ℤ) + (H + 1 : ℕ) - H; push_cast; omega)
    (by push_cast; omega) (by change Q + (H + 1) ≤ N; omega)
    (by change j ≤ N; omega) (by omega) (by change H + 1 ≤ N; omega)
    (by change H + N < N + H + 1; omega)
  refine ⟨R, d0, d1, firstEq.symm.trans d0, secondEq.symm.trans d1, ?_⟩
  intro long
  have q0 : quadPart D.X (H + 1) (N - (j - Q)) (N - (H + 1)) = 0 :=
    D.quadPart_eq_zero (by change H + 1 + (N - (j - Q)) + (N - (H + 1)) + 2 * H < 2 * N
                           omega)
  have q1 : quadPart D.X (Q + (H + 1)) (N - j) (N - (H + 1)) = 0 :=
    D.quadPart_eq_zero (by change Q + (H + 1) + (N - j) + (N - (H + 1)) + 2 * H < 2 * N
                           omega)
  have dl : D.l = N := rfl
  rw [dl] at firstEq secondEq
  constructor
  · rw [q0, add_zero] at firstEq
    exact firstEq.symm.trans d0
  · rw [q1, add_zero] at secondEq
    exact secondEq.symm.trans d1

end SkewExistenceAyb.OneShort
