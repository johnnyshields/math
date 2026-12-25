/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.OneShort.NoDropLongArmPayment

/-! A different fitted derivative direction with the actual active leading arm. -/

namespace SkewExistenceAyb.OneShort

open SkewExistenceAyb SkewExistenceAyb.Induction SkewExistenceAyb.Layers
  SkewExistenceAyb.Placements SkewGluing SkewRestorationClock SkewRestorationClock.Words

/-- The derivative direction `t = N - Q` puts the nonzero physical leading entry in the
zero-grade padded arm.  Both tests fit through the actual stop; no other arm is discarded. -/
theorem tied_active_moving_direction_literal {F B : Diagram} {N m Q H : ℕ} {h : Coequal F B N}
    {φ : PowerSeries HField} (S : StopData h φ m Q Q H (H + 1))
    (headF : IsCut F (Q + H)) (headB : IsCut B (Q + H)) :
    ∃ e, H + 1 ≤ e ∧ e < Q + H ∧ IsCut F (Q + e) ∧ IsCut B (Q + e) ∧
      ∀ j, Q + (H + 1) ≤ j → j ≤ Q + e →
        ∃ (R : ∀ i k, i + k + H < N → ent h.xM i k = 0) (x : ℤ) (T : ℕ),
        let D := h.board H R
        x = (H + 1 : ℕ) + (H : ℤ) - (N - Q : ℕ) ∧
        x < 0 ∧ x + T = (j - Q : ℕ) ∧
        D.arm 0 Q = ent h.xM Q (m - Q) ∧ D.arm 0 Q ≠ 0 ∧
        D.arms x T (N - Q) (H + 1) (j - Q) 0 =
          D.arm 0 Q * (D.ent x (j - Q) -
            D.ent (H + 1) ((j - Q : ℕ) + (N - Q : ℕ) - H)) ∧
        D.arms (x + Q) T (N - Q) (Q + (H + 1)) j 0 =
          D.arm 0 Q * (D.ent (x + Q) j -
            D.ent (Q + (H + 1)) ((j : ℤ) + (N - Q : ℕ) - H)) ∧
        D.ent x (j - Q) = 0 ∧ D.ent (x + Q) j = 0 ∧
        D.ent (Q + (H + 1)) ((j : ℤ) + (N - Q : ℕ) - H) = 0 ∧
        (∑ u ∈ Finset.range (N + H + 1), D.arms x T (N - Q) (H + 1) (j - Q) u) = 0 ∧
        (∑ u ∈ Finset.range (N + H + 1), D.arms (x + Q) T (N - Q)
          (Q + (H + 1)) j u) = 0 := by
  obtain ⟨e, he, eQ, f, b, tests⟩ := tied_first_inside_leading_arm_zero S headF headB
  have sp := S.span
  have room := S.room
  have tQ := S.tP
  have Q0 := S.Q0
  have stopN : Q + e < N := h.span_left ▸ f.1
  refine ⟨e, he, eQ, f, b, ?_⟩
  intro j jlo jhi
  obtain ⟨R, a, a', _, d, d', _, _⟩ := tests j jlo jhi
  let D := h.board H R
  let x : ℤ := (H + 1 : ℕ) + (H : ℤ) - (N - Q : ℕ)
  let T : ℕ := (((j - Q : ℕ) : ℤ) - x).toNat
  have xneg : x < 0 := by dsimp [x]; omega
  have tx : x + T = ((j - Q : ℕ) : ℤ) := by dsimp [T]; omega
  have active : D.arm 0 Q = ent h.xM Q (m - Q) := by
    change armF (ent h.xM) N H 0 Q = _
    rw [armF, ite_eq_left (by omega), show N + 0 - H - Q = m - Q by omega]
  have k : N - (N - Q) = Q := by omega
  have a0 : D.arm 0 (H + 1) = 0 := a
  have a1 : D.arm 0 (Q + (H + 1)) = 0 := a'
  have d0 : D.arm 0 (N - (j - Q)) = 0 := d
  have d1 : D.arm 0 (N - j) = 0 := d'
  have formula0 : D.arms x T (N - Q) (H + 1) (j - Q) 0 =
      D.arm 0 Q * (D.ent x (j - Q) -
        D.ent (H + 1) ((j - Q : ℕ) + (N - Q : ℕ) - H)) := by
    simp only [Board.arms, show D.l = N from rfl, show D.e = H from rfl,
      k, a0, d0, zero_add, add_zero, zero_mul, sub_zero]
    simp only [Nat.cast_sub (show Q ≤ j by omega), Nat.cast_add, Nat.cast_one]
    ring_nf
  have formula1 : D.arms (x + Q) T (N - Q) (Q + (H + 1)) j 0 =
      D.arm 0 Q * (D.ent (x + Q) j - D.ent (Q + (H + 1)) ((j : ℤ) + (N - Q : ℕ) - H)) := by
    simp only [Board.arms, show D.l = N from rfl, show D.e = H from rfl,
      k, a1, d1, zero_add, add_zero, zero_mul, sub_zero]
    simp only [Nat.cast_add, Nat.cast_one]
    ring_nf
  have outside0 : D.ent x (j - Q) = 0 := by
    simp only [Board.ent, cint, ite_eq_right (by omega : ¬(0 ≤ x ∧ 0 ≤ (D.l : ℤ) - (j - Q)))]
  have crossed : D.ent (x + Q) j = 0 := by
    by_cases hx : 0 ≤ x + Q
    · have cut : ent (cM h.left h.span_left) (x + Q).toNat (N - j) = 0 :=
        cM_eq_zero_of_cut h.left h.span_left headF (by omega) (by omega) (by omega)
      unfold Board.ent cint
      rw [show D.l = N from rfl, ite_eq_left ⟨hx, by omega⟩,
        show ((N : ℤ) - j).toNat = N - j by omega]
      exact cut
    · unfold Board.ent cint
      rw [ite_eq_right (by omega : ¬(0 ≤ x + Q ∧ 0 ≤ (D.l : ℤ) - j))]
  have outside1 : D.ent (Q + (H + 1)) ((j : ℤ) + (N - Q : ℕ) - H) = 0 := by
    have neg : (N : ℤ) - ((j : ℤ) + (N - Q : ℕ) - H) < 0 := by omega
    simp only [Board.ent, show D.l = N from rfl, cint]
    split_ifs with cond
    · omega
    · rfl
  have R0 : ent h.xM (H + 1) (N - (j - Q)) = 0 :=
    rows_below_lag h (D := Q) (by omega) S.lag tQ _
  have layer : LeadingLayer h φ m Q := ⟨S.lead, S.period⟩
  have R1 : ent h.xM (Q + (H + 1)) (N - j) = 0 :=
    row_vanishes layer S.zero S.one sp dvd_rfl (by omega) (by omega) (by omega) (by omega)
  have deriv0 : D.deriv (H + 1) (N - (j - Q)) Q = 0 := by
    change ∑ n ∈ Finset.Ico 1 N, ent (hankelInv N (wS h.left)) n Q *
      dh n.toPNat' (ent h.xM (H + 1) (N - (j - Q))) = 0
    simp [R0, dh_zero]
  have deriv1 : D.deriv (Q + (H + 1)) (N - j) Q = 0 := by
    change ∑ n ∈ Finset.Ico 1 N, ent (hankelInv N (wS h.left)) n Q *
      dh n.toPNat' (ent h.xM (Q + (H + 1)) (N - j)) = 0
    simp [R1, dh_zero]
  have i0 : ((H + 1 : ℕ) : ℤ) = x + (N - Q : ℕ) - H := by dsimp [x]; omega
  have i1 : ((Q + (H + 1) : ℕ) : ℤ) = x + Q + (N - Q : ℕ) - H := by dsimp [x]; omega
  have j1 : (j : ℤ) = x + Q + T := by omega
  have ordered0 := D.ordered_arms (x := x) (T := T) (t := N - Q) (I := H + 1)
    (J := j - Q) (U := N + H + 1) (by change _ = x + (N - Q : ℕ) - H; exact i0)
    tx.symm (by change H + 1 ≤ N; omega) (by change j - Q ≤ N; omega)
    (by omega) (by change N - Q ≤ N; omega) (by change H + N < N + H + 1; omega)
  have ordered1 := D.ordered_arms (x := x + Q) (T := T) (t := N - Q) (I := Q + (H + 1))
    (J := j) (U := N + H + 1) (by change _ = x + Q + (N - Q : ℕ) - H; exact i1)
    j1 (by change Q + (H + 1) ≤ N; omega) (by change j ≤ N; omega)
    (by omega) (by change N - Q ≤ N; omega) (by change H + N < N + H + 1; omega)
  have quad0 : quadPart D.X (H + 1) (N - (j - Q)) Q = 0 :=
    D.quadPart_eq_zero (by change H + 1 + (N - (j - Q)) + Q + 2 * H < 2 * N; omega)
  have quad1 : quadPart D.X (Q + (H + 1)) (N - j) Q = 0 :=
    D.quadPart_eq_zero (by change Q + (H + 1) + (N - j) + Q + 2 * H < 2 * N; omega)
  have dl : D.l = N := rfl
  rw [dl, k, quad0, add_zero] at ordered0
  rw [dl, k, quad1, add_zero] at ordered1
  exact ⟨R, x, T, rfl, xneg, tx, active, by rw [active]; exact S.active, formula0, formula1,
    outside0, crossed, outside1, ordered0.symm.trans deriv0, ordered1.symm.trans deriv1⟩

/-- The same fitted direction, without recording the explicit value of its origin. -/
theorem tied_active_moving_direction {F B : Diagram} {N m Q H : ℕ} {h : Coequal F B N}
    {φ : PowerSeries HField} (S : StopData h φ m Q Q H (H + 1))
    (headF : IsCut F (Q + H)) (headB : IsCut B (Q + H)) :
    ∃ e, H + 1 ≤ e ∧ e < Q + H ∧ IsCut F (Q + e) ∧ IsCut B (Q + e) ∧
      ∀ j, Q + (H + 1) ≤ j → j ≤ Q + e →
        ∃ (R : ∀ i k, i + k + H < N → ent h.xM i k = 0) (x : ℤ) (T : ℕ),
        let D := h.board H R
        x < 0 ∧ x + T = (j - Q : ℕ) ∧
        D.arm 0 Q = ent h.xM Q (m - Q) ∧ D.arm 0 Q ≠ 0 ∧
        D.arms x T (N - Q) (H + 1) (j - Q) 0 =
          D.arm 0 Q * (D.ent x (j - Q) -
            D.ent (H + 1) ((j - Q : ℕ) + (N - Q : ℕ) - H)) ∧
        D.arms (x + Q) T (N - Q) (Q + (H + 1)) j 0 =
          D.arm 0 Q * (D.ent (x + Q) j -
            D.ent (Q + (H + 1)) ((j : ℤ) + (N - Q : ℕ) - H)) ∧
        D.ent x (j - Q) = 0 ∧ D.ent (x + Q) j = 0 ∧
        D.ent (Q + (H + 1)) ((j : ℤ) + (N - Q : ℕ) - H) = 0 ∧
        (∑ u ∈ Finset.range (N + H + 1), D.arms x T (N - Q) (H + 1) (j - Q) u) = 0 ∧
        (∑ u ∈ Finset.range (N + H + 1), D.arms (x + Q) T (N - Q)
          (Q + (H + 1)) j u) = 0 := by
  obtain ⟨e, he, eQ, f, b, tests⟩ := tied_active_moving_direction_literal S headF headB
  refine ⟨e, he, eQ, f, b, ?_⟩
  intro j jlo jhi
  obtain ⟨R, x, T, -, rest⟩ := tests j jlo jhi
  exact ⟨R, x, T, rest⟩

end SkewExistenceAyb.OneShort
