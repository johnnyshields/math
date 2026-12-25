/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.OneShort.NoDropMovingDirection
import SkewExistenceAyb.OneShort.NoDropTurnArmPayment

/-! Exact positive-grade remainders at the distinct fitted direction. -/

namespace SkewExistenceAyb.OneShort

open SkewExistenceAyb SkewExistenceAyb.Induction SkewExistenceAyb.Layers
  SkewExistenceAyb.Placements SkewGluing SkewRestorationClock SkewRestorationClock.Words

/-- At the true stop, the positive grades of the initial test pay the actual endpoint
`[C_F]_(H+1, 2Q+H-j)` with the nonzero leading coefficient.  The positive grades of the
shifted test sum to zero.  No equality between these two remainders is assumed. -/
theorem tied_active_endpoint_payment_literal {F B : Diagram} {N m Q H : ℕ} {h : Coequal F B N}
    {φ : PowerSeries HField} (S : StopData h φ m Q Q H (H + 1))
    (headF : IsCut F (Q + H)) (headB : IsCut B (Q + H)) :
    ∃ e, H + 1 ≤ e ∧ e < Q + H ∧ IsCut F (Q + e) ∧ IsCut B (Q + e) ∧
      ∀ j, Q + (H + 1) ≤ j → j ≤ Q + e →
        ∃ (R : ∀ i k, i + k + H < N → ent h.xM i k = 0) (x : ℤ) (T : ℕ),
        let D := h.board H R
        x = (H + 1 : ℕ) + (H : ℤ) - (N - Q : ℕ) ∧
        x < 0 ∧ x + T = (j - Q : ℕ) ∧
        D.arm 0 Q = ent h.xM Q (m - Q) ∧ D.arm 0 Q ≠ 0 ∧
        (∑ u ∈ Finset.Ico 1 (N + H + 1),
          D.arms x T (N - Q) (H + 1) (j - Q) u) =
            ent h.xM Q (m - Q) * ent (cM h.left h.span_left) (H + 1) (2 * Q + H - j) ∧
        (∑ u ∈ Finset.Ico 1 (N + H + 1),
          D.arms (x + Q) T (N - Q) (Q + (H + 1)) j u) = 0 ∧
        (∑ u ∈ Finset.Ico 1 (N + H + 1),
          D.arms x T (N - Q) (H + 1) (j - Q) u) -
        (∑ u ∈ Finset.Ico 1 (N + H + 1),
          D.arms (x + Q) T (N - Q) (Q + (H + 1)) j u) =
            ent h.xM Q (m - Q) * ent (cM h.left h.span_left) (H + 1) (2 * Q + H - j) := by
  obtain ⟨e, he, eQ, f, b, test⟩ := tied_active_moving_direction_literal S headF headB
  have sp := S.span
  have room := S.room
  have tQ := S.tP
  have stopN : Q + e < N := h.span_left ▸ f.1
  refine ⟨e, he, eQ, f, b, ?_⟩
  intro j jlo jhi
  obtain ⟨R, x, T, direction, xn, fit, active, activeNe, form0, form1, out0, cross, out1, sum0, sum1⟩ :=
    test j jlo jhi
  let D := h.board H R
  have endpoint : D.ent (H + 1) ((j - Q : ℕ) + (N - Q : ℕ) - H) =
      ent (cM h.left h.span_left) (H + 1) (2 * Q + H - j) := by
    have ep : (0 : ℤ) ≤ (j - Q : ℕ) + (N - Q : ℕ) - (H : ℤ) := by omega
    have rem : ((N : ℤ) - ((j - Q : ℕ) + (N - Q : ℕ) - (H : ℤ))).toNat =
        2 * Q + H - j := by omega
    change cint (ent (cM h.left h.span_left)) (H + 1)
      ((N : ℤ) - ((j - Q : ℕ) + (N - Q : ℕ) - (H : ℤ))) = _
    rw [cint, ite_eq_left (by omega), show ((H : ℤ) + 1).toNat = H + 1 by omega, rem]
  have split0 := Finset.sum_range_add_sum_Ico
    (fun u => D.arms x T (N - Q) (H + 1) (j - Q) u)
    (show 1 ≤ N + H + 1 by omega)
  have split1 := Finset.sum_range_add_sum_Ico
    (fun u => D.arms (x + Q) T (N - Q) (Q + (H + 1)) j u)
    (show 1 ≤ N + H + 1 by omega)
  simp only [Finset.sum_range_one] at split0 split1
  rw [sum0, form0, out0, zero_sub, active, endpoint] at split0
  rw [sum1, form1, cross, out1, sub_self, mul_zero, zero_add] at split1
  have payment : (∑ u ∈ Finset.Ico 1 (N + H + 1),
      D.arms x T (N - Q) (H + 1) (j - Q) u) =
        ent h.xM Q (m - Q) * ent (cM h.left h.span_left) (H + 1) (2 * Q + H - j) := by
    linear_combination split0
  refine ⟨R, x, T, direction, xn, fit, active, activeNe, payment, split1, ?_⟩
  rw [split1, sub_zero]
  exact payment

/-- The endpoint payment without the explicit origin. -/
theorem tied_active_endpoint_payment {F B : Diagram} {N m Q H : ℕ} {h : Coequal F B N}
    {φ : PowerSeries HField} (S : StopData h φ m Q Q H (H + 1))
    (headF : IsCut F (Q + H)) (headB : IsCut B (Q + H)) :
    ∃ e, H + 1 ≤ e ∧ e < Q + H ∧ IsCut F (Q + e) ∧ IsCut B (Q + e) ∧
      ∀ j, Q + (H + 1) ≤ j → j ≤ Q + e →
        ∃ (R : ∀ i k, i + k + H < N → ent h.xM i k = 0) (x : ℤ) (T : ℕ),
        let D := h.board H R
        x < 0 ∧ x + T = (j - Q : ℕ) ∧
        D.arm 0 Q = ent h.xM Q (m - Q) ∧ D.arm 0 Q ≠ 0 ∧
        (∑ u ∈ Finset.Ico 1 (N + H + 1),
          D.arms x T (N - Q) (H + 1) (j - Q) u) =
            ent h.xM Q (m - Q) * ent (cM h.left h.span_left) (H + 1) (2 * Q + H - j) ∧
        (∑ u ∈ Finset.Ico 1 (N + H + 1),
          D.arms (x + Q) T (N - Q) (Q + (H + 1)) j u) = 0 ∧
        (∑ u ∈ Finset.Ico 1 (N + H + 1),
          D.arms x T (N - Q) (H + 1) (j - Q) u) -
        (∑ u ∈ Finset.Ico 1 (N + H + 1),
          D.arms (x + Q) T (N - Q) (Q + (H + 1)) j u) =
            ent h.xM Q (m - Q) * ent (cM h.left h.span_left) (H + 1) (2 * Q + H - j) := by
  obtain ⟨e, he, eQ, f, b, tests⟩ := tied_active_endpoint_payment_literal S headF headB
  refine ⟨e, he, eQ, f, b, ?_⟩
  intro j jlo jhi
  obtain ⟨R, x, T, -, rest⟩ := tests j jlo jhi
  exact ⟨R, x, T, rest⟩

/-- On the larger physical fit, the true stopped head pays the positive arms; the actual
endpoint on the first word therefore vanishes. This is not a translation statement. -/
theorem tied_active_endpoint_zero {F B : Diagram} {N m Q H : ℕ} {h : Coequal F B N}
    {φ : PowerSeries HField} (S : StopData h φ m Q Q H (H + 1))
    (headF : IsCut F (Q + H)) (headB : IsCut B (Q + H))
    (room : 2 * Q + 2 * H + 3 ≤ N) :
    ∃ e, H + 1 ≤ e ∧ e < Q + H ∧ IsCut F (Q + e) ∧ IsCut B (Q + e) ∧
      ∀ j, Q + (H + 1) ≤ j → j ≤ Q + e →
        ent (cM h.left h.span_left) (H + 1) (2 * Q + H - j) = 0 := by
  obtain ⟨e, he, eQ, f, b, tests⟩ := tied_active_endpoint_payment_literal S headF headB
  have stopN : Q + e < N := h.span_left ▸ f.1
  refine ⟨e, he, eQ, f, b, ?_⟩
  intro j jlo jhi
  obtain ⟨R, x, T, direction, xn, fit, active, activeNe, payment, shifted, delta⟩ :=
    tests j jlo jhi
  have same {G₁ G₂ : Diagram} (eq : G₁ = G₂) (h₁ : Coequal F G₁ N) (h₂ : Coequal F G₂ N) :
      h₁.xM = h₂.xM := by subst eq; rfl
  have back : h.turn.turn.xM = h.xM := same SkewGluing.rotate_rotate _ _
  have R' : ∀ i k, i + k + H < N → ent h.turn.turn.xM i k = 0 := by
    simpa only [back] using R
  have paid := (noDrop_turn_paired_remainders_zero (h := h.turn) R' headF room jlo
    (by omega) direction fit (N + H + 1)).1
  have arm : ∀ x T t I J u, (h.turn.turn.board H R').arms x T t I J u =
      (h.board H R).arms x T t I J u := by
    intro x T t I J u
    simp only [Board.arms, Board.arm, Board.ent, Coequal.board, back]
  have paid' : (∑ u ∈ Finset.Ico 1 (N + H + 1),
      (h.board H R).arms x T (N - Q) (H + 1) (j - Q) u) = 0 := by
    simpa only [arm] using paid
  rw [paid'] at payment
  have ne : ent h.xM Q (m - Q) ≠ 0 := S.active
  exact (mul_eq_zero.mp payment.symm).resolve_left ne

end SkewExistenceAyb.OneShort
