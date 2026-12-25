/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.OneShort.NoDropInsideSlab

/-! The leading arm in the fitted first-row tests. -/

namespace SkewExistenceAyb.OneShort

open SkewExistenceAyb SkewExistenceAyb.Induction SkewExistenceAyb.Layers
  SkewExistenceAyb.Placements SkewGluing SkewRestorationClock SkewRestorationClock.Words

/-- In the actual first-row tests of the tied stop, all four leading coefficients in the
padded-arm expression are zero. Thus these tests cannot pay for the desired discrepancy with
the nonzero leading entry at `Q`; a different direction or a positive grade is needed. -/
theorem tied_first_inside_leading_arm_zero {F B : Diagram} {N m Q H : ℕ} {h : Coequal F B N}
    {φ : PowerSeries HField} (S : StopData h φ m Q Q H (H + 1))
    (headF : IsCut F (Q + H)) (headB : IsCut B (Q + H)) :
    ∃ e, H + 1 ≤ e ∧ e < Q + H ∧ IsCut F (Q + e) ∧ IsCut B (Q + e) ∧
      ∀ j, Q + (H + 1) ≤ j → j ≤ Q + e →
        ∃ (R : ∀ i k, i + k + H < N → ent h.xM i k = 0),
        let D := h.board H R
        D.arm 0 (H + 1) = 0 ∧ D.arm 0 (Q + (H + 1)) = 0 ∧
        D.arm 0 (N - (H + 1)) = 0 ∧ D.arm 0 (N - (j - Q)) = 0 ∧
        D.arm 0 (N - j) = 0 ∧
        D.arms H (j - Q - H) (H + 1) (H + 1) (j - Q) 0 = 0 ∧
        D.arms (Q + H) (j - Q - H) (H + 1) (Q + (H + 1)) j 0 = 0 := by
  obtain ⟨e, he, eQ, f, b, first, tests⟩ := tied_first_inside_ordered_tests S headF headB
  have sp := S.span
  have room := S.room
  have tQ := S.tP
  have Q0 := S.Q0
  have stopN : Q + e < N := h.span_left ▸ f.1
  refine ⟨e, he, eQ, f, b, ?_⟩
  intro j jlo jhi
  obtain ⟨R, -⟩ := tests j jlo jhi
  let D := h.board H R
  have key : ∀ i, i ≤ m → ¬Q ∣ i → D.arm 0 i = 0 := by
    intro i im nd
    have z : ent h.xM i (m - i) = 0 := by
      by_contra ne
      exact nd (S.period i im ne)
    change armF (ent h.xM) N H 0 i = 0
    rw [armF, ite_eq_left (by omega), show N + 0 - H - i = m - i by omega, z]
  have ndsmall : ∀ i, 0 < i → i < Q → ¬Q ∣ i := fun i i0 iQ dv => by
    have := Nat.le_of_dvd i0 dv
    omega
  have ndadd : ∀ i, 0 < i → i < Q → ¬Q ∣ Q + i := fun i i0 iQ dv =>
    ndsmall i i0 iQ ((Nat.dvd_add_right (dvd_refl Q)).1 dv)
  have complement : ∀ i, i ≤ m → 0 < m - i → m - i < Q → D.arm 0 i = 0 := by
    intro i im pos small
    have z : ent h.xM (m - i) (m - (m - i)) = 0 := by
      by_contra ne
      exact ndsmall _ pos small (S.period _ (by omega) ne)
    have zi : ent h.xM i (m - i) = 0 := by
      rw [h.ent_skew, show m - (m - i) = i by omega] at z
      exact neg_eq_zero.mp z
    change armF (ent h.xM) N H 0 i = 0
    rw [armF, ite_eq_left (by omega), show N + 0 - H - i = m - i by omega, zi]
  have a : D.arm 0 (H + 1) = 0 := key _ (by omega) (ndsmall _ (by omega) tQ)
  have b' : D.arm 0 (Q + (H + 1)) = 0 := key _ (by omega) (ndadd _ (by omega) tQ)
  have c : D.arm 0 (N - (H + 1)) = 0 := complement _ (by omega) (by omega) (by omega)
  have d : D.arm 0 (N - (j - Q)) = 0 := complement _ (by omega) (by omega) (by omega)
  have f' : D.arm 0 (N - j) = 0 := by
    have v : m - (N - j) = Q + (j - Q - H) := by omega
    have small : 0 < j - Q - H ∧ j - Q - H < Q := by omega
    have nd := ndadd _ small.1 small.2
    have zi : ent h.xM (m - (N - j)) (m - (m - (N - j))) = 0 := by
      by_contra ne
      apply nd
      rw [← v]
      exact S.period _ (by omega) ne
    have z : ent h.xM (N - j) (m - (N - j)) = 0 := by
      rw [h.ent_skew, show m - (m - (N - j)) = N - j by omega] at zi
      exact neg_eq_zero.mp zi
    change armF (ent h.xM) N H 0 (N - j) = 0
    rw [armF, ite_eq_left (by omega), show N + 0 - H - (N - j) = m - (N - j) by omega, z]
  refine ⟨R, a, b', c, d, f', ?_, ?_⟩
  · change D.arms H (j - Q - H) (H + 1) (H + 1) (j - Q) 0 = 0
    simp only [Board.arms, show D.l = N from rfl, a, c, d, zero_mul, sub_zero,
      add_zero]
  · change D.arms (Q + H) (j - Q - H) (H + 1) (Q + (H + 1)) j 0 = 0
    simp only [Board.arms, show D.l = N from rfl, b', c, f', zero_mul, sub_zero,
      add_zero]

end SkewExistenceAyb.OneShort
