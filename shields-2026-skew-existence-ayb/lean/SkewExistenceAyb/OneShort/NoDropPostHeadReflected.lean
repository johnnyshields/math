/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.OneShort.NoDropPostHeadDifference

/-! The second-family weights at the actual crossing-item closing. -/

namespace SkewExistenceAyb.OneShort

open SkewExistenceAyb SkewExistenceAyb.Induction SkewExistenceAyb.Layers
  SkewExistenceAyb.Placements SkewGluing SkewRestorationClock SkewRestorationClock.Words

/-- An actual cut kills an individual board entry crossing it, including padded endpoints. -/
private theorem board_cut_weight {F B : Diagram} {N H : ℕ} {h : Coequal F B N}
    (R : ∀ i k, i + k + H < N → ent h.xM i k = 0)
    {c i : ℕ} (cut : IsCut F c) (ic : i ≤ c) {y : ℤ} (cy : (c : ℤ) < y) :
    (h.board H R).ent i y = 0 := by
  by_cases yn : y ≤ N
  · have y0 : 0 ≤ y := by omega
    have z : ent (cM h.left h.span_left) i (N - y.toNat) = 0 :=
      cM_eq_zero_of_cut h.left h.span_left cut ic (by omega) (by omega)
    change cint (ent (cM h.left h.span_left)) i ((N : ℤ) - y) = 0
    rw [cint, ite_eq_left (by omega), Int.toNat_natCast,
      show ((N : ℤ) - y).toNat = N - y.toNat by omega, z]
  · change cint (ent (cM h.left h.span_left)) i ((N : ℤ) - y) = 0
    rw [cint, ite_eq_right (by omega)]

/-- At the actual fitted item closing `j=Q+z`, every initial second-family weight is zero
across the item's true closing.  The shifted weights are paid after the true stop; earlier
grades remain inside it.  Quadratics are discarded only when `z>2H`. -/
theorem crossing_second_family_cutoff {F B : Diagram} {N m Q H : ℕ}
    {h : Coequal F B N} {φ : PowerSeries HField} (S : StopData h φ m Q Q H (Q - 1))
    (headF : IsCut F (Q + H)) (headB : IsCut B (Q + H)) (notCut : ¬IsCut F H) :
    ∃ (a z : ℕ) (D₀ : Diagram) (I : ItemOf F a (z - a) D₀) (e : ℕ),
      1 ≤ a ∧ a ≤ H ∧ H < z ∧ z ≤ Q - 1 ∧
      ent (cM h.left h.span_left) a (N - z) = -(chi I.connected)⁻¹ ∧
      ent (cM h.left h.span_left) a (N - z) ≠ 0 ∧
      H + 1 ≤ e ∧ e < Q + H ∧ IsCut F (Q + e) ∧ IsCut B (Q + e) ∧
      ((¬(∀ k, H < k → k ≤ e → wordX F (Q + k) = wordX F k ∧
          wordY F (Q + k) = wordY F k)) →
        ∃ r, H < r ∧ r ≤ e ∧
          ¬(wordX F (Q + r) = wordX F r ∧ wordY F (Q + r) = wordY F r) ∧
          ∀ k, H < k → k < r → wordX F (Q + k) = wordX F k ∧
            wordY F (Q + k) = wordY F k) ∧
      (z ≤ e → ∃ (R : ∀ i k, i + k + H < N → ent h.xM i k = 0),
        let D := h.board H R
        (∀ u : ℕ, D.ent (H + 1) ((z : ℤ) + 1 + u) = 0) ∧
        (∀ u : ℕ, e - z ≤ u → D.ent (Q + (H + 1)) ((Q + z : ℕ) + (1 : ℤ) + u) = 0) ∧
        (∀ u : ℕ, (D.arm u (N - z) + D.arm u (N - (H + 1))) *
          D.ent (H + 1) ((z : ℤ) + 1 + u) = 0) ∧
        (∀ u : ℕ, e - z ≤ u →
          (D.arm u (N - (Q + z)) + D.arm u (N - (H + 1))) *
            D.ent (Q + (H + 1)) ((Q + z : ℕ) + (1 : ℤ) + u) = 0) ∧
        D.arm 0 (N - (Q + z)) + D.arm 0 (N - (H + 1)) = 0 ∧
        (e ≤ z + 1 → ∀ u : ℕ,
          (D.arm u (N - (Q + z)) + D.arm u (N - (H + 1))) *
            D.ent (Q + (H + 1)) ((Q + z : ℕ) + (1 : ℤ) + u) = 0) ∧
        (∀ u : ℕ, u < e - z → (Q + z : ℕ) + (1 : ℤ) + u ≤ Q + e) ∧
        (z > 2 * H →
          quadPart D.X (H + 1) (N - z) (N - (H + 1)) = 0 ∧
          quadPart D.X (Q + (H + 1)) (N - (Q + z)) (N - (H + 1)) = 0) ∧
        (∑ u ∈ Finset.range (N + H + 1),
          D.arms H (z - H) (H + 1) (H + 1) z u) +
            quadPart D.X (H + 1) (N - z) (N - (H + 1)) = 0 ∧
        (∑ u ∈ Finset.range (N + H + 1),
          D.arms (Q + H) (z - H) (H + 1) (Q + (H + 1)) (Q + z) u) +
            quadPart D.X (Q + (H + 1)) (N - (Q + z)) (N - (H + 1)) = 0) := by
  obtain ⟨a, z, D₀, I, e, a1, aH, Hz, zQ, itemF, itemB, extreme, extremeNe,
    shiftedZero, he, eQ, stopF, stopB, words, mismatch, border, tests⟩ :=
      crossing_border_and_post_head_tests S headF headB notCut
  refine ⟨a, z, D₀, I, e, a1, aH, Hz, zQ, extreme, extremeNe, he, eQ, stopF, stopB,
    mismatch, ?_⟩
  intro ze
  obtain ⟨R, eq0, eq1⟩ := tests (Q + z) (by omega) (by omega)
  let D := h.board H R
  have itemCut : IsCut F z := by
    have c := I.cut_right
    rwa [show a + (z - a) = z by omega] at c
  have sp := S.span
  have room := S.room
  have stopN : Q + e < N := h.span_left ▸ stopF.1
  have q0 (long : z > 2 * H) : quadPart D.X (H + 1) (N - z) (N - (H + 1)) = 0 :=
    D.quadPart_eq_zero (by change H + 1 + (N - z) + (N - (H + 1)) + 2 * H < 2 * N; omega)
  have q1 (long : z > 2 * H) :
      quadPart D.X (Q + (H + 1)) (N - (Q + z)) (N - (H + 1)) = 0 :=
    D.quadPart_eq_zero (by change Q + (H + 1) + (N - (Q + z)) + (N - (H + 1)) + 2 * H < 2 * N; omega)
  have initialWeight : ∀ u : ℕ, D.ent (H + 1) ((z : ℤ) + 1 + u) = 0 := by
    intro u
    exact board_cut_weight R (c := z) (i := H + 1) itemCut (by omega)
      (y := (z : ℤ) + 1 + u) (by omega)
  have shiftedWeight : ∀ u : ℕ, e - z ≤ u →
      D.ent (Q + (H + 1)) ((Q + z : ℕ) + (1 : ℤ) + u) = 0 := by
    intro u hu
    exact board_cut_weight R (c := Q + e) (i := Q + (H + 1)) stopF (by omega)
      (y := (Q + z : ℕ) + (1 : ℤ) + u) (by omega)
  have complement : ∀ i, i ≤ m → ¬Q ∣ m - i → D.arm 0 i = 0 := by
    intro i im nd
    have z' : ent h.xM (m - i) (m - (m - i)) = 0 := by
      by_contra ne
      exact nd (S.period (m - i) (by omega) ne)
    have zi : ent h.xM i (m - i) = 0 := by
      rw [h.ent_skew, show m - (m - i) = i by omega] at z'
      exact neg_eq_zero.mp z'
    change armF (ent h.xM) N H 0 i = 0
    rw [armF, ite_eq_left (by omega), show N + 0 - H - i = m - i by omega, zi]
  have ndsmall : ∀ i, 0 < i → i < Q → ¬Q ∣ i := fun i pos lt div => by
    have := Nat.le_of_dvd pos div
    omega
  have nd1 : ¬Q ∣ m - (N - (Q + z)) := by
    rw [show m - (N - (Q + z)) = Q + (z - H) by omega]
    intro div
    exact ndsmall (z - H) (by omega) (by omega) ((Nat.dvd_add_right (dvd_refl Q)).1 div)
  have nd2 : ¬Q ∣ m - (N - (H + 1)) := by
    rw [show m - (N - (H + 1)) = 1 by omega]
    exact ndsmall 1 (by omega) (by omega)
  have lead0 : D.arm 0 (N - (Q + z)) + D.arm 0 (N - (H + 1)) = 0 := by
    rw [complement (N - (Q + z)) (by omega) nd1,
      complement (N - (H + 1)) (by omega) nd2, add_zero]
  refine ⟨R, initialWeight, shiftedWeight, ?_, ?_, lead0, ?_, ?_,
    fun long => ⟨q0 long, q1 long⟩, ?_, ?_⟩
  · intro u
    rw [initialWeight u, mul_zero]
  · intro u hu
    rw [shiftedWeight u hu, mul_zero]
  · intro close u
    rcases Nat.eq_zero_or_pos u with rfl | up
    · rw [lead0, zero_mul]
    · rw [shiftedWeight u (by omega), mul_zero]
  · intro u hu
    omega
  · simpa only [Nat.add_sub_cancel_left] using eq0
  · simpa only [Nat.add_sub_cancel_left] using eq1

end SkewExistenceAyb.OneShort
