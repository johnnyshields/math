/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.OneShort.NoDropPostHeadResidual

/-! The true quadratic terms on the first private post-head row. -/

namespace SkewExistenceAyb.OneShort

open SkewExistenceAyb SkewExistenceAyb.Induction SkewExistenceAyb.Layers
  SkewExistenceAyb.Top SkewExistenceAyb.Placements SkewGluing
  SkewRestorationClock SkewRestorationClock.Words
open PowerSeries (coeff)

/-- Physical low and high row clearance eliminates each quadratic summand on both first-row
tests. On the shifted row the only possible middle index is `Q`, whose partner is low. -/
theorem physical_first_row_quadratic_zero {F B : Diagram} {N Q H : ℕ}
    {h : Coequal F B N} (_Q0 : 0 < Q) (QN : Q ≤ N) (Hq : H + 1 < Q)
    (lag : ∀ i < Q, uA h.left i = uA h.right i)
    (rows : ∀ w, 0 < w → w < Q → ∀ j ≤ N, ent h.xM (Q + w) j = 0)
    (R : ∀ i k, i + k + H < N → ent h.xM i k = 0) :
    ∀ b k, let D := h.board H R
      (∀ p ≤ H + 1, D.X p b = 0) ∧
      (∀ p ≤ Q + (H + 1), p ≠ Q → D.X p b = 0) ∧
      (∀ p ≤ H + 1, D.X (H + 1 - p) k * D.X p b = 0) ∧
      (∀ p ≤ Q + (H + 1), D.X (Q + (H + 1) - p) k * D.X p b = 0) ∧
      quadPart D.X (H + 1) b k = 0 ∧ quadPart D.X (Q + (H + 1)) b k = 0 := by
  intro b k
  dsimp only
  let D := h.board H R
  have low : ∀ i < Q, ∀ j, D.X i j = 0 := fun i hi j =>
    rows_below_lag h QN lag hi j
  have high : ∀ w, 0 < w → w < Q → ∀ j, D.X (Q + w) j = 0 := by
    intro w w0 wQ j
    by_cases jN : j ≤ N
    · exact rows w w0 wQ j jN
    · change ent h.xM (Q + w) j = 0
      unfold ent
      exact dite_eq_right (by omega)
  have lowSupp : ∀ p ≤ H + 1, D.X p b = 0 := fun p hp => low p (by omega) b
  have support : ∀ p ≤ Q + (H + 1), p ≠ Q → D.X p b = 0 := by
    intro p pp pQ
    by_cases psmall : p < Q
    · exact low p psmall b
    · have w : 0 < p - Q ∧ p - Q < Q := by omega
      have eq : Q + (p - Q) = p := by omega
      rw [← eq]
      exact high (p - Q) w.1 w.2 b
  have cross0 : ∀ p ≤ H + 1, D.X (H + 1 - p) k * D.X p b = 0 := by
    intro p hp
    rw [lowSupp p hp, mul_zero]
  have cross1 : ∀ p ≤ Q + (H + 1), D.X (Q + (H + 1) - p) k * D.X p b = 0 := by
    intro p hp
    by_cases pQ : p = Q
    · subst p
      rw [show Q + (H + 1) - Q = H + 1 by omega, low (H + 1) Hq k, zero_mul]
    · rw [support p hp pQ, mul_zero]
  have qzero : ∀ a, (∀ j, D.X a j = 0) →
      (∀ p ≤ a, D.X (a - p) k * D.X p b = 0) → quadPart D.X a b k = 0 := by
    intro a row cross
    unfold quadPart
    have s0 : (∑ p ∈ Finset.range (k + 1), D.X a p * D.X (k - p) b) = 0 := by
      apply Finset.sum_eq_zero
      intro p hp
      rw [row p, zero_mul]
    have s1 : (∑ p ∈ Finset.range (b + 1), D.X a p * D.X (b - p) k) = 0 := by
      apply Finset.sum_eq_zero
      intro p hp
      rw [row p, zero_mul]
    have s2 : (∑ p ∈ Finset.range (a + 1), D.X (a - p) k * D.X p b) = 0 := by
      apply Finset.sum_eq_zero
      intro p hp
      exact cross p (by simpa using Finset.mem_range.mp hp)
    rw [s0, s1, s2, zero_add, sub_self]
  refine ⟨lowSupp, support, cross0, cross1, ?_, ?_⟩
  · exact qzero (H + 1) (low (H + 1) Hq) cross0
  · exact qzero (Q + (H + 1)) (high (H + 1) (by omega) Hq) cross1

private theorem board_nonpositive {F B : Diagram} {N H : ℕ} {h : Coequal F B N}
    (R : ∀ i k, i + k + H < N → ent h.xM i k = 0) {x y : ℤ} (hx : x ≤ 0) :
    (h.board H R).ent x y = 0 := by
  by_cases neg : x < 0
  · change cint (ent (cM h.left h.span_left)) x ((N : ℤ) - y) = 0
    rw [cint, ite_eq_right (by omega)]
  · have x0 : x = 0 := by omega
    subst x
    change cint (ent (cM h.left h.span_left)) 0 ((N : ℤ) - y) = 0
    unfold cint
    split_ifs
    · simp only [Int.toNat_zero, ent_cM_row_zero]
    · rfl

private theorem board_cross_cut {F B : Diagram} {N H c : ℕ} {h : Coequal F B N}
    (R : ∀ i k, i + k + H < N → ent h.xM i k = 0) (cut : IsCut F c)
    {x y : ℤ} (xc : x ≤ c) (cy : (c : ℤ) < y) : (h.board H R).ent x y = 0 := by
  by_cases inside : 0 ≤ x ∧ y ≤ N
  · have cut0 : ent (cM h.left h.span_left) x.toNat (N - y.toNat) = 0 :=
      cM_eq_zero_of_cut h.left h.span_left cut (by omega) (by omega) (by omega)
    change cint (ent (cM h.left h.span_left)) x ((N : ℤ) - y) = 0
    rw [cint, ite_eq_left (by omega), show ((N : ℤ) - y).toNat = N - y.toNat by omega, cut0]
  · change cint (ent (cM h.left h.span_left)) x ((N : ℤ) - y) = 0
    rw [cint, ite_eq_right (by omega)]

/-- The short fitted tests are blind: each grade vanishes on both placements after the paid
second family is supplied. This does not identify any translated kernel value. -/
theorem short_first_row_arms_zero {F B : Diagram} {N m Q H z : ℕ}
    {h : Coequal F B N} {φ : PowerSeries HField}
    (S : StopData h φ m Q Q H (Q - 1)) (headF : IsCut F (Q + H))
    (Hq : H + 1 < Q) (Hz : H < z) (short : z ≤ 2 * H)
    (rows : ∀ w, 0 < w → w < Q → ∀ j ≤ N, ent h.xM (Q + w) j = 0)
    (R : ∀ i k, i + k + H < N → ent h.xM i k = 0)
    (second0 : ∀ u : ℕ, ((h.board H R).arm u (N - z) + (h.board H R).arm u (N - (H + 1))) *
      (h.board H R).ent (H + 1) ((z : ℤ) + 1 + u) = 0)
    (second1 : ∀ u : ℕ, ((h.board H R).arm u (N - (Q + z)) + (h.board H R).arm u (N - (H + 1))) *
      (h.board H R).ent (Q + (H + 1)) ((Q + z : ℕ) + (1 : ℤ) + u) = 0) :
    ∀ u, (h.board H R).arms H (z - H) (H + 1) (H + 1) z u = 0 ∧
      (h.board H R).arms (Q + H) (z - H) (H + 1) (Q + (H + 1)) (Q + z) u = 0 := by
  let D := h.board H R
  have sp := S.span
  have room := S.room
  have stopN : Q + H < N := h.span_left ▸ headF.1
  have lowArm : ∀ u, D.arm u (H + 1) = 0 := by
    intro u
    change armF (ent h.xM) N H u (H + 1) = 0
    unfold armF
    split_ifs
    · exact rows_below_lag h (D := Q) (by omega) S.lag Hq _
    · rfl
  have highArm : ∀ u, D.arm u (Q + (H + 1)) = 0 := by
    intro u
    change armF (ent h.xM) N H u (Q + (H + 1)) = 0
    unfold armF
    split_ifs
    · by_cases inN : N + u - H - (Q + (H + 1)) ≤ N
      · exact rows (H + 1) (by omega) Hq _ inN
      · unfold ent
        exact dite_eq_right (by omega)
    · rfl
  have farArm : ∀ u, u ≤ H → D.arm u (N - (H + 1)) = 0 := by
    intro u uH
    change armF (ent h.xM) N H u (N - (H + 1)) = 0
    unfold armF
    split_ifs
    · rw [show N + u - H - (N - (H + 1)) = u + 1 by omega,
        h.ent_skew, rows_below_lag h (D := Q) (by omega) S.lag (by omega), neg_zero]
    · rfl
  have first0 : ∀ u, (D.arm u (H + 1) + D.arm u (N - (H + 1))) *
      D.ent ((H : ℤ) - u) z = 0 := by
    intro u
    by_cases uH : u ≤ H
    · rw [lowArm u, farArm u uH, add_zero, zero_mul]
    · rw [board_nonpositive R (by omega : (H : ℤ) - u ≤ 0), mul_zero]
  have first1 : ∀ u, (D.arm u (Q + (H + 1)) + D.arm u (N - (H + 1))) *
      D.ent ((Q + H : ℕ) - (u : ℤ)) (Q + z) = 0 := by
    intro u
    rw [board_cross_cut R headF (by omega : ((Q + H : ℕ) : ℤ) - u ≤ Q + H)
      (by omega : (Q + H : ℤ) < Q + z), mul_zero]
  have third0 : ∀ u, D.arm u (N - z) *
      D.ent ((H + 1 : ℤ) - (z - H : ℕ) - u) (H + 1) = 0 := by
    intro u
    by_cases exterior : (H + 1 : ℤ) - (z - H : ℕ) - u ≤ 0
    · rw [board_nonpositive R exterior, mul_zero]
    · have w0 : 0 < z + u - H := by omega
      have wQ : z + u - H < Q := by omega
      have arm : D.arm u (N - z) = 0 := by
        change armF (ent h.xM) N H u (N - z) = 0
        unfold armF
        split_ifs
        · rw [show N + u - H - (N - z) = z + u - H by omega, h.ent_skew,
            rows_below_lag h (D := Q) (by omega) S.lag wQ _, neg_zero]
        · rfl
      rw [arm, zero_mul]
  have third1 : ∀ u, D.arm u (N - (Q + z)) *
      D.ent ((H + 1 : ℤ) - (z - H : ℕ) - u) (H + 1) = 0 := by
    intro u
    by_cases exterior : (H + 1 : ℤ) - (z - H : ℕ) - u ≤ 0
    · rw [board_nonpositive R exterior, mul_zero]
    · have w0 : 0 < z + u - H := by omega
      have wQ : z + u - H < Q := by omega
      have arm : D.arm u (N - (Q + z)) = 0 := by
        change armF (ent h.xM) N H u (N - (Q + z)) = 0
        unfold armF
        split_ifs
        · have jN : N - (Q + z) ≤ N := by omega
          rw [show N + u - H - (N - (Q + z)) = Q + (z + u - H) by omega, h.ent_skew,
            rows (z + u - H) w0 wQ (N - (Q + z)) jN, neg_zero]
        · rfl
      rw [arm, zero_mul]
  intro u
  have f0 := first0 u
  have f1 := first1 u
  have s0 := second0 u
  have s1 := second1 u
  have c0 := third0 u
  have c1 := third1 u
  simp only [Nat.cast_add] at f1 s1
  constructor
  · change D.arms H (z - H) (H + 1) (H + 1) z u = 0
    simp only [Board.arms, show D.l = N from rfl, show D.e = H from rfl, Nat.cast_add, Nat.cast_one]
    rw [show (z : ℤ) + ((H : ℤ) + 1) - H + u = (z : ℤ) + 1 + u by ring,
      f0, s0, c0, lowArm u, zero_mul]
    simp
  · change D.arms (Q + H) (z - H) (H + 1) (Q + (H + 1)) (Q + z) u = 0
    simp only [Board.arms, show D.l = N from rfl, show D.e = H from rfl, Nat.cast_add, Nat.cast_one]
    rw [show (Q : ℤ) + z + ((H : ℤ) + 1) - H + u = (Q : ℤ) + z + 1 + u by ring,
      f1, s1, c1, highArm u, zero_mul]
    simp

/-- The first private-row quadratic terms vanish on the true fitted crossing-item stop. -/
def ShortCrossingQuadratic {F B : Diagram} {N : ℕ} (h : Coequal F B N) (Q H : ℕ) : Prop :=
  ∃ a z e, 1 ≤ a ∧ a ≤ H ∧ H < z ∧ z ≤ Q - 1 ∧
    ent (cM h.left h.span_left) a (N - z) ≠ 0 ∧
    H + 1 ≤ e ∧ e < Q + H ∧ IsCut F (Q + e) ∧ IsCut B (Q + e) ∧
    (z ≤ e → z ≤ 2 * H → ∃ (R : ∀ i k, i + k + H < N → ent h.xM i k = 0),
      let D := h.board H R
      (∀ p ≤ H + 1, D.X p (N - z) = 0) ∧
      (∀ p ≤ Q + (H + 1), p ≠ Q → D.X p (N - (Q + z)) = 0) ∧
      (∀ p ≤ Q + (H + 1),
        D.X (Q + (H + 1) - p) (N - (H + 1)) * D.X p (N - (Q + z)) = 0) ∧
      quadPart D.X (H + 1) (N - z) (N - (H + 1)) = 0 ∧
      quadPart D.X (Q + (H + 1)) (N - (Q + z)) (N - (H + 1)) = 0 ∧
      (∑ u ∈ Finset.range (N + H + 1),
        D.arms H (z - H) (H + 1) (H + 1) z u) = 0 ∧
      (∑ u ∈ Finset.range (N + H + 1),
        D.arms (Q + H) (z - H) (H + 1) (Q + (H + 1)) (Q + z) u) = 0 ∧
      ∀ u, D.arms H (z - H) (H + 1) (H + 1) z u = 0 ∧
        D.arms (Q + H) (z - H) (H + 1) (Q + (H + 1)) (Q + z) u = 0)

/-- The actual `CaseA` table supplies the stop and physical high rows; no translated word
or initial cut is used. -/
theorem short_crossing_quadratic_of_caseA {F B : Diagram} {N m n Q t q₀ : ℕ}
    {h : Coequal F B N} {X' Y' : ℕ → ℕ → HField} {φ : PowerSeries HField}
    (FM : FirstMarkBelow N) (OB : OrientedBelow N) (pair : IsNonrotationPair F B)
    (mN : m < N) (nm : n ≤ m) (lose : TwoReadingsLose F B)
    (data : Entry h m n Q t Q q₀)
    (interior : ∃ a, Q < a ∧ a < m - Q ∧ diagList (ent h.xM) m a ≠ 0)
    (ch : Changed (ent h.xM) (ent h.turn.xM) X' Y')
    (low : ∀ i ≤ N, ∀ j ≤ N, m < i + j → i + j ≤ N → X' i j = 0)
    (h0 : PowerSeries.constantCoeff φ = 0) (h1 : coeff 1 φ = 1)
    (gcd : AddSubgroup.closure (Function.support (intList (diagList (ent h.xM) m))) =
      AddSubgroup.zmultiples (Q : ℤ))
    (norm : ∀ u, 0 < u → u < Q → substXY φ X' (m - Q) (Q + u) = 0)
    (empty : CaseA (boxX X' m φ) (m : ℤ) Q Q) (notCut : ¬IsCut F (N - m)) :
    ShortCrossingQuadratic h Q (N - m) := by
  obtain ⟨Ψ, S, headF, headB⟩ := no_drop_caseA_settled_stop mN nm data ch low h0 h1 gcd norm empty
  have rows := caseA_physical_rows_through_lag FM OB pair mN nm lose data interior ch low h0 h1
    gcd norm empty
  obtain ⟨a, z, D₀, I, e, a1, aH, Hz, zQ, extreme, extremeNe, he, eQ, stopF, stopB, fit⟩ :=
    crossing_second_family_all_grades S headF headB notCut rows
  refine ⟨a, z, e, a1, aH, Hz, zQ, extremeNe, he, eQ, stopF, stopB, ?_⟩
  intro ze short
  obtain ⟨R, second0, second1, _, _, eq0, eq1⟩ := fit ze
  have Hq : N - m + 1 < Q := by omega
  have supp := physical_first_row_quadratic_zero (h := h) (H := N - m) data.lag_pos
    (by omega) Hq data.lag_eq rows R
    (N - (Q + z)) (N - (N - m + 1))
  have supp0 := physical_first_row_quadratic_zero (h := h) (H := N - m) data.lag_pos
    (by omega) Hq data.lag_eq rows R
    (N - z) (N - (N - m + 1))
  have q0 := supp0.2.2.2.2.1
  have q1 := supp.2.2.2.2.2
  refine ⟨R, supp0.1, supp.2.1, supp.2.2.2.1, q0, q1, ?_, ?_, ?_⟩
  · simpa only [q0, add_zero] using eq0
  · simpa only [q1, add_zero] using eq1
  · exact short_first_row_arms_zero S headF Hq Hz short rows R second0 second1

end SkewExistenceAyb.OneShort
