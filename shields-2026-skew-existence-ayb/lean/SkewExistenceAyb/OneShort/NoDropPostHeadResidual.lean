/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.OneShort.NoDropPostHeadInteriorArm
import SkewExistenceAyb.OneShort.NoDropSettledStop

/-! Long-reach residuals at the crossing-item closing. -/

namespace SkewExistenceAyb.OneShort

open SkewExistenceAyb SkewExistenceAyb.Induction SkewExistenceAyb.Layers
  SkewExistenceAyb.Top SkewExistenceAyb.Placements SkewGluing
  SkewRestorationClock SkewRestorationClock.Words
open PowerSeries (coeff)

private theorem board_left_zero {F B : Diagram} {N H : ℕ} {h : Coequal F B N}
    (R : ∀ i k, i + k + H < N → ent h.xM i k = 0) {x y : ℤ} (hx : x ≤ 0) :
    (h.board H R).ent x y = 0 := by
  by_cases hneg : x < 0
  · change cint (ent (cM h.left h.span_left)) x ((N : ℤ) - y) = 0
    rw [cint, ite_eq_right (by omega)]
  · have x0 : x = 0 := by omega
    subst x
    change cint (ent (cM h.left h.span_left)) 0 ((N : ℤ) - y) = 0
    unfold cint
    split_ifs
    · simp only [Int.toNat_zero, ent_cM_row_zero]
    · rfl

private theorem board_right_zero {F B : Diagram} {N H : ℕ} {h : Coequal F B N}
    (R : ∀ i k, i + k + H < N → ent h.xM i k = 0) {x y : ℤ} (hy : (N : ℤ) ≤ y) :
    (h.board H R).ent x y = 0 := by
  by_cases big : (N : ℤ) < y
  · change cint (ent (cM h.left h.span_left)) x ((N : ℤ) - y) = 0
    rw [cint, ite_eq_right (by omega)]
  · have yN : y = N := by omega
    subst y
    change cint (ent (cM h.left h.span_left)) x ((N : ℤ) - N) = 0
    rw [sub_self]
    unfold cint
    split_ifs
    · simp only [Int.toNat_zero, ent_cM_col_zero]
    · rfl

private theorem board_cross_zero {F B : Diagram} {N H c : ℕ} {h : Coequal F B N}
    (R : ∀ i k, i + k + H < N → ent h.xM i k = 0) (cut : IsCut F c)
    {x y : ℤ} (xc : x ≤ c) (cy : (c : ℤ) < y) : (h.board H R).ent x y = 0 := by
  by_cases inside : 0 ≤ x ∧ y ≤ N
  · have cut0 : ent (cM h.left h.span_left) x.toNat (N - y.toNat) = 0 :=
      cM_eq_zero_of_cut h.left h.span_left cut (by omega) (by omega) (by omega)
    change cint (ent (cM h.left h.span_left)) x ((N : ℤ) - y) = 0
    rw [cint, ite_eq_left (by omega), show ((N : ℤ) - y).toNat = N - y.toNat by omega, cut0]
  · change cint (ent (cM h.left h.span_left)) x ((N : ℤ) - y) = 0
    rw [cint, ite_eq_right (by omega)]

/-- In the long fitted crossing-item case, every family in both ordered equations vanishes
separately. The equations therefore do not yet recover a translation coefficient. -/
def LongCrossingResidual {F B : Diagram} {N : ℕ} (h : Coequal F B N) (Q H : ℕ) : Prop :=
  ∃ a z e, 1 ≤ a ∧ a ≤ H ∧ H < z ∧ z ≤ Q - 1 ∧
    ent (cM h.left h.span_left) a (N - z) ≠ 0 ∧
    H + 1 ≤ e ∧ e < Q + H ∧ IsCut F (Q + e) ∧ IsCut B (Q + e) ∧
    (z ≤ e → 2 * H < z → ∃ (R : ∀ i k, i + k + H < N → ent h.xM i k = 0),
      let D := h.board H R
      (∀ u : ℕ,
        (D.arm u (H + 1) + D.arm u (N - (H + 1))) * D.ent ((H : ℤ) - u) z = 0 ∧
        (D.arm u (Q + (H + 1)) + D.arm u (N - (H + 1))) *
          D.ent ((Q + H : ℕ) - (u : ℤ)) (Q + z) = 0 ∧
        (D.arm u (N - z) + D.arm u (N - (H + 1))) *
          D.ent (H + 1) ((z : ℤ) + 1 + u) = 0 ∧
        (D.arm u (N - (Q + z)) + D.arm u (N - (H + 1))) *
          D.ent (Q + (H + 1)) ((Q + z : ℕ) + (1 : ℤ) + u) = 0 ∧
        D.ent ((H + 1 : ℤ) - (z - H : ℕ) - u) (H + 1) = 0 ∧
        D.ent ((N : ℤ) - (H + 1 : ℕ))
          ((N : ℤ) - (H + 1 : ℕ) + (z - H : ℕ) + u) = 0) ∧
      quadPart D.X (H + 1) (N - z) (N - (H + 1)) = 0 ∧
      quadPart D.X (Q + (H + 1)) (N - (Q + z)) (N - (H + 1)) = 0 ∧
      (∀ u, D.arms H (z - H) (H + 1) (H + 1) z u = 0 ∧
        D.arms (Q + H) (z - H) (H + 1) (Q + (H + 1)) (Q + z) u = 0))

/-- Physical high-row clearance pays the remaining families in the long fitted case. -/
theorem long_crossing_residual_of_rows {F B : Diagram} {N m Q H : ℕ}
    {h : Coequal F B N} {φ : PowerSeries HField} (S : StopData h φ m Q Q H (Q - 1))
    (headF : IsCut F (Q + H)) (headB : IsCut B (Q + H)) (notCut : ¬IsCut F H)
    (rows : ∀ w, 0 < w → w < Q → ∀ j ≤ N, ent h.xM (Q + w) j = 0) :
    LongCrossingResidual h Q H := by
  obtain ⟨a, z, D₀, I, e, a1, aH, Hz, zQ, extreme, extremeNe, he, eQ, stopF, stopB, fit⟩ :=
    crossing_second_family_all_grades S headF headB notCut rows
  have sp := S.span
  have room := S.room
  have Q0 := S.Q0
  have Hq : H + 1 < Q := by omega
  have stopN : Q + e < N := h.span_left ▸ stopF.1
  refine ⟨a, z, e, a1, aH, Hz, zQ, extremeNe, he, eQ, stopF, stopB, ?_⟩
  intro ze long
  obtain ⟨R, initialPaid, shiftedPaid, firstGrade, quad, eq0, eq1⟩ := fit ze
  let D := h.board H R
  have lowArm : ∀ u, D.arm u (H + 1) = 0 := by
    intro u
    change armF (ent h.xM) N H u (H + 1) = 0
    unfold armF
    split_ifs
    · exact rows_below_lag h (D := Q) (by omega) S.lag Hq _
    · rfl
  have farArm : ∀ u, u ≤ H → D.arm u (N - (H + 1)) = 0 := by
    intro u uH
    change armF (ent h.xM) N H u (N - (H + 1)) = 0
    unfold armF
    split_ifs
    · rw [show N + u - H - (N - (H + 1)) = u + 1 by omega,
        h.ent_skew, rows_below_lag h (D := Q) (by omega) S.lag (by omega), neg_zero]
    · rfl
  have pF : ∀ u, (D.arm u (H + 1) + D.arm u (N - (H + 1))) *
      D.ent ((H : ℤ) - u) z = 0 := by
    intro u
    by_cases small : u ≤ H
    · rw [lowArm u, farArm u small, add_zero, zero_mul]
    · have zleft : D.ent ((H : ℤ) - u) z = 0 :=
        board_left_zero R (by omega)
      rw [zleft, mul_zero]
  have pF' : ∀ u, (D.arm u (Q + (H + 1)) + D.arm u (N - (H + 1))) *
      D.ent ((Q + H : ℕ) - (u : ℤ)) (Q + z) = 0 := by
    intro u
    have cut : D.ent ((Q + H : ℕ) - (u : ℤ)) (Q + z) = 0 :=
      board_cross_zero R headF (by omega) (by omega)
    rw [cut, mul_zero]
  have third : ∀ u : ℕ, D.ent ((H + 1 : ℤ) - (z - H : ℕ) - u) (H + 1) = 0 := by
    intro u
    exact board_left_zero R (by omega)
  have fourth : ∀ u : ℕ, D.ent ((N : ℤ) - (H + 1 : ℕ))
      ((N : ℤ) - (H + 1 : ℕ) + (z - H : ℕ) + u) = 0 := by
    intro u
    exact board_right_zero R (by omega)
  refine ⟨R, ?_, (quad long).1, (quad long).2, ?_⟩
  · intro u
    exact ⟨pF u, pF' u, initialPaid u, shiftedPaid u, third u, fourth u⟩
  · intro u
    have first := pF u
    have first' := pF' u
    have second := initialPaid u
    have second' := shiftedPaid u
    simp only [Nat.cast_add] at first' second'
    have third' := third u
    have fourth' := fourth u
    simp only [Nat.cast_add, Nat.cast_one] at fourth'
    constructor
    · change D.arms H (z - H) (H + 1) (H + 1) z u = 0
      simp only [Board.arms, show D.l = N from rfl, show D.e = H from rfl,
        Nat.cast_add, Nat.cast_one]
      rw [show (z : ℤ) + ((H : ℤ) + 1) - H + u = (z : ℤ) + 1 + u by ring,
        first, second, third', fourth']
      simp
    · change D.arms (Q + H) (z - H) (H + 1) (Q + (H + 1)) (Q + z) u = 0
      simp only [Board.arms, show D.l = N from rfl, show D.e = H from rfl,
        Nat.cast_add, Nat.cast_one]
      rw [show (Q : ℤ) + z + ((H : ℤ) + 1) - H + u = (Q : ℤ) + z + 1 + u by
        ring, first', second', third', fourth']
      simp

/-- The long residual on the actual `CaseA` table, with its physical stop and rows produced
by the established same-table theorems. -/
theorem long_crossing_residual_of_caseA {F B : Diagram} {N m n Q t q₀ : ℕ}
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
    LongCrossingResidual h Q (N - m) := by
  obtain ⟨Ψ, S, headF, headB⟩ :=
    no_drop_caseA_settled_stop mN nm data ch low h0 h1 gcd norm empty
  have rows := caseA_physical_rows_through_lag FM OB pair mN nm lose data interior ch low h0 h1
    gcd norm empty
  exact long_crossing_residual_of_rows S headF headB notCut rows

end SkewExistenceAyb.OneShort
