/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.OneShort.NoDropPostHeadReflected
import SkewExistenceAyb.Top.CaseA

/-! Positive-grade second-arm payment on the true stopped interval. -/

namespace SkewExistenceAyb.OneShort

open SkewExistenceAyb SkewExistenceAyb.Induction SkewExistenceAyb.Layers
  SkewExistenceAyb.Top SkewExistenceAyb.Placements SkewGluing
  SkewRestorationClock SkewRestorationClock.Words
open PowerSeries (coeff)

/-- The physical high rows through `Q-1` pay the shifted second-arm multiplier on every
positive-grade interior position of the real stop. -/
theorem shifted_second_interior_multiplier {F B : Diagram} {N m Q H e z : ℕ}
    {h : Coequal F B N} {φ : PowerSeries HField}
    (S : StopData h φ m Q Q H (Q - 1))
    (rows : ∀ w, 0 < w → w < Q → ∀ j ≤ N, ent h.xM (Q + w) j = 0)
    (Hz : H < z) (ze : z ≤ e) (eQ : e < Q + H)
    (R : ∀ i k, i + k + H < N → ent h.xM i k = 0) :
    ∀ u : ℕ, 0 < u → u < e - z →
      let D := h.board H R
      D.arm u (N - (Q + z)) + D.arm u (N - (H + 1)) = 0 := by
  have sp := S.span
  have room := S.room
  have HQ := S.HP
  have Q0 := S.Q0
  have lag := S.lag
  intro u u0 uz
  dsimp only
  let D := h.board H R
  have w0 : 0 < z + u - H := by omega
  have wQ : z + u - H < Q := by omega
  have uQ : u + 1 < Q := by omega
  have first : D.arm u (N - (Q + z)) = 0 := by
    change armF (ent h.xM) N H u (N - (Q + z)) = 0
    unfold armF
    split_ifs with fit
    · rw [show N + u - H - (N - (Q + z)) = Q + (z + u - H) by omega,
        h.ent_skew, rows (z + u - H) w0 wQ (N - (Q + z)) (by omega), neg_zero]
    · rfl
  have second : D.arm u (N - (H + 1)) = 0 := by
    change armF (ent h.xM) N H u (N - (H + 1)) = 0
    unfold armF
    split_ifs with fit
    · rw [show N + u - H - (N - (H + 1)) = u + 1 by omega,
        h.ent_skew, rows_below_lag h (D := Q) (by omega) lag uQ _, neg_zero]
    · rfl
  change D.arm u (N - (Q + z)) + D.arm u (N - (H + 1)) = 0
  rw [first, second, add_zero]

/-- In the `CaseA` branch the same changed table supplies the required physical high rows;
this is exactly the existing natural-drive theorem at cutoff `Q-1`. -/
theorem caseA_physical_rows_through_lag {F B : Diagram} {N m n Q t q₀ : ℕ}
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
    (empty : CaseA (boxX X' m φ) (m : ℤ) Q Q) :
    ∀ w, 0 < w → w < Q → ∀ j ≤ N, ent h.xM (Q + w) j = 0 := by
  have Q0 := data.lag_pos
  have square : ∀ (u : ℕ) (i : ℤ), 0 < u → u ≤ Q - 1 → (Q : ℤ) ≤ i →
      i + u ≤ (m : ℤ) - Q → boxX X' m φ u i = 0 := by
    intro u i u0 uQ Qi bound
    exact empty.2 u i u0 (by omega) Qi bound
  have drive := naturalDrive N FM OB F B pair h m n Q t q₀ mN nm lose data interior X' Y' φ ch
    low h0 h1 gcd norm (Q - 1) (by omega) square
  intro w w0 wQ j jN
  exact drive w w0 (by omega) j jN

/-- On the real fitted closing, the whole second family is paid, including its interior
positive grades. The `u=1` multiplier is recorded when that grade lies inside the stop.
All remaining arms and both quadratic terms remain in the ordered equations. -/
theorem crossing_second_family_all_grades {F B : Diagram} {N m Q H : ℕ}
    {h : Coequal F B N} {φ : PowerSeries HField} (S : StopData h φ m Q Q H (Q - 1))
    (headF : IsCut F (Q + H)) (headB : IsCut B (Q + H)) (notCut : ¬IsCut F H)
    (rows : ∀ w, 0 < w → w < Q → ∀ j ≤ N, ent h.xM (Q + w) j = 0) :
    ∃ (a z : ℕ) (D₀ : Diagram) (I : ItemOf F a (z - a) D₀) (e : ℕ),
      1 ≤ a ∧ a ≤ H ∧ H < z ∧ z ≤ Q - 1 ∧
      ent (cM h.left h.span_left) a (N - z) = -(chi I.connected)⁻¹ ∧
      ent (cM h.left h.span_left) a (N - z) ≠ 0 ∧
      H + 1 ≤ e ∧ e < Q + H ∧ IsCut F (Q + e) ∧ IsCut B (Q + e) ∧
      (z ≤ e → ∃ (R : ∀ i k, i + k + H < N → ent h.xM i k = 0),
        let D := h.board H R
        (∀ u : ℕ, (D.arm u (N - z) + D.arm u (N - (H + 1))) *
          D.ent (H + 1) ((z : ℤ) + 1 + u) = 0) ∧
        (∀ u : ℕ, (D.arm u (N - (Q + z)) + D.arm u (N - (H + 1))) *
          D.ent (Q + (H + 1)) ((Q + z : ℕ) + (1 : ℤ) + u) = 0) ∧
        (z + 2 ≤ e →
          D.arm 1 (N - (Q + z)) =
            -ent h.xM (Q + (z + 1 - H)) (N - (Q + z)) ∧
          D.arm 1 (N - (H + 1)) = -ent h.xM 2 (N - (H + 1)) ∧
          D.arm 1 (N - (Q + z)) = 0 ∧ D.arm 1 (N - (H + 1)) = 0) ∧
        (z > 2 * H →
          quadPart D.X (H + 1) (N - z) (N - (H + 1)) = 0 ∧
          quadPart D.X (Q + (H + 1)) (N - (Q + z)) (N - (H + 1)) = 0) ∧
        (∑ u ∈ Finset.range (N + H + 1),
          D.arms H (z - H) (H + 1) (H + 1) z u) +
            quadPart D.X (H + 1) (N - z) (N - (H + 1)) = 0 ∧
        (∑ u ∈ Finset.range (N + H + 1),
          D.arms (Q + H) (z - H) (H + 1) (Q + (H + 1)) (Q + z) u) +
            quadPart D.X (Q + (H + 1)) (N - (Q + z)) (N - (H + 1)) = 0) := by
  obtain ⟨a, z, D₀, I, e, a1, aH, Hz, zQ, extreme, extremeNe, he, eQ, stopF, stopB,
    mismatch, fit⟩ := crossing_second_family_cutoff S headF headB notCut
  refine ⟨a, z, D₀, I, e, a1, aH, Hz, zQ, extreme, extremeNe, he, eQ, stopF, stopB, ?_⟩
  intro ze
  obtain ⟨R, initialWeight, shiftedWeight, initialPaid, shiftedTail, lead0, short, inside,
    quad, eq0, eq1⟩ := fit ze
  let D := h.board H R
  have interiorPaid := shifted_second_interior_multiplier S rows Hz ze eQ R
  refine ⟨R, initialPaid, ?_, ?_, quad, eq0, eq1⟩
  · intro u
    rcases Nat.eq_zero_or_pos u with rfl | u0
    · rw [lead0, zero_mul]
    · by_cases tail : e - z ≤ u
      · exact shiftedTail u tail
      · have c : D.arm u (N - (Q + z)) + D.arm u (N - (H + 1)) = 0 :=
          interiorPaid u u0 (by omega)
        rw [c, zero_mul]
  · intro fit1
    have sp := S.span
    have room := S.room
    have read0 : D.arm 1 (N - (Q + z)) =
        -ent h.xM (Q + (z + 1 - H)) (N - (Q + z)) := by
      change armF (ent h.xM) N H 1 (N - (Q + z)) = _
      rw [armF, ite_eq_left (by omega),
        show N + 1 - H - (N - (Q + z)) = Q + (z + 1 - H) by omega, h.ent_skew]
    have read1 : D.arm 1 (N - (H + 1)) = -ent h.xM 2 (N - (H + 1)) := by
      change armF (ent h.xM) N H 1 (N - (H + 1)) = _
      rw [armF, ite_eq_left (by omega),
        show N + 1 - H - (N - (H + 1)) = 2 by omega, h.ent_skew]
    have hi : D.arm 1 (N - (Q + z)) = 0 := by
      rw [read0, rows (z + 1 - H) (by omega) (by omega) (N - (Q + z)) (by omega), neg_zero]
    have lo : D.arm 1 (N - (H + 1)) = 0 := by
      rw [read1, rows_below_lag h (D := Q) (by omega) S.lag (by omega), neg_zero]
    exact ⟨read0, read1, hi, lo⟩

end SkewExistenceAyb.OneShort
