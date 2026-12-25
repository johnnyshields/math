/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Offsets.LongFiberTwoTerminals
import SkewExistenceAyb.Boundary.CutWindowBridge

/-!
# Physical contact of two terminal gauges

A common child width supplies neither a common monic nor a high-grade profile.
The actual parent extremes are compared before using the first-difference theorem.
-/

namespace SkewExistenceAyb.Offsets

open SkewExistenceAyb.Columns SkewExistenceAyb.FullDiagonal SkewExistenceAyb.Placements
  SkewGluing SkewRestorationClock.Words Finset

variable {F G D E : Diagram} {N b c d a l : ℕ} [NeZero b] [NeZero d]
  {Fu : ℕ → ZMod b → HField}

/-- Two actual terminal extremes agree exactly when their intrinsic nonzero monics
agree. The equality on the left is a genuine cross-parent contact, not a consequence
of the widths. -/
theorem terminal_cross_monic_iff {h : Coequal F G N}
    (H : LongTestDomain h b c d Fu a l D E) (growth : OffsetGrowth Fu 0 d b)
    {p w : ℕ} (pos : IsPositiveItem (wordX D) (wordY D) p (p + w))
    (proper : p + w < span D) (wide : b + c < w)
    {a₂ l₂ p₂ w₂ : ℕ} {D₂ E₂ : Diagram}
    (H₂ : LongTestDomain h b c d Fu a₂ l₂ D₂ E₂)
    (pos₂ : IsPositiveItem (wordX D₂) (wordY D₂) p₂ (p₂ + w₂))
    (proper₂ : p₂ + w₂ < span D₂) (wide₂ : b + c < w₂) :
    let K := itemWord_spec H.pair.left pos proper
    let K₂ := itemWord_spec H₂.pair.left pos₂ proper₂
    let P := H.pair.turn.board (0 + c) H.lists.reach
    let Q := H₂.pair.turn.board (0 + c) H₂.lists.reach
    P.ent p (p + w : ℕ) = Q.ent p₂ (p₂ + w₂ : ℕ) ↔
      chi K.connected = chi K₂.connected := by
  have b := two_terminal_actual_gauges H growth pos proper wide H₂ pos₂ proper₂ wide₂ 0 0
  dsimp only at b ⊢
  rw [b.1, b.2.1, neg_inj, inv_inj]

/-- With genuine equal-width monic contact, the intrinsic child words have equal
cell Schur functions. If they are not translates, the unconditional first-coefficient
theorem supplies an actual first unequal unit coefficient, earlier equal letters,
and its nonzero derivative. -/
theorem terminal_cross_first_difference {h : Coequal F G N}
    (H : LongTestDomain h b c d Fu a l D E) (growth : OffsetGrowth Fu 0 d b)
    {p w : ℕ} (pos : IsPositiveItem (wordX D) (wordY D) p (p + w))
    (proper : p + w < span D) (wide : b + c < w)
    {a₂ l₂ p₂ : ℕ} {D₂ E₂ : Diagram}
    (H₂ : LongTestDomain h b c d Fu a₂ l₂ D₂ E₂)
    (pos₂ : IsPositiveItem (wordX D₂) (wordY D₂) p₂ (p₂ + w))
    (proper₂ : p₂ + w < span D₂)
    (contact : (H.pair.turn.board (0 + c) H.lists.reach).ent p (p + w : ℕ) =
      (H₂.pair.turn.board (0 + c) H₂.lists.reach).ent p₂ (p₂ + w : ℕ)) :
    let K := itemWord_spec H.pair.left pos proper
    let K₂ := itemWord_spec H₂.pair.left pos₂ proper₂
    cellSchur (itemWord H.pair.left pos proper) = cellSchur (itemWord H₂.pair.left pos₂ proper₂) ∧
    (IsTranslate (itemWord H.pair.left pos proper) (itemWord H₂.pair.left pos₂ proper₂) ∨
      ∃ q, 1 ≤ q ∧ q < w ∧ IsCut (itemWord H.pair.left pos proper) (q - 1) ∧
        (∀ k < q, wordX (itemWord H₂.pair.left pos₂ proper₂) k =
            wordX (itemWord H.pair.left pos proper) k ∧
          wordY (itemWord H₂.pair.left pos₂ proper₂) k =
            wordY (itemWord H.pair.left pos proper) k) ∧
        (∀ i < q, uA K.connected i = uA K₂.connected i) ∧
        ∃ s : ℕ+, q ≤ s ∧ dh s (uA K₂.connected q - uA K.connected q) ≠ 0 ∧
          (heightB (itemWord H.pair.left pos proper) q ≠ 1 ∨
            heightB (itemWord H₂.pair.left pos₂ proper₂) q ≠ 1 → q < s)) := by
  let K := itemWord_spec H.pair.left pos proper
  let K₂ := itemWord_spec H₂.pair.left pos₂ proper₂
  have monic := (terminal_cross_monic_iff H growth pos proper wide H₂ pos₂ proper₂ wide).1 contact
  have sch := cellSchur_eq_of_chi_eq K.connected K₂.connected (by rw [K.span_eq, K₂.span_eq]) monic
  refine ⟨sch, ?_⟩
  by_cases tr : IsTranslate (itemWord H.pair.left pos proper) (itemWord H₂.pair.left pos₂ proper₂)
  · exact Or.inl tr
  · exact Or.inr (first_difference_unconditional K.connected K₂.connected K.span_eq K₂.span_eq tr)

/-- Once the true parent extremes agree, cancellation still requires exactly the
independent equality of the two actual high-grade matrix increments. -/
theorem terminal_cross_contact_increment_iff {h : Coequal F G N}
    (H : LongTestDomain h b c d Fu a l D E) (growth : OffsetGrowth Fu 0 d b)
    {p w : ℕ} (pos : IsPositiveItem (wordX D) (wordY D) p (p + w))
    (proper : p + w < span D) (wide : b + c < w)
    {a₂ l₂ p₂ w₂ : ℕ} {D₂ E₂ : Diagram}
    (H₂ : LongTestDomain h b c d Fu a₂ l₂ D₂ E₂)
    (pos₂ : IsPositiveItem (wordX D₂) (wordY D₂) p₂ (p₂ + w₂))
    (proper₂ : p₂ + w₂ < span D₂) (wide₂ : b + c < w₂) (t u : ℕ)
    (contact : (H.pair.turn.board (0 + c) H.lists.reach).ent p (p + w : ℕ) =
      (H₂.pair.turn.board (0 + c) H₂.lists.reach).ent p₂ (p₂ + w₂ : ℕ)) :
    (twoTerminalIncrement H p t u *
      (H.pair.turn.board (0 + c) H.lists.reach).ent p (p + w : ℕ) =
      twoTerminalIncrement H₂ p₂ t u *
        (H₂.pair.turn.board (0 + c) H₂.lists.reach).ent p₂ (p₂ + w₂ : ℕ)) ↔
      twoTerminalIncrement H p t u = twoTerminalIncrement H₂ p₂ t u := by
  have nz : (H.pair.turn.board (0 + c) H.lists.reach).ent p (p + w : ℕ) ≠ 0 := by
    have border := (two_terminal_actual_gauges H growth pos proper wide H₂ pos₂ proper₂ wide₂ t u).1
    rw [border, neg_ne_zero]
    exact inv_ne_zero (chi_ne_zero _)
  rw [← contact]
  exact mul_left_inj' nz

end SkewExistenceAyb.Offsets
