/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.OneShort.NoDropPhysicalLists

/-!
# A real fitted terminal sample

In `subsec:no-drop`, the triple `(m-Q,n+j,Q+u-j)` gives the fitted
sample `Y'_(n+j,u-j)` for `0 < j < u`, `j ≤ H+c`, on the same
changed table.  Its negative mate is `Y'_(Q+u-j,n-Q+j)`; the equality
is not asserted at `j=u`.  In particular, the true terminal `n+j=N`
uses `j=H+c`, and has positive mate `u-H-c`.

The result below reads this terminal and its `b`-translate on the *turned*
physical board.  The two explicit read equalities are the remaining
change-of-variable undo, not a period hypothesis.  They include the actual
values at both exponents; no simultaneous or cap value is filled in.
-/
namespace SkewExistenceAyb.OneShort

open SkewExistenceAyb SkewExistenceAyb.Induction SkewExistenceAyb.Layers
  SkewExistenceAyb.Top SkewExistenceAyb.Placements SkewGluing SkewRestorationClock
  SkewRestorationClock.Words

/-- The actual terminal and its fitted translate give the first weighted
arm family of `Board.arms`.  This is a positive-grade statement, not the
zero-grade multiplier from the earlier first-row tests. -/
theorem noDrop_terminal_weighted_arm
    {F B : Diagram} {m c n Q t q₀ p d : ℕ} {h : Coequal F B (m + c)}
    (pair : IsNonrotationPair F B) (data : Entry h m n Q t Q q₀) (c0 : 0 < c) (nm : n ≤ m)
    {X' Y' : ℕ → ℕ → HField} {φ : PowerSeries HField} {G : ℤ → HField}
    (ch : Changed (ent h.xM) (ent h.turn.xM) X' Y')
    (h0 : PowerSeries.constantCoeff φ = 0) (h1 : PowerSeries.coeff 1 φ = 1)
    (T : TopLists (m : ℤ) p d ((m - n : ℕ) : ℤ) Q G (boxX X' m φ) (boxY Y' m φ (m - n)))
    (hstep : m - n + 2 * c + 3 ≤ d)
    (hG : ∀ i : ℤ, -(c : ℤ) ≤ i → i ≤ (m - n : ℕ) + c → G i = 0) :
    ∃ b : ℕ, b ∣ p ∧
      ∀ u : ℕ, m - n + c < u → u < b → b < m + c →
      (∀ i, i = m + c ∨ i = m + c - b →
        ent h.turn.xM i (n + u - i) = substXY φ Y' i (n + u - i)) →
      ∀ (R : ∀ i j, i + j + (m - n + c) < m + c → ent h.turn.xM i j = 0)
        (x : ℤ) (J t : ℕ),
        let D := h.turn.board (m - n + c) R
        D.arm u (m + c) = D.arm u (m + c - b) ∧
        (D.arm u (m + c) + D.arm u (D.l - t)) * D.ent (x - u) J =
          (D.arm u (m + c - b) + D.arm u (D.l - t)) * D.ent (x - u) J := by
  obtain ⟨b, Fu, bp, _, _, _, _, _, lists, _⟩ :=
    noDrop_shorter_fields pair data c0 nm ch h0 h1 T hstep hG
  have p0 : 0 < p := by exact_mod_cast T.p_pos
  have bp_le : b ≤ p := Nat.le_of_dvd p0 bp
  have pq : p ≤ Q := by exact_mod_cast T.p_le_q
  have room : 2 * Q + p ≤ m := by exact_mod_cast T.room
  refine ⟨b, bp, ?_⟩
  intro u hu ub bn reads R x J t
  let D := h.turn.board (m - n + c) R
  have first := lists u ub (m + c) (by omega) (by omega) (by omega)
    (by omega) (by omega)
  have second := lists u ub (m + c - b) (by omega) (by omega) (by omega)
    (by omega) (by omega)
  have idx : ((m + c - b : ℕ) : ZMod b) = ((m + c : ℕ) : ZMod b) := by
    rw [Nat.cast_sub (by omega : b ≤ m + c), ZMod.natCast_self, sub_zero]
  have e : ent h.turn.xM (m + c) (n + u - (m + c)) =
      ent h.turn.xM (m + c - b) (n + u - (m + c - b)) := by
    rw [reads _ (Or.inl rfl), reads _ (Or.inr rfl)]
    rw [show m + c + u - (m - n + c) - (m + c) = n + u - (m + c) by omega] at first
    rw [show m + c + u - (m - n + c) - (m + c - b) = n + u - (m + c - b) by omega] at second
    rw [first, second, idx]
  have arm : D.arm u (m + c) = D.arm u (m + c - b) := by
    change armF (ent h.turn.xM) (m + c) (m - n + c) u (m + c) =
      armF (ent h.turn.xM) (m + c) (m - n + c) u (m + c - b)
    rw [armF, armF, ite_eq_left (by omega), ite_eq_left (by omega),
      show m + c + u - (m - n + c) = n + u by omega]
    exact e
  exact ⟨arm, by rw [arm]⟩

/-- The two fitted carrier samples at the first-row indices used by the paired
arm tests.  The read equalities are precisely the two required undo instances. -/
theorem noDrop_paired_first_arm
    {F B : Diagram} {m c n Q t q₀ p d : ℕ} {h : Coequal F B (m + c)}
    (pair : IsNonrotationPair F B) (data : Entry h m n Q t Q q₀) (c0 : 0 < c) (nm : n ≤ m)
    {X' Y' : ℕ → ℕ → HField} {φ : PowerSeries HField} {G : ℤ → HField}
    (ch : Changed (ent h.xM) (ent h.turn.xM) X' Y')
    (h0 : PowerSeries.constantCoeff φ = 0) (h1 : PowerSeries.coeff 1 φ = 1)
    (T : TopLists (m : ℤ) p d ((m - n : ℕ) : ℤ) Q G (boxX X' m φ) (boxY Y' m φ (m - n)))
    (hstep : m - n + 2 * c + 3 ≤ d)
    (hG : ∀ i : ℤ, -(c : ℤ) ≤ i → i ≤ (m - n : ℕ) + c → G i = 0) :
    ∃ b : ℕ, b ∣ p ∧ ∀ u : ℕ, 0 < u → u < b → u ≤ m - n + c + (c + 1) →
      Q + (c + 1) + (m - n + c) < m + c + u → Q + (c + 1) ≤ m + c →
      (u = m - n → ¬b ∣ c + 1) →
      (∀ i, i = c + 1 ∨ i = Q + (c + 1) →
        ent h.turn.xM i (n + u - i) = substXY φ Y' i (n + u - i)) →
      ∀ (R : ∀ i j, i + j + (m - n + c) < m + c → ent h.turn.xM i j = 0)
        (x : ℤ) (j t : ℕ),
        let D := h.turn.board (m - n + c) R
        D.arm u (c + 1) = D.arm u (Q + (c + 1)) ∧
        (D.ent (x - u) (j - Q : ℕ) = D.ent (x + Q - u) j →
        (D.arm u (c + 1) + D.arm u (D.l - t)) * D.ent (x - u) (j - Q : ℕ) =
          (D.arm u (Q + (c + 1)) + D.arm u (D.l - t)) * D.ent (x + Q - u) j) := by
  obtain ⟨b, Fu, bp, _, _, _, _, _, lists, _⟩ :=
    noDrop_shorter_fields pair data c0 nm ch h0 h1 T hstep hG
  have bQ : b ∣ Q := bp.trans (by exact_mod_cast T.p_dvd_q)
  refine ⟨b, bp, ?_⟩
  intro u u0 ub ulo hi hN cls reads R x j t
  dsimp only
  let D := h.turn.board (m - n + c) R
  have cls' : u = m - n → ¬b ∣ Q + (c + 1) := by
    intro eq dv
    have z := Nat.dvd_sub dv bQ
    exact cls eq (by simpa using z)
  have first := lists u ub (c + 1) (by omega) ulo (by omega) cls (by omega)
  have second := lists u ub (Q + (c + 1)) (by omega) (by omega) hi cls' hN
  have idx : ((Q + (c + 1) : ℕ) : ZMod b) = ((c + 1 : ℕ) : ZMod b) := by
    rw [Nat.cast_add, (ZMod.natCast_eq_zero_iff Q b).2 bQ, zero_add]
  have e : ent h.turn.xM (c + 1) (n + u - (c + 1)) =
      ent h.turn.xM (Q + (c + 1)) (n + u - (Q + (c + 1))) := by
    rw [reads _ (Or.inl rfl), reads _ (Or.inr rfl)]
    rw [show m + c + u - (m - n + c) - (c + 1) = n + u - (c + 1) by omega] at first
    rw [show m + c + u - (m - n + c) - (Q + (c + 1)) =
      n + u - (Q + (c + 1)) by omega] at second
    rw [first, second, idx]
  have arm : D.arm u (c + 1) = D.arm u (Q + (c + 1)) := by
    change armF (ent h.turn.xM) (m + c) (m - n + c) u (c + 1) =
      armF (ent h.turn.xM) (m + c) (m - n + c) u (Q + (c + 1))
    rw [armF, armF, ite_eq_left (by omega), ite_eq_left (by omega),
      show m + c + u - (m - n + c) = n + u by omega]
    exact e
  exact ⟨arm, by intro weight; rw [arm, weight]⟩

/-- Unchanged-table specialization: no read equalities are assumed.  The
normalization and the final substitution are both the identity. -/
theorem noDrop_paired_first_arm_identity
    {F B : Diagram} {m c n Q t q₀ p d : ℕ} {h : Coequal F B (m + c)}
    (pair : IsNonrotationPair F B) (data : Entry h m n Q t Q q₀) (c0 : 0 < c) (nm : n ≤ m)
    {G : ℤ → HField}
    (T : TopLists (m : ℤ) p d ((m - n : ℕ) : ℤ) Q G
      (boxX (ent h.xM) m PowerSeries.X) (boxY (ent h.turn.xM) m PowerSeries.X (m - n)))
    (hstep : m - n + 2 * c + 3 ≤ d)
    (hG : ∀ i : ℤ, -(c : ℤ) ≤ i → i ≤ (m - n : ℕ) + c → G i = 0) :
    ∃ b : ℕ, b ∣ p ∧ ∀ u : ℕ, 0 < u → u < b → u ≤ m - n + c + (c + 1) →
      Q + (c + 1) + (m - n + c) < m + c + u → Q + (c + 1) ≤ m + c →
      (u = m - n → ¬b ∣ c + 1) →
      ∀ (R : ∀ i j, i + j + (m - n + c) < m + c → ent h.turn.xM i j = 0)
        (x : ℤ) (j t : ℕ),
        let D := h.turn.board (m - n + c) R
        D.arm u (c + 1) = D.arm u (Q + (c + 1)) ∧
        (D.ent (x - u) (j - Q : ℕ) = D.ent (x + Q - u) j →
        (D.arm u (c + 1) + D.arm u (D.l - t)) * D.ent (x - u) (j - Q : ℕ) =
          (D.arm u (Q + (c + 1)) + D.arm u (D.l - t)) * D.ent (x + Q - u) j) := by
  have ch : Changed (ent h.xM) (ent h.turn.xM) (ent h.xM) (ent h.turn.xM) := .refl
  have h0 : PowerSeries.constantCoeff (PowerSeries.X : PowerSeries HField) = 0 := by simp
  have h1 : PowerSeries.coeff 1 (PowerSeries.X : PowerSeries HField) = 1 := by simp
  obtain ⟨b, bp, work⟩ := noDrop_paired_first_arm pair data c0 nm ch h0 h1 T hstep hG
  refine ⟨b, bp, ?_⟩
  intro u u0 ub ulo hi hn cls R x j t
  exact work u u0 ub ulo hi hn cls (fun i _ => (substXY_X _ _ _).symm) R x j t

end SkewExistenceAyb.OneShort
