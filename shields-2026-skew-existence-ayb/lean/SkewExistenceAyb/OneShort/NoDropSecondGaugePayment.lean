/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.OneShort.NoDropFirstArmGauge
import SkewExistenceAyb.Boundary.LocalBlock

/-!
# The second-arm payment at the tied moving direction

At `t=N-Q`, the second arm samples are at `N-(j-Q)` and `N-j`, with the
common sample at `Q`.  Their true individual weights are, respectively,
`[C]_(c+1, (j-Q)+(N-Q)-c+r)` and
`[C]_(Q+c+1, j+(N-Q)-c+r)`.  The latter is exterior; the former is either
exterior or crosses the actual cut at `Q+c`.  Thus no period or equality of
individual weights is assumed, and no sample at a cap is assigned a value.
-/
namespace SkewExistenceAyb.OneShort

open SkewExistenceAyb SkewExistenceAyb.Induction SkewExistenceAyb.Layers
  SkewExistenceAyb.Top SkewExistenceAyb.Placements SkewGluing SkewRestorationClock
  SkewRestorationClock.Words

/-- The second-family weights at the actual moving direction, including the
case where the first landing is still inside the board. -/
theorem noDrop_second_arm_weights
    {F B : Diagram} {N Q c r j : ℕ} {h : Coequal F B N}
    (R : ∀ i k, i + k + c < N → ent h.turn.xM i k = 0)
    (head : IsCut F (Q + c))
    (room : 2 * Q + 2 * c + 3 ≤ N) (r0 : 0 < r)
    (jlo : Q + (c + 1) ≤ j) (jhi : j ≤ N) :
    let D := h.turn.board c R
    D.ent (c + 1) (((j - Q : ℕ) : ℤ) + (N - Q : ℕ) - c + r) = 0 ∧
    D.ent (Q + (c + 1)) ((j : ℤ) + (N - Q : ℕ) - c + r) = 0 := by
  dsimp only
  let D := h.turn.board c R
  let y : ℤ := ((j - Q : ℕ) : ℤ) + (N - Q : ℕ) - c + r
  have yr : (Q + c : ℤ) < y := by dsimp [y]; omega
  have yn : 0 ≤ y := by omega
  have second : (N : ℤ) < (j : ℤ) + (N - Q : ℕ) - c + r := by omega
  have w0 : D.ent (c + 1) y = 0 := by
    by_cases fit : y ≤ N
    · have cut : ent (cM h.turn.left h.turn.span_left) (c + 1) (N - y.toNat) = 0 :=
        cM_eq_zero_of_cut h.turn.left h.turn.span_left (c := Q + c) (i := c + 1)
          (j := y.toNat) head (by omega) (by omega) (by omega)
      unfold Board.ent cint
      rw [show D.l = N from rfl, ite_eq_left (by omega),
        show ((N : ℤ) - y).toNat = N - y.toNat by omega]
      exact cut
    · unfold Board.ent cint
      rw [show D.l = N from rfl, ite_eq_right (by omega)]
  have w1 : D.ent (Q + (c + 1)) ((j : ℤ) + (N - Q : ℕ) - c + r) = 0 := by
    unfold Board.ent cint
    rw [show D.l = N from rfl, ite_eq_right (by omega)]
  exact ⟨w0, w1⟩

/-- The consumed `r < b` branch of the second first-gauge arm.  The two
sample positions are kept verbatim, and both their actual weights are proved
zero independently. -/
theorem noDrop_tied_second_gauge_paid
    {F B : Diagram} {m c Q p d r : ℕ} {h : Coequal F B (m + c)}
    (r0 : 0 < r) (θ : HField) {G : ℤ → HField}
    (T : TopLists (m : ℤ) p d 0 Q G
      (boxX (ent h.xM) m (shift θ r)) (boxY (ent h.turn.xM) m (shift θ r) 0))
    (hstep : 2 * c + 3 ≤ d)
    (head : IsCut F (Q + c)) (b : ℕ) (_rb : r < b) :
      ∀ (R : ∀ i k, i + k + c < m + c → ent h.turn.xM i k = 0) (j : ℕ),
        Q + (c + 1) ≤ j → j ≤ m + c →
        let D := h.turn.board c R
        let N := m + c
        D.ent (c + 1) (((j - Q : ℕ) : ℤ) + (N - Q : ℕ) - c + r) = 0 ∧
        D.ent (Q + (c + 1)) ((j : ℤ) + (N - Q : ℕ) - c + r) = 0 ∧
        ((D.arm r (N - (j - Q)) + D.arm r (N - (N - Q))) *
          D.ent (c + 1) (((j - Q : ℕ) : ℤ) + (N - Q : ℕ) - c + r)) -
        ((D.arm r (N - j) + D.arm r (N - (N - Q))) *
          D.ent (Q + (c + 1)) ((j : ℤ) + (N - Q : ℕ) - c + r)) = 0 := by
  have p0 : 0 < p := by exact_mod_cast T.p_pos
  have dp : d ∣ p := by exact_mod_cast T.d_dvd
  have dp' : d ≤ p := Nat.le_of_dvd p0 dp
  have room : 2 * Q + p ≤ m := by exact_mod_cast T.room
  intro R j jl jh
  dsimp only
  obtain ⟨w0, w1⟩ := noDrop_second_arm_weights (h := h) R head (by omega) r0 jl jh
  exact ⟨w0, w1, by rw [w0, w1, mul_zero, mul_zero, sub_self]⟩

end SkewExistenceAyb.OneShort
