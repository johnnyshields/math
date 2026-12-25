/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.OneShort.NoDropFirstGaugePayment
import SkewExistenceAyb.OneShort.NoDropSecondGaugePayment

/-!
# Four physical weights at the turned moving test

`Coequal.turn` replaces the mate by its rotation, but keeps the first word:
the individual `C` table is the same, whereas the difference table is
`h.turn.xM`.  For the paired test the two first-family weights are exterior,
the second-family weights are paid by the actual cut or exterior, and the
common third and fourth weights cross the same cut or lie outside the board.
The tail payment below is geometric, not an undo of higher gauge orders.
-/
namespace SkewExistenceAyb.OneShort

open SkewExistenceAyb SkewExistenceAyb.Induction SkewExistenceAyb.Layers
  SkewExistenceAyb.Top SkewExistenceAyb.Placements SkewGluing SkewRestorationClock
  SkewRestorationClock.Words

/-- Turning the mate preserves the physical individual-entry table. -/
theorem noDrop_turn_individual_entry {F B : Diagram} {N c : ℕ} {h : Coequal F B N}
    (R : ∀ i j, i + j + c < N → ent h.xM i j = 0)
    (R' : ∀ i j, i + j + c < N → ent h.turn.xM i j = 0) (x y : ℤ) :
    (h.turn.board c R').ent x y = (h.board c R).ent x y := by
  change cint (ent (cM h.turn.left h.turn.span_left)) x ((N : ℤ) - y) =
    cint (ent (cM h.left h.span_left)) x ((N : ℤ) - y)
  have left_eq : h.turn.left = h.left := Subsingleton.elim _ _
  have span_eq : h.turn.span_left = h.span_left := Subsingleton.elim _ _
  rw [left_eq, span_eq]

/-- An individual board entry is zero across a true cut, including its
zero-padded exterior. -/
private theorem cut_weight {F B : Diagram} {N c Q : ℕ} {h : Coequal F B N}
    (R : ∀ i j, i + j + c < N → ent h.turn.xM i j = 0)
    (head : IsCut F (Q + c)) {x y : ℤ} (hx : x ≤ Q + c) (hy : (Q + c : ℤ) < y) :
    (h.turn.board c R).ent x y = 0 := by
  let D := h.turn.board c R
  by_cases inside : 0 ≤ x ∧ y ≤ N
  · have yn : 0 ≤ y := by omega
    have cut : ent (cM h.turn.left h.turn.span_left) x.toNat (N - y.toNat) = 0 :=
      cM_eq_zero_of_cut h.turn.left h.turn.span_left (c := Q + c) (i := x.toNat)
        (j := y.toNat) head (by omega) (by omega) (by omega)
    unfold Board.ent cint
    rw [show D.l = N from rfl, ite_eq_left (by omega),
      show ((N : ℤ) - y).toNat = N - y.toNat by omega]
    exact cut
  · unfold Board.ent cint
    rw [show D.l = N from rfl, ite_eq_right (by omega)]

/-- All four families vanish separately on both actual paired tests, for
all positive grades.  The arbitrary positive tail is paid only by physical
cut and padding, not by a higher-gauge period. -/
theorem noDrop_turn_paired_arms_zero
    {F B : Diagram} {N Q c j : ℕ} {h : Coequal F B N}
    (R : ∀ i k, i + k + c < N → ent h.turn.xM i k = 0)
    (head : IsCut F (Q + c)) (room : 2 * Q + 2 * c + 3 ≤ N)
    (jlo : Q + (c + 1) ≤ j) (jhi : j ≤ N)
    {x : ℤ} {T : ℕ}
    (direction : x = (c + 1 : ℕ) + (c : ℤ) - (N - Q : ℕ))
    (fit : x + T = (j - Q : ℕ)) :
    ∀ u : ℕ, 0 < u →
      let D := h.turn.board c R
      D.arms x T (N - Q) (c + 1) (j - Q) u = 0 ∧
      D.arms (x + Q) T (N - Q) (Q + (c + 1)) j u = 0 := by
  intro u u0
  dsimp only
  let D := h.turn.board c R
  have w10 : D.ent (x - u) (j - Q : ℕ) = 0 := by
    simp only [Board.ent, cint, ite_eq_right (by omega :
      ¬(0 ≤ x - (u : ℤ) ∧ 0 ≤ (D.l : ℤ) - (j - Q : ℕ)))]
  have w11 : D.ent (x + Q - u) j = 0 := by
    simp only [Board.ent, cint, ite_eq_right (by omega :
      ¬(0 ≤ x + (Q : ℤ) - u ∧ 0 ≤ (D.l : ℤ) - j))]
  obtain ⟨w20, w21⟩ := noDrop_second_arm_weights (h := h) R head room u0 jlo jhi
  change D.ent (c + 1) (((j - Q : ℕ) : ℤ) + (N - Q : ℕ) - c + u) = 0 at w20
  change D.ent (Q + (c + 1)) ((j : ℤ) + (N - Q : ℕ) - c + u) = 0 at w21
  have w3 : D.ent ((N - Q : ℕ) - (T : ℤ) - u) (N - Q : ℕ) = 0 := by
    apply cut_weight (h := h) R head <;> omega
  have w4 : D.ent ((N : ℤ) - (N - Q : ℕ)) ((N : ℤ) - (N - Q : ℕ) + T + u) = 0 := by
    apply cut_weight (h := h) R head <;> omega
  change D.arms x T (N - Q) (c + 1) (j - Q) u = 0 ∧
    D.arms (x + Q) T (N - Q) (Q + (c + 1)) j u = 0
  constructor
  · simp only [Board.arms, show D.l = N from rfl, show D.e = c from rfl,
      Nat.cast_add, Nat.cast_one, w10, w20, w3, w4, mul_zero, sub_zero, add_zero]
  · simp only [Board.arms, show D.l = N from rfl, show D.e = c from rfl,
      Nat.cast_add, Nat.cast_one, w11, w21, w3, w4, mul_zero, sub_zero, add_zero]

/-- Both complete positive-grade remainders vanish, with no upper cutoff on
the geometric payment.  The `r < b` first-gauge part is included, but no
claim about undoing a gauge at grades `r ≥ b` is made. -/
theorem noDrop_turn_paired_remainders_zero
    {F B : Diagram} {N Q c j : ℕ} {h : Coequal F B N}
    (R : ∀ i k, i + k + c < N → ent h.turn.xM i k = 0)
    (head : IsCut F (Q + c)) (room : 2 * Q + 2 * c + 3 ≤ N)
    (jlo : Q + (c + 1) ≤ j) (jhi : j ≤ N)
    {x : ℤ} {T : ℕ}
    (direction : x = (c + 1 : ℕ) + (c : ℤ) - (N - Q : ℕ))
    (fit : x + T = (j - Q : ℕ)) (K : ℕ) :
    let D := h.turn.board c R
    (∑ u ∈ Finset.Ico 1 K, D.arms x T (N - Q) (c + 1) (j - Q) u) = 0 ∧
    (∑ u ∈ Finset.Ico 1 K, D.arms (x + Q) T (N - Q) (Q + (c + 1)) j u) = 0 := by
  dsimp only
  constructor <;> apply Finset.sum_eq_zero <;> intro u hu
  · exact (noDrop_turn_paired_arms_zero (h := h) R head room jlo jhi direction fit u
      (Finset.mem_Ico.1 hu).1).1
  · exact (noDrop_turn_paired_arms_zero (h := h) R head room jlo jhi direction fit u
      (Finset.mem_Ico.1 hu).1).2

/-- The same remainders at the literal direction and length constructed in
`NoDropMovingDirection`, without requiring a separate fit hypothesis. -/
theorem noDrop_turn_fitted_remainders_zero
    {F B : Diagram} {N Q c j : ℕ} {h : Coequal F B N}
    (R : ∀ i k, i + k + c < N → ent h.turn.xM i k = 0)
    (head : IsCut F (Q + c)) (room : 2 * Q + 2 * c + 3 ≤ N)
    (jlo : Q + (c + 1) ≤ j) (jhi : j ≤ N) (K : ℕ) :
    let D := h.turn.board c R
    let x : ℤ := (c + 1 : ℕ) + (c : ℤ) - (N - Q : ℕ)
    let T : ℕ := (((j - Q : ℕ) : ℤ) - x).toNat
    x < 0 ∧ x + T = (j - Q : ℕ) ∧
    (∑ u ∈ Finset.Ico 1 K, D.arms x T (N - Q) (c + 1) (j - Q) u) = 0 ∧
    (∑ u ∈ Finset.Ico 1 K, D.arms (x + Q) T (N - Q) (Q + (c + 1)) j u) = 0 := by
  dsimp only
  let x : ℤ := (c + 1 : ℕ) + (c : ℤ) - (N - Q : ℕ)
  let T : ℕ := (((j - Q : ℕ) : ℤ) - x).toNat
  have xn : x < 0 := by dsimp [x]; omega
  have tx : x + T = ((j - Q : ℕ) : ℤ) := by dsimp [T]; omega
  have sums := noDrop_turn_paired_remainders_zero (h := h) R head room jlo jhi rfl tx K
  exact ⟨xn, tx, sums.1, sums.2⟩

end SkewExistenceAyb.OneShort
