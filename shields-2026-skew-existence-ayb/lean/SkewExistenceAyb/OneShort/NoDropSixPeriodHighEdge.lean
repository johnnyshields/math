/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.OneShort.NoDropSixPeriodHighMultiplier

/-! The first high-grade edge, its actual central block, and an active-endpoint test. -/

namespace SkewExistenceAyb.OneShort

open SkewExistenceAyb SkewExistenceAyb.Induction SkewExistenceAyb.Layers
  SkewExistenceAyb.Top SkewExistenceAyb.FullDiagonal SkewExistenceAyb.Placements
  SkewExistenceAyb.Offsets SkewGluing SkewRestorationClock.Words Finset
open PowerSeries (coeff)

/-- On the genuine matched central pair, the later below-diagonal sample has this
actual block reading. Both gauges agree through the complete fitted block, but the
sum retains their high coefficients and the child's unpaid high entry. -/
theorem six_period_edge_central_block {F B : Diagram} {m Q c : ℕ} [NeZero Q]
    {h : Coequal F B (m + c)} {φ : PowerSeries HField} {Fu : ℕ → ZMod Q → HField}
    (S : StopData h φ m Q Q c (Q - 1)) (six : m = 6 * Q)
    (SL : ShorterLists h 0 Q c Q Fu)
    (headF : NaturalHead F (m + c) Q c Q)
    (headRotF : NaturalHead (rotate F) (m + c) Q c Q)
    {x y : ℕ} (item : IsPositiveItem (wordX F) (wordY F) x y)
    (yN : y < m + c) (wide : Q + c < y - x) :
    ∃ (A A' : Diagram) (M : Matched (D := A) (D' := A') h.turn (2 * Q) (2 * Q + c)),
      (∀ s, 0 < s → s < Q → coeff s (M.left.nu h.left) = 0) ∧
      (∀ s, 0 < s → s < Q → coeff s (M.left.mu h.left) = 0) ∧
      (∀ s, 0 < s → s < Q → coeff s (M.right.nu h.turn.right) = 0) ∧
      (∀ s, 0 < s → s < Q → coeff s (M.right.mu h.turn.right) = 0) ∧
      ent h.turn.xM (4 * Q - c) (3 * Q + c) =
        ∑ p ∈ Finset.range (2 * Q - c + 1), ∑ q ∈ Finset.range (Q + c + 1),
          coeff (2 * Q - c - p) (M.left.nu h.left) *
            coeff (Q + c - q) (M.left.mu h.left) * ent M.coequal.xM p q := by
  have step := SL.step
  have c0 := SL.width
  obtain ⟨xe, ye, _, A, K, nu, mu⟩ :=
    tied_six_period_central_item S six SL headF headRotF item yN wide
  have r : h.turn.ReachLE c := fun i j _ _ below => SL.reach i j (by omega)
  have pos : IsPositiveItem (wordX F) (wordY F) (2 * Q) (2 * Q + (2 * Q + c)) := by
    rw [xe, ye] at item
    simpa only [show 2 * Q + (2 * Q + c) = 4 * Q + c by omega] using item
  obtain ⟨A', M, _⟩ := h.turn.reach_match_item r K pos (by have := S.Q0; omega)
  have kle : M.left = K := Subsingleton.elim _ _
  have hn : Agree (2 * Q - c) (M.left.nu h.turn.left) (M.right.nu h.turn.right) := by
    intro s hs
    apply M.reach_nu r
    omega
  have hm : Agree (Q + c) (M.left.mu h.turn.left) (M.right.mu h.turn.right) := by
    intro s hs
    apply M.reach_mu r
    omega
  have read := M.diff (x := 2 * Q - c) (y := Q + c) (by omega) (by omega) hn hm
  have cn : h.turn.left = h.left := Subsingleton.elim _ _
  rw [cn] at read
  refine ⟨A, A', M, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [kle] using nu
  · simpa only [kle] using mu
  · intro s s0 sb
    rw [← M.reach_nu r s (by omega), cn, kle]
    exact nu s s0 sb
  · intro s s0 sb
    rw [← M.reach_mu r s (by omega), cn, kle]
    exact mu s s0 sb
  · simpa only [show 2 * Q + (2 * Q - c) = 4 * Q - c by omega,
      show m + c - (2 * Q + (2 * Q + c) - (Q + c)) = 3 * Q + c by omega] using read

/-- The terminal summand of the real central block is an unmodified child entry.
Its exponent pair is fitted and is exactly grade `Q` for reach `c`. -/
theorem six_period_edge_child_top_term {F B A A' : Diagram} {m Q c : ℕ}
    {h : Coequal F B (m + c)} {Fu : ℕ → ZMod Q → HField}
    (SL : ShorterLists h 0 Q c Q Fu)
    (M : Matched (D := A) (D' := A') h.turn (2 * Q) (2 * Q + c)) :
    0 < 2 * Q - c ∧ 0 < Q + c ∧
      2 * Q - c ≤ 2 * Q + c ∧ Q + c ≤ 2 * Q + c ∧
      (2 * Q - c) + (Q + c) + c = (2 * Q + c) + Q ∧
      coeff (2 * Q - c - (2 * Q - c)) (M.left.nu h.left) *
          coeff (Q + c - (Q + c)) (M.left.mu h.left) *
          ent M.coequal.xM (2 * Q - c) (Q + c) =
        ent M.coequal.xM (2 * Q - c) (Q + c) := by
  have step := SL.step
  have c0 := SL.width
  refine ⟨by omega, by omega, by omega, by omega, by omega, ?_⟩
  rw [Nat.sub_self, Nat.sub_self, PowerSeries.coeff_zero_eq_constantCoeff_apply,
    PowerSeries.coeff_zero_eq_constantCoeff_apply, (constantCoeff_nu M.left h.left).1,
    (constantCoeff_nu M.left h.left).2, one_mul, one_mul]

/-- At the physical edge the first pair crosses the actual head cut in the
below-diagonal direction; the second lies inside the central item. -/
theorem six_period_edge_true_cuts {F B : Diagram} {m Q c : ℕ}
    {h : Coequal F B (m + c)} {Fu : ℕ → ZMod Q → HField}
    (six : m = 6 * Q) (SL : ShorterLists h 0 Q c Q Fu)
    (headF : NaturalHead F (m + c) Q c Q)
    (headRB : NaturalHead (rotate B) (m + c) Q c Q) :
    IsCut F c ∧ IsCut F (Q + c) ∧
      IsCut (rotate B) c ∧ IsCut (rotate B) (Q + c) ∧
      Q ≤ Q + c ∧ Q + c < 2 * Q - c ∧
      2 * Q < 3 * Q ∧ 3 * Q < 4 * Q - c ∧ 4 * Q - c < 4 * Q + c := by
  have step := SL.step
  have c0 := SL.width
  refine ⟨⟨by rw [h.span_left]; omega, headF.initial_cut⟩,
    ⟨by rw [h.span_left]; omega, headF.cut_after⟩,
    ⟨by rw [h.turn.span_right]; omega, headRB.initial_cut⟩,
    ⟨by rw [h.turn.span_right]; omega, headRB.cut_after⟩,
    by omega, by omega, by omega, by omega, by omega⟩

/-- The actual fitted edge multiplier is the difference of the two physical reads. -/
theorem six_period_edge_multiplier {F B : Diagram} {m Q c : ℕ}
    {h : Coequal F B (m + c)} {Fu : ℕ → ZMod Q → HField}
    (six : m = 6 * Q) (SL : ShorterLists h 0 Q c Q Fu) :
    (h.turn.board (0 + c) SL.reach).arm Q (4 * Q - c) +
        (h.turn.board (0 + c) SL.reach).arm Q (m + c - Q) =
      ent h.turn.xM (4 * Q - c) (3 * Q + c) -
        ent h.turn.xM (2 * Q - c) (5 * Q + c) := by
  have step := SL.step
  have e := six_period_high_multiplier_displacement six SL (t := Q) (I := 4 * Q - c)
    (by omega) le_rfl (by omega)
  dsimp only at e
  have read := e.2.2.2.2.2.2.2.2.2.2
  simpa only [show Q + Q - c = 2 * Q - c by omega,
    show 6 * Q + c - Q = 5 * Q + c by omega,
    show 2 * Q - c + 2 * Q = 4 * Q - c by omega,
    show 5 * Q + c - 2 * Q = 3 * Q + c by omega] using read

/-- The coefficient of the one-period test is the genuine active endpoint. -/
theorem six_period_edge_active_nonzero {F B : Diagram} {m Q c t q₀ : ℕ}
    {h : Coequal F B (m + c)} (six : m = 6 * Q)
    (data : Entry h m m Q t Q q₀) :
    ent h.xM (5 * Q) Q ≠ 0 := by
  have active := data.activeX
  rw [h.ent_skew] at active
  have e : m - Q = 5 * Q := by have := data.double; omega
  rw [e] at active
  exact neg_ne_zero.mp active

/-- The actual active-endpoint test's remaining finite polarized terms. -/
noncomputable def sixPeriodEdgeActiveRemainder (X Y : ℕ → ℕ → HField) (Q c : ℕ) : HField :=
  (∑ p ∈ (Finset.range (3 * Q - c + 1)).erase Q,
    X (5 * Q) p * Y (3 * Q - c - p) (5 * Q + c)) +
  (∑ p ∈ Finset.range (5 * Q + 1), X p (3 * Q - c) * Y (5 * Q + c) (5 * Q - p)) +
  polTerm X Y (3 * Q - c) (5 * Q + c) (5 * Q) +
  (∑ p ∈ Finset.range (5 * Q + 1), X (5 * Q + c) p * Y (5 * Q - p) (3 * Q - c)) +
  (∑ p ∈ (Finset.range (5 * Q + c + 1)).erase Q,
    X p (5 * Q) * Y (3 * Q - c) (5 * Q + c - p))

/-- A fitted active-endpoint polarized triple controls the first one-period difference,
not the desired two-period difference. Its entire remaining sum is retained. -/
theorem six_period_edge_active_balance {F B : Diagram} {m Q c : ℕ}
    {h : Coequal F B (m + c)} {Fu : ℕ → ZMod Q → HField}
    (six : m = 6 * Q) (SL : ShorterLists h 0 Q c Q Fu) :
    ent h.xM (5 * Q) Q *
      (ent h.turn.xM (3 * Q - c) (4 * Q + c) -
        ent h.turn.xM (2 * Q - c) (5 * Q + c)) =
      sixPeriodEdgeActiveRemainder (ent h.xM) (ent h.turn.xM) Q c := by
  have step := SL.step
  let a := 5 * Q
  let b := 3 * Q - c
  let d := 5 * Q + c
  have kb : Q ∈ Finset.range (b + 1) := Finset.mem_range.mpr (by dsimp [b]; omega)
  have kd : Q ∈ Finset.range (d + 1) := Finset.mem_range.mpr (by dsimp [d]; omega)
  have pol := h.polarized (a := a) (b := b) (c := d)
    (by dsimp [a]; omega) (by dsimp [b]; omega) (by dsimp [d]; omega)
  unfold polTerm at pol
  have splitD := Finset.sum_erase_add (Finset.range (d + 1))
    (fun p => ent h.xM p a * ent h.turn.xM b (d - p)) kd
  rw [← Finset.sum_erase_add _ _ kb, ← splitD] at pol
  have skew := h.ent_skew Q a
  dsimp [a, b, d] at pol skew
  rw [skew] at pol
  have lc : 3 * Q - c - Q = 2 * Q - c := by omega
  have rc : 5 * Q + c - Q = 4 * Q + c := by omega
  rw [lc, rc] at pol
  unfold sixPeriodEdgeActiveRemainder polTerm
  linear_combination -pol

/-- The desired physical edge difference is the measured active-test displacement plus
one distinct, fitted, still-unpaid adjacent displacement. -/
theorem six_period_edge_two_steps {F B : Diagram} {m Q c : ℕ}
    {h : Coequal F B (m + c)} {Fu : ℕ → ZMod Q → HField}
    (six : m = 6 * Q) (SL : ShorterLists h 0 Q c Q Fu) :
    let Y := ent h.turn.xM
    (0 < 2 * Q - c ∧ 4 * Q - c < m + c ∧ 5 * Q + c < m + c) ∧
    Y (4 * Q - c) (3 * Q + c) - Y (2 * Q - c) (5 * Q + c) =
      (Y (3 * Q - c) (4 * Q + c) - Y (2 * Q - c) (5 * Q + c)) +
      (Y (4 * Q - c) (3 * Q + c) - Y (3 * Q - c) (4 * Q + c)) := by
  have step := SL.step
  dsimp only
  constructor
  · omega
  · ring

end SkewExistenceAyb.OneShort
