/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.OneShort.NoDropCrossingItem

/-! The initial item's real border and the first possible post-head mismatch. -/

namespace SkewExistenceAyb.OneShort

open SkewExistenceAyb SkewExistenceAyb.Induction SkewExistenceAyb.Layers
  SkewExistenceAyb.Placements SkewGluing SkewRestorationClock SkewRestorationClock.Words

/-- On the no-initial-cut branch, the initial item's genuine nonzero extreme has zero at its
translated location across the real head cut.  The first post-head mismatch, if any, is chosen
separately, and both fitted ordered equations retain all arms and quadratic terms. -/
theorem crossing_border_and_post_head_tests {F B : Diagram} {N m Q H : ℕ}
    {h : Coequal F B N} {φ : PowerSeries HField} (S : StopData h φ m Q Q H (Q - 1))
    (headF : IsCut F (Q + H)) (headB : IsCut B (Q + H)) (notCut : ¬IsCut F H) :
    ∃ (a z : ℕ) (D₀ : Diagram) (I : ItemOf F a (z - a) D₀) (e : ℕ),
      1 ≤ a ∧ a ≤ H ∧ H < z ∧ z ≤ Q - 1 ∧
      IsPositiveItem (wordX F) (wordY F) a z ∧ IsPositiveItem (wordX B) (wordY B) a z ∧
      ent (cM h.left h.span_left) a (N - z) = -(chi I.connected)⁻¹ ∧
      ent (cM h.left h.span_left) a (N - z) ≠ 0 ∧
      ent (cM h.left h.span_left) (Q + a) (N - (Q + z)) = 0 ∧
      H + 1 ≤ e ∧ e < Q + H ∧ IsCut F (Q + e) ∧ IsCut B (Q + e) ∧
      (∀ k, H < k → k ≤ e → wordX F (Q + k) = wordX B (Q + k) ∧
        wordY F (Q + k) = wordY B (Q + k)) ∧
      ((¬(∀ k, H < k → k ≤ e → wordX F (Q + k) = wordX F k ∧
          wordY F (Q + k) = wordY F k)) →
        ∃ r, H < r ∧ r ≤ e ∧
          ¬(wordX F (Q + r) = wordX F r ∧ wordY F (Q + r) = wordY F r) ∧
          ∀ k, H < k → k < r → wordX F (Q + k) = wordX F k ∧
            wordY F (Q + k) = wordY F k) ∧
      (z ≤ e →
        ∃ (R : ∀ i k, i + k + H < N → ent h.xM i k = 0),
        let D := h.board H R
        D.ent ((H : ℤ) - (H - a : ℕ)) z = -(chi I.connected)⁻¹ ∧
        D.ent ((Q + H : ℕ) - (H - a : ℤ)) (Q + z) = 0 ∧
        (D.arm (H - a) (H + 1) + D.arm (H - a) (N - (H + 1))) *
            D.ent ((H : ℤ) - (H - a : ℕ)) z =
          (D.arm (H - a) (H + 1) + D.arm (H - a) (N - (H + 1))) *
            (-(chi I.connected)⁻¹) ∧
        (D.arm (H - a) (Q + (H + 1)) + D.arm (H - a) (N - (H + 1))) *
            D.ent ((Q + H : ℕ) - (H - a : ℤ)) (Q + z) = 0 ∧
       ((D.arm (H - a) (H + 1) + D.arm (H - a) (N - (H + 1))) *
         (-(chi I.connected)⁻¹) = 0 ↔
         D.arm (H - a) (H + 1) + D.arm (H - a) (N - (H + 1)) = 0) ∧
       D.arm (H - a) (H + 1) + D.arm (H - a) (N - (H + 1)) = 0) ∧
      ∀ j, Q + (H + 1) ≤ j → j ≤ Q + e →
        ∃ (R : ∀ i k, i + k + H < N → ent h.xM i k = 0),
        let D := h.board H R
        (∑ u ∈ Finset.range (N + H + 1),
          D.arms H (j - Q - H) (H + 1) (H + 1) (j - Q) u) +
            quadPart D.X (H + 1) (N - (j - Q)) (N - (H + 1)) = 0 ∧
        (∑ u ∈ Finset.range (N + H + 1),
          D.arms (Q + H) (j - Q - H) (H + 1) (Q + (H + 1)) j u) +
            quadPart D.X (Q + (H + 1)) (N - j) (N - (H + 1)) = 0 := by
  classical
  obtain ⟨_, cuts | ⟨a, z, Hq, a1, aH, Hz, zQ, width, itemF, itemB, zN, initialWords⟩⟩ :=
    tied_initial_cut_or_shared_item S
  · exact (notCut cuts.1).elim
  obtain ⟨D₀, I⟩ := exists_itemOf h.left itemF (by rw [h.span_left]; exact zN)
  have ext : ent (cM h.left h.span_left) a (N - z) = -(chi I.connected)⁻¹ := by
    have x := I.extreme h.left h.span_left
    rwa [show a + (z - a) = z by omega] at x
  have extNe : ent (cM h.left h.span_left) a (N - z) ≠ 0 := by
    have x := I.extreme_ne_zero h.left h.span_left
    rwa [show a + (z - a) = z by omega] at x
  have room := S.room
  have sp := S.span
  have cutZero : ent (cM h.left h.span_left) (Q + a) (N - (Q + z)) = 0 :=
    cM_eq_zero_of_cut h.left h.span_left headF (by omega) (by omega) (by omega)
  have S' : StopData h φ m Q Q H (H + 1) :=
    { S with
      tP := Hq
      vanish := fun i j iQ jQ high top => S.vanish i j iQ jQ high (by omega) }
  obtain ⟨e, he, eQ, f, b, first, words, _, _, _, _⟩ := tied_first_next_slab S' headF headB
  obtain ⟨e', he', eQ', f', b', first', tests⟩ := tied_first_inside_ordered_tests S' headF headB
  have ee : e = e' := by
    apply Nat.le_antisymm
    · by_contra bad
      have lt : e' < e := by omega
      exact first e' (by omega) lt f'
    · by_contra bad
      have lt : e < e' := by omega
      exact first' e (by omega) lt f
  subst e'
  refine ⟨a, z, D₀, I, e, a1, aH, Hz, zQ, itemF, itemB, ext, extNe, cutZero,
    he, eQ, f, b, words, ?_, ?_, ?_⟩
  · intro fail
    have existsBad : ∃ r, H < r ∧ r ≤ e ∧
        ¬(wordX F (Q + r) = wordX F r ∧ wordY F (Q + r) = wordY F r) := by
      by_contra none
      apply fail
      intro k kH ke
      by_contra bad
      exact none ⟨k, kH, ke, bad⟩
    let r := Nat.find existsBad
    obtain ⟨rH, re, bad⟩ := Nat.find_spec existsBad
    refine ⟨r, rH, re, bad, ?_⟩
    intro k kH kr
    by_contra badk
    exact Nat.find_min existsBad kr ⟨kH, by omega, badk⟩
  · intro ze
    obtain ⟨R, _, _, _, _, _⟩ := tests (Q + z) (by omega) (by omega)
    let D := h.board H R
    have w0 : D.ent ((H : ℤ) - (H - a : ℕ)) z = -(chi I.connected)⁻¹ := by
      change cint (ent (cM h.left h.span_left)) ((H : ℤ) - (H - a : ℕ)) ((N : ℤ) - z) = _
      rw [cint, ite_eq_left (by omega),
        show ((H : ℤ) - (H - a : ℕ)).toNat = a by omega,
        show ((N : ℤ) - z).toNat = N - z by omega, ext]
    have w1 : D.ent ((Q + H : ℕ) - (H - a : ℤ)) (Q + z) = 0 := by
      change cint (ent (cM h.left h.span_left)) ((Q + H : ℕ) - (H - a : ℤ))
        ((N : ℤ) - (Q + z : ℕ)) = _
      rw [cint, ite_eq_left (by omega),
        show (((Q + H : ℕ) : ℤ) - (H - a : ℤ)).toNat = Q + a by omega,
        show ((N : ℤ) - (Q + z : ℕ)).toNat = N - (Q + z) by omega, cutZero]
    have ar0 : D.arm (H - a) (H + 1) = 0 := by
      change armF (ent h.xM) N H (H - a) (H + 1) = 0
      unfold armF
      split_ifs
      · exact rows_below_lag h (D := Q) (by omega) S.lag Hq _
      · rfl
    have ar1 : D.arm (H - a) (N - (H + 1)) = 0 := by
      change armF (ent h.xM) N H (H - a) (N - (H + 1)) = 0
      unfold armF
      split_ifs with fit
      · rw [show N + (H - a) - H - (N - (H + 1)) = H - a + 1 by omega,
          h.ent_skew, rows_below_lag h (D := Q) (by omega) S.lag (by omega), neg_zero]
      · rfl
    refine ⟨R, w0, w1, by rw [w0], by rw [w1, mul_zero], ?_, by rw [ar0, ar1, add_zero]⟩
    have ne : -(chi I.connected)⁻¹ ≠ 0 := neg_ne_zero.mpr (inv_ne_zero (chi_ne_zero _))
    constructor
    · intro zero
      exact (mul_eq_zero.mp zero).resolve_right ne
    · intro zero
      rw [zero, zero_mul]
  · intro j jlo jhi
    obtain ⟨R, _, _, eq0, eq1, _⟩ := tests j jlo jhi
    exact ⟨R, eq0, eq1⟩

end SkewExistenceAyb.OneShort
