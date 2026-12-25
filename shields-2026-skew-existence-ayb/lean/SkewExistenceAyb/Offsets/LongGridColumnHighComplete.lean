/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Offsets.LongGridColumnNonlost

/-!
# High-range ordered tests at a grid column

Above the measured grades, canonical reach alone is not a statement about the parent
kernel. The actual high arms are bounded in the derivative domain with the tested row
and column retained; only then is the canonical reach bound applied.
-/

namespace SkewExistenceAyb.Offsets

open SkewExistenceAyb.Columns SkewExistenceAyb.FullDiagonal SkewExistenceAyb.Placements
  SkewGluing SkewRestorationClock.Words Finset

variable {F G : Diagram} {N b c d : ℕ} [NeZero b] [NeZero d]
  {Fu : ℕ → ZMod b → HField}

/-- At `T≥b`, a high first moving arm vanishes in the actual derivative board. A wider
child cannot contain both tested sites; the remaining terminal alternative is excluded by
the physical nonterminal-column condition. -/
theorem long_high_first_tail_zero (h : Coequal F G N)
    (S : ShorterLists h 0 b c d Fu)
    {x T t u : ℕ} (Tb : b ≤ T) (t0 : 0 < t) (tb : t ≤ b) (ub : b ≤ u)
    (fit : c ≤ x + t) (colfit : x + T ≤ N)
    (nonterminal : ∀ p w, IsPositiveItem (wordX F) (wordY F) p (p + w) →
      p + w < span F → b + c < w → x + T ≠ p + w)
    (deepest : ∀ p w, IsPositiveItem (wordX F) (wordY F) p (p + w) →
      p + w < span F → b + c < w →
      ¬ (p < x + t - c ∧ x + t - c < p + w ∧ p < x + T ∧ x + T < p + w)) :
    (h.turn.board (0 + c) S.reach).ent ((x : ℤ) - u) (x + T : ℕ) = 0 := by
  let B := h.turn.board (0 + c) S.reach
  have lists := (natural_domains h S).1
  have db := Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne b)) S.dvd
  have step := S.step
  have c0 := S.width
  have big : b + c < T + u := by omega
  by_cases ux : u ≤ x
  · have free : ∀ p w, ¬ Wide F (b + c) (x - u) (x + T) p w := by
      intro p w W
      have low := W.2.2.2.1
      have high := W.2.2.2.2
      have ne := nonterminal p w W.1 W.2.1 W.2.2.1
      apply deepest p w W.1 W.2.1 W.2.2.1
      omega
    have canonical := long_canonical_large h.left h.span_left (T := T + u) (x := x - u) big
    have kernel : ent (cM h.left h.span_left) (x - u) (N - (x + T)) = 0 := by
      rw [show x - u + (T + u) = x + T by omega,
        domEntry_root h.left h.span_left free] at canonical
      exact canonical
    have e := lists.ent (T + u) (x - u)
    rw [show ((x - u : ℕ) : ℤ) = (x : ℤ) - u by omega,
      show x - u + (T + u) = x + T by omega,
      entryAt_eq h.left h.span_left (by omega),
      show x - u + (T + u) = x + T by omega, kernel] at e
    exact e
  · have e := lists.neg ((x : ℤ) - u) (T + u) (by omega)
    have stop : (x : ℤ) - u + (T + u : ℕ) = (x + T : ℕ) := by push_cast; ring
    rwa [stop] at e

/-- Without the nonterminal condition, a nonzero high first arm forces the tested column
to be the actual terminal of a wide child. This isolates the only remaining high-tail
family; the second moving and both fixed families are treated independently below. -/
theorem long_high_first_tail_terminal (h : Coequal F G N)
    (S : ShorterLists h 0 b c d Fu)
    {x T t u : ℕ} (Tb : b ≤ T) (t0 : 0 < t) (tb : t ≤ b) (ub : b ≤ u)
    (fit : c ≤ x + t) (colfit : x + T ≤ N)
    (deepest : ∀ p w, IsPositiveItem (wordX F) (wordY F) p (p + w) →
      p + w < span F → b + c < w →
      ¬ (p < x + t - c ∧ x + t - c < p + w ∧ p < x + T ∧ x + T < p + w))
    (nonzero : (h.turn.board (0 + c) S.reach).ent ((x : ℤ) - u) (x + T : ℕ) ≠ 0) :
    ∃ p w, IsPositiveItem (wordX F) (wordY F) p (p + w) ∧
      p + w < span F ∧ b + c < w ∧ x + T = p + w := by
  by_contra no
  apply nonzero
  apply long_high_first_tail_zero h S Tb t0 tb ub fit colfit
  · intro p w item proper big eq
    exact no ⟨p, w, item, proper, big, eq⟩
  · exact deepest

/-- At `T≥b`, a high second moving arm vanishes in the actual derivative board. The row
is protected: its privacy excludes a wide child's opening, and for `u≥b` the tested column
lies strictly between the retained row and the moving endpoint. -/
theorem long_high_second_tail_zero (h : Coequal F G N)
    (S : ShorterLists h 0 b c d Fu) (growth : OffsetGrowth Fu 0 d b)
    {x T t u : ℕ} (Tb : b ≤ T) (t0 : 0 < t) (tb : t ≤ b) (ub : b ≤ u)
    (fit : c ≤ x + t) (rowpriv : ((x + t - c : ℕ) : ZMod b) ≠ 0)
    (deepest : ∀ p w, IsPositiveItem (wordX F) (wordY F) p (p + w) →
      p + w < span F → b + c < w →
      ¬ (p < x + t - c ∧ x + t - c < p + w ∧ p < x + T ∧ x + T < p + w)) :
    (h.turn.board (0 + c) S.reach).ent ((x + t - c : ℕ) : ℤ)
      (((x + T : ℕ) : ℤ) + t - c + u) = 0 := by
  let B := h.turn.board (0 + c) S.reach
  have lists := (natural_domains h S).1
  have db := Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne b)) S.dvd
  have step := S.step
  have c0 := S.width
  let row := x + t - c
  let stop := row + T + u
  have big : b + c < T + u := by omega
  have free : ∀ p w, ¬ Wide F (b + c) row stop p w := by
    intro p w W
    let I := itemWord_spec h.left W.1 W.2.1
    have aligned := (long_item_alignment h S growth I W.1 W.2.2.1).1
    have notopen : row ≠ p := by
      intro eq
      apply rowpriv
      change (row : ZMod b) = 0
      rw [eq, (ZMod.natCast_eq_zero_iff _ _).2 aligned]
    have low := W.2.2.2.1
    have high := W.2.2.2.2
    apply deepest p w W.1 W.2.1 W.2.2.1
    dsimp [stop, row] at *
    omega
  have canonical := long_canonical_large h.left h.span_left (T := T + u) (x := row) big
  have entEq : B.ent (row : ℤ) (stop : ℤ) = entryAt h.left h.span_left (T + u) row := by
    have e := lists.ent (T + u) row
    simpa only [stop, Nat.add_assoc] using e
  have zero : B.ent (row : ℤ) (stop : ℤ) = 0 := by
    rw [entEq]
    by_cases inside : row + (T + u) ≤ N
    · rw [entryAt_eq h.left h.span_left inside]
      rw [show row + (T + u) = stop by dsimp [stop]; omega,
        domEntry_root h.left h.span_left free] at canonical
      simpa only [stop, Nat.add_assoc] using canonical
    · exact ite_eq_right inside
  have endeq : (((x + T : ℕ) : ℤ) + t - c + u) = (stop : ℤ) := by dsimp [stop, row]; omega
  change B.ent (row : ℤ) (((x + T : ℕ) : ℤ) + t - c + u) = 0
  rw [endeq]
  exact zero

/-- Every actual high-grade `eq:padded-arms` term vanishes in the derivative domain.
No high-grade profile value or assumed parent-kernel reach bound is used. -/
theorem long_high_tail_arms_zero (h : Coequal F G N)
    (S : ShorterLists h 0 b c d Fu) (growth : OffsetGrowth Fu 0 d b)
    {x T t u : ℕ} (Tb : b ≤ T) (t0 : 0 < t) (tb : t ≤ b) (ub : b ≤ u)
    (fit : c ≤ x + t) (colfit : x + T ≤ N)
    (rowpriv : ((x + t - c : ℕ) : ZMod b) ≠ 0)
    (nonterminal : ∀ p w, IsPositiveItem (wordX F) (wordY F) p (p + w) →
      p + w < span F → b + c < w → x + T ≠ p + w)
    (deepest : ∀ p w, IsPositiveItem (wordX F) (wordY F) p (p + w) →
      p + w < span F → b + c < w →
      ¬ (p < x + t - c ∧ x + t - c < p + w ∧ p < x + T ∧ x + T < p + w)) :
    let B := h.turn.board (0 + c) S.reach
    B.arms x T t (x + t - c) (x + T) u = 0 := by
  let B := h.turn.board (0 + c) S.reach
  have first := long_high_first_tail_zero h S Tb t0 tb ub fit colfit nonterminal deepest
  have second := long_high_second_tail_zero h S growth Tb t0 tb ub fit rowpriv deepest
  have openzero : B.ent ((t : ℤ) - T - u) t = 0 := by
    unfold Board.ent cint
    exact ite_eq_right (by omega)
  have closezero : B.ent ((B.l : ℤ) - t) ((B.l : ℤ) - t + T + u) = 0 := by
    unfold Board.ent cint
    exact ite_eq_right (by omega)
  change B.arms x T t (x + t - c) (x + T) u = 0
  unfold Board.arms
  have be : B.e = c := by change 0 + c = c; omega
  rw [be]
  change (B.arm u (x + t - c) + B.arm u (B.l - t)) *
      B.ent ((x : ℤ) - u) (x + T : ℕ) -
    (B.arm u (B.l - (x + T)) + B.arm u (B.l - t)) *
      B.ent ((x + t - c : ℕ) : ℤ) (((x + T : ℕ) : ℤ) + t - c + u) +
    B.arm u (B.l - (x + T)) * B.ent ((t : ℤ) - T - u) t -
    B.arm u (x + t - c) * B.ent ((B.l : ℤ) - t) ((B.l : ℤ) - t + T + u) = 0
  rw [first, second, openzero, closezero]
  ring

/-- The high tail is zero on an actual matched long derivative board, with its own
inherited lists and its true local tested sites. -/
theorem long_high_domain_tail_zero {D D' : Diagram} {a l x T t u : ℕ}
    (h : Coequal F G N) (S : ShorterLists h 0 b c d Fu)
    (growth : OffsetGrowth Fu 0 d b) (M : Matched (D := D) (D' := D') h.turn a l)
    (pos : IsPositiveItem (wordX F) (wordY F) a (a + l)) (wide : b + c < l)
    (Tb : b ≤ T) (t0 : 0 < t) (tb : t ≤ b) (ub : b ≤ u)
    (fit : c ≤ x + t) (colfit : x + T ≤ l)
    (rowpriv : ((x + t - c : ℕ) : ZMod b) ≠ 0)
    (nonterminal : ∀ p w, IsPositiveItem (wordX D) (wordY D) p (p + w) →
      p + w < span D → b + c < w → x + T ≠ p + w)
    (deepest : ∀ p w, IsPositiveItem (wordX D) (wordY D) p (p + w) →
      p + w < span D → b + c < w →
      ¬ (p < x + t - c ∧ x + t - c < p + w ∧ p < x + T ∧ x + T < p + w)) :
    let al := long_item_alignment h S growth M.left pos wide
    let child := long_domain_lists h S M al.2.2.1 al.2.1 al.2.2.2.1 al.2.2.2.2
    let B := M.coequal.turn.turn.board (0 + c) child.reach
    B.arms x T t (x + t - c) (x + T) u = 0 := by
  obtain ⟨_, lc, bl, ν, μ⟩ := long_item_alignment h S growth M.left pos wide
  have child := long_domain_lists h S M bl lc ν μ
  exact long_high_tail_arms_zero M.coequal.turn child growth Tb t0 tb ub fit colfit rowpriv
    nonterminal deepest

/-- A nonwrapping fiber has no direction represented by the omitted endpoint `b`. -/
theorem long_high_direction_lt (h : Coequal F G N) (S : ShorterLists h 0 b c d Fu)
    (q : ZMod d) (nowrap : q.val + c < d) (r : ZMod b)
    (fiber : ZMod.castHom S.dvd (ZMod d) r = q) :
    longGridDirection c r < b := by
  have dir := long_grid_direction (b := b) S.width r
  by_contra! ge
  have eq : longGridDirection c r = b := by omega
  have mapped := congrArg (ZMod.castHom S.dvd (ZMod d)) dir.2.2
  simp only [map_natCast, map_add, fiber] at mapped
  rw [eq, (ZMod.natCast_eq_zero_iff _ _).2 S.dvd] at mapped
  have sumzero : ((q.val + c : ℕ) : ZMod d) = 0 := by
    rw [Nat.cast_add, ZMod.natCast_zmod_val]
    exact mapped.symm
  have div := (ZMod.natCast_eq_zero_iff _ _).1 sumzero
  have bound := Nat.le_of_dvd (by have := S.width; omega : 0 < q.val + c) div
  omega

/-- For `T≥b` the leading ordered arm on an admitted nonwrapping direction is the actual
first entry times the measured leading increment. The unmeasured column and `K` arms are
kept until their contact term cancels. -/
theorem long_high_leading_arm {D D' E : Diagram} {a l a₀ l₀ x T : ℕ}
    (h : Coequal F G N) (S : ShorterLists h 0 b c d Fu)
    (growth : OffsetGrowth Fu 0 d b)
    (I₀ : ItemOf F a₀ l₀ E)
    (pos₀ : IsPositiveItem (wordX F) (wordY F) a₀ (a₀ + l₀))
    (wide₀ : b + c < l₀) (left : 2 * b ≤ a₀) (right : a₀ + l₀ + 2 * b ≤ N)
    (M : Matched (D := D) (D' := D') h.turn a l)
    (pos : IsPositiveItem (wordX F) (wordY F) a (a + l)) (wide : b + c < l)
    (Tb : b ≤ T) (r : ZMod b) (q : ZMod d)
    (fiber : ZMod.castHom S.dvd (ZMod d) r = q) (q0 : q ≠ 0) (nowrap : q.val + c < d)
    (fit : c ≤ x + longGridDirection c r)
    (near : b ≤ x + longGridDirection c r - c + c)
    (room : x + longGridDirection c r - c + c < l)
    (rowfit : x + longGridDirection c r - c < l) (colfit : x + T ≤ l)
    (window : InWindow N b T (a + x)) (grid : ((a + x + T : ℕ) : ZMod b) = c)
    (rowpriv : ((a + x + longGridDirection c r - c : ℕ) : ZMod d) ≠ 0)
    (deepest : ∀ p w, IsPositiveItem (wordX D) (wordY D) p (p + w) →
      p + w < span D → b + c < w →
      ¬ (p < x + longGridDirection c r - c ∧ x + longGridDirection c r - c < p + w ∧
        p < x + T ∧ x + T < p + w))
    (two : ∀ z z', InWindow N b T z → InWindow N b T z' → (z : ZMod b) = z' →
      (z : ZMod d) ≠ 0 → (z : ZMod d) + T ≠ c →
      domEntry (b + c) F h.left z (z + T) =
        domEntry (b + c) F h.left z' (z' + T)) :
    let al := long_item_alignment h S growth M.left pos wide
    let child := long_domain_lists h S M al.2.2.1 al.2.1 al.2.2.2.1 al.2.2.2.2
    let B := M.coequal.turn.turn.board (0 + c) child.reach
    B.arms x T (longGridDirection c r) (x + longGridDirection c r - c) (x + T) 0 =
      (Fu 0 (((a + x : ℕ) : ZMod b) + r) - Fu 0 r) * B.ent x (x + T : ℕ) := by
  obtain ⟨_, lc, bl, ν, μ⟩ := long_item_alignment h S growth M.left pos wide
  let child := long_domain_lists h S M bl lc ν μ
  let B := M.coequal.turn.turn.board (0 + c) child.reach
  have dir := long_grid_direction (b := b) S.width r
  have tlt := long_high_direction_lt h S q nowrap r fiber
  have mapped := congrArg (ZMod.castHom S.dvd (ZMod d)) dir.2.2
  simp only [map_natCast, map_add, fiber] at mapped
  have td : (longGridDirection c r : ZMod d) ≠ c := by
    intro eq
    apply q0
    linear_combination eq - mapped
  have tphase : (longGridDirection c r : ZMod b) ≠ c := by
    intro eq
    apply td
    have cast := congrArg (ZMod.castHom S.dvd (ZMod d)) eq
    simpa only [map_natCast] using cast
  have coords := long_cross_coordinates h S growth M.left pos wide (T := T) fit
  have rowb : ((x + longGridDirection c r - c : ℕ) : ZMod b) ≠ 0 := by
    intro zero
    apply rowpriv
    have cast := congrArg (ZMod.castHom S.dvd (ZMod d)) coords.2.2.2.1
    simp only [map_natCast] at cast
    rw [cast]
    exact (ZMod.natCast_eq_zero_iff _ _).2
      (S.dvd.trans ((ZMod.natCast_eq_zero_iff _ _).1 zero))
  have coef := long_grid_leading_first_coefficient h S growth M pos wide r fit near room rowb tphase
  have db := Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne b)) S.dvd
  have step := S.step
  have Tc : c < T := by omega
  have contact := long_grid_actual_contact h S growth I₀ pos₀ wide₀ left right M pos wide
    Tc dir.1 dir.2.1 fit rowfit colfit window grid rowpriv td deepest two
  have refzero : B.ent ((longGridDirection c r : ℤ) - T) (longGridDirection c r) = 0 := by
    unfold Board.ent cint
    exact ite_eq_right (by omega)
  have closezero : B.ent ((B.l : ℤ) - longGridDirection c r)
      ((B.l : ℤ) - longGridDirection c r + T + 0) = 0 := by
    unfold Board.ent cint
    exact ite_eq_right (by omega)
  have omitted : (B.arm 0 (l - (x + T)) + B.arm 0 (l - longGridDirection c r)) *
      B.ent ((x + longGridDirection c r - c : ℕ) : ℤ)
        (((x + T : ℕ) : ℤ) + longGridDirection c r - c) = 0 := by
    dsimp only at contact
    rw [refzero, zero_sub] at contact
    linear_combination -contact
  change B.arms x T (longGridDirection c r) (x + longGridDirection c r - c) (x + T) 0 = _
  unfold Board.arms
  have be : B.e = c := by change 0 + c = c; omega
  have blen : B.l = l := rfl
  rw [blen, add_zero] at closezero
  change B.arm 0 (x + longGridDirection c r - c) + B.arm 0 (l - longGridDirection c r) =
    Fu 0 (((a + x : ℕ) : ZMod b) + r) - Fu 0 r at coef
  rw [be, blen]
  simp only [Nat.cast_zero, sub_zero, add_zero]
  rw [omitted, refzero, closezero]
  simp only [mul_zero, sub_zero, add_zero]
  rw [coef]

/-- Finite ordered sums reduce to grade zero when the complete positive measured mean
and each high-grade contribution vanish. -/
private theorem long_high_assemble {α : Type*}
    (R : Finset α) (b U : ℕ) (b0 : 0 < b) (bU : b ≤ U) (f : α → ℕ → HField)
    (positive : ∑ u ∈ (Finset.range b).filter (fun u : ℕ => 0 < u), ∑ r ∈ R, f r u = 0)
    (tail : ∀ r ∈ R, ∀ u, b ≤ u → f r u = 0) :
    ∑ r ∈ R, ∑ u ∈ Finset.range U, f r u = ∑ r ∈ R, f r 0 := by
  classical
  rw [Finset.sum_comm]
  let g := fun u => ∑ r ∈ R, f r u
  have trunc : (∑ u ∈ Finset.range U, g u) = ∑ u ∈ Finset.range b, g u := by
    refine (Finset.sum_subset (Finset.range_mono bU) fun u _ un => ?_).symm
    have ub : b ≤ u := by rw [Finset.mem_range] at un; omega
    exact Finset.sum_eq_zero fun r hr => tail r hr u ub
  change (∑ u ∈ Finset.range U, g u) = g 0
  rw [trunc]
  have zeros : (Finset.range b).filter (fun u : ℕ => ¬ 0 < u) = {0} := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
    omega
  have split := Finset.sum_filter_add_sum_filter_not (Finset.range b) (fun u : ℕ => 0 < u) g
  change (∑ u ∈ (Finset.range b).filter (fun u : ℕ => 0 < u), g u) = 0 at positive
  rw [positive, zeros, Finset.sum_singleton, zero_add] at split
  exact split.symm

/-- On a nonwrapping active fiber and at `T≥b`, the complete paired ordered sum in two
actual long derivative domains reduces to the leading physical first-arm difference.
Every measured positive grade and every actual high-tail grade is discharged. -/
theorem long_grid_high_complete
    {D₁ E₁ D₂ E₂ E : Diagram} {a₀ l₀ a₁ l₁ a₂ l₂ x₁ x₂ T U : ℕ}
    (h : Coequal F G N) (S : ShorterLists h 0 b c d Fu)
    (growth : OffsetGrowth Fu 0 d b)
    (I₀ : ItemOf F a₀ l₀ E)
    (pos₀ : IsPositiveItem (wordX F) (wordY F) a₀ (a₀ + l₀))
    (wide₀ : b + c < l₀) (left : 2 * b ≤ a₀) (right : a₀ + l₀ + 2 * b ≤ N)
    (M₁ : Matched (D := D₁) (D' := E₁) h.turn a₁ l₁)
    (M₂ : Matched (D := D₂) (D' := E₂) h.turn a₂ l₂)
    (pos₁ : IsPositiveItem (wordX F) (wordY F) a₁ (a₁ + l₁))
    (pos₂ : IsPositiveItem (wordX F) (wordY F) a₂ (a₂ + l₂))
    (wide₁ : b + c < l₁) (wide₂ : b + c < l₂)
    (Tb : b ≤ T) (bU : b ≤ U)
    (wy₁ : InWindow N b T (a₁ + x₁)) (wy₂ : InWindow N b T (a₂ + x₂))
    (same : ((a₁ + x₁ : ℕ) : ZMod b) = ((a₂ + x₂ : ℕ) : ZMod b))
    (q : ZMod d) (q0 : q ≠ 0) (active : q ≠ -((a₁ + x₁ : ℕ) : ZMod d))
    (nowrap : q.val + c < d) (grid : ((a₁ + x₁ + T : ℕ) : ZMod b) = c)
    (col₁ : x₁ + T + b ≤ l₁) (col₂ : x₂ + T + b ≤ l₂)
    (fits₁ : ∀ r : ZMod b, ZMod.castHom S.dvd (ZMod d) r = q →
      c ≤ x₁ + longGridDirection c r ∧ b ≤ x₁ + longGridDirection c r - c + c ∧
      x₁ + longGridDirection c r - c + c < l₁)
    (fits₂ : ∀ r : ZMod b, ZMod.castHom S.dvd (ZMod d) r = q →
      c ≤ x₂ + longGridDirection c r ∧ b ≤ x₂ + longGridDirection c r - c + c ∧
      x₂ + longGridDirection c r - c + c < l₂)
    (nt₁ : ∀ p w, IsPositiveItem (wordX D₁) (wordY D₁) p (p + w) →
      p + w < span D₁ → b + c < w → x₁ + T ≠ p + w)
    (nt₂ : ∀ p w, IsPositiveItem (wordX D₂) (wordY D₂) p (p + w) →
      p + w < span D₂ → b + c < w → x₂ + T ≠ p + w)
    (deep₁ : ∀ r : ZMod b, ZMod.castHom S.dvd (ZMod d) r = q → ∀ p w,
      IsPositiveItem (wordX D₁) (wordY D₁) p (p + w) → p + w < span D₁ → b + c < w →
      ¬ (p < x₁ + longGridDirection c r - c ∧ x₁ + longGridDirection c r - c < p + w ∧
        p < x₁ + T ∧ x₁ + T < p + w))
    (deep₂ : ∀ r : ZMod b, ZMod.castHom S.dvd (ZMod d) r = q → ∀ p w,
      IsPositiveItem (wordX D₂) (wordY D₂) p (p + w) → p + w < span D₂ → b + c < w →
      ¬ (p < x₂ + longGridDirection c r - c ∧ x₂ + longGridDirection c r - c < p + w ∧
        p < x₂ + T ∧ x₂ + T < p + w))
    (two : ∀ z z', InWindow N b T z → InWindow N b T z' → (z : ZMod b) = z' →
      (z : ZMod d) ≠ 0 → (z : ZMod d) + T ≠ c →
      domEntry (b + c) F h.left z (z + T) =
        domEntry (b + c) F h.left z' (z' + T))
    (higher : ∀ u, 0 < u → u < b →
      PrivCompared S.dvd N c (fun V z => domEntry (b + c) F h.left z (z + V)) (T + u)) :
    let al₁ := long_item_alignment h S growth M₁.left pos₁ wide₁
    let al₂ := long_item_alignment h S growth M₂.left pos₂ wide₂
    let child₁ := long_domain_lists h S M₁ al₁.2.2.1 al₁.2.1 al₁.2.2.2.1 al₁.2.2.2.2
    let child₂ := long_domain_lists h S M₂ al₂.2.2.1 al₂.2.1 al₂.2.2.2.1 al₂.2.2.2.2
    let B₁ := M₁.coequal.turn.turn.board (0 + c) child₁.reach
    let B₂ := M₂.coequal.turn.turn.board (0 + c) child₂.reach
    let R := Finset.univ.filter (fun r : ZMod b => ZMod.castHom S.dvd (ZMod d) r = q)
    ∑ r ∈ R, ∑ u ∈ Finset.range U,
      (B₁.arms x₁ T (longGridDirection c r) (x₁ + longGridDirection c r - c) (x₁ + T) u -
       B₂.arms x₂ T (longGridDirection c r) (x₂ + longGridDirection c r - c) (x₂ + T) u) =
    ∑ r ∈ R,
      ((Fu 0 (((a₁ + x₁ : ℕ) : ZMod b) + r) - Fu 0 r) *
        (B₁.ent x₁ (x₁ + T : ℕ) - B₂.ent x₂ (x₂ + T : ℕ))) := by
  classical
  have b0 := Nat.pos_of_ne_zero (NeZero.ne b)
  have db := Nat.le_of_dvd b0 S.dvd
  have step := S.step
  have Tc : c < T := by omega
  have dirs := fun r fr => long_nonlost_unwrapped_directions h S q nowrap r fr
  have positive := long_grid_positive_ordered_mean h S growth M₁ M₂ pos₁ pos₂ wide₁ wide₂
    Tc (by omega) wy₁ wy₂ same q active grid col₁ col₂ dirs fits₁ fits₂ nt₁ nt₂ deep₁ deep₂ higher
  let R : Finset (ZMod b) := Finset.univ.filter (fun r => ZMod.castHom S.dvd (ZMod d) r = q)
  have mem : ∀ r, r ∈ R ↔ ZMod.castHom S.dvd (ZMod d) r = q := fun r => by
    simp only [R, Finset.mem_filter, Finset.mem_univ, true_and]
  let B₁ := M₁.coequal.turn.turn.board (0 + c)
    (long_domain_lists h S M₁
      (long_item_alignment h S growth M₁.left pos₁ wide₁).2.2.1
      (long_item_alignment h S growth M₁.left pos₁ wide₁).2.1
      (long_item_alignment h S growth M₁.left pos₁ wide₁).2.2.2.1
      (long_item_alignment h S growth M₁.left pos₁ wide₁).2.2.2.2).reach
  let B₂ := M₂.coequal.turn.turn.board (0 + c)
    (long_domain_lists h S M₂
      (long_item_alignment h S growth M₂.left pos₂ wide₂).2.2.1
      (long_item_alignment h S growth M₂.left pos₂ wide₂).2.1
      (long_item_alignment h S growth M₂.left pos₂ wide₂).2.2.2.1
      (long_item_alignment h S growth M₂.left pos₂ wide₂).2.2.2.2).reach
  let f := fun (r : ZMod b) (u : ℕ) =>
    B₁.arms x₁ T (longGridDirection c r) (x₁ + longGridDirection c r - c) (x₁ + T) u -
    B₂.arms x₂ T (longGridDirection c r) (x₂ + longGridDirection c r - c) (x₂ + T) u
  have grid₂ : ((a₂ + x₂ + T : ℕ) : ZMod b) = c := by
    rw [Nat.cast_add, ← same, ← Nat.cast_add]
    exact grid
  have rowdata : ∀ r ∈ R,
      ((a₁ + x₁ + longGridDirection c r - c : ℕ) : ZMod d) ≠ 0 ∧
      ((a₂ + x₂ + longGridDirection c r - c : ℕ) : ZMod d) ≠ 0 := by
    intro r hr
    have fr := (mem r).1 hr
    obtain ⟨f₁, -, -⟩ := fits₁ r fr
    obtain ⟨f₂, -, -⟩ := fits₂ r fr
    have dir := long_grid_direction (b := b) S.width r
    have rowphase : ((a₁ + x₁ + longGridDirection c r - c : ℕ) : ZMod d) =
        ((a₁ + x₁ : ℕ) : ZMod d) + q := by
      have ff : c ≤ a₁ + x₁ + longGridDirection c r := by omega
      have cast := congrArg (ZMod.castHom S.dvd (ZMod d)) dir.2.2
      simp only [map_natCast, map_add, fr] at cast
      rw [Nat.cast_sub ff, Nat.cast_add, cast]
      ring
    have rp₁ : ((a₁ + x₁ + longGridDirection c r - c : ℕ) : ZMod d) ≠ 0 := by
      rw [rowphase]
      intro bad
      exact active (by linear_combination bad)
    have f₁' : c ≤ a₁ + x₁ + longGridDirection c r := by omega
    have f₂' : c ≤ a₂ + x₂ + longGridDirection c r := by omega
    have roweq : ((a₁ + x₁ + longGridDirection c r - c : ℕ) : ZMod b) =
        ((a₂ + x₂ + longGridDirection c r - c : ℕ) : ZMod b) := by
      rw [Nat.cast_sub f₁', Nat.cast_sub f₂']
      simp only [Nat.cast_add] at same ⊢
      rw [same]
    have roweq' := congrArg (ZMod.castHom S.dvd (ZMod d)) roweq
    simp only [map_natCast] at roweq'
    exact ⟨rp₁, by rwa [← roweq']⟩
  have tail : ∀ r ∈ R, ∀ u, b ≤ u → f r u = 0 := by
    intro r hr u ub
    have fr := (mem r).1 hr
    obtain ⟨f₁, -, h₁⟩ := fits₁ r fr
    obtain ⟨f₂, -, h₂⟩ := fits₂ r fr
    have dir := long_grid_direction (b := b) S.width r
    have coord₁ := long_cross_coordinates h S growth M₁.left pos₁ wide₁ (T := T) f₁
    have coord₂ := long_cross_coordinates h S growth M₂.left pos₂ wide₂ (T := T) f₂
    have rp₁ : ((x₁ + longGridDirection c r - c : ℕ) : ZMod b) ≠ 0 := by
      intro zero
      apply (rowdata r hr).1
      have e := congrArg (ZMod.castHom S.dvd (ZMod d)) coord₁.2.2.2.1
      simp only [map_natCast] at e
      rw [e]
      exact (ZMod.natCast_eq_zero_iff _ _).2
        (S.dvd.trans ((ZMod.natCast_eq_zero_iff _ _).1 zero))
    have rp₂ : ((x₂ + longGridDirection c r - c : ℕ) : ZMod b) ≠ 0 := by
      intro zero
      apply (rowdata r hr).2
      have e := congrArg (ZMod.castHom S.dvd (ZMod d)) coord₂.2.2.2.1
      simp only [map_natCast] at e
      rw [e]
      exact (ZMod.natCast_eq_zero_iff _ _).2
        (S.dvd.trans ((ZMod.natCast_eq_zero_iff _ _).1 zero))
    have z₁ := long_high_domain_tail_zero h S growth M₁ pos₁ wide₁ (by omega)
      dir.1 dir.2.1 ub f₁ (by omega) rp₁ nt₁ (deep₁ r fr)
    have z₂ := long_high_domain_tail_zero h S growth M₂ pos₂ wide₂ (by omega)
      dir.1 dir.2.1 ub f₂ (by omega) rp₂ nt₂ (deep₂ r fr)
    dsimp only [f, B₁, B₂]
    rw [z₁, z₂, sub_self]
  have pos' : ∑ u ∈ (Finset.range b).filter (fun u : ℕ => 0 < u), ∑ r ∈ R, f r u = 0 := by
    simpa only [f, R, B₁, B₂] using positive
  have assembled := long_high_assemble R b U b0 bU f pos' tail
  dsimp only
  change (∑ r ∈ R, ∑ u ∈ Finset.range U, f r u) = _
  rw [assembled]
  refine Finset.sum_congr rfl fun r hr => ?_
  have fr := (mem r).1 hr
  obtain ⟨f₁, n₁, h₁⟩ := fits₁ r fr
  obtain ⟨f₂, n₂, h₂⟩ := fits₂ r fr
  have one := long_high_leading_arm h S growth I₀ pos₀ wide₀ left right M₁ pos₁ wide₁ Tb r q fr
    q0 nowrap f₁ n₁ h₁ (by omega) (by omega) wy₁ grid (rowdata r hr).1 (deep₁ r fr) two
  have other := long_high_leading_arm h S growth I₀ pos₀ wide₀ left right M₂ pos₂ wide₂ Tb r q fr
    q0 nowrap f₂ n₂ h₂ (by omega) (by omega) wy₂ grid₂ (rowdata r hr).2 (deep₂ r fr) two
  dsimp only [f]
  rw [one, other, ← same]
  ring

omit [NeZero b] [NeZero d] in
/-- When the direction lies below a high reach, the differentiated entry and the quadratic
part of the actual ordered equation both vanish. -/
theorem long_high_ordered_zero (h : Coequal F G N) (S : ShorterLists h 0 b c d Fu)
    {x T t U : ℕ} (Tc : c < T) (tT : t < T) (t0 : 0 < t) (tN : t ≤ N)
    (fit : c ≤ x + t) (rowfit : x + t - c ≤ N) (colfit : x + T ≤ N)
    (Ufit : c + N < U) :
    let B := h.turn.board (0 + c) S.reach
    ∑ u ∈ Finset.range U, B.arms x T t (x + t - c) (x + T) u = 0 := by
  let B := h.turn.board (0 + c) S.reach
  have row : (((x + t - c : ℕ) : ℤ)) = (x : ℤ) + t - B.e := by
    change ((x + t - c : ℕ) : ℤ) = (x : ℤ) + t - (0 + c : ℕ)
    omega
  have col : (((x + T : ℕ) : ℤ)) = (x : ℤ) + T := by push_cast; ring
  have diffzero : ent h.turn.xM (x + t - c) (N - (x + T)) = 0 :=
    S.reach _ _ (by omega)
  have derivzero := h.turn.board_deriv_zero S.reach diffzero (k := N - t)
  have quadzero : quadPart B.X (x + t - c) (B.l - (x + T)) (B.l - t) = 0 := by
    apply B.quadPart_eq_zero
    change x + t - c + (N - (x + T)) + (N - t) + 2 * (0 + c) < 2 * N
    omega
  have uf : B.e + B.l < U := by change 0 + c + N < U; omega
  have dz : B.deriv (x + t - c) (B.l - (x + T)) (B.l - t) = 0 := by
    change (h.turn.board (0 + c) S.reach).deriv (x + t - c) (N - (x + T)) (N - t) = 0
    exact derivzero
  have ordered := B.ordered_arms (x := x) (T := T) (t := t) (I := x + t - c)
    (J := x + T) (U := U) row col rowfit colfit t0 tN uf
  rw [dz, quadzero, add_zero] at ordered
  exact ordered.symm

omit [NeZero b] [NeZero d] in
/-- A high target with nonterminal column is already read in the derivative domain when
the positive direction puts its retained row strictly between the target endpoints. -/
theorem long_high_target_in_domain (h : Coequal F G N) {x T t : ℕ}
    (ct : c < t) (tT : t < T + c) (fit : c ≤ x + t) (T0 : 0 < T)
    (nonterminal : ∀ p w, IsPositiveItem (wordX F) (wordY F) p (p + w) →
      p + w < span F → b + c < w → x + T ≠ p + w)
    (deepest : ∀ p w, IsPositiveItem (wordX F) (wordY F) p (p + w) →
      p + w < span F → b + c < w →
      ¬ (p < x + t - c ∧ x + t - c < p + w ∧ p < x + T ∧ x + T < p + w)) :
    ent (cM h.left h.span_left) x (N - (x + T)) =
      domEntry (b + c) F h.left x (x + T) := by
  have free : ∀ p w, ¬ Wide F (b + c) x (x + T) p w := by
    intro p w W
    have low := W.2.2.2.1
    have high := W.2.2.2.2
    have ne := nonterminal p w W.1 W.2.1 W.2.2.1
    apply deepest p w W.1 W.2.1 W.2.2.1
    omega
  exact (domEntry_root h.left h.span_left free).symm

/-- The true target entry on a matched long derivative board is its ambient canonical
entry, if a positive shift keeps the retained row strictly between target endpoints. -/
theorem long_high_domain_target {D D' : Diagram} {a l x T t : ℕ}
    (h : Coequal F G N) (S : ShorterLists h 0 b c d Fu)
    (growth : OffsetGrowth Fu 0 d b) (M : Matched (D := D) (D' := D') h.turn a l)
    (pos : IsPositiveItem (wordX F) (wordY F) a (a + l)) (wide : b + c < l)
    (ct : c < t) (tT : t < T + c) (fit : c ≤ x + t) (T0 : 0 < T)
    (colfit : x + T ≤ l)
    (nonterminal : ∀ p w, IsPositiveItem (wordX D) (wordY D) p (p + w) →
      p + w < span D → b + c < w → x + T ≠ p + w)
    (deepest : ∀ p w, IsPositiveItem (wordX D) (wordY D) p (p + w) →
      p + w < span D → b + c < w →
      ¬ (p < x + t - c ∧ x + t - c < p + w ∧ p < x + T ∧ x + T < p + w)) :
    let al := long_item_alignment h S growth M.left pos wide
    let child := long_domain_lists h S M al.2.2.1 al.2.1 al.2.2.2.1 al.2.2.2.2
    let B := M.coequal.turn.turn.board (0 + c) child.reach
    B.ent x (x + T : ℕ) = domEntry (b + c) F h.left (a + x) (a + x + T) := by
  obtain ⟨_, lc, bl, ν, μ⟩ := long_item_alignment h S growth M.left pos wide
  let child := long_domain_lists h S M bl lc ν μ
  let B := M.coequal.turn.turn.board (0 + c) child.reach
  have lists := (natural_domains M.coequal.turn child).1
  have value := lists.ent T x
  rw [entryAt_eq M.left.connected M.left.span_eq colfit] at value
  have localEq := long_high_target_in_domain (b := b) (c := c) M.coequal.turn
    ct tT fit T0 nonterminal deepest
  have moved := long_cross_domEntry h.left M.left pos wide (p := x) (q := x + T) (by omega) colfit
  rw [show a + (x + T) = a + x + T by omega] at moved
  exact value.trans (localEq.trans moved)

/-- A positive small-grid direction on a nonwrapping fiber is strictly later than `c`. -/
theorem long_high_direction_gt (h : Coequal F G N) (S : ShorterLists h 0 b c d Fu)
    (q : ZMod d) (q0 : q ≠ 0) (nowrap : q.val + c < d) (r : ZMod b)
    (fiber : ZMod.castHom S.dvd (ZMod d) r = q) :
    c < longGridDirection c r := by
  have ge := long_nonlost_unwrapped_directions h S q nowrap r fiber
  have dir := long_grid_direction (b := b) S.width r
  have mapped := congrArg (ZMod.castHom S.dvd (ZMod d)) dir.2.2
  simp only [map_natCast, map_add, fiber] at mapped
  by_contra! le
  have eq : longGridDirection c r = c := by omega
  rw [eq] at mapped
  apply q0
  linear_combination -mapped

/-- A moving nonwrapping fiber forces the high mixed targets to agree in the actual
ambient canonical array, for the physical two-long-domain placement specified here. -/
theorem long_grid_high_compared
    {D₁ E₁ D₂ E₂ E : Diagram} {a₀ l₀ a₁ l₁ a₂ l₂ x₁ x₂ T : ℕ}
    (h : Coequal F G N) (S : ShorterLists h 0 b c d Fu)
    (growth : OffsetGrowth Fu 0 d b)
    (I₀ : ItemOf F a₀ l₀ E)
    (pos₀ : IsPositiveItem (wordX F) (wordY F) a₀ (a₀ + l₀))
    (wide₀ : b + c < l₀) (left : 2 * b ≤ a₀) (right : a₀ + l₀ + 2 * b ≤ N)
    (M₁ : Matched (D := D₁) (D' := E₁) h.turn a₁ l₁)
    (M₂ : Matched (D := D₂) (D' := E₂) h.turn a₂ l₂)
    (pos₁ : IsPositiveItem (wordX F) (wordY F) a₁ (a₁ + l₁))
    (pos₂ : IsPositiveItem (wordX F) (wordY F) a₂ (a₂ + l₂))
    (wide₁ : b + c < l₁) (wide₂ : b + c < l₂)
    (Tb : b ≤ T)
    (wy₁ : InWindow N b T (a₁ + x₁)) (wy₂ : InWindow N b T (a₂ + x₂))
    (same : ((a₁ + x₁ : ℕ) : ZMod b) = ((a₂ + x₂ : ℕ) : ZMod b))
    (q : ZMod d) (q0 : q ≠ 0) (active : q ≠ -((a₁ + x₁ : ℕ) : ZMod d))
    (nowrap : q.val + c < d) (grid : ((a₁ + x₁ + T : ℕ) : ZMod b) = c)
    (moving : ∃ r : ZMod b, ZMod.castHom S.dvd (ZMod d) r = q ∧
      Fu 0 (((a₁ + x₁ : ℕ) : ZMod b) + r) ≠ Fu 0 r)
    (col₁ : x₁ + T + b ≤ l₁) (col₂ : x₂ + T + b ≤ l₂)
    (fits₁ : ∀ r : ZMod b, ZMod.castHom S.dvd (ZMod d) r = q →
      c ≤ x₁ + longGridDirection c r ∧ b ≤ x₁ + longGridDirection c r - c + c ∧
      x₁ + longGridDirection c r - c + c < l₁)
    (fits₂ : ∀ r : ZMod b, ZMod.castHom S.dvd (ZMod d) r = q →
      c ≤ x₂ + longGridDirection c r ∧ b ≤ x₂ + longGridDirection c r - c + c ∧
      x₂ + longGridDirection c r - c + c < l₂)
    (nt₁ : ∀ p w, IsPositiveItem (wordX D₁) (wordY D₁) p (p + w) →
      p + w < span D₁ → b + c < w → x₁ + T ≠ p + w)
    (nt₂ : ∀ p w, IsPositiveItem (wordX D₂) (wordY D₂) p (p + w) →
      p + w < span D₂ → b + c < w → x₂ + T ≠ p + w)
    (deep₁ : ∀ r : ZMod b, ZMod.castHom S.dvd (ZMod d) r = q → ∀ p w,
      IsPositiveItem (wordX D₁) (wordY D₁) p (p + w) → p + w < span D₁ → b + c < w →
      ¬ (p < x₁ + longGridDirection c r - c ∧ x₁ + longGridDirection c r - c < p + w ∧
        p < x₁ + T ∧ x₁ + T < p + w))
    (deep₂ : ∀ r : ZMod b, ZMod.castHom S.dvd (ZMod d) r = q → ∀ p w,
      IsPositiveItem (wordX D₂) (wordY D₂) p (p + w) → p + w < span D₂ → b + c < w →
      ¬ (p < x₂ + longGridDirection c r - c ∧ x₂ + longGridDirection c r - c < p + w ∧
        p < x₂ + T ∧ x₂ + T < p + w))
    (two : ∀ z z', InWindow N b T z → InWindow N b T z' → (z : ZMod b) = z' →
      (z : ZMod d) ≠ 0 → (z : ZMod d) + T ≠ c →
      domEntry (b + c) F h.left z (z + T) =
        domEntry (b + c) F h.left z' (z' + T))
    (higher : ∀ u, 0 < u → u < b →
      PrivCompared S.dvd N c (fun V z => domEntry (b + c) F h.left z (z + V)) (T + u)) :
    domEntry (b + c) F h.left (a₁ + x₁) (a₁ + x₁ + T) =
      domEntry (b + c) F h.left (a₂ + x₂) (a₂ + x₂ + T) := by
  classical
  obtain ⟨r₀, fr₀, moved⟩ := moving
  let R : Finset (ZMod b) := Finset.univ.filter (fun r => ZMod.castHom S.dvd (ZMod d) r = q)
  have mem : ∀ r, r ∈ R ↔ ZMod.castHom S.dvd (ZMod d) r = q := fun r => by
    simp only [R, Finset.mem_filter, Finset.mem_univ, true_and]
  have b0 := Nat.pos_of_ne_zero (NeZero.ne b)
  have db := Nat.le_of_dvd b0 S.dvd
  have step := S.step
  have Tc : c < T := by omega
  obtain ⟨_, lc₁, bl₁, ν₁, μ₁⟩ := long_item_alignment h S growth M₁.left pos₁ wide₁
  obtain ⟨_, lc₂, bl₂, ν₂, μ₂⟩ := long_item_alignment h S growth M₂.left pos₂ wide₂
  let U := c + max l₁ l₂ + 1
  have U₁ : c + l₁ < U := by dsimp [U]; omega
  have U₂ : c + l₂ < U := by dsimp [U]; omega
  have bU : b ≤ U := by dsimp [U]; omega
  let child₁ := long_domain_lists h S M₁ bl₁ lc₁ ν₁ μ₁
  let child₂ := long_domain_lists h S M₂ bl₂ lc₂ ν₂ μ₂
  let B₁ := M₁.coequal.turn.turn.board (0 + c) child₁.reach
  let B₂ := M₂.coequal.turn.turn.board (0 + c) child₂.reach
  have full := long_grid_high_complete h S growth I₀ pos₀ wide₀ left right M₁ M₂
    pos₁ pos₂ wide₁ wide₂ Tb bU wy₁ wy₂ same q q0 active nowrap grid col₁ col₂
    fits₁ fits₂ nt₁ nt₂ deep₁ deep₂ two higher (U := U)
  have lhszero : (∑ r ∈ R, ∑ u ∈ Finset.range U,
      (B₁.arms x₁ T (longGridDirection c r) (x₁ + longGridDirection c r - c) (x₁ + T) u -
       B₂.arms x₂ T (longGridDirection c r) (x₂ + longGridDirection c r - c) (x₂ + T) u)) = 0 := by
    refine Finset.sum_eq_zero fun r hr => ?_
    have fr := (mem r).1 hr
    obtain ⟨f₁, -, h₁⟩ := fits₁ r fr
    obtain ⟨f₂, -, h₂⟩ := fits₂ r fr
    have dir := long_grid_direction (b := b) S.width r
    have tlt := long_high_direction_lt h S q nowrap r fr
    have o₁ := long_high_ordered_zero M₁.coequal.turn child₁ Tc (by omega) dir.1 (by omega)
      f₁ (by omega) (by omega) U₁
    have o₂ := long_high_ordered_zero M₂.coequal.turn child₂ Tc (by omega) dir.1 (by omega)
      f₂ (by omega) (by omega) U₂
    dsimp only at o₁ o₂
    rw [Finset.sum_sub_distrib, o₁, o₂, sub_self]
  dsimp only at full
  have leadzero : (∑ r ∈ R,
      (Fu 0 (((a₁ + x₁ : ℕ) : ZMod b) + r) - Fu 0 r) *
        (B₁.ent x₁ (x₁ + T : ℕ) - B₂.ent x₂ (x₂ + T : ℕ))) = 0 := by
    rw [← full]
    exact lhszero
  obtain ⟨L, lists, -⟩ := shorter_lists S
  have lead : ∀ z : ZMod b, Fu 0 z = L (ZMod.castHom S.dvd (ZMod d) z) := fun z =>
    lists.leading z
  let δ := Fu 0 (((a₁ + x₁ : ℕ) : ZMod b) + r₀) - Fu 0 r₀
  have δne : δ ≠ 0 := sub_ne_zero.mpr moved
  have constant : ∀ r ∈ R, Fu 0 (((a₁ + x₁ : ℕ) : ZMod b) + r) - Fu 0 r = δ := by
    intro r hr
    have fr := (mem r).1 hr
    dsimp [δ]
    simp only [lead, map_add, fr, fr₀]
  have factored : (R.card : HField) * (δ *
      (B₁.ent x₁ (x₁ + T : ℕ) - B₂.ent x₂ (x₂ + T : ℕ))) = 0 := by
    have e : (∑ r ∈ R,
        (Fu 0 (((a₁ + x₁ : ℕ) : ZMod b) + r) - Fu 0 r) *
          (B₁.ent x₁ (x₁ + T : ℕ) - B₂.ent x₂ (x₂ + T : ℕ))) =
        (R.card : HField) * (δ *
          (B₁.ent x₁ (x₁ + T : ℕ) - B₂.ent x₂ (x₂ + T : ℕ))) := by
      rw [Finset.sum_congr rfl (fun r hr => by rw [constant r hr]), Finset.sum_const, nsmul_eq_mul]
    exact e.symm.trans leadzero
  have cardne : (R.card : HField) ≠ 0 := by
    have nonempty : R.Nonempty := ⟨r₀, (mem r₀).2 fr₀⟩
    exact Nat.cast_ne_zero.mpr nonempty.card_pos.ne'
  have diffzero := (mul_eq_zero.mp ((mul_eq_zero.mp factored).resolve_left cardne)).resolve_left δne
  have entryEq := sub_eq_zero.mp diffzero
  obtain ⟨f₁, -, -⟩ := fits₁ r₀ fr₀
  obtain ⟨f₂, -, -⟩ := fits₂ r₀ fr₀
  have dir := long_grid_direction (b := b) S.width r₀
  have c0 := S.width
  have ct := long_high_direction_gt h S q q0 nowrap r₀ fr₀
  have target₁ := long_high_domain_target h S growth M₁ pos₁ wide₁ ct (by omega) f₁
    (by omega) (by omega) nt₁ (deep₁ r₀ fr₀)
  have target₂ := long_high_domain_target h S growth M₂ pos₂ wide₂ ct (by omega) f₂
    (by omega) (by omega) nt₂ (deep₂ r₀ fr₀)
  dsimp only at target₁ target₂
  rw [target₁, target₂] at entryEq
  exact entryEq

end SkewExistenceAyb.Offsets
