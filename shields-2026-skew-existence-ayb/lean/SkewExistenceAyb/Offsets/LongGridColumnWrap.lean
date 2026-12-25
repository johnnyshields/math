/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Offsets.LongGridColumnShortHigh

/-!
# Wrapping mixed-column directions

When a positive direction wraps past the smaller-grid origin, the fixed partner of one
positive grade may land on the exceptional axis. At that actual direction the two moving
entries coincide on each physical derivative board; their shared multiplier is retained
until the two terms are combined.
-/

namespace SkewExistenceAyb.Offsets

open SkewExistenceAyb.Columns SkewExistenceAyb.FullDiagonal SkewExistenceAyb.Placements
  SkewGluing SkewRestorationClock.Words Finset

variable {F G D : Diagram} {N b c d a l : ℕ} [NeZero b] [NeZero d]
  {Fu : ℕ → ZMod b → HField}

omit [NeZero d] in
/-- At each positive grade the unmeasured fixed-partner axis is reached by at most one
actual direction, namely `r=-u`. No second endpoint is introduced by a lift reindexing. -/
theorem wrap_axis_unique (h : Coequal F G N) (S : ShorterLists h 0 b c d Fu)
    {u : ℕ} (r : ZMod b) (axis : longGridDirection c r + u = c) :
    r = -(u : ZMod b) := by
  have dir := (long_grid_direction (b := b) S.width r).2.2
  have eq := congrArg (Nat.cast : ℕ → ZMod b) axis
  rw [Nat.cast_add, dir] at eq
  linear_combination eq

/-- At the unique fixed-partner axis, the two actual moving arguments are identical.
The full positive ordered arm therefore has a measured multiplier and is transported
to the true ambient canonical interval, without evaluating the unmeasured axis arm. -/
theorem wrap_axis_board {D' : Diagram} (h : Coequal F G N)
    (S : ShorterLists h 0 b c d Fu) (growth : OffsetGrowth Fu 0 d b)
    (M : Matched (D := D) (D' := D') h.turn a l)
    (pos : IsPositiveItem (wordX F) (wordY F) a (a + l)) (wide : b + c < l)
    {x T u : ℕ} (Tc : c < T) (u0 : 0 < u) (ub : u < b) (r : ZMod b)
    (fit : c ≤ x + longGridDirection c r)
    (near : b ≤ x + longGridDirection c r - c + c)
    (room : x + longGridDirection c r - c + c < l)
    (colfit : x + T + b ≤ l) (axis : longGridDirection c r + u = c)
    (rowpriv : ((x + longGridDirection c r - c : ℕ) : ZMod b) ≠ 0)
    (grid : ((x + T : ℕ) : ZMod b) = c)
    (nonterminal : ∀ p w, IsPositiveItem (wordX D) (wordY D) p (p + w) →
      p + w < span D → b + c < w → x + T ≠ p + w)
    (deepest : ∀ p w, IsPositiveItem (wordX D) (wordY D) p (p + w) →
      p + w < span D → b + c < w →
      ¬ (p < x + longGridDirection c r - c ∧ x + longGridDirection c r - c < p + w ∧
        p < x + T ∧ x + T < p + w)) :
    let al := long_item_alignment h S growth M.left pos wide
    let child := long_domain_lists h S M al.2.2.1 al.2.1 al.2.2.2.1 al.2.2.2.2
    let B := M.coequal.turn.turn.board (0 + c) child.reach
    B.arms x T (longGridDirection c r) (x + longGridDirection c r - c) (x + T) u =
      (Fu u (((a + x : ℕ) : ZMod b) + r) - Fu u (r + u)) *
        domEntry (b + c) F h.left (a + x - u) (a + x + T) := by
  obtain ⟨aligned, lc, bl, ν, μ⟩ := long_item_alignment h S growth M.left pos wide
  let child := long_domain_lists h S M bl lc ν μ
  let B := M.coequal.turn.turn.board (0 + c) child.reach
  have lists := (natural_domains M.coequal.turn child).1
  have dir := long_grid_direction (b := b) S.width r
  have ux : u ≤ x := by omega
  have row : x + longGridDirection c r - c = x - u := by omega
  have raxis : r + (u : ZMod b) = 0 := by
    have eq := congrArg (Nat.cast : ℕ → ZMod b) axis
    rw [Nat.cast_add, dir.2.2] at eq
    linear_combination eq
  have X : ((a + x : ℕ) : ZMod b) = x := by
    rw [Nat.cast_add, (ZMod.natCast_eq_zero_iff _ _).2 aligned, zero_add]
  have ix : ((x + longGridDirection c r - c : ℕ) : ZMod b) = (x : ZMod b) + r := by
    rw [Nat.cast_sub fit, Nat.cast_add, dir.2.2]
    ring
  have start := lists.arm_open u ub (x + longGridDirection c r - c)
    (by simpa using near) (by simpa using room) (by omega)
  have close := lists.arm_close u ub (x + T) (by omega) colfit (by omega) (by omega)
  have reflect : Fu u (u : ZMod b) = -Fu u 0 := by
    simpa using S.reflect u ub (0 : ZMod b)
  have coef : B.arm u (x + longGridDirection c r - c) - B.arm u (l - (x + T)) =
      Fu u (((a + x : ℕ) : ZMod b) + r) - Fu u (r + u) := by
    have jarg : ((x + T : ℕ) : ZMod b) - (0 + c : ℕ) + u = u := by
      rw [grid]
      simp only [sub_self, zero_add]
    rw [start, close, ix, X, raxis, jarg, reflect]
    ring
  have localEq := long_nonterminal_first M.coequal.turn child growth Tc dir.1 dir.2.1 ux fit
    rowpriv nonterminal deepest
  have move := long_cross_domEntry h.left M.left pos wide (p := x - u) (q := x + T) (by omega)
    (by omega)
  rw [show a + (x - u) = a + x - u by omega,
    show a + (x + T) = a + x + T by omega] at move
  have board : B.ent ((x : ℤ) - u) (x + T : ℕ) =
      ent (cM M.left.connected M.left.span_eq) (x - u) (l - (x + T)) := by
    have e := lists.ent (T + u) (x - u)
    have start' : ((x - u : ℕ) : ℤ) = (x : ℤ) - u := by omega
    have stop : x - u + (T + u) = x + T := by omega
    rw [start', stop, entryAt_eq M.left.connected M.left.span_eq (by omega), stop] at e
    exact e
  have weight : Fu u (((a + x : ℕ) : ZMod b) + r) - Fu u (r + u) =
      Fu u ((x : ZMod b) + ((longGridDirection c r : ZMod b) - c)) -
        Fu u (((longGridDirection c r : ZMod b) - c) + u) := by
    rw [X, dir.2.2, add_sub_cancel_right]
  have transfer : (Fu u (((a + x : ℕ) : ZMod b) + r) - Fu u (r + u)) *
        B.ent ((x : ℤ) - u) (x + T : ℕ) =
      (Fu u (((a + x : ℕ) : ZMod b) + r) - Fu u (r + u)) *
        domEntry (b + c) F h.left (a + x - u) (a + x + T) := by
    rw [weight, board, ← move]
    exact localEq
  have joint : B.ent ((x + longGridDirection c r - c : ℕ) : ℤ)
      (((x + T : ℕ) : ℤ) + longGridDirection c r - c + u) =
      B.ent ((x : ℤ) - u) (x + T : ℕ) := by
    congr 1 <;> omega
  have openzero : B.ent ((longGridDirection c r : ℤ) - T - u) (longGridDirection c r) = 0 := by
    unfold Board.ent cint
    exact ite_eq_right (by omega)
  have closezero : B.ent ((B.l : ℤ) - longGridDirection c r)
      ((B.l : ℤ) - longGridDirection c r + T + u) = 0 := by
    unfold Board.ent cint
    exact ite_eq_right (by omega)
  change B.arms x T (longGridDirection c r) (x + longGridDirection c r - c) (x + T) u = _
  unfold Board.arms
  have be : B.e = c := by change 0 + c = c; omega
  have blen : B.l = l := rfl
  rw [blen] at closezero
  rw [be, blen]
  rw [joint, openzero, closezero]
  simp only [mul_zero, add_zero, sub_zero]
  rw [← transfer, ← coef]
  ring

/-- The actual paired ordered arms agree at the wrapping axis for a nonlost grade.
The retained output is private, so the prior higher-reach comparison applies. -/
theorem wrap_axis_pair
    {D₁ E₁ D₂ E₂ : Diagram} {a₁ l₁ a₂ l₂ x₁ x₂ T u : ℕ}
    (h : Coequal F G N) (S : ShorterLists h 0 b c d Fu)
    (growth : OffsetGrowth Fu 0 d b)
    (M₁ : Matched (D := D₁) (D' := E₁) h.turn a₁ l₁)
    (M₂ : Matched (D := D₂) (D' := E₂) h.turn a₂ l₂)
    (pos₁ : IsPositiveItem (wordX F) (wordY F) a₁ (a₁ + l₁))
    (pos₂ : IsPositiveItem (wordX F) (wordY F) a₂ (a₂ + l₂))
    (wide₁ : b + c < l₁) (wide₂ : b + c < l₂)
    (Tc : c < T) (u0 : 0 < u) (ub : u < b) (r : ZMod b)
    (fit₁ : c ≤ x₁ + longGridDirection c r) (fit₂ : c ≤ x₂ + longGridDirection c r)
    (near₁ : b ≤ x₁ + longGridDirection c r - c + c)
    (near₂ : b ≤ x₂ + longGridDirection c r - c + c)
    (room₁ : x₁ + longGridDirection c r - c + c < l₁)
    (room₂ : x₂ + longGridDirection c r - c + c < l₂)
    (col₁ : x₁ + T + b ≤ l₁) (col₂ : x₂ + T + b ≤ l₂)
    (axis : longGridDirection c r + u = c)
    (wy₁ : InWindow N b T (a₁ + x₁)) (wy₂ : InWindow N b T (a₂ + x₂))
    (same : ((a₁ + x₁ : ℕ) : ZMod b) = ((a₂ + x₂ : ℕ) : ZMod b))
    (grid : ((a₁ + x₁ + T : ℕ) : ZMod b) = c)
    (nonlost : ((a₁ + x₁ : ℕ) : ZMod d) ≠ u)
    (nt₁ : ∀ p w, IsPositiveItem (wordX D₁) (wordY D₁) p (p + w) →
      p + w < span D₁ → b + c < w → x₁ + T ≠ p + w)
    (nt₂ : ∀ p w, IsPositiveItem (wordX D₂) (wordY D₂) p (p + w) →
      p + w < span D₂ → b + c < w → x₂ + T ≠ p + w)
    (deep₁ : ∀ p w, IsPositiveItem (wordX D₁) (wordY D₁) p (p + w) →
      p + w < span D₁ → b + c < w →
      ¬ (p < x₁ + longGridDirection c r - c ∧ x₁ + longGridDirection c r - c < p + w ∧
        p < x₁ + T ∧ x₁ + T < p + w))
    (deep₂ : ∀ p w, IsPositiveItem (wordX D₂) (wordY D₂) p (p + w) →
      p + w < span D₂ → b + c < w →
      ¬ (p < x₂ + longGridDirection c r - c ∧ x₂ + longGridDirection c r - c < p + w ∧
        p < x₂ + T ∧ x₂ + T < p + w))
    (higher : PrivCompared S.dvd N c
      (fun U z => domEntry (b + c) F h.left z (z + U)) (T + u)) :
    let al₁ := long_item_alignment h S growth M₁.left pos₁ wide₁
    let al₂ := long_item_alignment h S growth M₂.left pos₂ wide₂
    let child₁ := long_domain_lists h S M₁ al₁.2.2.1 al₁.2.1 al₁.2.2.2.1 al₁.2.2.2.2
    let child₂ := long_domain_lists h S M₂ al₂.2.2.1 al₂.2.1 al₂.2.2.2.1 al₂.2.2.2.2
    let B₁ := M₁.coequal.turn.turn.board (0 + c) child₁.reach
    let B₂ := M₂.coequal.turn.turn.board (0 + c) child₂.reach
    B₁.arms x₁ T (longGridDirection c r) (x₁ + longGridDirection c r - c) (x₁ + T) u =
      B₂.arms x₂ T (longGridDirection c r) (x₂ + longGridDirection c r - c) (x₂ + T) u := by
  have coord₁ := long_cross_coordinates h S growth M₁.left pos₁ wide₁ (T := T) fit₁
  have coord₂ := long_cross_coordinates h S growth M₂.left pos₂ wide₂ (T := T) fit₂
  have x₁u : u ≤ a₁ + x₁ := by have := wy₁.1; omega
  have x₂u : u ≤ a₂ + x₂ := by have := wy₂.1; omega
  have diffSame : (((a₁ + x₁) - u : ℕ) : ZMod b) = (((a₂ + x₂) - u : ℕ) : ZMod b) := by
    rw [Nat.cast_sub x₁u, Nat.cast_sub x₂u, same]
  have dp : (((a₁ + x₁) - u : ℕ) : ZMod d) ≠ 0 := by
    rw [Nat.cast_sub x₁u, sub_ne_zero]
    exact nonlost
  have bp : (((a₁ + x₁) - u : ℕ) : ZMod b) ≠ 0 := by
    intro zero
    apply dp
    exact (ZMod.natCast_eq_zero_iff _ _).2
      (S.dvd.trans ((ZMod.natCast_eq_zero_iff _ _).1 zero))
  have higherEq := higher _ _
    (by have := wy₁.2; omega) (by have := wy₂.2; omega) diffSame bp (Or.inl dp)
  dsimp only at higherEq
  have end₁ : (a₁ + x₁ - u) + (T + u) = a₁ + x₁ + T := by omega
  have end₂ : (a₂ + x₂ - u) + (T + u) = a₂ + x₂ + T := by omega
  rw [end₁, end₂] at higherEq
  have row₁ : ((x₁ + longGridDirection c r - c : ℕ) : ZMod b) ≠ 0 := by
    intro zero
    apply bp
    have e := coord₁.2.2.2.1
    have roweq : a₁ + x₁ + longGridDirection c r - c = a₁ + x₁ - u := by omega
    rw [← roweq, e]
    exact zero
  have row₂ : ((x₂ + longGridDirection c r - c : ℕ) : ZMod b) ≠ 0 := by
    intro zero
    apply bp
    have e := coord₂.2.2.2.1
    have roweq : a₂ + x₂ + longGridDirection c r - c = a₂ + x₂ - u := by omega
    have z₂ : (((a₂ + x₂) - u : ℕ) : ZMod b) = 0 := by
      rw [← roweq, e]
      exact zero
    exact diffSame.trans z₂
  have grid₁ : ((x₁ + T : ℕ) : ZMod b) = c := by rwa [coord₁.2.2.2.2] at grid
  have grid₂ : ((x₂ + T : ℕ) : ZMod b) = c := by
    have localSame : (x₁ : ZMod b) = x₂ := coord₁.1.symm.trans (same.trans coord₂.1)
    simp only [Nat.cast_add] at grid₁ ⊢
    rwa [← localSame]
  have one := wrap_axis_board h S growth M₁ pos₁ wide₁ Tc u0 ub r fit₁ near₁ room₁ col₁
    axis row₁ grid₁ nt₁ deep₁
  have two := wrap_axis_board h S growth M₂ pos₂ wide₂ Tc u0 ub r fit₂ near₂ room₂ col₂
    axis row₂ grid₂ nt₂ deep₂
  dsimp only at one two ⊢
  rw [one, two, ← same, higherEq]

/-- The nonlost ordered arm is paid at every admitted direction, including the unique
wrapping axis; no profile is substituted at that axis. -/
theorem wrap_nonlost_ordered_at
    {D₁ E₁ D₂ E₂ : Diagram} {a₁ l₁ a₂ l₂ x₁ x₂ T u : ℕ}
    (h : Coequal F G N) (S : ShorterLists h 0 b c d Fu)
    (growth : OffsetGrowth Fu 0 d b)
    (M₁ : Matched (D := D₁) (D' := E₁) h.turn a₁ l₁)
    (M₂ : Matched (D := D₂) (D' := E₂) h.turn a₂ l₂)
    (pos₁ : IsPositiveItem (wordX F) (wordY F) a₁ (a₁ + l₁))
    (pos₂ : IsPositiveItem (wordX F) (wordY F) a₂ (a₂ + l₂))
    (wide₁ : b + c < l₁) (wide₂ : b + c < l₂)
    (Tc : c < T) (u0 : 0 < u) (ub : u < b) (r : ZMod b)
    (fit₁ : c ≤ x₁ + longGridDirection c r) (fit₂ : c ≤ x₂ + longGridDirection c r)
    (near₁ : b ≤ x₁ + longGridDirection c r - c + c)
    (near₂ : b ≤ x₂ + longGridDirection c r - c + c)
    (room₁ : x₁ + longGridDirection c r - c + c < l₁)
    (room₂ : x₂ + longGridDirection c r - c + c < l₂)
    (col₁ : x₁ + T + b ≤ l₁) (col₂ : x₂ + T + b ≤ l₂)
    (wy₁ : InWindow N b T (a₁ + x₁)) (wy₂ : InWindow N b T (a₂ + x₂))
    (same : ((a₁ + x₁ : ℕ) : ZMod b) = ((a₂ + x₂ : ℕ) : ZMod b))
    (grid : ((a₁ + x₁ + T : ℕ) : ZMod b) = c)
    (rowpriv : ((a₁ + x₁ + longGridDirection c r - c : ℕ) : ZMod d) ≠ 0)
    (nonlost : ((a₁ + x₁ : ℕ) : ZMod d) ≠ u)
    (nt₁ : ∀ p w, IsPositiveItem (wordX D₁) (wordY D₁) p (p + w) →
      p + w < span D₁ → b + c < w → x₁ + T ≠ p + w)
    (nt₂ : ∀ p w, IsPositiveItem (wordX D₂) (wordY D₂) p (p + w) →
      p + w < span D₂ → b + c < w → x₂ + T ≠ p + w)
    (deep₁ : ∀ p w, IsPositiveItem (wordX D₁) (wordY D₁) p (p + w) →
      p + w < span D₁ → b + c < w →
      ¬ (p < x₁ + longGridDirection c r - c ∧ x₁ + longGridDirection c r - c < p + w ∧
        p < x₁ + T ∧ x₁ + T < p + w))
    (deep₂ : ∀ p w, IsPositiveItem (wordX D₂) (wordY D₂) p (p + w) →
      p + w < span D₂ → b + c < w →
      ¬ (p < x₂ + longGridDirection c r - c ∧ x₂ + longGridDirection c r - c < p + w ∧
        p < x₂ + T ∧ x₂ + T < p + w))
    (higher : PrivCompared S.dvd N c
      (fun U z => domEntry (b + c) F h.left z (z + U)) (T + u)) :
    let al₁ := long_item_alignment h S growth M₁.left pos₁ wide₁
    let al₂ := long_item_alignment h S growth M₂.left pos₂ wide₂
    let child₁ := long_domain_lists h S M₁ al₁.2.2.1 al₁.2.1 al₁.2.2.2.1 al₁.2.2.2.2
    let child₂ := long_domain_lists h S M₂ al₂.2.2.1 al₂.2.1 al₂.2.2.2.1 al₂.2.2.2.2
    let B₁ := M₁.coequal.turn.turn.board (0 + c) child₁.reach
    let B₂ := M₂.coequal.turn.turn.board (0 + c) child₂.reach
    B₁.arms x₁ T (longGridDirection c r) (x₁ + longGridDirection c r - c) (x₁ + T) u =
      B₂.arms x₂ T (longGridDirection c r) (x₂ + longGridDirection c r - c) (x₂ + T) u := by
  by_cases axis : longGridDirection c r + u = c
  · exact wrap_axis_pair h S growth M₁ M₂ pos₁ pos₂ wide₁ wide₂ Tc u0 ub r
      fit₁ fit₂ near₁ near₂ room₁ room₂ col₁ col₂ axis wy₁ wy₂ same grid nonlost
      nt₁ nt₂ deep₁ deep₂ higher
  · exact short_high_nonlost_ordered_at h S growth M₁ M₂ pos₁ pos₂ wide₁ wide₂ Tc u0 ub r
      fit₁ fit₂ near₁ near₂ room₁ room₂ col₁ col₂ axis wy₁ wy₂ same grid rowpriv nonlost
      nt₁ nt₂ deep₁ deep₂ higher

/-- All positive measured grades cancel on an active fiber, including a wrapping fiber.
Lost grades use the entire-fiber mean; nonlost grades use their actual private outputs,
with the unique axis handled by the joint moving term. -/
theorem wrap_positive_ordered_mean
    {D₁ E₁ D₂ E₂ : Diagram} {a₁ l₁ a₂ l₂ x₁ x₂ T : ℕ}
    (h : Coequal F G N) (S : ShorterLists h 0 b c d Fu)
    (growth : OffsetGrowth Fu 0 d b)
    (M₁ : Matched (D := D₁) (D' := E₁) h.turn a₁ l₁)
    (M₂ : Matched (D := D₂) (D' := E₂) h.turn a₂ l₂)
    (pos₁ : IsPositiveItem (wordX F) (wordY F) a₁ (a₁ + l₁))
    (pos₂ : IsPositiveItem (wordX F) (wordY F) a₂ (a₂ + l₂))
    (wide₁ : b + c < l₁) (wide₂ : b + c < l₂) (Tc : c < T)
    (wy₁ : InWindow N b T (a₁ + x₁)) (wy₂ : InWindow N b T (a₂ + x₂))
    (same : ((a₁ + x₁ : ℕ) : ZMod b) = ((a₂ + x₂ : ℕ) : ZMod b))
    (q : ZMod d) (active : q ≠ -((a₁ + x₁ : ℕ) : ZMod d))
    (grid : ((a₁ + x₁ + T : ℕ) : ZMod b) = c)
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
    (higher : ∀ u, 0 < u → u < b →
      PrivCompared S.dvd N c (fun U z => domEntry (b + c) F h.left z (z + U)) (T + u)) :
    let al₁ := long_item_alignment h S growth M₁.left pos₁ wide₁
    let al₂ := long_item_alignment h S growth M₂.left pos₂ wide₂
    let child₁ := long_domain_lists h S M₁ al₁.2.2.1 al₁.2.1 al₁.2.2.2.1 al₁.2.2.2.2
    let child₂ := long_domain_lists h S M₂ al₂.2.2.1 al₂.2.1 al₂.2.2.2.1 al₂.2.2.2.2
    let B₁ := M₁.coequal.turn.turn.board (0 + c) child₁.reach
    let B₂ := M₂.coequal.turn.turn.board (0 + c) child₂.reach
    let U := (Finset.range b).filter (fun u : ℕ => 0 < u)
    let R := Finset.univ.filter (fun r : ZMod b => ZMod.castHom S.dvd (ZMod d) r = q)
    ∑ u ∈ U, ∑ r ∈ R,
      (B₁.arms x₁ T (longGridDirection c r) (x₁ + longGridDirection c r - c) (x₁ + T) u -
       B₂.arms x₂ T (longGridDirection c r) (x₂ + longGridDirection c r - c) (x₂ + T) u) = 0 := by
  classical
  dsimp only
  refine Finset.sum_eq_zero fun u hu => ?_
  have udata := Finset.mem_filter.mp hu
  have u0 := udata.2
  have ub := Finset.mem_range.mp udata.1
  by_cases lost : ((a₁ + x₁ : ℕ) : ZMod d) = u
  · exact short_high_lost_ordered_mean h S growth M₁ M₂ pos₁ pos₂ wide₁ wide₂ Tc u0 ub
      wy₁ wy₂ same lost q active grid col₁ col₂ fits₁ fits₂ deep₁ deep₂ (higher u u0 ub)
  refine Finset.sum_eq_zero fun r hr => ?_
  have fr := (Finset.mem_filter.mp hr).2
  obtain ⟨f₁, n₁, l₁'⟩ := fits₁ r fr
  obtain ⟨f₂, n₂, l₂'⟩ := fits₂ r fr
  have dir := long_grid_direction (b := b) S.width r
  have rowphase : ((a₁ + x₁ + longGridDirection c r - c : ℕ) : ZMod d) =
      ((a₁ + x₁ : ℕ) : ZMod d) + q := by
    have f : c ≤ a₁ + x₁ + longGridDirection c r := by omega
    have cast := congrArg (ZMod.castHom S.dvd (ZMod d)) dir.2.2
    simp only [map_natCast, map_add, fr] at cast
    rw [Nat.cast_sub f, Nat.cast_add, cast]
    ring
  have rp : ((a₁ + x₁ + longGridDirection c r - c : ℕ) : ZMod d) ≠ 0 := by
    rw [rowphase]
    intro bad
    exact active (by linear_combination bad)
  apply sub_eq_zero.mpr
  exact wrap_nonlost_ordered_at h S growth M₁ M₂ pos₁ pos₂ wide₁ wide₂
    Tc u0 ub r f₁ f₂ n₁ n₂ l₁' l₂' col₁ col₂ wy₁ wy₂ same grid rp lost
    nt₁ nt₂ (deep₁ r fr) (deep₂ r fr) (higher u u0 ub)

private theorem wrap_assemble {α : Type*} (R : Finset α) (b U : ℕ)
    (b0 : 0 < b) (bU : b ≤ U) (f : α → ℕ → HField)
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

/-- The full paired ordered sum on any active nonzero fiber, wrapping or not, reduces
to the physical grade-zero first-arm difference. -/
theorem wrap_complete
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
    (Tc : c < T) (bU : b ≤ U)
    (wy₁ : InWindow N b T (a₁ + x₁)) (wy₂ : InWindow N b T (a₂ + x₂))
    (same : ((a₁ + x₁ : ℕ) : ZMod b) = ((a₂ + x₂ : ℕ) : ZMod b))
    (q : ZMod d) (q0 : q ≠ 0) (active : q ≠ -((a₁ + x₁ : ℕ) : ZMod d))
    (grid : ((a₁ + x₁ + T : ℕ) : ZMod b) = c)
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
  have positive := wrap_positive_ordered_mean h S growth M₁ M₂ pos₁ pos₂ wide₁ wide₂
    Tc wy₁ wy₂ same q active grid col₁ col₂ fits₁ fits₂ nt₁ nt₂ deep₁ deep₂ higher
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
  have rowdata : ∀ r ∈ R,
      ((a₁ + x₁ + longGridDirection c r - c : ℕ) : ZMod d) ≠ 0 := by
    intro r hr
    have fr := (mem r).1 hr
    obtain ⟨f₁, -, -⟩ := fits₁ r fr
    have dir := long_grid_direction (b := b) S.width r
    have rowphase : ((a₁ + x₁ + longGridDirection c r - c : ℕ) : ZMod d) =
        ((a₁ + x₁ : ℕ) : ZMod d) + q := by
      have ff : c ≤ a₁ + x₁ + longGridDirection c r := by omega
      have cast := congrArg (ZMod.castHom S.dvd (ZMod d)) dir.2.2
      simp only [map_natCast, map_add, fr] at cast
      rw [Nat.cast_sub ff, Nat.cast_add, cast]
      ring
    rw [rowphase]
    intro bad
    exact active (by linear_combination bad)
  have tail : ∀ r ∈ R, ∀ u, b ≤ u → f r u = 0 := by
    intro r hr u ub
    have fr := (mem r).1 hr
    obtain ⟨f₁, -, h₁⟩ := fits₁ r fr
    obtain ⟨f₂, -, h₂⟩ := fits₂ r fr
    have dir := long_grid_direction (b := b) S.width r
    have coord₁ := long_cross_coordinates h S growth M₁.left pos₁ wide₁ (T := T) f₁
    have coord₂ := long_cross_coordinates h S growth M₂.left pos₂ wide₂ (T := T) f₂
    have f₁' : c ≤ a₁ + x₁ + longGridDirection c r := by omega
    have f₂' : c ≤ a₂ + x₂ + longGridDirection c r := by omega
    have roweq : ((a₁ + x₁ + longGridDirection c r - c : ℕ) : ZMod b) =
        ((a₂ + x₂ + longGridDirection c r - c : ℕ) : ZMod b) := by
      rw [Nat.cast_sub f₁', Nat.cast_sub f₂']
      simp only [Nat.cast_add] at same ⊢
      rw [same]
    have roweq' := congrArg (ZMod.castHom S.dvd (ZMod d)) roweq
    simp only [map_natCast] at roweq'
    have rp₂d : ((a₂ + x₂ + longGridDirection c r - c : ℕ) : ZMod d) ≠ 0 := by
      rw [← roweq']
      exact rowdata r hr
    have rp₁ : ((x₁ + longGridDirection c r - c : ℕ) : ZMod b) ≠ 0 := by
      intro zero
      apply rowdata r hr
      have e := congrArg (ZMod.castHom S.dvd (ZMod d)) coord₁.2.2.2.1
      simp only [map_natCast] at e
      rw [e]
      exact (ZMod.natCast_eq_zero_iff _ _).2
        (S.dvd.trans ((ZMod.natCast_eq_zero_iff _ _).1 zero))
    have rp₂ : ((x₂ + longGridDirection c r - c : ℕ) : ZMod b) ≠ 0 := by
      intro zero
      apply rp₂d
      have e := congrArg (ZMod.castHom S.dvd (ZMod d)) coord₂.2.2.2.1
      simp only [map_natCast] at e
      rw [e]
      exact (ZMod.natCast_eq_zero_iff _ _).2
        (S.dvd.trans ((ZMod.natCast_eq_zero_iff _ _).1 zero))
    obtain ⟨_, lc₁, bl₁, ν₁, μ₁⟩ := long_item_alignment h S growth M₁.left pos₁ wide₁
    obtain ⟨_, lc₂, bl₂, ν₂, μ₂⟩ := long_item_alignment h S growth M₂.left pos₂ wide₂
    have child₁ := long_domain_lists h S M₁ bl₁ lc₁ ν₁ μ₁
    have child₂ := long_domain_lists h S M₂ bl₂ lc₂ ν₂ μ₂
    have z₁ := short_high_tail_arms_zero M₁.coequal.turn child₁ growth Tc dir.1 dir.2.1 ub f₁
      (by omega) rp₁ nt₁ (deep₁ r fr)
    have z₂ := short_high_tail_arms_zero M₂.coequal.turn child₂ growth Tc dir.1 dir.2.1 ub f₂
      (by omega) rp₂ nt₂ (deep₂ r fr)
    dsimp only [f, B₁, B₂]
    rw [z₁, z₂, sub_self]
  have pos' : ∑ u ∈ (Finset.range b).filter (fun u : ℕ => 0 < u), ∑ r ∈ R, f r u = 0 := by
    simpa only [f, R, B₁, B₂] using positive
  have assembled := wrap_assemble R b U b0 bU f pos' tail
  dsimp only
  change (∑ r ∈ R, ∑ u ∈ Finset.range U, f r u) = _
  rw [assembled]
  refine Finset.sum_congr rfl fun r hr => ?_
  have fr := (mem r).1 hr
  obtain ⟨f₁, n₁, h₁⟩ := fits₁ r fr
  obtain ⟨f₂, n₂, h₂⟩ := fits₂ r fr
  have leading := short_high_leading_pair h S growth I₀ pos₀ wide₀ left right M₁ M₂ pos₁ pos₂
    wide₁ wide₂ Tc r q fr q0 f₁ f₂ n₁ n₂ h₁ h₂ (by omega) (by omega)
    wy₁ wy₂ same grid (rowdata r hr) (deep₁ r fr) (deep₂ r fr) two
  exact leading

/-- A private mixed target is read in the derivative domain even for a wrapping direction.
If a wide child covers the target but not both derivative sites, its actual opening or
closing lip supplies the transfer; an exact opening is excluded by target privacy. -/
theorem wrap_target_in_domain (h : Coequal F G N) (S : ShorterLists h 0 b c d Fu)
    (growth : OffsetGrowth Fu 0 d b) {x T t : ℕ}
    (Tc : c < T) (t0 : 0 < t) (tb : t ≤ b) (fit : c ≤ x + t)
    (startpriv : (x : ZMod b) ≠ 0)
    (nonterminal : ∀ p w, IsPositiveItem (wordX F) (wordY F) p (p + w) →
      p + w < span F → b + c < w → x + T ≠ p + w)
    (deepest : ∀ p w, IsPositiveItem (wordX F) (wordY F) p (p + w) →
      p + w < span F → b + c < w →
      ¬ (p < x + t - c ∧ x + t - c < p + w ∧ p < x + T ∧ x + T < p + w)) :
    ent (cM h.left h.span_left) x (N - (x + T)) =
      domEntry (b + c) F h.left x (x + T) := by
  classical
  by_cases has : ∃ p w, Wide F (b + c) x (x + T) p w
  · obtain ⟨p, w, W⟩ := has
    let I := itemWord_spec h.left W.1 W.2.1
    have aligned := (long_item_alignment h S growth I W.1 W.2.2.1).1
    have ne : x ≠ p := by
      intro eq
      apply startpriv
      rw [eq, (ZMod.natCast_eq_zero_iff _ _).2 aligned]
    have close : x + T < p + w := by
      have end_ := W.2.2.2.2
      have nc := nonterminal p w W.1 W.2.1 W.2.2.1
      omega
    have outside : x + t - c ≤ p ∨ p + w ≤ x + t - c := by
      have notboth := deepest p w W.1 W.2.1 W.2.2.1
      have low := W.2.2.2.1
      omega
    let p' := x - p
    let q' := x + T - p
    have p0 : 0 < p' := by have := W.2.2.2.1; dsimp [p']; omega
    have pq : p' < q' := by have := W.2.2.2.1; dsimp [p', q']; omega
    have qw : q' < w := by have := W.2.2.2.1; dsimp [q']; omega
    have db := Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne b)) S.dvd
    have step := S.step
    have near : p' < b ∨ w - q' < b := by
      rcases outside with low | high
      · left
        dsimp [p']
        omega
      · right
        dsimp [q']
        omega
    have reach : c < q' - p' := by have := W.2.2.2.1; dsimp [p', q']; omega
    have eq := long_kernel_near_domEntry h S growth I W.1 W.2.2.1 p0 pq qw near reach
    rw [show p + p' = x by have := W.2.2.2.1; dsimp [p']; omega,
      show p + q' = x + T by have := W.2.2.2.1; dsimp [q']; omega] at eq
    exact eq
  · exact (domEntry_root h.left h.span_left (fun p w W => has ⟨p, w, W⟩)).symm

/-- The actual board target in a matched long derivative domain agrees with its ambient
canonical target for an arbitrary admitted wrapping or nonwrapping direction. -/
theorem wrap_domain_target {D' : Diagram} (h : Coequal F G N)
    (S : ShorterLists h 0 b c d Fu) (growth : OffsetGrowth Fu 0 d b)
    (M : Matched (D := D) (D' := D') h.turn a l)
    (pos : IsPositiveItem (wordX F) (wordY F) a (a + l)) (wide : b + c < l)
    {x T t : ℕ} (Tc : c < T) (t0 : 0 < t) (tb : t ≤ b) (fit : c ≤ x + t)
    (colfit : x + T ≤ l) (startpriv : ((a + x : ℕ) : ZMod d) ≠ 0)
    (nonterminal : ∀ p w, IsPositiveItem (wordX D) (wordY D) p (p + w) →
      p + w < span D → b + c < w → x + T ≠ p + w)
    (deepest : ∀ p w, IsPositiveItem (wordX D) (wordY D) p (p + w) →
      p + w < span D → b + c < w →
      ¬ (p < x + t - c ∧ x + t - c < p + w ∧ p < x + T ∧ x + T < p + w)) :
    let al := long_item_alignment h S growth M.left pos wide
    let child := long_domain_lists h S M al.2.2.1 al.2.1 al.2.2.2.1 al.2.2.2.2
    let B := M.coequal.turn.turn.board (0 + c) child.reach
    B.ent x (x + T : ℕ) = domEntry (b + c) F h.left (a + x) (a + x + T) := by
  obtain ⟨aligned, lc, bl, ν, μ⟩ := long_item_alignment h S growth M.left pos wide
  let child := long_domain_lists h S M bl lc ν μ
  let B := M.coequal.turn.turn.board (0 + c) child.reach
  have lists := (natural_domains M.coequal.turn child).1
  have localpriv : (x : ZMod b) ≠ 0 := by
    intro zero
    apply startpriv
    have ad : d ∣ a := S.dvd.trans aligned
    have xd : d ∣ x := S.dvd.trans ((ZMod.natCast_eq_zero_iff _ _).1 zero)
    exact (ZMod.natCast_eq_zero_iff _ _).2 (dvd_add ad xd)
  have value := lists.ent T x
  rw [entryAt_eq M.left.connected M.left.span_eq colfit] at value
  have localEq := wrap_target_in_domain M.coequal.turn child growth Tc t0 tb fit localpriv
    nonterminal deepest
  have moved := long_cross_domEntry h.left M.left pos wide (p := x) (q := x + T) (by omega) colfit
  rw [show a + (x + T) = a + x + T by omega] at moved
  exact value.trans (localEq.trans moved)

/-- The actual high mixed targets agree on any admitted active moving fiber, wrapping or
not. The two physical domains remain fixed throughout the fiber and no target terminal
is replaced by zero. -/
theorem wrap_compared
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
    (wide₁ : b + c < l₁) (wide₂ : b + c < l₂) (Tc : c < T)
    (wy₁ : InWindow N b T (a₁ + x₁)) (wy₂ : InWindow N b T (a₂ + x₂))
    (same : ((a₁ + x₁ : ℕ) : ZMod b) = ((a₂ + x₂ : ℕ) : ZMod b))
    (startpriv : ((a₁ + x₁ : ℕ) : ZMod d) ≠ 0)
    (q : ZMod d) (q0 : q ≠ 0) (active : q ≠ -((a₁ + x₁ : ℕ) : ZMod d))
    (grid : ((a₁ + x₁ + T : ℕ) : ZMod b) = c)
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
  have full := wrap_complete h S growth I₀ pos₀ wide₀ left right M₁ M₂
    pos₁ pos₂ wide₁ wide₂ Tc bU wy₁ wy₂ same q q0 active grid col₁ col₂
    fits₁ fits₂ nt₁ nt₂ deep₁ deep₂ two higher (U := U)
  have lhszero : (∑ r ∈ R, ∑ u ∈ Finset.range U,
      (B₁.arms x₁ T (longGridDirection c r) (x₁ + longGridDirection c r - c) (x₁ + T) u -
       B₂.arms x₂ T (longGridDirection c r) (x₂ + longGridDirection c r - c) (x₂ + T) u)) = 0 := by
    refine Finset.sum_eq_zero fun r hr => ?_
    have fr := (mem r).1 hr
    obtain ⟨f₁, n₁, room₁⟩ := fits₁ r fr
    obtain ⟨f₂, n₂, room₂⟩ := fits₂ r fr
    have dir := long_grid_direction (b := b) S.width r
    have rowphase : ((a₁ + x₁ + longGridDirection c r - c : ℕ) : ZMod d) =
        ((a₁ + x₁ : ℕ) : ZMod d) + q := by
      have f : c ≤ a₁ + x₁ + longGridDirection c r := by omega
      have cast := congrArg (ZMod.castHom S.dvd (ZMod d)) dir.2.2
      simp only [map_natCast, map_add, fr] at cast
      rw [Nat.cast_sub f, Nat.cast_add, cast]
      ring
    have rp : ((a₁ + x₁ + longGridDirection c r - c : ℕ) : ZMod d) ≠ 0 := by
      rw [rowphase]
      intro bad
      exact active (by linear_combination bad)
    have deriv := short_high_derivatives_equal h S growth M₁ M₂ pos₁ pos₂ wide₁ wide₂
      Tc dir.2.1 f₁ f₂ n₁ n₂ room₁ room₂ col₁ col₂ wy₁ same rp
    have quad := short_high_quadratics_zero h S growth M₁ M₂ pos₁ pos₂ wide₁ wide₂
      Tc dir.2.1 f₁ f₂ (by omega) (by omega)
    have row₁ : (((x₁ + longGridDirection c r - c : ℕ) : ℤ)) =
        (x₁ : ℤ) + longGridDirection c r - B₁.e := by
      change ((x₁ + longGridDirection c r - c : ℕ) : ℤ) =
        (x₁ : ℤ) + longGridDirection c r - (0 + c : ℕ)
      omega
    have row₂ : (((x₂ + longGridDirection c r - c : ℕ) : ℤ)) =
        (x₂ : ℤ) + longGridDirection c r - B₂.e := by
      change ((x₂ + longGridDirection c r - c : ℕ) : ℤ) =
        (x₂ : ℤ) + longGridDirection c r - (0 + c : ℕ)
      omega
    have col'₁ : (((x₁ + T : ℕ) : ℤ)) = (x₁ : ℤ) + T := by push_cast; ring
    have col'₂ : (((x₂ + T : ℕ) : ℤ)) = (x₂ : ℤ) + T := by push_cast; ring
    have uf₁ : B₁.e + B₁.l < U := by change 0 + c + l₁ < U; omega
    have uf₂ : B₂.e + B₂.l < U := by change 0 + c + l₂ < U; omega
    have len₁ : B₁.l = l₁ := rfl
    have len₂ : B₂.l = l₂ := rfl
    have o₁ := B₁.ordered_arms (x := x₁) (T := T) (t := longGridDirection c r)
      (I := x₁ + longGridDirection c r - c) (J := x₁ + T) (U := U)
      row₁ col'₁ (by rw [len₁]; omega) (by rw [len₁]; omega) dir.1
      (by rw [len₁]; omega) uf₁
    have o₂ := B₂.ordered_arms (x := x₂) (T := T) (t := longGridDirection c r)
      (I := x₂ + longGridDirection c r - c) (J := x₂ + T) (U := U)
      row₂ col'₂ (by rw [len₂]; omega) (by rw [len₂]; omega) dir.1
      (by rw [len₂]; omega) uf₂
    rw [len₁] at o₁
    rw [len₂] at o₂
    dsimp only at deriv quad
    change B₁.deriv _ _ _ = B₂.deriv _ _ _ at deriv
    change quadPart B₁.X _ _ _ = 0 ∧ quadPart B₂.X _ _ _ = 0 at quad
    rw [quad.1, add_zero] at o₁
    rw [quad.2, add_zero] at o₂
    rw [Finset.sum_sub_distrib, ← o₁, ← o₂, deriv, sub_self]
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
  have startpriv₂ : ((a₂ + x₂ : ℕ) : ZMod d) ≠ 0 := by
    intro zero
    apply startpriv
    have cast := congrArg (ZMod.castHom S.dvd (ZMod d)) same
    simp only [map_natCast] at cast
    rw [cast]
    exact zero
  have target₁ := wrap_domain_target h S growth M₁ pos₁ wide₁ Tc dir.1 dir.2.1 f₁
    (by omega) startpriv nt₁ (deep₁ r₀ fr₀)
  have target₂ := wrap_domain_target h S growth M₂ pos₂ wide₂ Tc dir.1 dir.2.1 f₂
    (by omega) startpriv₂ nt₂ (deep₂ r₀ fr₀)
  dsimp only at target₁ target₂
  rw [target₁, target₂] at entryEq
  exact entryEq

/-- The physical leading list supplies an active moving fiber. It avoids zero, the
row-privacy omission, and the `-c` endpoint, without assuming the fiber does not wrap. -/
theorem wrap_exists_moving_fiber (h : Coequal F G N) (S : ShorterLists h 0 b c d Fu)
    (X : ZMod b) (priv : ZMod.castHom S.dvd (ZMod d) X ≠ 0) :
    ∃ q : ZMod d, q ≠ 0 ∧ q ≠ -ZMod.castHom S.dvd (ZMod d) X ∧ q ≠ -(c : ZMod d) ∧
      ∃ r : ZMod b, ZMod.castHom S.dvd (ZMod d) r = q ∧ Fu 0 (X + r) ≠ Fu 0 r := by
  obtain ⟨B, L, -⟩ := shorter_lists S
  have refl : ∀ i, B ((0 : ZMod d) - i) = -B i := by
    intro i
    simpa only [Nat.cast_zero, Nat.zero_add, sub_self] using L.refl i
  have c0 : (c : ZMod d) ≠ 0 := by
    intro zero
    have div := (ZMod.natCast_eq_zero_iff _ _).1 zero
    have lower := Nat.le_of_dvd S.width div
    have step := S.step
    omega
  obtain ⟨q, qx, q0, qc, moved⟩ :=
    exists_moving_shift (B := B) (a := 0) (c := (c : ZMod d)) refl c0 L.blank L.least priv
  obtain ⟨r, fr⟩ := ZMod.castHom_surjective S.dvd q
  refine ⟨q, by simpa using q0, qx, by simpa using qc, r, fr, ?_⟩
  intro equal
  have lead : ∀ z : ZMod b, Fu 0 z = B (ZMod.castHom S.dvd (ZMod d) z) := fun z => L.leading z
  apply moved
  simpa only [lead, map_add, fr] using equal

omit [NeZero d] in
/-- Avoiding the `-c` class ensures that every actual lift uses a direction strictly below
`b`, including on a wrapping fiber. -/
theorem wrap_direction_lt (h : Coequal F G N) (S : ShorterLists h 0 b c d Fu)
    (q : ZMod d) (qne : q ≠ -(c : ZMod d)) (r : ZMod b)
    (fiber : ZMod.castHom S.dvd (ZMod d) r = q) :
    longGridDirection c r < b := by
  have dir := long_grid_direction (b := b) S.width r
  by_contra! ge
  have eq : longGridDirection c r = b := by omega
  have mapped := congrArg (ZMod.castHom S.dvd (ZMod d)) dir.2.2
  simp only [map_natCast, map_add, fiber] at mapped
  rw [eq, (ZMod.natCast_eq_zero_iff _ _).2 S.dvd] at mapped
  apply qne
  linear_combination -mapped

end SkewExistenceAyb.Offsets
