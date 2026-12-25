/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Offsets.LongGridColumnMean

/-!
# Nonlost positive grades at the high mixed column

At a real nonterminal grid column the first moving output of a nonlost positive grade is
private on the smaller grid. Its actual weighted entries can therefore be transported to
the canonical array and compared at the already established higher reach.
-/

namespace SkewExistenceAyb.Offsets

open SkewExistenceAyb.Columns SkewExistenceAyb.FullDiagonal SkewExistenceAyb.Placements
  SkewGluing SkewRestorationClock.Words Finset

variable {F G D : Diagram} {N b c d a l : ℕ} [NeZero b] [NeZero d]
  {Fu : ℕ → ZMod b → HField}

/-- The first moving arm at a nonterminal column is read in its actual canonical domain.
The nonterminal condition is geometric and makes no assertion about any terminal entry. -/
theorem long_nonterminal_first (h : Coequal F G N) (S : ShorterLists h 0 b c d Fu)
    (growth : OffsetGrowth Fu 0 d b) {x T t u : ℕ}
    (Tc : c < T) (t0 : 0 < t) (tb : t ≤ b) (ux : u ≤ x) (fit : c ≤ x + t)
    (rowpriv : ((x + t - c : ℕ) : ZMod b) ≠ 0)
    (nonterminal : ∀ p w, IsPositiveItem (wordX F) (wordY F) p (p + w) →
      p + w < span F → b + c < w → x + T ≠ p + w)
    (deepest : ∀ p w, IsPositiveItem (wordX F) (wordY F) p (p + w) →
      p + w < span F → b + c < w →
      ¬ (p < x + t - c ∧ x + t - c < p + w ∧ p < x + T ∧ x + T < p + w)) :
    (Fu u ((x : ZMod b) + ((t : ZMod b) - c)) - Fu u (((t : ZMod b) - c) + u)) *
        ent (cM h.left h.span_left) (x - u) (N - (x + T)) =
    (Fu u ((x : ZMod b) + ((t : ZMod b) - c)) - Fu u (((t : ZMod b) - c) + u)) *
        domEntry (b + c) F h.left (x - u) (x + T) := by
  classical
  by_cases has : ∃ p w, Wide F (b + c) (x - u) (x + T) p w
  · obtain ⟨p, w, W⟩ := has
    let I := itemWord_spec h.left W.1 W.2.1
    have col : p < x + T ∧ x + T < p + w := by
      have low := W.2.2.2.1
      have high := W.2.2.2.2
      have ne := nonterminal p w W.1 W.2.1 W.2.2.1
      omega
    have notboth : ¬ (p < x + t - c ∧ x + t - c < p + w) := by
      intro inside
      exact deepest p w W.1 W.2.1 W.2.2.1 ⟨inside.1, inside.2, col.1, col.2⟩
    exact long_protected_first_transfer h S growth I W.1 W.2.2.1 Tc t0 tb ux fit
      col W.2.2.2.1 rowpriv notboth
  · rw [domEntry_root h.left h.span_left (fun p w W => has ⟨p, w, W⟩)]

omit [NeZero b] in
/-- A retained nonzero physical target is not the terminal of any wide child of its
derivative domain. Both genuine items and crossings are covered by the canonical reading. -/
theorem long_nonterminal_of_retained {D' : Diagram} (h : Coequal F G N)
    (M : Matched (D := D) (D' := D') h.turn a l)
    (pos : IsPositiveItem (wordX F) (wordY F) a (a + l)) (wide : b + c < l)
    {x T : ℕ} (T0 : 0 < T) (fit : x + T ≤ l)
    (retained : domEntry (b + c) F h.left (a + x) (a + x + T) ≠ 0) :
    ∀ p w, IsPositiveItem (wordX D) (wordY D) p (p + w) →
      p + w < span D → b + c < w → x + T ≠ p + w := by
  intro p w item proper big terminal
  let J := itemWord_spec M.left.connected item proper
  have zero := long_grid_long_terminal_target M.left.connected J item big (x := x) (by omega)
  rw [← terminal] at zero
  have eq := long_cross_domEntry h.left M.left pos wide (p := x) (q := x + T) (by omega) fit
  rw [show a + (x + T) = a + x + T by omega] at eq
  exact retained (eq.symm.trans zero)

/-- A fiber whose smaller-grid residue does not wrap past `d` has no direction before `c`. -/
theorem long_nonlost_unwrapped_directions (h : Coequal F G N)
    (S : ShorterLists h 0 b c d Fu) (q : ZMod d) (nowrap : q.val + c < d)
    (r : ZMod b) (fiber : ZMod.castHom S.dvd (ZMod d) r = q) :
    c ≤ longGridDirection c r := by
  by_contra! lt
  have dir := long_grid_direction (b := b) S.width r
  have cast := congrArg (ZMod.castHom S.dvd (ZMod d)) dir.2.2
  simp only [map_natCast, map_add, fiber] at cast
  have step := S.step
  have tlt : longGridDirection c r < d := by omega
  have value := congrArg ZMod.val cast
  rw [ZMod.val_natCast_of_lt tlt, ← ZMod.natCast_zmod_val q, ← Nat.cast_add,
    ZMod.val_natCast_of_lt nowrap] at value
  omega

/-- On an admitted grid-column direction, the two actual leading first-arm multipliers
read the physical leading profile; neither tested grid-column arm is evaluated here. -/
theorem long_grid_leading_first_coefficient {D' : Diagram} (h : Coequal F G N)
    (S : ShorterLists h 0 b c d Fu) (growth : OffsetGrowth Fu 0 d b)
    (M : Matched (D := D) (D' := D') h.turn a l)
    (pos : IsPositiveItem (wordX F) (wordY F) a (a + l)) (wide : b + c < l)
    {x : ℕ} (r : ZMod b) (fit : c ≤ x + longGridDirection c r)
    (near : b ≤ x + longGridDirection c r - c + c)
    (room : x + longGridDirection c r - c + c < l)
    (rowpriv : ((x + longGridDirection c r - c : ℕ) : ZMod b) ≠ 0)
    (direction : (longGridDirection c r : ZMod b) ≠ c) :
    let al := long_item_alignment h S growth M.left pos wide
    let child := long_domain_lists h S M al.2.2.1 al.2.1 al.2.2.2.1 al.2.2.2.2
    let B := M.coequal.turn.turn.board (0 + c) child.reach
    B.arm 0 (x + longGridDirection c r - c) + B.arm 0 (l - longGridDirection c r) =
      Fu 0 (((a + x : ℕ) : ZMod b) + r) - Fu 0 r := by
  obtain ⟨aligned, lc, bl, ν, μ⟩ := long_item_alignment h S growth M.left pos wide
  let child := long_domain_lists h S M bl lc ν μ
  let B := M.coequal.turn.turn.board (0 + c) child.reach
  have lists := (natural_domains M.coequal.turn child).1
  have dir := long_grid_direction (b := b) S.width r
  have start := lists.arm_open 0 (Nat.pos_of_ne_zero (NeZero.ne b))
    (x + longGridDirection c r - c) (by simpa using near) (by simpa using room) (by
      intro _
      exact fun div => rowpriv ((ZMod.natCast_eq_zero_iff _ _).2 div))
  have ending := lists.arm_close 0 (Nat.pos_of_ne_zero (NeZero.ne b))
    (longGridDirection c r) dir.1 (by omega) (by
      intro eq
      apply direction
      congr 1
      omega) (fun _ => direction)
  have ix : ((x + longGridDirection c r - c : ℕ) : ZMod b) = (x : ZMod b) + r := by
    rw [Nat.cast_sub fit, Nat.cast_add, dir.2.2]
    ring
  have ax : ((a + x : ℕ) : ZMod b) = x := by
    rw [Nat.cast_add, (ZMod.natCast_eq_zero_iff _ _).2 aligned, zero_add]
  change B.arm 0 (x + longGridDirection c r - c) + B.arm 0 (l - longGridDirection c r) = _
  rw [start, ending, ix, ax, dir.2.2]
  simp only [Nat.zero_add, Nat.cast_zero, add_zero]
  rw [add_sub_cancel_right, sub_eq_add_neg]

/-- One actual positive first-family term is transported to the ambient canonical
interval. A negative local row is padded and crosses the actual opening cut in the root. -/
theorem long_nonlost_board_first {D' : Diagram} (h : Coequal F G N)
    (S : ShorterLists h 0 b c d Fu) (growth : OffsetGrowth Fu 0 d b)
    (M : Matched (D := D) (D' := D') h.turn a l)
    (pos : IsPositiveItem (wordX F) (wordY F) a (a + l)) (wide : b + c < l)
    {x T u : ℕ} (Tc : c < T) (u0 : 0 < u) (ub : u < b) (r : ZMod b)
    (fit : c ≤ x + longGridDirection c r)
    (near : b ≤ x + longGridDirection c r - c + c)
    (room : x + longGridDirection c r - c + c < l)
    (colfit : x + T ≤ l) (offaxis : longGridDirection c r + u ≠ c)
    (rowpriv : ((x + longGridDirection c r - c : ℕ) : ZMod b) ≠ 0)
    (nonterminal : ∀ p w, IsPositiveItem (wordX D) (wordY D) p (p + w) →
      p + w < span D → b + c < w → x + T ≠ p + w)
    (deepest : ∀ p w, IsPositiveItem (wordX D) (wordY D) p (p + w) →
      p + w < span D → b + c < w →
      ¬ (p < x + longGridDirection c r - c ∧ x + longGridDirection c r - c < p + w ∧
        p < x + T ∧ x + T < p + w)) :
    let al := long_item_alignment h S growth M.left pos wide
    let child := long_domain_lists h S M al.2.2.1 al.2.1 al.2.2.2.1 al.2.2.2.2
    let B := M.coequal.turn.turn.board (0 + c) child.reach
    (B.arm u (x + longGridDirection c r - c) + B.arm u (l - longGridDirection c r)) *
      B.ent ((x : ℤ) - u) (x + T : ℕ) =
    (Fu u (((a + x : ℕ) : ZMod b) + r) - Fu u (r + u)) *
      domEntry (b + c) F h.left (a + x - u) (a + x + T) := by
  obtain ⟨aligned, lc, bl, ν, μ⟩ := long_item_alignment h S growth M.left pos wide
  let child := long_domain_lists h S M bl lc ν μ
  let B := M.coequal.turn.turn.board (0 + c) child.reach
  have lists := (natural_domains M.coequal.turn child).1
  have dir := long_grid_direction (b := b) S.width r
  have coeff := long_grid_first_coefficient h S growth M pos wide u0 ub r fit near room offaxis
  change (B.arm u (x + longGridDirection c r - c) + B.arm u (l - longGridDirection c r)) *
    B.ent ((x : ℤ) - u) (x + T : ℕ) = _
  rw [coeff]
  have ax : ((a + x : ℕ) : ZMod b) = x := by
    rw [Nat.cast_add, (ZMod.natCast_eq_zero_iff _ _).2 aligned, zero_add]
  have factor : Fu u (((a + x : ℕ) : ZMod b) + r) - Fu u (r + u) =
      Fu u ((x : ZMod b) + ((longGridDirection c r : ZMod b) - c)) -
        Fu u (((longGridDirection c r : ZMod b) - c) + u) := by
    rw [ax, dir.2.2, add_sub_cancel_right]
  rw [factor]
  by_cases ux : u ≤ x
  · have localEq := long_nonterminal_first M.coequal.turn child growth Tc dir.1 dir.2.1 ux fit
      rowpriv nonterminal deepest
    have move := long_cross_domEntry h.left M.left pos wide
      (p := x - u) (q := x + T) (by omega) colfit
    rw [show a + (x - u) = a + x - u by omega,
      show a + (x + T) = a + x + T by omega] at move
    have board : B.ent ((x : ℤ) - u) (x + T : ℕ) =
        ent (cM M.left.connected M.left.span_eq) (x - u) (l - (x + T)) := by
      have e := lists.ent (T + u) (x - u)
      have start : ((x - u : ℕ) : ℤ) = (x : ℤ) - u := by omega
      have stop : x - u + (T + u) = x + T := by omega
      rw [start, stop, entryAt_eq M.left.connected M.left.span_eq (by omega), stop] at e
      exact e
    rw [board, ← move]
    exact localEq
  · have ab : b ≤ a := Nat.le_of_dvd pos.one_le aligned
    have afit : a + l < N := h.span_left ▸ M.left.lt_span
    have zero : B.ent ((x : ℤ) - u) (x + T : ℕ) = 0 := by
      have e := lists.neg ((x : ℤ) - u) (T + u) (by omega)
      have stop : (x : ℤ) - u + (T + u : ℕ) = (x + T : ℕ) := by push_cast; ring
      rwa [stop] at e
    have cross : domEntry (b + c) F h.left (a + x - u) (a + x + T) = 0 :=
      domEntry_cut h.left M.left.cut_left (by omega) (by omega) (by rw [h.span_left]; omega)
    rw [zero, cross, mul_zero]

/-- For a nonlost positive grade the paired actual first-family terms agree by the
already established comparison at the higher reach, with both output starts private. -/
theorem long_nonlost_pair_first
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
    (col₁ : x₁ + T ≤ l₁) (col₂ : x₂ + T ≤ l₂)
    (offaxis : longGridDirection c r + u ≠ c)
    (wy₁ : InWindow N b T (a₁ + x₁)) (wy₂ : InWindow N b T (a₂ + x₂))
    (same : ((a₁ + x₁ : ℕ) : ZMod b) = ((a₂ + x₂ : ℕ) : ZMod b))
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
    (B₁.arm u (x₁ + longGridDirection c r - c) + B₁.arm u (l₁ - longGridDirection c r)) *
      B₁.ent ((x₁ : ℤ) - u) (x₁ + T : ℕ) -
    (B₂.arm u (x₂ + longGridDirection c r - c) + B₂.arm u (l₂ - longGridDirection c r)) *
      B₂.ent ((x₂ : ℤ) - u) (x₂ + T : ℕ) = 0 := by
  have coord₁ := long_cross_coordinates h S growth M₁.left pos₁ wide₁ (T := T) fit₁
  have coord₂ := long_cross_coordinates h S growth M₂.left pos₂ wide₂ (T := T) fit₂
  have f₁ : c ≤ a₁ + x₁ + longGridDirection c r := by omega
  have f₂ : c ≤ a₂ + x₂ + longGridDirection c r := by omega
  have rowSame : ((a₁ + x₁ + longGridDirection c r - c : ℕ) : ZMod b) =
      ((a₂ + x₂ + longGridDirection c r - c : ℕ) : ZMod b) := by
    rw [Nat.cast_sub f₁, Nat.cast_sub f₂]
    simp only [Nat.cast_add] at same ⊢
    rw [same]
  have rowSameD := congrArg (ZMod.castHom S.dvd (ZMod d)) rowSame
  simp only [map_natCast] at rowSameD
  have rp₂ : ((a₂ + x₂ + longGridDirection c r - c : ℕ) : ZMod d) ≠ 0 := by rwa [← rowSameD]
  have local₁ : ((x₁ + longGridDirection c r - c : ℕ) : ZMod b) ≠ 0 := by
    intro zero
    apply rowpriv
    have e := congrArg (ZMod.castHom S.dvd (ZMod d)) coord₁.2.2.2.1
    simp only [map_natCast] at e
    rw [e]
    exact (ZMod.natCast_eq_zero_iff _ _).2
      (S.dvd.trans ((ZMod.natCast_eq_zero_iff _ _).1 zero))
  have local₂ : ((x₂ + longGridDirection c r - c : ℕ) : ZMod b) ≠ 0 := by
    intro zero
    apply rp₂
    have e := congrArg (ZMod.castHom S.dvd (ZMod d)) coord₂.2.2.2.1
    simp only [map_natCast] at e
    rw [e]
    exact (ZMod.natCast_eq_zero_iff _ _).2
      (S.dvd.trans ((ZMod.natCast_eq_zero_iff _ _).1 zero))
  have first₁ := long_nonlost_board_first h S growth M₁ pos₁ wide₁ Tc u0 ub r fit₁ near₁ room₁
    col₁ offaxis local₁ nt₁ deep₁
  have first₂ := long_nonlost_board_first h S growth M₂ pos₂ wide₂ Tc u0 ub r fit₂ near₂ room₂
    col₂ offaxis local₂ nt₂ deep₂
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
  dsimp only at first₁ first₂ higherEq ⊢
  rw [← same] at first₂
  have end₁ : (a₁ + x₁ - u) + (T + u) = a₁ + x₁ + T := by omega
  have end₂ : (a₂ + x₂ - u) + (T + u) = a₂ + x₂ + T := by omega
  rw [end₁, end₂] at higherEq
  rw [first₁, first₂, higherEq, sub_self]

/-- In the high-range nonlost branch the actual ordered arms agree at one admitted
direction. Both moving outputs are paid by the higher-reach comparison; the two fixed
terms are literal padded zeros because `b≤T<T+u`. -/
theorem long_nonlost_ordered_at
    {D₁ E₁ D₂ E₂ : Diagram} {a₁ l₁ a₂ l₂ x₁ x₂ T u : ℕ}
    (h : Coequal F G N) (S : ShorterLists h 0 b c d Fu)
    (growth : OffsetGrowth Fu 0 d b)
    (M₁ : Matched (D := D₁) (D' := E₁) h.turn a₁ l₁)
    (M₂ : Matched (D := D₂) (D' := E₂) h.turn a₂ l₂)
    (pos₁ : IsPositiveItem (wordX F) (wordY F) a₁ (a₁ + l₁))
    (pos₂ : IsPositiveItem (wordX F) (wordY F) a₂ (a₂ + l₂))
    (wide₁ : b + c < l₁) (wide₂ : b + c < l₂)
    (Tc : c < T) (Tb : b ≤ T) (u0 : 0 < u) (ub : u < b) (r : ZMod b)
    (fit₁ : c ≤ x₁ + longGridDirection c r) (fit₂ : c ≤ x₂ + longGridDirection c r)
    (near₁ : b ≤ x₁ + longGridDirection c r - c + c)
    (near₂ : b ≤ x₂ + longGridDirection c r - c + c)
    (room₁ : x₁ + longGridDirection c r - c + c < l₁)
    (room₂ : x₂ + longGridDirection c r - c + c < l₂)
    (col₁ : x₁ + T + b ≤ l₁) (col₂ : x₂ + T + b ≤ l₂)
    (offaxis : longGridDirection c r + u ≠ c)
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
  have dir := long_grid_direction (b := b) S.width r
  have first := long_nonlost_pair_first h S growth M₁ M₂ pos₁ pos₂ wide₁ wide₂ Tc u0 ub r
    fit₁ fit₂ near₁ near₂ room₁ room₂ (by omega) (by omega) offaxis wy₁ wy₂ same rowpriv
    nonlost nt₁ nt₂ deep₁ deep₂ higher
  have second := long_grid_positive_pair_second h S growth M₁ M₂ pos₁ pos₂ wide₁ wide₂
    Tc dir.1 dir.2.1 u0 ub fit₁ fit₂ (by omega) (by omega) col₁ col₂ offaxis
    wy₁ wy₂ same grid rowpriv deep₁ deep₂ higher
  have above : longGridDirection c r < T + u := by omega
  dsimp only at first second ⊢
  unfold Board.arms
  have openzero : ∀ (B : Board HField),
      B.ent ((longGridDirection c r : ℤ) - T - u) (longGridDirection c r) = 0 := by
    intro B
    unfold Board.ent cint
    exact ite_eq_right (by omega)
  have closezero : ∀ (B : Board HField),
      B.ent ((B.l : ℤ) - longGridDirection c r)
        ((B.l : ℤ) - longGridDirection c r + T + u) = 0 := by
    intro B
    unfold Board.ent cint
    exact ite_eq_right (by omega)
  simp only [openzero, closezero, mul_zero, add_zero, sub_zero, Coequal.board, Nat.zero_add] at *
  linear_combination first - second

/-- The complete nonlost positive-grade contribution on an active fiber vanishes in the
high range when every direction on the fiber is at or beyond `c`. -/
theorem long_nonlost_all_ordered_mean
    {D₁ E₁ D₂ E₂ : Diagram} {a₁ l₁ a₂ l₂ x₁ x₂ T : ℕ}
    (h : Coequal F G N) (S : ShorterLists h 0 b c d Fu)
    (growth : OffsetGrowth Fu 0 d b)
    (M₁ : Matched (D := D₁) (D' := E₁) h.turn a₁ l₁)
    (M₂ : Matched (D := D₂) (D' := E₂) h.turn a₂ l₂)
    (pos₁ : IsPositiveItem (wordX F) (wordY F) a₁ (a₁ + l₁))
    (pos₂ : IsPositiveItem (wordX F) (wordY F) a₂ (a₂ + l₂))
    (wide₁ : b + c < l₁) (wide₂ : b + c < l₂)
    (Tc : c < T) (Tb : b ≤ T)
    (wy₁ : InWindow N b T (a₁ + x₁)) (wy₂ : InWindow N b T (a₂ + x₂))
    (same : ((a₁ + x₁ : ℕ) : ZMod b) = ((a₂ + x₂ : ℕ) : ZMod b))
    (q : ZMod d) (active : q ≠ -((a₁ + x₁ : ℕ) : ZMod d))
    (grid : ((a₁ + x₁ + T : ℕ) : ZMod b) = c)
    (col₁ : x₁ + T + b ≤ l₁) (col₂ : x₂ + T + b ≤ l₂)
    (dirs : ∀ r : ZMod b, ZMod.castHom S.dvd (ZMod d) r = q → c ≤ longGridDirection c r)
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
    (higher : ∀ u, 0 < u → u < b → ((a₁ + x₁ : ℕ) : ZMod d) ≠ u →
      PrivCompared S.dvd N c (fun U z => domEntry (b + c) F h.left z (z + U)) (T + u)) :
    let al₁ := long_item_alignment h S growth M₁.left pos₁ wide₁
    let al₂ := long_item_alignment h S growth M₂.left pos₂ wide₂
    let child₁ := long_domain_lists h S M₁ al₁.2.2.1 al₁.2.1 al₁.2.2.2.1 al₁.2.2.2.2
    let child₂ := long_domain_lists h S M₂ al₂.2.2.1 al₂.2.1 al₂.2.2.2.1 al₂.2.2.2.2
    let B₁ := M₁.coequal.turn.turn.board (0 + c) child₁.reach
    let B₂ := M₂.coequal.turn.turn.board (0 + c) child₂.reach
    let U := (Finset.range b).filter (fun u : ℕ => 0 < u ∧ ((a₁ + x₁ : ℕ) : ZMod d) ≠ u)
    let R := Finset.univ.filter (fun r : ZMod b => ZMod.castHom S.dvd (ZMod d) r = q)
    ∑ u ∈ U, ∑ r ∈ R,
      (B₁.arms x₁ T (longGridDirection c r) (x₁ + longGridDirection c r - c) (x₁ + T) u -
       B₂.arms x₂ T (longGridDirection c r) (x₂ + longGridDirection c r - c) (x₂ + T) u) = 0 := by
  classical
  dsimp only
  refine Finset.sum_eq_zero fun u hu => ?_
  have udata := Finset.mem_filter.mp hu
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
  have off : longGridDirection c r + u ≠ c := by
    have := dirs r fr
    omega
  apply sub_eq_zero.mpr
  exact long_nonlost_ordered_at h S growth M₁ M₂ pos₁ pos₂ wide₁ wide₂
    Tc Tb udata.2.1 (Finset.mem_range.mp udata.1) r f₁ f₂ n₁ n₂ l₁' l₂'
    col₁ col₂ off wy₁ wy₂ same grid rp udata.2.2 nt₁ nt₂ (deep₁ r fr) (deep₂ r fr)
    (higher u udata.2.1 (Finset.mem_range.mp udata.1) udata.2.2)

/-- The entire positive measured-grade ordered sum on the active fiber: lost grades cancel
by permutation, while nonlost grades cancel by the higher-reach comparisons. -/
theorem long_grid_positive_ordered_mean
    {D₁ E₁ D₂ E₂ : Diagram} {a₁ l₁ a₂ l₂ x₁ x₂ T : ℕ}
    (h : Coequal F G N) (S : ShorterLists h 0 b c d Fu)
    (growth : OffsetGrowth Fu 0 d b)
    (M₁ : Matched (D := D₁) (D' := E₁) h.turn a₁ l₁)
    (M₂ : Matched (D := D₂) (D' := E₂) h.turn a₂ l₂)
    (pos₁ : IsPositiveItem (wordX F) (wordY F) a₁ (a₁ + l₁))
    (pos₂ : IsPositiveItem (wordX F) (wordY F) a₂ (a₂ + l₂))
    (wide₁ : b + c < l₁) (wide₂ : b + c < l₂)
    (Tc : c < T) (Tb : b ≤ T)
    (wy₁ : InWindow N b T (a₁ + x₁)) (wy₂ : InWindow N b T (a₂ + x₂))
    (same : ((a₁ + x₁ : ℕ) : ZMod b) = ((a₂ + x₂ : ℕ) : ZMod b))
    (q : ZMod d) (active : q ≠ -((a₁ + x₁ : ℕ) : ZMod d))
    (grid : ((a₁ + x₁ + T : ℕ) : ZMod b) = c)
    (col₁ : x₁ + T + b ≤ l₁) (col₂ : x₂ + T + b ≤ l₂)
    (dirs : ∀ r : ZMod b, ZMod.castHom S.dvd (ZMod d) r = q → c ≤ longGridDirection c r)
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
  have lost := long_grid_all_lost_ordered_mean h S growth M₁ M₂ pos₁ pos₂ wide₁ wide₂
    Tc Tb wy₁ wy₂ same q active grid col₁ col₂ fits₁ fits₂ deep₁ deep₂
    (fun u u0 ub _ => higher u u0 ub)
  have nonlost := long_nonlost_all_ordered_mean h S growth M₁ M₂ pos₁ pos₂ wide₁ wide₂
    Tc Tb wy₁ wy₂ same q active grid col₁ col₂ dirs fits₁ fits₂ nt₁ nt₂ deep₁ deep₂
    (fun u u0 ub _ => higher u u0 ub)
  dsimp only at lost nonlost ⊢
  let U := (Finset.range b).filter (fun u : ℕ => 0 < u)
  let R : Finset (ZMod b) := Finset.univ.filter (fun r => ZMod.castHom S.dvd (ZMod d) r = q)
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
  let f := fun u : ℕ => ∑ r ∈ R,
    (B₁.arms x₁ T (longGridDirection c r) (x₁ + longGridDirection c r - c) (x₁ + T) u -
     B₂.arms x₂ T (longGridDirection c r) (x₂ + longGridDirection c r - c) (x₂ + T) u)
  have part := Finset.sum_filter_add_sum_filter_not U
    (fun u : ℕ => ((a₁ + x₁ : ℕ) : ZMod d) = u) f
  have lzero : (∑ u ∈ U.filter (fun u : ℕ => ((a₁ + x₁ : ℕ) : ZMod d) = u), f u) = 0 := by
    simpa only [U, f, R, B₁, B₂, Finset.filter_filter, and_comm] using lost
  have nzero : (∑ u ∈ U.filter (fun u : ℕ => ((a₁ + x₁ : ℕ) : ZMod d) ≠ u), f u) = 0 := by
    simpa only [U, f, R, B₁, B₂, Finset.filter_filter, and_comm] using nonlost
  rw [lzero, nzero, zero_add] at part
  exact part.symm

end SkewExistenceAyb.Offsets
