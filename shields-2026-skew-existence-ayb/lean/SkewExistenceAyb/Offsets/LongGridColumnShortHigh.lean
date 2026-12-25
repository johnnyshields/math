/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Offsets.LongGridColumnHighComplete

/-!
# Short-high mixed-column arms

For `c<T<b`, an arm outside the measured grades can clip a long child even when
it is too long to survive in its deepest domain. Its protected endpoint must be kept
while the child's actual near gauge removes the border.
-/

namespace SkewExistenceAyb.Offsets

open SkewExistenceAyb.Columns SkewExistenceAyb.FullDiagonal SkewExistenceAyb.Placements
  SkewGluing SkewRestorationClock.Words Finset
open PowerSeries (coeff)

variable {F G : Diagram} {N b c d : ℕ} [NeZero b] [NeZero d]
  {Fu : ℕ → ZMod b → HField}

/-- Above the measured grades the actual first arm vanishes even when `c<T<b` and it
clips a wide child. At the child's opening the true near gauge removes the actual border. -/
theorem short_high_first_tail_zero (h : Coequal F G N)
    (S : ShorterLists h 0 b c d Fu) (growth : OffsetGrowth Fu 0 d b)
    {x T t u : ℕ} (Tc : c < T) (t0 : 0 < t) (tb : t ≤ b) (ub : b ≤ u)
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
  · have kernel : ent (cM h.left h.span_left) (x - u) (N - (x + T)) = 0 := by
      classical
      by_cases has : ∃ p w, Wide F (b + c) (x - u) (x + T) p w
      · obtain ⟨p, w, W⟩ := has
        let I := itemWord_spec h.left W.1 W.2.1
        obtain ⟨_, _, _, _, μ⟩ := long_item_alignment h S growth I W.1 W.2.2.1
        have low := W.2.2.2.1
        have high := W.2.2.2.2
        have ne := nonterminal p w W.1 W.2.1 W.2.2.1
        have col : p < x + T ∧ x + T < p + w := by omega
        have rowoutside : p + w ≤ x + t - c := by
          have notboth := deepest p w W.1 W.2.1 W.2.2.1
          omega
        have lip : 0 < p + w - (x + T) ∧ p + w - (x + T) < b := by omega
        by_cases boundary : x - u = p
        · have border := I.opening_row h.left h.span_left (y := p + w - (x + T)) (by omega)
          rw [show p + w - (p + w - (x + T)) = x + T by omega,
            μ _ lip.1 lip.2, zero_mul, neg_zero] at border
          rwa [boundary]
        let p' := x - u - p
        let q' := x + T - p
        have p0 : 0 < p' := by dsimp [p']; omega
        have pq : p' < q' := by dsimp [p', q']; omega
        have qw : q' < w := by dsimp [q']; omega
        have near : p' < b ∨ w - q' < b := by right; dsimp [q']; omega
        have reach : c < q' - p' := by dsimp [p', q']; omega
        have eq := long_kernel_near_domEntry h S growth I W.1 W.2.2.1 p0 pq qw near reach
        rw [show p + p' = x - u by dsimp [p']; omega,
          show p + q' = x + T by dsimp [q']; omega] at eq
        rw [eq]
        have large := long_canonical_large h.left h.span_left (x := x - u) (T := T + u) big
        rwa [show x - u + (T + u) = x + T by omega] at large
      · have free : ∀ p w, ¬ Wide F (b + c) (x - u) (x + T) p w := fun p w W => has ⟨p, w, W⟩
        have large := long_canonical_large h.left h.span_left (x := x - u) (T := T + u) big
        rwa [show x - u + (T + u) = x + T by omega,
          domEntry_root h.left h.span_left free] at large
    have e := lists.ent (T + u) (x - u)
    rw [show ((x - u : ℕ) : ℤ) = (x : ℤ) - u by omega,
      show x - u + (T + u) = x + T by omega,
      entryAt_eq h.left h.span_left (by omega),
      show x - u + (T + u) = x + T by omega, kernel] at e
    exact e
  · have e := lists.neg ((x : ℤ) - u) (T + u) (by omega)
    have stop : (x : ℤ) - u + (T + u : ℕ) = (x + T : ℕ) := by push_cast; ring
    rwa [stop] at e

/-- Above the measured grades the actual second arm vanishes at `c<T<b` as well.
If its moving endpoint is a long child's true terminal, the near opening gauge removes
that parent's border; the private row is retained throughout. -/
theorem short_high_second_tail_zero (h : Coequal F G N)
    (S : ShorterLists h 0 b c d Fu) (growth : OffsetGrowth Fu 0 d b)
    {x T t u : ℕ} (Tc : c < T) (t0 : 0 < t) (tb : t ≤ b) (ub : b ≤ u)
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
  have entEq : B.ent (row : ℤ) (stop : ℤ) = entryAt h.left h.span_left (T + u) row := by
    have e := lists.ent (T + u) row
    simpa only [stop, Nat.add_assoc] using e
  have zero : B.ent (row : ℤ) (stop : ℤ) = 0 := by
    rw [entEq]
    by_cases inside : row + (T + u) ≤ N
    · rw [entryAt_eq h.left h.span_left inside]
      have kernel : ent (cM h.left h.span_left) row (N - stop) = 0 := by
        classical
        by_cases has : ∃ p w, Wide F (b + c) row stop p w
        · obtain ⟨p, w, W⟩ := has
          let I := itemWord_spec h.left W.1 W.2.1
          obtain ⟨aligned, _, _, ν, _⟩ := long_item_alignment h S growth I W.1 W.2.2.1
          have low := W.2.2.2.1
          have high := W.2.2.2.2
          have notopen : row ≠ p := by
            intro eq
            apply rowpriv
            change (row : ZMod b) = 0
            rw [eq, (ZMod.natCast_eq_zero_iff _ _).2 aligned]
          have rowinside : p < row ∧ row < p + w := by dsimp [stop] at high; omega
          have Jleft : x + T ≤ p := by
            have notboth := deepest p w W.1 W.2.1 W.2.2.1
            dsimp [row, stop] at rowinside high
            omega
          have lip : 0 < row - p ∧ row - p < b := by dsimp [row] at *; omega
          by_cases boundary : stop = p + w
          · have border := I.closing_col h.left h.span_left (x := row - p) (by omega)
            rw [show p + (row - p) = row by omega, ν _ lip.1 lip.2,
              zero_mul, neg_zero] at border
            rwa [boundary]
          let p' := row - p
          let q' := stop - p
          have p0 : 0 < p' := by dsimp [p']; omega
          have pq : p' < q' := by dsimp [p', q', stop]; omega
          have qw : q' < w := by dsimp [q']; omega
          have near : p' < b ∨ w - q' < b := Or.inl lip.2
          have reach : c < q' - p' := by dsimp [q', p', stop]; omega
          have eq := long_kernel_near_domEntry h S growth I W.1 W.2.2.1 p0 pq qw near reach
          rw [show p + p' = row by dsimp [p']; omega,
            show p + q' = stop by dsimp [q']; omega] at eq
          rw [eq]
          have large := long_canonical_large h.left h.span_left (x := row) (T := T + u) big
          rwa [show row + (T + u) = stop by dsimp [stop]; omega] at large
        · have free : ∀ p w, ¬ Wide F (b + c) row stop p w := fun p w W => has ⟨p, w, W⟩
          have large := long_canonical_large h.left h.span_left (x := row) (T := T + u) big
          rwa [show row + (T + u) = stop by dsimp [stop]; omega,
            domEntry_root h.left h.span_left free] at large
      simpa only [stop, Nat.add_assoc] using kernel
    · exact ite_eq_right inside
  have endeq : (((x + T : ℕ) : ℤ) + t - c + u) = (stop : ℤ) := by dsimp [stop, row]; omega
  change B.ent (row : ℤ) (((x + T : ℕ) : ℤ) + t - c + u) = 0
  rw [endeq]
  exact zero

/-- The short-high tail vanishes on an actual derivative board. At no point is a width
`b+c` leaf discarded or an unmeasured high-grade multiplier assigned a value. -/
theorem short_high_tail_arms_zero (h : Coequal F G N)
    (S : ShorterLists h 0 b c d Fu) (growth : OffsetGrowth Fu 0 d b)
    {x T t u : ℕ} (Tc : c < T) (t0 : 0 < t) (tb : t ≤ b) (ub : b ≤ u)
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
  have first := short_high_first_tail_zero h S growth Tc t0 tb ub fit colfit nonterminal deepest
  have second := short_high_second_tail_zero h S growth Tc t0 tb ub fit rowpriv deepest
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

/-- At a positive measured grade, the two fixed-arm contributions agree on actual
long derivative boards. When the fixed interval does not fit, both are literal padded
zeros; when it fits, the true first and last end strips supply the comparison. -/
theorem short_high_fixed_pair
    {D₁ E₁ D₂ E₂ : Diagram} {a₁ l₁ a₂ l₂ x₁ x₂ T t u : ℕ}
    (h : Coequal F G N) (S : ShorterLists h 0 b c d Fu)
    (growth : OffsetGrowth Fu 0 d b)
    (M₁ : Matched (D := D₁) (D' := E₁) h.turn a₁ l₁)
    (M₂ : Matched (D := D₂) (D' := E₂) h.turn a₂ l₂)
    (pos₁ : IsPositiveItem (wordX F) (wordY F) a₁ (a₁ + l₁))
    (pos₂ : IsPositiveItem (wordX F) (wordY F) a₂ (a₂ + l₂))
    (wide₁ : b + c < l₁) (wide₂ : b + c < l₂)
    (Tc : c < T) (tb : t ≤ b) (u0 : 0 < u) (ub : u < b)
    (fit₁ : c ≤ x₁ + t) (fit₂ : c ≤ x₂ + t)
    (near₁ : b ≤ x₁ + t - c + c) (near₂ : b ≤ x₂ + t - c + c)
    (room₁ : x₁ + t - c + c < l₁) (room₂ : x₂ + t - c + c < l₂)
    (col₁ : x₁ + T + b ≤ l₁) (col₂ : x₂ + T + b ≤ l₂)
    (same : ((a₁ + x₁ : ℕ) : ZMod b) = ((a₂ + x₂ : ℕ) : ZMod b)) :
    let al₁ := long_item_alignment h S growth M₁.left pos₁ wide₁
    let al₂ := long_item_alignment h S growth M₂.left pos₂ wide₂
    let child₁ := long_domain_lists h S M₁ al₁.2.2.1 al₁.2.1 al₁.2.2.2.1 al₁.2.2.2.2
    let child₂ := long_domain_lists h S M₂ al₂.2.2.1 al₂.2.1 al₂.2.2.2.1 al₂.2.2.2.2
    let B₁ := M₁.coequal.turn.turn.board (0 + c) child₁.reach
    let B₂ := M₂.coequal.turn.turn.board (0 + c) child₂.reach
    B₁.arm u (l₁ - (x₁ + T)) * B₁.ent ((t : ℤ) - T - u) t -
      B₁.arm u (x₁ + t - c) * B₁.ent ((l₁ : ℤ) - t) ((l₁ : ℤ) - t + T + u) =
    B₂.arm u (l₂ - (x₂ + T)) * B₂.ent ((t : ℤ) - T - u) t -
      B₂.arm u (x₂ + t - c) * B₂.ent ((l₂ : ℤ) - t) ((l₂ : ℤ) - t + T + u) := by
  obtain ⟨_, lc₁, bl₁, ν₁, μ₁⟩ := long_item_alignment h S growth M₁.left pos₁ wide₁
  obtain ⟨_, lc₂, bl₂, ν₂, μ₂⟩ := long_item_alignment h S growth M₂.left pos₂ wide₂
  let child₁ := long_domain_lists h S M₁ bl₁ lc₁ ν₁ μ₁
  let child₂ := long_domain_lists h S M₂ bl₂ lc₂ ν₂ μ₂
  let B₁ := M₁.coequal.turn.turn.board (0 + c) child₁.reach
  let B₂ := M₂.coequal.turn.turn.board (0 + c) child₂.reach
  have L₁ := (natural_domains M₁.coequal.turn child₁).1
  have L₂ := (natural_domains M₂.coequal.turn child₂).1
  have coord₁ := long_cross_coordinates h S growth M₁.left pos₁ wide₁ (T := T) fit₁
  have coord₂ := long_cross_coordinates h S growth M₂.left pos₂ wide₂ (T := T) fit₂
  have localSame : (x₁ : ZMod b) = x₂ := coord₁.1.symm.trans (same.trans coord₂.1)
  have rowSame : ((x₁ + t - c : ℕ) : ZMod b) = ((x₂ + t - c : ℕ) : ZMod b) := by
    rw [Nat.cast_sub fit₁, Nat.cast_sub fit₂, Nat.cast_add, Nat.cast_add, localSame]
  have colSame : ((x₁ + T : ℕ) : ZMod b) = ((x₂ + T : ℕ) : ZMod b) := by
    simp only [Nat.cast_add, localSame]
  have start₁ := L₁.arm_open u ub (x₁ + t - c) (by simpa using near₁)
    (by simpa using room₁) (by omega)
  have start₂ := L₂.arm_open u ub (x₂ + t - c) (by simpa using near₂)
    (by simpa using room₂) (by omega)
  have end₁ := L₁.arm_close u ub (x₁ + T) (by omega) col₁ (by omega) (by omega)
  have end₂ := L₂.arm_close u ub (x₂ + T) (by omega) col₂ (by omega) (by omega)
  have starts : B₁.arm u (x₁ + t - c) = B₂.arm u (x₂ + t - c) := by
    rw [start₁, start₂, rowSame]
  have ends : B₁.arm u (l₁ - (x₁ + T)) = B₂.arm u (l₂ - (x₂ + T)) := by
    rw [end₁, end₂, colSame]
  change B₁.arm u (l₁ - (x₁ + T)) * B₁.ent ((t : ℤ) - T - u) t -
      B₁.arm u (x₁ + t - c) * B₁.ent ((l₁ : ℤ) - t) ((l₁ : ℤ) - t + T + u) =
    B₂.arm u (l₂ - (x₂ + T)) * B₂.ent ((t : ℤ) - T - u) t -
      B₂.arm u (x₂ + t - c) * B₂.ent ((l₂ : ℤ) - t) ((l₂ : ℤ) - t + T + u)
  by_cases fits : T + u ≤ t
  · have open₁ := long_fixed_open h S growth M₁.left (by omega) ν₁ μ₁ tb fits (by omega)
      (Or.inl (by omega : c < T + u))
    have open₂ := long_fixed_open h S growth M₂.left (by omega) ν₂ μ₂ tb fits (by omega)
      (Or.inl (by omega : c < T + u))
    have close₁ := long_fixed_close h S growth M₁.left (by omega) ν₁ μ₁ tb fits (by omega)
      (Or.inl (by omega : c < T + u))
    have close₂ := long_fixed_close h S growth M₂.left (by omega) ν₂ μ₂ tb fits (by omega)
      (Or.inl (by omega : c < T + u))
    have openEq : B₁.ent ((t : ℤ) - T - u) t = B₂.ent ((t : ℤ) - T - u) t := by
      have e₁ := L₁.ent (T + u) (t - (T + u))
      have e₂ := L₂.ent (T + u) (t - (T + u))
      have row : ((t - (T + u) : ℕ) : ℤ) = (t : ℤ) - T - u := by omega
      have end_ : t - (T + u) + (T + u) = t := by omega
      rw [row, end_] at e₁ e₂
      rw [e₁, e₂]
      exact open₁.symm.trans open₂
    have closeEq : B₁.ent ((l₁ : ℤ) - t) ((l₁ : ℤ) - t + T + u) =
        B₂.ent ((l₂ : ℤ) - t) ((l₂ : ℤ) - t + T + u) := by
      have e₁ := L₁.ent (T + u) (l₁ - t)
      have e₂ := L₂.ent (T + u) (l₂ - t)
      have row₁ : ((l₁ - t : ℕ) : ℤ) = (l₁ : ℤ) - t := by omega
      have row₂ : ((l₂ - t : ℕ) : ℤ) = (l₂ : ℤ) - t := by omega
      rw [row₁] at e₁
      rw [row₂] at e₂
      have end₁' : (((l₁ - t + (T + u) : ℕ) : ℤ)) =
          (l₁ : ℤ) - t + T + u := by omega
      have end₂' : (((l₂ - t + (T + u) : ℕ) : ℤ)) =
          (l₂ : ℤ) - t + T + u := by omega
      rw [end₁'] at e₁
      rw [end₂'] at e₂
      rw [e₁, e₂]
      exact close₁.symm.trans close₂
    rw [starts, ends, openEq, closeEq]
  · have open₁ : B₁.ent ((t : ℤ) - T - u) t = 0 := by
      unfold Board.ent cint
      exact ite_eq_right (by omega)
    have open₂ : B₂.ent ((t : ℤ) - T - u) t = 0 := by
      unfold Board.ent cint
      exact ite_eq_right (by omega)
    have close₁ : B₁.ent ((l₁ : ℤ) - t) ((l₁ : ℤ) - t + T + u) = 0 := by
      unfold Board.ent cint
      change (if 0 ≤ (l₁ : ℤ) - t ∧ 0 ≤ (l₁ : ℤ) - ((l₁ : ℤ) - t + T + u)
        then _ else 0) = 0
      exact ite_eq_right (by omega)
    have close₂ : B₂.ent ((l₂ : ℤ) - t) ((l₂ : ℤ) - t + T + u) = 0 := by
      unfold Board.ent cint
      change (if 0 ≤ (l₂ : ℤ) - t ∧ 0 ≤ (l₂ : ℤ) - ((l₂ : ℤ) - t + T + u)
        then _ else 0) = 0
      exact ite_eq_right (by omega)
    rw [open₁, open₂, close₁, close₂]
    ring

/-- In the short-high nonlost branch, the full actual ordered arms agree at each
admitted direction. The fixed terms are compared through the true end strips rather
than discarded; the moving terms use the previous higher-reach comparison. -/
theorem short_high_nonlost_ordered_at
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
    Tc dir.1 dir.2.1 u0 ub fit₁ fit₂ (by have := S.width; omega) (by have := S.width; omega)
    col₁ col₂ offaxis wy₁ wy₂ same grid rowpriv deep₁ deep₂ higher
  have fixed := short_high_fixed_pair h S growth M₁ M₂ pos₁ pos₂ wide₁ wide₂ Tc dir.2.1 u0 ub
    fit₁ fit₂ near₁ near₂ room₁ room₂ col₁ col₂ same
  dsimp only at first second fixed ⊢
  unfold Board.arms
  simp only [Coequal.board, Nat.zero_add] at *
  linear_combination first - second + fixed

/-- At a lost positive grade the paired actual ordered arms have zero fiber mean. The
moving terms use the lost-fiber permutation; the fixed terms agree on the true end strips. -/
theorem short_high_lost_ordered_mean
    {D₁ E₁ D₂ E₂ : Diagram} {a₁ l₁ a₂ l₂ x₁ x₂ T u : ℕ}
    (h : Coequal F G N) (S : ShorterLists h 0 b c d Fu)
    (growth : OffsetGrowth Fu 0 d b)
    (M₁ : Matched (D := D₁) (D' := E₁) h.turn a₁ l₁)
    (M₂ : Matched (D := D₂) (D' := E₂) h.turn a₂ l₂)
    (pos₁ : IsPositiveItem (wordX F) (wordY F) a₁ (a₁ + l₁))
    (pos₂ : IsPositiveItem (wordX F) (wordY F) a₂ (a₂ + l₂))
    (wide₁ : b + c < l₁) (wide₂ : b + c < l₂)
    (Tc : c < T) (u0 : 0 < u) (ub : u < b)
    (wy₁ : InWindow N b T (a₁ + x₁)) (wy₂ : InWindow N b T (a₂ + x₂))
    (same : ((a₁ + x₁ : ℕ) : ZMod b) = ((a₂ + x₂ : ℕ) : ZMod b))
    (lost : ((a₁ + x₁ : ℕ) : ZMod d) = u) (q : ZMod d)
    (active : q ≠ -((a₁ + x₁ : ℕ) : ZMod d))
    (grid : ((a₁ + x₁ + T : ℕ) : ZMod b) = c)
    (col₁ : x₁ + T + b ≤ l₁) (col₂ : x₂ + T + b ≤ l₂)
    (fits₁ : ∀ r : ZMod b, ZMod.castHom S.dvd (ZMod d) r = q →
      c ≤ x₁ + longGridDirection c r ∧ b ≤ x₁ + longGridDirection c r - c + c ∧
      x₁ + longGridDirection c r - c + c < l₁)
    (fits₂ : ∀ r : ZMod b, ZMod.castHom S.dvd (ZMod d) r = q →
      c ≤ x₂ + longGridDirection c r ∧ b ≤ x₂ + longGridDirection c r - c + c ∧
      x₂ + longGridDirection c r - c + c < l₂)
    (deep₁ : ∀ r : ZMod b, ZMod.castHom S.dvd (ZMod d) r = q → ∀ p w,
      IsPositiveItem (wordX D₁) (wordY D₁) p (p + w) → p + w < span D₁ → b + c < w →
      ¬ (p < x₁ + longGridDirection c r - c ∧ x₁ + longGridDirection c r - c < p + w ∧
        p < x₁ + T ∧ x₁ + T < p + w))
    (deep₂ : ∀ r : ZMod b, ZMod.castHom S.dvd (ZMod d) r = q → ∀ p w,
      IsPositiveItem (wordX D₂) (wordY D₂) p (p + w) → p + w < span D₂ → b + c < w →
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
    let R := Finset.univ.filter (fun r : ZMod b => ZMod.castHom S.dvd (ZMod d) r = q)
    ∑ r ∈ R,
      (B₁.arms x₁ T (longGridDirection c r) (x₁ + longGridDirection c r - c) (x₁ + T) u -
       B₂.arms x₂ T (longGridDirection c r) (x₂ + longGridDirection c r - c) (x₂ + T) u) = 0 := by
  classical
  have moving := long_grid_lost_paired_mean h S growth M₁ M₂ pos₁ pos₂ wide₁ wide₂
    Tc u0 ub wy₁ wy₂ same lost q active grid col₁ col₂ fits₁ fits₂ deep₁ deep₂ higher
  dsimp only at moving ⊢
  refine (Finset.sum_congr rfl fun r hr => ?_).trans moving
  have fr := (Finset.mem_filter.mp hr).2
  obtain ⟨f₁, n₁, room₁⟩ := fits₁ r fr
  obtain ⟨f₂, n₂, room₂⟩ := fits₂ r fr
  have dir := long_grid_direction (b := b) S.width r
  have fixed := short_high_fixed_pair h S growth M₁ M₂ pos₁ pos₂ wide₁ wide₂ Tc dir.2.1 u0 ub
    f₁ f₂ n₁ n₂ room₁ room₂ col₁ col₂ same
  dsimp only at fixed
  unfold Board.arms
  simp only [Coequal.board, Nat.zero_add] at *
  linear_combination fixed

/-- The complete positive measured-grade paired ordered mean at `c<T`, including the
short range `T<b`. Lost grades cancel over the full fiber; nonlost grades use their
retained private outputs. -/
theorem short_high_positive_ordered_mean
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
  have off : longGridDirection c r + u ≠ c := by have := dirs r fr; omega
  apply sub_eq_zero.mpr
  exact short_high_nonlost_ordered_at h S growth M₁ M₂ pos₁ pos₂ wide₁ wide₂
    Tc u0 ub r f₁ f₂ n₁ n₂ l₁' l₂' col₁ col₂ off wy₁ wy₂ same grid rp lost
    nt₁ nt₂ (deep₁ r fr) (deep₂ r fr) (higher u u0 ub)

/-- The actual fixed closing arm of a matched long derivative domain is the physical
root end-strip value when it fits, and a genuine padded zero otherwise. -/
theorem short_high_board_fixed_close {D D' : Diagram} {a l T t : ℕ}
    (h : Coequal F G N) (S : ShorterLists h 0 b c d Fu)
    (growth : OffsetGrowth Fu 0 d b) (M : Matched (D := D) (D' := D') h.turn a l)
    (pos : IsPositiveItem (wordX F) (wordY F) a (a + l)) (wide : b + c < l)
    (Tc : c < T) (tb : t ≤ b) :
    let al := long_item_alignment h S growth M.left pos wide
    let child := long_domain_lists h S M al.2.2.1 al.2.1 al.2.2.2.1 al.2.2.2.2
    let B := M.coequal.turn.turn.board (0 + c) child.reach
    B.ent ((l : ℤ) - t) ((l : ℤ) - t + T) =
      if T ≤ t then entryAt h.left h.span_left T (N - t) else 0 := by
  obtain ⟨_, lc, bl, ν, μ⟩ := long_item_alignment h S growth M.left pos wide
  let child := long_domain_lists h S M bl lc ν μ
  let B := M.coequal.turn.turn.board (0 + c) child.reach
  have lists := (natural_domains M.coequal.turn child).1
  change B.ent ((l : ℤ) - t) ((l : ℤ) - t + T) = _
  by_cases fit : T ≤ t
  · rw [ite_eq_left fit]
    have fixed := long_fixed_close h S growth M.left (by omega) ν μ tb fit (by omega) (Or.inl Tc)
    have e := lists.ent T (l - t)
    have row : ((l - t : ℕ) : ℤ) = (l : ℤ) - t := by omega
    have end_ : (((l - t + T : ℕ) : ℤ)) = (l : ℤ) - t + T := by omega
    rw [row, end_] at e
    exact e.trans fixed.symm
  · rw [ite_eq_right fit]
    unfold Board.ent cint
    change (if 0 ≤ (l : ℤ) - t ∧ 0 ≤ (l : ℤ) - ((l : ℤ) - t + T)
      then _ else 0) = 0
    exact ite_eq_right (by omega)

/-- The leading row arm is measured at the true private row of a long derivative board. -/
theorem short_high_lead_start {D D' : Diagram} {a l x : ℕ}
    (h : Coequal F G N) (S : ShorterLists h 0 b c d Fu)
    (growth : OffsetGrowth Fu 0 d b) (M : Matched (D := D) (D' := D') h.turn a l)
    (pos : IsPositiveItem (wordX F) (wordY F) a (a + l)) (wide : b + c < l)
    (r : ZMod b) (fit : c ≤ x + longGridDirection c r)
    (near : b ≤ x + longGridDirection c r - c + c)
    (room : x + longGridDirection c r - c + c < l)
    (rowpriv : ((x + longGridDirection c r - c : ℕ) : ZMod b) ≠ 0) :
    let al := long_item_alignment h S growth M.left pos wide
    let child := long_domain_lists h S M al.2.2.1 al.2.1 al.2.2.2.1 al.2.2.2.2
    let B := M.coequal.turn.turn.board (0 + c) child.reach
    B.arm 0 (x + longGridDirection c r - c) =
      Fu 0 (((a + x : ℕ) : ZMod b) + r) := by
  obtain ⟨aligned, lc, bl, ν, μ⟩ := long_item_alignment h S growth M.left pos wide
  let child := long_domain_lists h S M bl lc ν μ
  have lists := (natural_domains M.coequal.turn child).1
  have dir := long_grid_direction (b := b) S.width r
  have start := lists.arm_open 0 (Nat.pos_of_ne_zero (NeZero.ne b))
    (x + longGridDirection c r - c) (by simpa using near) (by simpa using room) (by
      intro _
      exact fun div => rowpriv ((ZMod.natCast_eq_zero_iff _ _).2 div))
  have ix : ((x + longGridDirection c r - c : ℕ) : ZMod b) = (x : ZMod b) + r := by
    rw [Nat.cast_sub fit, Nat.cast_add, dir.2.2]
    ring
  have ax : ((a + x : ℕ) : ZMod b) = x := by
    rw [Nat.cast_add, (ZMod.natCast_eq_zero_iff _ _).2 aligned, zero_add]
  change (M.coequal.turn.turn.board (0 + c) child.reach).arm 0
    (x + longGridDirection c r - c) = Fu 0 (((a + x : ℕ) : ZMod b) + r)
  rw [start, ix, ax]

/-- At the leading grade, the paired actual ordered arms reduce to the measured leading
increment times the physical first-arm difference. The omitted grid-column arms are
canceled only through their actual paired contact. -/
theorem short_high_leading_pair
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
    (r : ZMod b) (q : ZMod d)
    (fiber : ZMod.castHom S.dvd (ZMod d) r = q) (q0 : q ≠ 0)
    (fit₁ : c ≤ x₁ + longGridDirection c r) (fit₂ : c ≤ x₂ + longGridDirection c r)
    (near₁ : b ≤ x₁ + longGridDirection c r - c + c)
    (near₂ : b ≤ x₂ + longGridDirection c r - c + c)
    (room₁ : x₁ + longGridDirection c r - c + c < l₁)
    (room₂ : x₂ + longGridDirection c r - c + c < l₂)
    (col₁ : x₁ + T ≤ l₁) (col₂ : x₂ + T ≤ l₂)
    (wy₁ : InWindow N b T (a₁ + x₁)) (wy₂ : InWindow N b T (a₂ + x₂))
    (same : ((a₁ + x₁ : ℕ) : ZMod b) = ((a₂ + x₂ : ℕ) : ZMod b))
    (grid : ((a₁ + x₁ + T : ℕ) : ZMod b) = c)
    (rowpriv : ((a₁ + x₁ + longGridDirection c r - c : ℕ) : ZMod d) ≠ 0)
    (deep₁ : ∀ p w, IsPositiveItem (wordX D₁) (wordY D₁) p (p + w) →
      p + w < span D₁ → b + c < w →
      ¬ (p < x₁ + longGridDirection c r - c ∧ x₁ + longGridDirection c r - c < p + w ∧
        p < x₁ + T ∧ x₁ + T < p + w))
    (deep₂ : ∀ p w, IsPositiveItem (wordX D₂) (wordY D₂) p (p + w) →
      p + w < span D₂ → b + c < w →
      ¬ (p < x₂ + longGridDirection c r - c ∧ x₂ + longGridDirection c r - c < p + w ∧
        p < x₂ + T ∧ x₂ + T < p + w))
    (two : ∀ z z', InWindow N b T z → InWindow N b T z' → (z : ZMod b) = z' →
      (z : ZMod d) ≠ 0 → (z : ZMod d) + T ≠ c →
      domEntry (b + c) F h.left z (z + T) =
        domEntry (b + c) F h.left z' (z' + T)) :
    let al₁ := long_item_alignment h S growth M₁.left pos₁ wide₁
    let al₂ := long_item_alignment h S growth M₂.left pos₂ wide₂
    let child₁ := long_domain_lists h S M₁ al₁.2.2.1 al₁.2.1 al₁.2.2.2.1 al₁.2.2.2.2
    let child₂ := long_domain_lists h S M₂ al₂.2.2.1 al₂.2.1 al₂.2.2.2.1 al₂.2.2.2.2
    let B₁ := M₁.coequal.turn.turn.board (0 + c) child₁.reach
    let B₂ := M₂.coequal.turn.turn.board (0 + c) child₂.reach
    B₁.arms x₁ T (longGridDirection c r) (x₁ + longGridDirection c r - c) (x₁ + T) 0 -
      B₂.arms x₂ T (longGridDirection c r) (x₂ + longGridDirection c r - c) (x₂ + T) 0 =
    (Fu 0 (((a₁ + x₁ : ℕ) : ZMod b) + r) - Fu 0 r) *
      (B₁.ent x₁ (x₁ + T : ℕ) - B₂.ent x₂ (x₂ + T : ℕ)) := by
  have dir := long_grid_direction (b := b) S.width r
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
  have c₁ := long_cross_coordinates h S growth M₁.left pos₁ wide₁ (T := T) fit₁
  have c₂ := long_cross_coordinates h S growth M₂.left pos₂ wide₂ (T := T) fit₂
  have f₁ : c ≤ a₁ + x₁ + longGridDirection c r := by omega
  have f₂ : c ≤ a₂ + x₂ + longGridDirection c r := by omega
  have rowEq : ((a₁ + x₁ + longGridDirection c r - c : ℕ) : ZMod b) =
      ((a₂ + x₂ + longGridDirection c r - c : ℕ) : ZMod b) := by
    rw [Nat.cast_sub f₁, Nat.cast_sub f₂]
    simp only [Nat.cast_add] at same ⊢
    rw [same]
  have rowEqD := congrArg (ZMod.castHom S.dvd (ZMod d)) rowEq
  simp only [map_natCast] at rowEqD
  have local₁ : ((x₁ + longGridDirection c r - c : ℕ) : ZMod b) ≠ 0 := by
    intro zero
    apply rowpriv
    have e := congrArg (ZMod.castHom S.dvd (ZMod d)) c₁.2.2.2.1
    simp only [map_natCast] at e
    rw [e]
    exact (ZMod.natCast_eq_zero_iff _ _).2
      (S.dvd.trans ((ZMod.natCast_eq_zero_iff _ _).1 zero))
  have local₂ : ((x₂ + longGridDirection c r - c : ℕ) : ZMod b) ≠ 0 := by
    intro zero
    apply rowpriv
    rw [rowEqD]
    have e := congrArg (ZMod.castHom S.dvd (ZMod d)) c₂.2.2.2.1
    simp only [map_natCast] at e
    rw [e]
    exact (ZMod.natCast_eq_zero_iff _ _).2
      (S.dvd.trans ((ZMod.natCast_eq_zero_iff _ _).1 zero))
  have coef₁ := long_grid_leading_first_coefficient h S growth M₁ pos₁ wide₁ r fit₁ near₁ room₁
    local₁ tphase
  have coef₂ := long_grid_leading_first_coefficient h S growth M₂ pos₂ wide₂ r fit₂ near₂ room₂
    local₂ tphase
  have start₁ := short_high_lead_start h S growth M₁ pos₁ wide₁ r fit₁ near₁ room₁ local₁
  have start₂ := short_high_lead_start h S growth M₂ pos₂ wide₂ r fit₂ near₂ room₂ local₂
  have close₁ := short_high_board_fixed_close h S growth M₁ pos₁ wide₁ Tc dir.2.1
  have close₂ := short_high_board_fixed_close h S growth M₂ pos₂ wide₂ Tc dir.2.1
  have contact := long_grid_paired_contact h S growth I₀ pos₀ wide₀ left right M₁ M₂ pos₁ pos₂
    wide₁ wide₂ Tc dir.1 dir.2.1 fit₁ fit₂ (by have := S.width; omega)
    (by have := S.width; omega) col₁ col₂ wy₁ wy₂ same grid rowpriv td deep₁ deep₂ two
  dsimp only at coef₁ coef₂ start₁ start₂ close₁ close₂ contact ⊢
  unfold Board.arms
  simp only [Coequal.board, Nat.zero_add, Nat.cast_zero, sub_zero, add_zero] at *
  simp only [← same] at coef₂ start₂
  rw [coef₁, coef₂, start₁, start₂, close₁, close₂]
  linear_combination contact

/-- The two actual differentiated values agree in the short-high range. Negative grade
is a reach zero; nonnegative grade uses the inherited long-domain derivative comparison. -/
theorem short_high_derivatives_equal
    {D₁ E₁ D₂ E₂ : Diagram} {a₁ l₁ a₂ l₂ x₁ x₂ T t : ℕ}
    (h : Coequal F G N) (S : ShorterLists h 0 b c d Fu)
    (growth : OffsetGrowth Fu 0 d b)
    (M₁ : Matched (D := D₁) (D' := E₁) h.turn a₁ l₁)
    (M₂ : Matched (D := D₂) (D' := E₂) h.turn a₂ l₂)
    (pos₁ : IsPositiveItem (wordX F) (wordY F) a₁ (a₁ + l₁))
    (pos₂ : IsPositiveItem (wordX F) (wordY F) a₂ (a₂ + l₂))
    (wide₁ : b + c < l₁) (wide₂ : b + c < l₂)
    (Tc : c < T) (tb : t ≤ b)
    (fit₁ : c ≤ x₁ + t) (fit₂ : c ≤ x₂ + t)
    (near₁ : b ≤ x₁ + t - c + c) (near₂ : b ≤ x₂ + t - c + c)
    (room₁ : x₁ + t - c + c < l₁) (room₂ : x₂ + t - c + c < l₂)
    (col₁ : x₁ + T + b ≤ l₁) (col₂ : x₂ + T + b ≤ l₂)
    (wy₁ : InWindow N b T (a₁ + x₁))
    (same : ((a₁ + x₁ : ℕ) : ZMod b) = ((a₂ + x₂ : ℕ) : ZMod b))
    (rowpriv : ((a₁ + x₁ + t - c : ℕ) : ZMod d) ≠ 0) :
    let al₁ := long_item_alignment h S growth M₁.left pos₁ wide₁
    let al₂ := long_item_alignment h S growth M₂.left pos₂ wide₂
    let child₁ := long_domain_lists h S M₁ al₁.2.2.1 al₁.2.1 al₁.2.2.2.1 al₁.2.2.2.2
    let child₂ := long_domain_lists h S M₂ al₂.2.2.1 al₂.2.1 al₂.2.2.2.1 al₂.2.2.2.2
    let B₁ := M₁.coequal.turn.turn.board (0 + c) child₁.reach
    let B₂ := M₂.coequal.turn.turn.board (0 + c) child₂.reach
    B₁.deriv (x₁ + t - c) (l₁ - (x₁ + T)) (l₁ - t) =
      B₂.deriv (x₂ + t - c) (l₂ - (x₂ + T)) (l₂ - t) := by
  obtain ⟨_, lc₁, bl₁, ν₁, μ₁⟩ := long_item_alignment h S growth M₁.left pos₁ wide₁
  obtain ⟨_, lc₂, bl₂, ν₂, μ₂⟩ := long_item_alignment h S growth M₂.left pos₂ wide₂
  let child₁ := long_domain_lists h S M₁ bl₁ lc₁ ν₁ μ₁
  let child₂ := long_domain_lists h S M₂ bl₂ lc₂ ν₂ μ₂
  let B₁ := M₁.coequal.turn.turn.board (0 + c) child₁.reach
  let B₂ := M₂.coequal.turn.turn.board (0 + c) child₂.reach
  change B₁.deriv (x₁ + t - c) (l₁ - (x₁ + T)) (l₁ - t) =
    B₂.deriv (x₂ + t - c) (l₂ - (x₂ + T)) (l₂ - t)
  by_cases tT : t < T
  · have z₁ : ent M₁.coequal.turn.turn.xM (x₁ + t - c) (l₁ - (x₁ + T)) = 0 :=
      child₁.reach _ _ (by omega)
    have z₂ : ent M₂.coequal.turn.turn.xM (x₂ + t - c) (l₂ - (x₂ + T)) = 0 :=
      child₂.reach _ _ (by omega)
    rw [M₁.coequal.turn.turn.board_deriv_zero child₁.reach z₁,
      M₂.coequal.turn.turn.board_deriv_zero child₂.reach z₂]
  have b0 := Nat.pos_of_ne_zero (NeZero.ne b)
  have db := Nat.le_of_dvd b0 S.dvd
  have step := S.step
  have c0 := S.width
  let i := a₁ + x₁ + t - c
  let i₁ := x₁ + t - c
  let i₂ := x₂ + t - c
  have coord₁ := long_cross_coordinates h S growth M₁.left pos₁ wide₁ (T := T) fit₁
  have coord₂ := long_cross_coordinates h S growth M₂.left pos₂ wide₂ (T := T) fit₂
  have same₁ : (i : ZMod b) = i₁ := coord₁.2.2.2.1
  have same₂ : (i : ZMod b) = i₂ := by
    have e : ((a₁ + x₁ + t - c : ℕ) : ZMod b) =
        ((a₂ + x₂ + t - c : ℕ) : ZMod b) := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
      simp only [Nat.cast_add] at same ⊢
      rw [same]
    exact e.trans coord₂.2.2.2.1
  have off : t = T → (i : ZMod b) ≠ 0 := by
    intro _ zero
    apply rowpriv
    exact (ZMod.natCast_eq_zero_iff _ _).2
      (S.dvd.trans ((ZMod.natCast_eq_zero_iff _ _).1 zero))
  have deriv := long_cross_derivative h S growth M₁ M₂ pos₁ pos₂ wide₁ wide₂ Tc (by omega) tb
    (i := i) (i₁ := i₁) (i₂ := i₂) (by dsimp [i]; have := wy₁.1; omega)
    (by dsimp [i₁]; omega) (by dsimp [i₂]; omega) same₁ same₂ off
    (by dsimp [i]; omega) (by dsimp [i₁]; omega) (by dsimp [i₂]; omega)
    (by dsimp [i]; have := wy₁.2; omega) (by dsimp [i₁]; omega) (by dsimp [i₂]; omega)
    (by dsimp [i]; have := wy₁.2; omega) (by dsimp [i₁]; omega) (by dsimp [i₂]; omega)
  dsimp only at deriv
  have j₁ : l₁ + (t - T) - (0 + c) - i₁ = l₁ - (x₁ + T) := by dsimp [i₁]; omega
  have j₂ : l₂ + (t - T) - (0 + c) - i₂ = l₂ - (x₂ + T) := by dsimp [i₂]; omega
  rw [j₁, j₂] at deriv
  exact deriv

/-- At strict high reach, both actual quadratic terms vanish on the two derivative boards. -/
theorem short_high_quadratics_zero
    {D₁ E₁ D₂ E₂ : Diagram} {a₁ l₁ a₂ l₂ x₁ x₂ T t : ℕ}
    (h : Coequal F G N) (S : ShorterLists h 0 b c d Fu)
    (growth : OffsetGrowth Fu 0 d b)
    (M₁ : Matched (D := D₁) (D' := E₁) h.turn a₁ l₁)
    (M₂ : Matched (D := D₂) (D' := E₂) h.turn a₂ l₂)
    (pos₁ : IsPositiveItem (wordX F) (wordY F) a₁ (a₁ + l₁))
    (pos₂ : IsPositiveItem (wordX F) (wordY F) a₂ (a₂ + l₂))
    (wide₁ : b + c < l₁) (wide₂ : b + c < l₂) (Tc : c < T) (tb : t ≤ b)
    (fit₁ : c ≤ x₁ + t) (fit₂ : c ≤ x₂ + t)
    (col₁ : x₁ + T ≤ l₁) (col₂ : x₂ + T ≤ l₂) :
    let al₁ := long_item_alignment h S growth M₁.left pos₁ wide₁
    let al₂ := long_item_alignment h S growth M₂.left pos₂ wide₂
    let child₁ := long_domain_lists h S M₁ al₁.2.2.1 al₁.2.1 al₁.2.2.2.1 al₁.2.2.2.2
    let child₂ := long_domain_lists h S M₂ al₂.2.2.1 al₂.2.1 al₂.2.2.2.1 al₂.2.2.2.2
    let B₁ := M₁.coequal.turn.turn.board (0 + c) child₁.reach
    let B₂ := M₂.coequal.turn.turn.board (0 + c) child₂.reach
    quadPart B₁.X (x₁ + t - c) (l₁ - (x₁ + T)) (l₁ - t) = 0 ∧
      quadPart B₂.X (x₂ + t - c) (l₂ - (x₂ + T)) (l₂ - t) = 0 := by
  obtain ⟨_, lc₁, bl₁, ν₁, μ₁⟩ := long_item_alignment h S growth M₁.left pos₁ wide₁
  obtain ⟨_, lc₂, bl₂, ν₂, μ₂⟩ := long_item_alignment h S growth M₂.left pos₂ wide₂
  let child₁ := long_domain_lists h S M₁ bl₁ lc₁ ν₁ μ₁
  let child₂ := long_domain_lists h S M₂ bl₂ lc₂ ν₂ μ₂
  let B₁ := M₁.coequal.turn.turn.board (0 + c) child₁.reach
  let B₂ := M₂.coequal.turn.turn.board (0 + c) child₂.reach
  change quadPart B₁.X (x₁ + t - c) (l₁ - (x₁ + T)) (l₁ - t) = 0 ∧
    quadPart B₂.X (x₂ + t - c) (l₂ - (x₂ + T)) (l₂ - t) = 0
  constructor
  · apply B₁.quadPart_eq_zero
    change x₁ + t - c + (l₁ - (x₁ + T)) + (l₁ - t) + 2 * (0 + c) < 2 * l₁
    omega
  · apply B₂.quadPart_eq_zero
    change x₂ + t - c + (l₂ - (x₂ + T)) + (l₂ - t) + 2 * (0 + c) < 2 * l₂
    omega

/-- Finite actual ordered sums reduce to their leading grade once the positive mean and
the actual high tail have been paid. -/
private theorem short_high_assemble {α : Type*}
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

/-- For `c<T`, the complete paired ordered sum on a nonwrapping active fiber reduces to
its measured leading first-arm difference. This uses the actual clipped tails and fixed
end strips, including when `T<b`. -/
theorem short_high_complete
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
  have dirs := fun r fr => long_nonlost_unwrapped_directions h S q nowrap r fr
  have positive := short_high_positive_ordered_mean h S growth M₁ M₂ pos₁ pos₂ wide₁ wide₂
    Tc wy₁ wy₂ same q active grid col₁ col₂ dirs fits₁ fits₂ nt₁ nt₂ deep₁ deep₂ higher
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
  have assembled := short_high_assemble R b U b0 bU f pos' tail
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

/-- On an admitted nonwrapping active fiber, the actual mixed targets agree for every
`c<T<b` as well as the larger high reaches. The moving lift also keeps the tested row
strictly between the target endpoints, so the board targets are canonical targets. -/
theorem short_high_compared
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
    (q : ZMod d) (q0 : q ≠ 0) (active : q ≠ -((a₁ + x₁ : ℕ) : ZMod d))
    (nowrap : q.val + c < d) (grid : ((a₁ + x₁ + T : ℕ) : ZMod b) = c)
    (moving : ∃ r : ZMod b, ZMod.castHom S.dvd (ZMod d) r = q ∧
      Fu 0 (((a₁ + x₁ : ℕ) : ZMod b) + r) ≠ Fu 0 r ∧ longGridDirection c r < T + c)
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
  obtain ⟨r₀, fr₀, moved, targetdir⟩ := moving
  let R : Finset (ZMod b) := Finset.univ.filter (fun r => ZMod.castHom S.dvd (ZMod d) r = q)
  have mem : ∀ r, r ∈ R ↔ ZMod.castHom S.dvd (ZMod d) r = q := fun r => by
    simp only [R, Finset.mem_filter, Finset.mem_univ, true_and]
  have b0 := Nat.pos_of_ne_zero (NeZero.ne b)
  have db := Nat.le_of_dvd b0 S.dvd
  have step := S.step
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
  have full := short_high_complete h S growth I₀ pos₀ wide₀ left right M₁ M₂
    pos₁ pos₂ wide₁ wide₂ Tc bU wy₁ wy₂ same q q0 active nowrap grid col₁ col₂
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
  have ct := long_high_direction_gt h S q q0 nowrap r₀ fr₀
  have target₁ := long_high_domain_target h S growth M₁ pos₁ wide₁ ct targetdir f₁
    (by omega) (by omega) nt₁ (deep₁ r₀ fr₀)
  have target₂ := long_high_domain_target h S growth M₂ pos₂ wide₂ ct targetdir f₂
    (by omega) (by omega) nt₂ (deep₂ r₀ fr₀)
  dsimp only at target₁ target₂
  rw [target₁, target₂] at entryEq
  exact entryEq

/-- At `T+u=b+c`, a pair of actual leaf extremes remains in its true parent. In the
`d`-grid landing case its first multiplier has zero whole-fiber mean, with no assumption
that the leaves are aligned modulo `b` or that either extreme is zero. -/
theorem short_high_leaf_lost_mean
    {D₁ E₁ D₂ E₂ L₁ L₂ : Diagram} {a₁ l₁ a₂ l₂ p₁ p₂ T : ℕ}
    (h : Coequal F G N) (S : ShorterLists h 0 b c d Fu)
    (growth : OffsetGrowth Fu 0 d b)
    (M₁ : Matched (D := D₁) (D' := E₁) h.turn a₁ l₁)
    (M₂ : Matched (D := D₂) (D' := E₂) h.turn a₂ l₂)
    (pos₁ : IsPositiveItem (wordX F) (wordY F) a₁ (a₁ + l₁))
    (wide₁ : b + c < l₁)
    (I₁ : ItemOf D₁ p₁ (b + c) L₁) (I₂ : ItemOf D₂ p₂ (b + c) L₂)
    (Tc : c < T) (Tb : T < b) (grid : d ∣ p₁) (q : ZMod d) :
    let u := b + c - T
    let X : ZMod b := (a₁ + p₁ + u : ℕ)
    let R := Finset.univ.filter (fun r : ZMod b => ZMod.castHom S.dvd (ZMod d) r = q)
    0 < u ∧ u < b ∧ T + u = b + c ∧
    ent (cM M₁.left.connected M₁.left.span_eq) p₁ (l₁ - (p₁ + (b + c))) ≠ 0 ∧
    ent (cM M₂.left.connected M₂.left.span_eq) p₂ (l₂ - (p₂ + (b + c))) ≠ 0 ∧
    (∑ r ∈ R, (Fu u (X + r) - Fu u (r + u)) *
      (ent (cM M₁.left.connected M₁.left.span_eq) p₁ (l₁ - (p₁ + (b + c))) -
       ent (cM M₂.left.connected M₂.left.span_eq) p₂ (l₂ - (p₂ + (b + c))))) = 0 := by
  let u := b + c - T
  let X : ZMod b := (a₁ + p₁ + u : ℕ)
  let R : Finset (ZMod b) := Finset.univ.filter (fun r => ZMod.castHom S.dvd (ZMod d) r = q)
  have aligned := (long_item_alignment h S growth M₁.left pos₁ wide₁).1
  have ad : d ∣ a₁ := S.dvd.trans aligned
  have lost : ZMod.castHom S.dvd (ZMod d) X = (u : ZMod d) := by
    change (ZMod.castHom S.dvd (ZMod d)) ((a₁ + p₁ + u : ℕ) : ZMod b) = (u : ZMod d)
    rw [map_natCast, Nat.cast_add, Nat.cast_add,
      (ZMod.natCast_eq_zero_iff _ _).2 ad, (ZMod.natCast_eq_zero_iff _ _).2 grid,
      zero_add, zero_add]
  have mean := long_grid_lost_coefficient_mean h S X q lost
  have c0 := S.width
  refine ⟨by omega, by omega, by omega,
    I₁.extreme_ne_zero M₁.left.connected M₁.left.span_eq,
    I₂.extreme_ne_zero M₂.left.connected M₂.left.span_eq, ?_⟩
  change (∑ r ∈ R, (Fu u (X + r) - Fu u (r + u)) *
    (ent (cM M₁.left.connected M₁.left.span_eq) p₁ (l₁ - (p₁ + (b + c))) -
      ent (cM M₂.left.connected M₂.left.span_eq) p₂ (l₂ - (p₂ + (b + c))))) = 0
  rw [← Finset.sum_mul]
  change (∑ r ∈ R, (Fu u (X + r) - Fu u (r + u))) * _ = 0
  rw [mean, zero_mul]

end SkewExistenceAyb.Offsets
