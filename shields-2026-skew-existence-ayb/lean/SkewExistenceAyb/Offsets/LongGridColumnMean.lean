/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Offsets.LongGridColumnArms

/-!
# Positive-grade mixed-column class sums

On a fixed pair of actual long derivative domains, the first moving arms retain their
physical column. In the lost residue class the weighted difference cancels only after
summing all lifts, rather than by asserting equality of the two entries.
-/

namespace SkewExistenceAyb.Offsets

open SkewExistenceAyb.Columns SkewExistenceAyb.FullDiagonal SkewExistenceAyb.Placements
  SkewGluing SkewRestorationClock.Words Finset

variable {F G D : Diagram} {N b c d a l : ℕ} [NeZero b] [NeZero d]
  {Fu : ℕ → ZMod b → HField}

/-- The unique positive direction representative used in `eq:shifted-upper`. -/
def longGridDirection (c : ℕ) (r : ZMod b) : ℕ := (r + ((c - 1 : ℕ) : ZMod b)).val + 1

/-- A positive direction has the correct class, including the representative `b`. -/
theorem long_grid_direction (c0 : 0 < c) (r : ZMod b) :
    0 < longGridDirection c r ∧ longGridDirection c r ≤ b ∧
      ((longGridDirection c r : ℕ) : ZMod b) = r + c := by
  have lt := ZMod.val_lt (r + ((c - 1 : ℕ) : ZMod b))
  refine ⟨by simp [longGridDirection], by simp only [longGridDirection]; omega, ?_⟩
  dsimp [longGridDirection]
  rw [Nat.cast_add, ZMod.natCast_zmod_val, Nat.cast_sub (by omega)]
  push_cast
  ring

omit [NeZero b] in
/-- The direction representative is the physical shift used in `eq:shifted-upper`. -/
theorem long_grid_direction_shift (r : ZMod b) :
    (longGridDirection c r : ℤ) = c + shift c r := by
  dsimp [longGridDirection, shift]
  ring

omit [NeZero d] in
/-- Every smaller-grid direction has an actual lift in the full period. -/
theorem long_grid_fiber_nonempty (h : Coequal F G N) (S : ShorterLists h 0 b c d Fu)
    (q : ZMod d) :
    (Finset.univ.filter (fun r : ZMod b => ZMod.castHom S.dvd (ZMod d) r = q)).Nonempty := by
  obtain ⟨r, hr⟩ := ZMod.castHom_surjective S.dvd q
  exact ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr⟩⟩

/-- An actual positive-grade first-arm multiplier in a long derivative domain reads the
inherited profiles when its tested row is fitted and the fixed partner is not the axis. -/
theorem long_grid_first_coefficient {D' : Diagram} (h : Coequal F G N)
    (S : ShorterLists h 0 b c d Fu) (growth : OffsetGrowth Fu 0 d b)
    (M : Matched (D := D) (D' := D') h.turn a l)
    (pos : IsPositiveItem (wordX F) (wordY F) a (a + l)) (wide : b + c < l)
    {x u : ℕ} (u0 : 0 < u) (ub : u < b) (r : ZMod b)
    (fit : c ≤ x + longGridDirection c r)
    (near : b ≤ (x + longGridDirection c r - c) + c)
    (room : (x + longGridDirection c r - c) + c < l)
    (offaxis : longGridDirection c r + u ≠ c) :
    let al := long_item_alignment h S growth M.left pos wide
    let child := long_domain_lists h S M al.2.2.1 al.2.1 al.2.2.2.1 al.2.2.2.2
    let B := M.coequal.turn.turn.board (0 + c) child.reach
    B.arm u (x + longGridDirection c r - c) + B.arm u (l - longGridDirection c r) =
      Fu u (((a + x : ℕ) : ZMod b) + r) - Fu u (r + u) := by
  obtain ⟨aligned, lc, bl, ν, μ⟩ := long_item_alignment h S growth M.left pos wide
  let child := long_domain_lists h S M bl lc ν μ
  let B := M.coequal.turn.turn.board (0 + c) child.reach
  have lists := (natural_domains M.coequal.turn child).1
  have dir := long_grid_direction (b := b) S.width r
  have start := lists.arm_open u ub (x + longGridDirection c r - c)
    (by simpa only [Nat.zero_add] using near) (by simpa only [Nat.zero_add] using room) (by omega)
  have ending := lists.arm_close u ub (longGridDirection c r) dir.1 (by omega)
    (by simpa only [Nat.zero_add] using offaxis) (by omega)
  have ix : ((x + longGridDirection c r - c : ℕ) : ZMod b) = (x : ZMod b) + r := by
    rw [Nat.cast_sub fit, Nat.cast_add, dir.2.2]
    ring
  have ax : ((a + x : ℕ) : ZMod b) = x := by
    rw [Nat.cast_add, (ZMod.natCast_eq_zero_iff _ _).2 aligned, zero_add]
  change B.arm u (x + longGridDirection c r - c) + B.arm u (l - longGridDirection c r) = _
  have arg : r + (c : ZMod b) - (0 + c : ℕ) + u = r + u := by
    simp only [Nat.zero_add]
    ring
  rw [start, ending, ix, ax, dir.2.2, arg, sub_eq_add_neg]

omit [NeZero d] in
/-- In the lost class, the fixed-partner axis is absent from the active residue fiber.
The exclusion is forced by privacy of the actual shifted row modulo `d`. -/
theorem long_grid_lost_offaxis (h : Coequal F G N) (S : ShorterLists h 0 b c d Fu)
    {u : ℕ} (X r : ZMod b) (q : ZMod d)
    (target : (u : ZMod d) = ZMod.castHom S.dvd (ZMod d) X)
    (fiber : ZMod.castHom S.dvd (ZMod d) r = q)
    (active : q ≠ -ZMod.castHom S.dvd (ZMod d) X) :
    longGridDirection c r + u ≠ c := by
  intro axis
  have dir := (long_grid_direction (b := b) S.width r).2.2
  have cast := congrArg (ZMod.castHom S.dvd (ZMod d)) dir
  simp only [map_natCast, map_add, fiber] at cast
  have axis' := congrArg (Nat.cast : ℕ → ZMod d) axis
  simp only [Nat.cast_add] at axis'
  apply active
  rw [← target]
  linear_combination axis' - cast

omit [NeZero d] in
/-- The coefficient in a lost `d`-class has zero mean over the entire fiber. This is a
permutation of the lifts, not pointwise equality or periodicity of a positive profile. -/
theorem long_grid_lost_coefficient_mean (h : Coequal F G N)
    (S : ShorterLists h 0 b c d Fu) {u : ℕ} (X : ZMod b) (q : ZMod d)
    (lost : ZMod.castHom S.dvd (ZMod d) X = (u : ZMod d)) :
    ∑ r ∈ Finset.univ.filter (fun r : ZMod b => ZMod.castHom S.dvd (ZMod d) r = q),
      (Fu u (X + r) - Fu u (r + u)) = 0 := by
  classical
  let ε := ZMod.castHom S.dvd (ZMod d)
  let R : Finset (ZMod b) := Finset.univ.filter (fun r => ε r = q)
  have mem : ∀ r, r ∈ R ↔ ε r = q := fun r => by simp [R]
  let e := X - (u : ZMod b)
  have ez : ε e = 0 := by
    change (ZMod.castHom S.dvd (ZMod d)) (X - (u : ZMod b)) = 0
    rw [map_sub, map_natCast, lost, sub_self]
  have perm : ∑ r ∈ R, Fu u (X + r) = ∑ r ∈ R, Fu u (r + u) := by
    refine Finset.sum_equiv (Equiv.addRight e) (fun r => ?_) (fun r _ => ?_)
    · rw [mem, mem, Equiv.coe_addRight, map_add, ez, add_zero]
    · rw [Equiv.coe_addRight]
      congr 1
      dsimp [e]
      ring
  change ∑ r ∈ R, (Fu u (X + r) - Fu u (r + u)) = 0
  rw [Finset.sum_sub_distrib, perm, sub_self]

/-- For one positive measured grade, the first-arm contribution of two actual derivative
boards cancels over a whole active lost-class fiber. The two fixed physical columns and the
two underlying entries are never replaced by canonical zeros or assumed equal. -/
theorem long_grid_lost_first_mean
    {D₁ E₁ D₂ E₂ : Diagram} {a₁ l₁ a₂ l₂ x₁ x₂ T u : ℕ}
    (h : Coequal F G N) (S : ShorterLists h 0 b c d Fu)
    (growth : OffsetGrowth Fu 0 d b)
    (M₁ : Matched (D := D₁) (D' := E₁) h.turn a₁ l₁)
    (M₂ : Matched (D := D₂) (D' := E₂) h.turn a₂ l₂)
    (pos₁ : IsPositiveItem (wordX F) (wordY F) a₁ (a₁ + l₁))
    (pos₂ : IsPositiveItem (wordX F) (wordY F) a₂ (a₂ + l₂))
    (wide₁ : b + c < l₁) (wide₂ : b + c < l₂)
    (u0 : 0 < u) (ub : u < b)
    (same : ((a₁ + x₁ : ℕ) : ZMod b) = ((a₂ + x₂ : ℕ) : ZMod b))
    (lost : ((a₁ + x₁ : ℕ) : ZMod d) = u) (q : ZMod d)
    (active : q ≠ -((a₁ + x₁ : ℕ) : ZMod d))
    (_grid : ((a₁ + x₁ + T : ℕ) : ZMod b) = c)
    (_col₁ : x₁ + T ≤ l₁) (_col₂ : x₂ + T ≤ l₂)
    (fits₁ : ∀ r : ZMod b, ZMod.castHom S.dvd (ZMod d) r = q →
      c ≤ x₁ + longGridDirection c r ∧
      b ≤ x₁ + longGridDirection c r - c + c ∧
      x₁ + longGridDirection c r - c + c < l₁)
    (fits₂ : ∀ r : ZMod b, ZMod.castHom S.dvd (ZMod d) r = q →
      c ≤ x₂ + longGridDirection c r ∧
      b ≤ x₂ + longGridDirection c r - c + c ∧
      x₂ + longGridDirection c r - c + c < l₂) :
    let al₁ := long_item_alignment h S growth M₁.left pos₁ wide₁
    let al₂ := long_item_alignment h S growth M₂.left pos₂ wide₂
    let child₁ := long_domain_lists h S M₁ al₁.2.2.1 al₁.2.1 al₁.2.2.2.1 al₁.2.2.2.2
    let child₂ := long_domain_lists h S M₂ al₂.2.2.1 al₂.2.1 al₂.2.2.2.1 al₂.2.2.2.2
    let B₁ := M₁.coequal.turn.turn.board (0 + c) child₁.reach
    let B₂ := M₂.coequal.turn.turn.board (0 + c) child₂.reach
    let R := Finset.univ.filter (fun r : ZMod b => ZMod.castHom S.dvd (ZMod d) r = q)
    ∑ r ∈ R,
      ((B₁.arm u (x₁ + longGridDirection c r - c) +
          B₁.arm u (l₁ - longGridDirection c r)) * B₁.ent ((x₁ : ℤ) - u) (x₁ + T : ℕ) -
       (B₂.arm u (x₂ + longGridDirection c r - c) +
          B₂.arm u (l₂ - longGridDirection c r)) * B₂.ent ((x₂ : ℤ) - u) (x₂ + T : ℕ)) = 0 := by
  classical
  let R : Finset (ZMod b) := Finset.univ.filter (fun r => ZMod.castHom S.dvd (ZMod d) r = q)
  have fiber : ∀ r, r ∈ R ↔ ZMod.castHom S.dvd (ZMod d) r = q := fun r => by
    simp only [R, Finset.mem_filter, Finset.mem_univ, true_and]
  have target : (u : ZMod d) = ZMod.castHom S.dvd (ZMod d) ((a₁ + x₁ : ℕ) : ZMod b) := by
    rw [map_natCast]
    exact lost.symm
  have off : ∀ r ∈ R, longGridDirection c r + u ≠ c := fun r hr =>
    long_grid_lost_offaxis h S ((a₁ + x₁ : ℕ) : ZMod b) r q target (fiber r |>.1 hr)
      (by simpa only [map_natCast] using active)
  have mean := long_grid_lost_coefficient_mean h S ((a₁ + x₁ : ℕ) : ZMod b) q
    (by simpa only [map_natCast] using lost)
  dsimp only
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
  change ∑ r ∈ R,
      ((B₁.arm u (x₁ + longGridDirection c r - c) +
          B₁.arm u (l₁ - longGridDirection c r)) * B₁.ent ((x₁ : ℤ) - u) (x₁ + T : ℕ) -
       (B₂.arm u (x₂ + longGridDirection c r - c) +
          B₂.arm u (l₂ - longGridDirection c r)) * B₂.ent ((x₂ : ℤ) - u) (x₂ + T : ℕ)) = 0
  have coeff : ∀ r ∈ R,
      B₁.arm u (x₁ + longGridDirection c r - c) + B₁.arm u (l₁ - longGridDirection c r) =
        Fu u (((a₁ + x₁ : ℕ) : ZMod b) + r) - Fu u (r + u) ∧
      B₂.arm u (x₂ + longGridDirection c r - c) + B₂.arm u (l₂ - longGridDirection c r) =
        Fu u (((a₁ + x₁ : ℕ) : ZMod b) + r) - Fu u (r + u) := by
    intro r hr
    obtain ⟨f₁, n₁, h₁⟩ := fits₁ r ((fiber r).1 hr)
    obtain ⟨f₂, n₂, h₂⟩ := fits₂ r ((fiber r).1 hr)
    constructor
    · exact long_grid_first_coefficient h S growth M₁ pos₁ wide₁ u0 ub r f₁ n₁ h₁ (off r hr)
    · rw [same]
      exact long_grid_first_coefficient h S growth M₂ pos₂ wide₂ u0 ub r f₂ n₂ h₂ (off r hr)
  rw [show (∑ r ∈ R,
      ((B₁.arm u (x₁ + longGridDirection c r - c) +
          B₁.arm u (l₁ - longGridDirection c r)) * B₁.ent ((x₁ : ℤ) - u) (x₁ + T : ℕ) -
       (B₂.arm u (x₂ + longGridDirection c r - c) +
          B₂.arm u (l₂ - longGridDirection c r)) * B₂.ent ((x₂ : ℤ) - u) (x₂ + T : ℕ))) =
      (∑ r ∈ R, (Fu u (((a₁ + x₁ : ℕ) : ZMod b) + r) - Fu u (r + u))) *
        (B₁.ent ((x₁ : ℤ) - u) (x₁ + T : ℕ) -
          B₂.ent ((x₂ : ℤ) - u) (x₂ + T : ℕ)) by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun r hr => ?_
      rw [(coeff r hr).1, (coeff r hr).2]
      ring]
  change (∑ r ∈ R, (Fu u (((a₁ + x₁ : ℕ) : ZMod b) + r) - Fu u (r + u))) *
    (B₁.ent ((x₁ : ℤ) - u) (x₁ + T : ℕ) -
      B₂.ent ((x₂ : ℤ) - u) (x₂ + T : ℕ)) = 0
  rw [show (∑ r ∈ R, (Fu u (((a₁ + x₁ : ℕ) : ZMod b) + r) - Fu u (r + u))) = 0 from mean,
    zero_mul]

omit [NeZero b] in
/-- Any strict canonical target ending at a wide child's terminal is zero. The target is
read in the child when contained there, and otherwise crosses the child's actual before-cut. -/
theorem long_grid_long_terminal_target (hA : IsConnectedSkew F) (I : ItemOf F a l D)
    (pos : IsPositiveItem (wordX F) (wordY F) a (a + l)) (wide : b + c < l)
    {x : ℕ} (xend : x < a + l) :
    domEntry (b + c) F hA x (a + l) = 0 := by
  by_cases left : x < a
  · exact domEntry_cut hA I.cut_left (by omega) (by omega) (by
      have := I.lt_span
      omega)
  have eq := long_cross_domEntry hA I pos wide (p := x - a) (q := l) (by omega) le_rfl
  rw [show a + (x - a) = x by omega] at eq
  rw [← eq]
  simpa only [I.span_eq] using (domEntry_closing (g := b + c) I.connected (x - a))

/-- On a nonzero target at the grid column, a positive first arm transfers to its actual
canonical domain. The nonzero target excludes a longer child's terminal, rather than
declaring that terminal entry zero in its parent. -/
theorem long_grid_positive_first (h : Coequal F G N)
    (S : ShorterLists h 0 b c d Fu) (growth : OffsetGrowth Fu 0 d b)
    {x T t u : ℕ} (Tc : c < T) (t0 : 0 < t) (tb : t ≤ b)
    (ux : u ≤ x) (fit : c ≤ x + t)
    (rowpriv : ((x + t - c : ℕ) : ZMod b) ≠ 0)
    (target : domEntry (b + c) F h.left x (x + T) ≠ 0)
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
    have noclose : x + T ≠ p + w := by
      intro eq
      apply target
      rw [eq]
      exact long_grid_long_terminal_target h.left I W.1 W.2.2.1 (by omega)
    have col : p < x + T ∧ x + T < p + w := by
      have low := W.2.2.2.1
      have high := W.2.2.2.2
      omega
    have notboth : ¬ (p < x + t - c ∧ x + t - c < p + w) := by
      intro inside
      exact deepest p w W.1 W.2.1 W.2.2.1 ⟨inside.1, inside.2, col.1, col.2⟩
    exact long_protected_first_transfer h S growth I W.1 W.2.2.1 Tc t0 tb ux fit
      col W.2.2.2.1 rowpriv notboth
  · rw [domEntry_root h.left h.span_left (fun p w W => has ⟨p, w, W⟩)]

/-- A positive-grade second arm at an actual grid column transfers to the canonical domain.
The tested row stays fixed. If its moving end is exactly a wide child's terminal, the
measured multiplier vanishes by reflection; the terminal itself is not replaced by zero. -/
theorem long_grid_positive_second (h : Coequal F G N)
    (S : ShorterLists h 0 b c d Fu) (growth : OffsetGrowth Fu 0 d b)
    {x T t u : ℕ} (Tc : c < T) (t0 : 0 < t) (tb : t ≤ b) (ub : u < b)
    (fit : c ≤ x + t) (rowpriv : ((x + t - c : ℕ) : ZMod b) ≠ 0)
    (_grid : ((x + T : ℕ) : ZMod b) = c)
    (deepest : ∀ p w, IsPositiveItem (wordX F) (wordY F) p (p + w) →
      p + w < span F → b + c < w →
      ¬ (p < x + t - c ∧ x + t - c < p + w ∧ p < x + T ∧ x + T < p + w)) :
    (Fu u ((x : ZMod b) + T - c + u) + Fu u (((t : ZMod b) - c) + u)) *
        ent (cM h.left h.span_left) (x + t - c) (N - ((x + t - c) + T + u)) =
    (Fu u ((x : ZMod b) + T - c + u) + Fu u (((t : ZMod b) - c) + u)) *
        domEntry (b + c) F h.left (x + t - c) ((x + t - c) + T + u) := by
  classical
  let r := x + t - c
  let j := r + T + u
  by_cases has : ∃ p w, Wide F (b + c) r j p w
  · obtain ⟨p, w, W⟩ := has
    let I := itemWord_spec h.left W.1 W.2.1
    obtain ⟨aligned, phase, -, -, -⟩ := long_item_alignment h S growth I W.1 W.2.2.1
    have startne : r ≠ p := by
      intro eq
      apply rowpriv
      change (r : ZMod b) = 0
      rw [eq, (ZMod.natCast_eq_zero_iff _ _).2 aligned]
    have rowinside : p < r ∧ r < p + w := by
      have low := W.2.2.2.1
      have high := W.2.2.2.2
      dsimp [j] at high
      omega
    have coloutside : x + T ≤ p ∨ p + w ≤ x + T := by
      have notboth := deepest p w W.1 W.2.1 W.2.2.1
      dsimp [r] at rowinside
      omega
    by_cases endeq : j = p + w
    · have termphase : ((p + w : ℕ) : ZMod b) = c := by
        rw [Nat.cast_add, (ZMod.natCast_eq_zero_iff _ _).2 aligned, zero_add, phase]
      have axis : (x : ZMod b) + T + ((t : ZMod b) - c) + u = c := by
        have ej := congrArg (Nat.cast : ℕ → ZMod b) endeq
        dsimp [j, r] at ej
        rw [Nat.cast_add, Nat.cast_add, Nat.cast_sub fit, Nat.cast_add, termphase] at ej
        linear_combination ej
      rw [long_second_axis_multiplier h S ub axis, zero_mul, zero_mul]
    let p' := r - p
    let q' := j - p
    have p0 : 0 < p' := by dsimp [p']; omega
    have pq : p' < q' := by dsimp [p', q', j]; omega
    have qw : q' < w := by
      have high := W.2.2.2.2
      dsimp [q']
      omega
    have db := Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne b)) S.dvd
    have step := S.step
    have near : p' < b ∨ w - q' < b := by
      rcases coloutside with left | right
      · left
        dsimp [p', r]
        omega
      · right
        dsimp [q', j, r]
        omega
    have high : c < q' - p' := by dsimp [q', p', j]; omega
    have eq := long_kernel_near_domEntry h S growth I W.1 W.2.2.1 p0 pq qw near high
    rw [show p + p' = r by dsimp [p']; have := W.2.2.2.1; omega,
      show p + q' = j by dsimp [q']; have := W.2.2.2.1; dsimp [j] at *; omega] at eq
    rw [eq]
  · rw [domEntry_root h.left h.span_left (fun p w W => has ⟨p, w, W⟩)]

/-- The positive-grade second family on an actual long derivative board reads the
measured multiplier and the ambient canonical moving entry. -/
theorem long_grid_positive_board_second {D' : Diagram} (h : Coequal F G N)
    (S : ShorterLists h 0 b c d Fu) (growth : OffsetGrowth Fu 0 d b)
    (M : Matched (D := D) (D' := D') h.turn a l)
    (pos : IsPositiveItem (wordX F) (wordY F) a (a + l)) (wide : b + c < l)
    {x T t u : ℕ} (Tc : c < T) (t0 : 0 < t) (tb : t ≤ b) (u0 : 0 < u) (ub : u < b)
    (fit : c ≤ x + t) (rowfit : x + t - c < l) (colfit : x + T + b ≤ l)
    (rowpriv : ((x + t - c : ℕ) : ZMod b) ≠ 0)
    (grid : ((x + T : ℕ) : ZMod b) = c) (offaxis : t + u ≠ c)
    (deepest : ∀ p w, IsPositiveItem (wordX D) (wordY D) p (p + w) →
      p + w < span D → b + c < w →
      ¬ (p < x + t - c ∧ x + t - c < p + w ∧ p < x + T ∧ x + T < p + w)) :
    let al := long_item_alignment h S growth M.left pos wide
    let child := long_domain_lists h S M al.2.2.1 al.2.1 al.2.2.2.1 al.2.2.2.2
    let B := M.coequal.turn.turn.board (0 + c) child.reach
    (B.arm u (l - (x + T)) + B.arm u (l - t)) *
      B.ent ((x + t - c : ℕ) : ℤ) (((x + T : ℕ) : ℤ) + t - c + u) =
    -(Fu u ((x : ZMod b) + T - c + u) + Fu u (((t : ZMod b) - c) + u)) *
      domEntry (b + c) F h.left (a + (x + t - c)) (a + ((x + t - c) + T + u)) := by
  obtain ⟨_, lc, bl, ν, μ⟩ := long_item_alignment h S growth M.left pos wide
  let child := long_domain_lists h S M bl lc ν μ
  let B := M.coequal.turn.turn.board (0 + c) child.reach
  have lists := (natural_domains M.coequal.turn child).1
  have close := lists.arm_close u ub (x + T) (by omega) colfit (by omega) (by omega)
  have shifted := lists.arm_close u ub t t0 (by omega) (by simpa using offaxis) (by omega)
  have factor : B.arm u (l - (x + T)) + B.arm u (l - t) =
      -(Fu u ((x : ZMod b) + T - c + u) + Fu u (((t : ZMod b) - c) + u)) := by
    rw [close, shifted]
    simp only [Nat.cast_add, zero_add, neg_add]
  have transfer := long_grid_positive_second M.coequal.turn child growth Tc t0 tb ub fit
    rowpriv grid deepest
  have move := long_cross_domEntry_right h.left M.left pos wide
    (p := x + t - c) (q := (x + t - c) + T + u) (by omega) rowfit
  rw [move] at transfer
  have board : B.ent ((x + t - c : ℕ) : ℤ) (((x + T : ℕ) : ℤ) + t - c + u) =
      ent (cM M.left.connected M.left.span_eq) (x + t - c) (l - ((x + t - c) + T + u)) := by
    have e : (((x + T : ℕ) : ℤ) + t - c + u) = (((x + t - c) + T + u : ℕ) : ℤ) := by
      omega
    rw [e, show (x + t - c) + T + u = (x + t - c) + (T + u) by omega, lists.ent]
    by_cases inside : (x + t - c) + (T + u) ≤ l
    · rw [entryAt_eq M.left.connected M.left.span_eq inside]
    · have zero : ent (cM M.left.connected M.left.span_eq) (x + t - c)
          (l - ((x + t - c) + T + u)) = 0 := by
        rw [show l - ((x + t - c) + T + u) = 0 by omega]
        exact ent_cM_col_zero M.left.connected M.left.span_eq _
      rw [entryAt, ite_eq_right inside]
      simpa only [Nat.add_assoc] using zero.symm
  change (B.arm u (l - (x + T)) + B.arm u (l - t)) *
    B.ent ((x + t - c : ℕ) : ℤ) (((x + T : ℕ) : ℤ) + t - c + u) = _
  rw [factor, board]
  linear_combination -transfer

/-- At an admitted positive-grade direction, the actual paired second family vanishes
using the previously compared higher reach. The two board entries keep their respective
physical rows; the canonical comparison is only made after transferring both entries. -/
theorem long_grid_positive_pair_second
    {D₁ E₁ D₂ E₂ : Diagram} {a₁ l₁ a₂ l₂ x₁ x₂ T t u : ℕ}
    (h : Coequal F G N) (S : ShorterLists h 0 b c d Fu)
    (growth : OffsetGrowth Fu 0 d b)
    (M₁ : Matched (D := D₁) (D' := E₁) h.turn a₁ l₁)
    (M₂ : Matched (D := D₂) (D' := E₂) h.turn a₂ l₂)
    (pos₁ : IsPositiveItem (wordX F) (wordY F) a₁ (a₁ + l₁))
    (pos₂ : IsPositiveItem (wordX F) (wordY F) a₂ (a₂ + l₂))
    (wide₁ : b + c < l₁) (wide₂ : b + c < l₂)
    (Tc : c < T) (t0 : 0 < t) (tb : t ≤ b) (u0 : 0 < u) (ub : u < b)
    (fit₁ : c ≤ x₁ + t) (fit₂ : c ≤ x₂ + t)
    (row₁ : x₁ + t - c < l₁) (row₂ : x₂ + t - c < l₂)
    (col₁ : x₁ + T + b ≤ l₁) (col₂ : x₂ + T + b ≤ l₂) (offaxis : t + u ≠ c)
    (wy₁ : InWindow N b T (a₁ + x₁)) (wy₂ : InWindow N b T (a₂ + x₂))
    (same : ((a₁ + x₁ : ℕ) : ZMod b) = ((a₂ + x₂ : ℕ) : ZMod b))
    (grid : ((a₁ + x₁ + T : ℕ) : ZMod b) = c)
    (rowpriv : ((a₁ + x₁ + t - c : ℕ) : ZMod d) ≠ 0)
    (deep₁ : ∀ p w, IsPositiveItem (wordX D₁) (wordY D₁) p (p + w) →
      p + w < span D₁ → b + c < w →
      ¬ (p < x₁ + t - c ∧ x₁ + t - c < p + w ∧ p < x₁ + T ∧ x₁ + T < p + w))
    (deep₂ : ∀ p w, IsPositiveItem (wordX D₂) (wordY D₂) p (p + w) →
      p + w < span D₂ → b + c < w →
      ¬ (p < x₂ + t - c ∧ x₂ + t - c < p + w ∧ p < x₂ + T ∧ x₂ + T < p + w))
    (higher : PrivCompared S.dvd N c
      (fun U z => domEntry (b + c) F h.left z (z + U)) (T + u)) :
    let al₁ := long_item_alignment h S growth M₁.left pos₁ wide₁
    let al₂ := long_item_alignment h S growth M₂.left pos₂ wide₂
    let child₁ := long_domain_lists h S M₁ al₁.2.2.1 al₁.2.1 al₁.2.2.2.1 al₁.2.2.2.2
    let child₂ := long_domain_lists h S M₂ al₂.2.2.1 al₂.2.1 al₂.2.2.2.1 al₂.2.2.2.2
    let B₁ := M₁.coequal.turn.turn.board (0 + c) child₁.reach
    let B₂ := M₂.coequal.turn.turn.board (0 + c) child₂.reach
    (B₁.arm u (l₁ - (x₁ + T)) + B₁.arm u (l₁ - t)) *
      B₁.ent ((x₁ + t - c : ℕ) : ℤ) (((x₁ + T : ℕ) : ℤ) + t - c + u) -
    (B₂.arm u (l₂ - (x₂ + T)) + B₂.arm u (l₂ - t)) *
      B₂.ent ((x₂ + t - c : ℕ) : ℤ) (((x₂ + T : ℕ) : ℤ) + t - c + u) = 0 := by
  have coord₁ := long_cross_coordinates h S growth M₁.left pos₁ wide₁ (T := T) fit₁
  have coord₂ := long_cross_coordinates h S growth M₂.left pos₂ wide₂ (T := T) fit₂
  have localSame : (x₁ : ZMod b) = x₂ := coord₁.1.symm.trans (same.trans coord₂.1)
  have g₁ : ((x₁ + T : ℕ) : ZMod b) = c := by rwa [coord₁.2.2.2.2] at grid
  have g₂ : ((x₂ + T : ℕ) : ZMod b) = c := by
    simp only [Nat.cast_add] at g₁ ⊢
    rwa [← localSame]
  have fit₁' : c ≤ a₁ + x₁ + t := by omega
  have fit₂' : c ≤ a₂ + x₂ + t := by omega
  have rows : ((a₁ + x₁ + t - c : ℕ) : ZMod b) =
      ((a₂ + x₂ + t - c : ℕ) : ZMod b) := by
    rw [Nat.cast_sub fit₁', Nat.cast_sub fit₂']
    simp only [Nat.cast_add] at same ⊢
    rw [same]
  have rowsD := congrArg (ZMod.castHom S.dvd (ZMod d)) rows
  simp only [map_natCast] at rowsD
  have rowpriv₂ : ((a₂ + x₂ + t - c : ℕ) : ZMod d) ≠ 0 := by rwa [← rowsD]
  have local₁ : ((x₁ + t - c : ℕ) : ZMod b) ≠ 0 := by
    intro zero
    apply rowpriv
    have e := congrArg (ZMod.castHom S.dvd (ZMod d)) coord₁.2.2.2.1
    simp only [map_natCast] at e
    rw [e]
    exact (ZMod.natCast_eq_zero_iff _ _).2
      (S.dvd.trans ((ZMod.natCast_eq_zero_iff _ _).1 zero))
  have local₂ : ((x₂ + t - c : ℕ) : ZMod b) ≠ 0 := by
    intro zero
    apply rowpriv₂
    have e := congrArg (ZMod.castHom S.dvd (ZMod d)) coord₂.2.2.2.1
    simp only [map_natCast] at e
    rw [e]
    exact (ZMod.natCast_eq_zero_iff _ _).2
      (S.dvd.trans ((ZMod.natCast_eq_zero_iff _ _).1 zero))
  have match₁ := long_grid_positive_board_second h S growth M₁ pos₁ wide₁ Tc t0 tb u0 ub fit₁
    row₁ col₁ local₁ g₁ offaxis deep₁
  have match₂ := long_grid_positive_board_second h S growth M₂ pos₂ wide₂ Tc t0 tb u0 ub fit₂
    row₂ col₂ local₂ g₂ offaxis deep₂
  have loc₁ : a₁ + (x₁ + t - c) = a₁ + x₁ + t - c := by omega
  have loc₂ : a₂ + (x₂ + t - c) = a₂ + x₂ + t - c := by omega
  have end₁ : a₁ + (x₁ + t - c + T + u) = a₁ + x₁ + t - c + (T + u) := by omega
  have end₂ : a₂ + (x₂ + t - c + T + u) = a₂ + x₂ + t - c + (T + u) := by omega
  rw [loc₁, end₁] at match₁
  rw [loc₂, end₂, ← localSame] at match₂
  have rowb : ((a₁ + x₁ + t - c : ℕ) : ZMod b) ≠ 0 := by
    intro zero
    apply rowpriv
    exact (ZMod.natCast_eq_zero_iff _ _).2
      (S.dvd.trans ((ZMod.natCast_eq_zero_iff _ _).1 zero))
  have higherEq := higher _ _
    (by have := wy₁.1; have := wy₁.2; omega)
    (by have := wy₂.1; have := wy₂.2; omega) rows rowb (Or.inl rowpriv)
  dsimp only at match₁ match₂ higherEq ⊢
  rw [match₁, match₂, higherEq, sub_self]

/-- One full positive-grade paired moving contribution in the lost class cancels over the
complete active direction fiber. The first family is canceled by permutation of lifts;
the second is canceled by the previously established higher-reach comparison. -/
theorem long_grid_lost_paired_mean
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
      c ≤ x₁ + longGridDirection c r ∧
      b ≤ x₁ + longGridDirection c r - c + c ∧
      x₁ + longGridDirection c r - c + c < l₁)
    (fits₂ : ∀ r : ZMod b, ZMod.castHom S.dvd (ZMod d) r = q →
      c ≤ x₂ + longGridDirection c r ∧
      b ≤ x₂ + longGridDirection c r - c + c ∧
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
      (((B₁.arm u (x₁ + longGridDirection c r - c) +
           B₁.arm u (l₁ - longGridDirection c r)) * B₁.ent ((x₁ : ℤ) - u) (x₁ + T : ℕ) -
        (B₂.arm u (x₂ + longGridDirection c r - c) +
           B₂.arm u (l₂ - longGridDirection c r)) * B₂.ent ((x₂ : ℤ) - u) (x₂ + T : ℕ)) -
       ((B₁.arm u (l₁ - (x₁ + T)) + B₁.arm u (l₁ - longGridDirection c r)) *
          B₁.ent ((x₁ + longGridDirection c r - c : ℕ) : ℤ)
            (((x₁ + T : ℕ) : ℤ) + longGridDirection c r - c + u) -
        (B₂.arm u (l₂ - (x₂ + T)) + B₂.arm u (l₂ - longGridDirection c r)) *
          B₂.ent ((x₂ + longGridDirection c r - c : ℕ) : ℤ)
            (((x₂ + T : ℕ) : ℤ) + longGridDirection c r - c + u))) = 0 := by
  classical
  have first := long_grid_lost_first_mean h S growth M₁ M₂ pos₁ pos₂ wide₁ wide₂ u0 ub
    same lost q active grid (by omega) (by omega) fits₁ fits₂
  let R : Finset (ZMod b) := Finset.univ.filter (fun r => ZMod.castHom S.dvd (ZMod d) r = q)
  have fiber : ∀ r, r ∈ R ↔ ZMod.castHom S.dvd (ZMod d) r = q := fun r => by
    simp only [R, Finset.mem_filter, Finset.mem_univ, true_and]
  have target : (u : ZMod d) = ZMod.castHom S.dvd (ZMod d) ((a₁ + x₁ : ℕ) : ZMod b) := by
    rw [map_natCast]
    exact lost.symm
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
  have second : ∀ r ∈ R, let t := longGridDirection c r
      (B₁.arm u (l₁ - (x₁ + T)) + B₁.arm u (l₁ - t)) *
        B₁.ent ((x₁ + t - c : ℕ) : ℤ) (((x₁ + T : ℕ) : ℤ) + t - c + u) -
      (B₂.arm u (l₂ - (x₂ + T)) + B₂.arm u (l₂ - t)) *
        B₂.ent ((x₂ + t - c : ℕ) : ℤ) (((x₂ + T : ℕ) : ℤ) + t - c + u) = 0 := by
    intro r hr
    have fr := (fiber r).1 hr
    obtain ⟨f₁, -, h₁⟩ := fits₁ r fr
    obtain ⟨f₂, -, h₂⟩ := fits₂ r fr
    have dir := long_grid_direction (b := b) S.width r
    have off := long_grid_lost_offaxis h S ((a₁ + x₁ : ℕ) : ZMod b) r q target fr
      (by simpa only [map_natCast] using active)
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
    exact long_grid_positive_pair_second h S growth M₁ M₂ pos₁ pos₂ wide₁ wide₂
      Tc dir.1 dir.2.1 u0 ub f₁ f₂ (by omega) (by omega) col₁ col₂ off
      wy₁ wy₂ same grid rp (deep₁ r fr) (deep₂ r fr) higher
  dsimp only at first ⊢
  rw [Finset.sum_sub_distrib]
  have zero : (∑ r ∈ R,
      ((B₁.arm u (l₁ - (x₁ + T)) + B₁.arm u (l₁ - longGridDirection c r)) *
        B₁.ent ((x₁ + longGridDirection c r - c : ℕ) : ℤ)
          (((x₁ + T : ℕ) : ℤ) + longGridDirection c r - c + u) -
       (B₂.arm u (l₂ - (x₂ + T)) + B₂.arm u (l₂ - longGridDirection c r)) *
        B₂.ent ((x₂ + longGridDirection c r - c : ℕ) : ℤ)
          (((x₂ + T : ℕ) : ℤ) + longGridDirection c r - c + u))) = 0 :=
    Finset.sum_eq_zero second
  change (∑ r ∈ R, _) - (∑ r ∈ R, _) = 0
  rw [first, zero, sub_self]

/-- Above the fixed direction the two fixed arms in `eq:padded-arms` are actual padded
zeros, leaving exactly the two moving families. -/
private theorem long_grid_arms_above_fixed (B : Board HField) {x : ℤ} {T t I J u : ℕ}
    (above : t < T + u) :
    B.arms x T t I J u =
      (B.arm u I + B.arm u (B.l - t)) * B.ent (x - u) J -
      (B.arm u (B.l - J) + B.arm u (B.l - t)) *
        B.ent I ((J : ℤ) + t - B.e + u) := by
  have openzero : B.ent ((t : ℤ) - T - u) t = 0 := by
    unfold Board.ent cint
    exact ite_eq_right (by omega)
  have closezero : B.ent ((B.l : ℤ) - t) ((B.l : ℤ) - t + T + u) = 0 := by
    unfold Board.ent cint
    exact ite_eq_right (by omega)
  simp only [Board.arms, openzero, closezero, mul_zero, add_zero, sub_zero]

/-- For a high reach `T≥b`, the full paired ordered-arm contribution of every positive
lost-class grade has zero mean over the actual complete fiber. No fixed-arm equality or
pointwise equality of first-arm entries is assumed. -/
theorem long_grid_lost_ordered_mean
    {D₁ E₁ D₂ E₂ : Diagram} {a₁ l₁ a₂ l₂ x₁ x₂ T u : ℕ}
    (h : Coequal F G N) (S : ShorterLists h 0 b c d Fu)
    (growth : OffsetGrowth Fu 0 d b)
    (M₁ : Matched (D := D₁) (D' := E₁) h.turn a₁ l₁)
    (M₂ : Matched (D := D₂) (D' := E₂) h.turn a₂ l₂)
    (pos₁ : IsPositiveItem (wordX F) (wordY F) a₁ (a₁ + l₁))
    (pos₂ : IsPositiveItem (wordX F) (wordY F) a₂ (a₂ + l₂))
    (wide₁ : b + c < l₁) (wide₂ : b + c < l₂)
    (Tc : c < T) (Tb : b ≤ T) (u0 : 0 < u) (ub : u < b)
    (wy₁ : InWindow N b T (a₁ + x₁)) (wy₂ : InWindow N b T (a₂ + x₂))
    (same : ((a₁ + x₁ : ℕ) : ZMod b) = ((a₂ + x₂ : ℕ) : ZMod b))
    (lost : ((a₁ + x₁ : ℕ) : ZMod d) = u) (q : ZMod d)
    (active : q ≠ -((a₁ + x₁ : ℕ) : ZMod d))
    (grid : ((a₁ + x₁ + T : ℕ) : ZMod b) = c)
    (col₁ : x₁ + T + b ≤ l₁) (col₂ : x₂ + T + b ≤ l₂)
    (fits₁ : ∀ r : ZMod b, ZMod.castHom S.dvd (ZMod d) r = q →
      c ≤ x₁ + longGridDirection c r ∧
      b ≤ x₁ + longGridDirection c r - c + c ∧
      x₁ + longGridDirection c r - c + c < l₁)
    (fits₂ : ∀ r : ZMod b, ZMod.castHom S.dvd (ZMod d) r = q →
      c ≤ x₂ + longGridDirection c r ∧
      b ≤ x₂ + longGridDirection c r - c + c ∧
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
  have moving := long_grid_lost_paired_mean h S growth M₁ M₂ pos₁ pos₂ wide₁ wide₂
    Tc u0 ub wy₁ wy₂ same lost q active grid col₁ col₂ fits₁ fits₂ deep₁ deep₂ higher
  dsimp only at moving ⊢
  refine (Finset.sum_congr rfl fun r _ => ?_).trans moving
  have dir := long_grid_direction (b := b) S.width r
  rw [long_grid_arms_above_fixed _ (by omega : longGridDirection c r < T + u),
    long_grid_arms_above_fixed _ (by omega : longGridDirection c r < T + u)]
  simp only [Coequal.board, Nat.zero_add]
  ring

/-- The whole sum of positive lost-class ordered arms vanishes, grade by grade, on the
same actual pair of derivative boards. -/
theorem long_grid_all_lost_ordered_mean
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
    (fits₁ : ∀ r : ZMod b, ZMod.castHom S.dvd (ZMod d) r = q →
      c ≤ x₁ + longGridDirection c r ∧
      b ≤ x₁ + longGridDirection c r - c + c ∧
      x₁ + longGridDirection c r - c + c < l₁)
    (fits₂ : ∀ r : ZMod b, ZMod.castHom S.dvd (ZMod d) r = q →
      c ≤ x₂ + longGridDirection c r ∧
      b ≤ x₂ + longGridDirection c r - c + c ∧
      x₂ + longGridDirection c r - c + c < l₂)
    (deep₁ : ∀ r : ZMod b, ZMod.castHom S.dvd (ZMod d) r = q → ∀ p w,
      IsPositiveItem (wordX D₁) (wordY D₁) p (p + w) → p + w < span D₁ → b + c < w →
      ¬ (p < x₁ + longGridDirection c r - c ∧ x₁ + longGridDirection c r - c < p + w ∧
        p < x₁ + T ∧ x₁ + T < p + w))
    (deep₂ : ∀ r : ZMod b, ZMod.castHom S.dvd (ZMod d) r = q → ∀ p w,
      IsPositiveItem (wordX D₂) (wordY D₂) p (p + w) → p + w < span D₂ → b + c < w →
      ¬ (p < x₂ + longGridDirection c r - c ∧ x₂ + longGridDirection c r - c < p + w ∧
        p < x₂ + T ∧ x₂ + T < p + w))
    (higher : ∀ u, 0 < u → u < b → ((a₁ + x₁ : ℕ) : ZMod d) = u →
      PrivCompared S.dvd N c (fun U z => domEntry (b + c) F h.left z (z + U)) (T + u)) :
    let al₁ := long_item_alignment h S growth M₁.left pos₁ wide₁
    let al₂ := long_item_alignment h S growth M₂.left pos₂ wide₂
    let child₁ := long_domain_lists h S M₁ al₁.2.2.1 al₁.2.1 al₁.2.2.2.1 al₁.2.2.2.2
    let child₂ := long_domain_lists h S M₂ al₂.2.2.1 al₂.2.1 al₂.2.2.2.1 al₂.2.2.2.2
    let B₁ := M₁.coequal.turn.turn.board (0 + c) child₁.reach
    let B₂ := M₂.coequal.turn.turn.board (0 + c) child₂.reach
    let U := (Finset.range b).filter (fun u : ℕ => 0 < u ∧ ((a₁ + x₁ : ℕ) : ZMod d) = u)
    let R := Finset.univ.filter (fun r : ZMod b => ZMod.castHom S.dvd (ZMod d) r = q)
    ∑ u ∈ U, ∑ r ∈ R,
      (B₁.arms x₁ T (longGridDirection c r) (x₁ + longGridDirection c r - c) (x₁ + T) u -
       B₂.arms x₂ T (longGridDirection c r) (x₂ + longGridDirection c r - c) (x₂ + T) u) = 0 := by
  classical
  dsimp only
  refine Finset.sum_eq_zero fun u hu => ?_
  have udata := Finset.mem_filter.mp hu
  exact long_grid_lost_ordered_mean h S growth M₁ M₂ pos₁ pos₂ wide₁ wide₂ Tc Tb
    udata.2.1 (Finset.mem_range.mp udata.1) wy₁ wy₂ same udata.2.2 q active grid col₁ col₂
    fits₁ fits₂ deep₁ deep₂ (higher u udata.2.1 (Finset.mem_range.mp udata.1) udata.2.2)

/-- All positive grades in the lost class cancel over the same complete direction fiber
on the actual paired derivative boards. -/
theorem long_grid_all_lost_first_mean
    {D₁ E₁ D₂ E₂ : Diagram} {a₁ l₁ a₂ l₂ x₁ x₂ T : ℕ}
    (h : Coequal F G N) (S : ShorterLists h 0 b c d Fu)
    (growth : OffsetGrowth Fu 0 d b)
    (M₁ : Matched (D := D₁) (D' := E₁) h.turn a₁ l₁)
    (M₂ : Matched (D := D₂) (D' := E₂) h.turn a₂ l₂)
    (pos₁ : IsPositiveItem (wordX F) (wordY F) a₁ (a₁ + l₁))
    (pos₂ : IsPositiveItem (wordX F) (wordY F) a₂ (a₂ + l₂))
    (wide₁ : b + c < l₁) (wide₂ : b + c < l₂)
    (same : ((a₁ + x₁ : ℕ) : ZMod b) = ((a₂ + x₂ : ℕ) : ZMod b))
    (q : ZMod d) (active : q ≠ -((a₁ + x₁ : ℕ) : ZMod d))
    (grid : ((a₁ + x₁ + T : ℕ) : ZMod b) = c)
    (col₁ : x₁ + T ≤ l₁) (col₂ : x₂ + T ≤ l₂)
    (fits₁ : ∀ r : ZMod b, ZMod.castHom S.dvd (ZMod d) r = q →
      c ≤ x₁ + longGridDirection c r ∧ b ≤ x₁ + longGridDirection c r - c + c ∧
      x₁ + longGridDirection c r - c + c < l₁)
    (fits₂ : ∀ r : ZMod b, ZMod.castHom S.dvd (ZMod d) r = q →
      c ≤ x₂ + longGridDirection c r ∧ b ≤ x₂ + longGridDirection c r - c + c ∧
      x₂ + longGridDirection c r - c + c < l₂) :
    let al₁ := long_item_alignment h S growth M₁.left pos₁ wide₁
    let al₂ := long_item_alignment h S growth M₂.left pos₂ wide₂
    let child₁ := long_domain_lists h S M₁ al₁.2.2.1 al₁.2.1 al₁.2.2.2.1 al₁.2.2.2.2
    let child₂ := long_domain_lists h S M₂ al₂.2.2.1 al₂.2.1 al₂.2.2.2.1 al₂.2.2.2.2
    let B₁ := M₁.coequal.turn.turn.board (0 + c) child₁.reach
    let B₂ := M₂.coequal.turn.turn.board (0 + c) child₂.reach
    let U := (Finset.range b).filter (fun u : ℕ => 0 < u ∧ ((a₁ + x₁ : ℕ) : ZMod d) = u)
    let R := Finset.univ.filter (fun r : ZMod b => ZMod.castHom S.dvd (ZMod d) r = q)
    ∑ u ∈ U, ∑ r ∈ R,
      ((B₁.arm u (x₁ + longGridDirection c r - c) +
          B₁.arm u (l₁ - longGridDirection c r)) * B₁.ent ((x₁ : ℤ) - u) (x₁ + T : ℕ) -
       (B₂.arm u (x₂ + longGridDirection c r - c) +
          B₂.arm u (l₂ - longGridDirection c r)) * B₂.ent ((x₂ : ℤ) - u) (x₂ + T : ℕ)) = 0 := by
  classical
  dsimp only
  refine Finset.sum_eq_zero fun u hu => ?_
  have udata := Finset.mem_filter.mp hu
  exact long_grid_lost_first_mean h S growth M₁ M₂ pos₁ pos₂ wide₁ wide₂
    udata.2.1 (Finset.mem_range.mp udata.1) same udata.2.2 q active grid col₁ col₂ fits₁ fits₂

end SkewExistenceAyb.Offsets
