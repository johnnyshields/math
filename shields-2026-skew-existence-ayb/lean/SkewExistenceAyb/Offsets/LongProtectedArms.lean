/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Offsets.LongMovingArms

/-!
# Protected moving arms in long domains

The two clipping alternatives in `eq:shifted-upper` retain the actual differentiated column
or row. A wide child meeting an arm but not containing both derivative sites meets it within
one period of the relevant end; exact boundary landings are handled by their multipliers.
-/

namespace SkewExistenceAyb.Offsets

open SkewExistenceAyb.Columns SkewExistenceAyb.FullDiagonal SkewExistenceAyb.Placements
  SkewGluing SkewRestorationClock.Words

variable {F G D : Diagram} {N b c d a w : ℕ} [NeZero b] [NeZero d]
  {Fu : ℕ → ZMod b → HField}

/-- The first moving arm retains its actual column `x+T`. If a wide child contains the arm
but not both differentiated sites, it meets the child's opening lip or its closing lip. At
an exact opening the first multiplier is zero. -/
theorem long_protected_first_lip (h : Coequal F G N) (S : ShorterLists h 0 b c d Fu)
    (growth : OffsetGrowth Fu 0 d b) (I : ItemOf F a w D)
    (pos : IsPositiveItem (wordX F) (wordY F) a (a + w)) (wide : b + c < w)
    {x T t u : ℕ} (Tbig : c < T) (t0 : 0 < t) (tb : t ≤ b)
    (ux : u ≤ x) (shiftfit : c ≤ x + t)
    (col : a < x + T ∧ x + T < a + w) (arm : a ≤ x - u)
    (priv : ((x + t - c : ℕ) : ZMod b) ≠ 0)
    (deepest : ¬ (a < x + t - c ∧ x + t - c < a + w)) :
    (x + t - c < a ∧ x - u - a < c ∧
      (x - u = a → Fu u ((x : ZMod b) + ((t : ZMod b) - c)) -
        Fu u (((t : ZMod b) - c) + u) = 0)) ∨
    (a + w ≤ x + t - c ∧ 0 < a + w - (x + T) ∧ a + w - (x + T) < b) := by
  have aligned := (long_item_alignment h S growth I pos wide).1
  have noaxis : x + t - c ≠ a := by
    intro eq
    exact priv (by rw [eq, (ZMod.natCast_eq_zero_iff _ _).2 aligned])
  by_cases left : x + t - c < a
  · refine Or.inl ⟨left, by omega, ?_⟩
    intro boundary
    have axis : (x : ZMod b) = u := by
      have eq : x = a + u := by omega
      rw [eq, Nat.cast_add, (ZMod.natCast_eq_zero_iff _ _).2 aligned, zero_add]
    exact long_first_axis_multiplier axis
  · exact Or.inr ⟨by omega, by omega, by omega⟩

/-- The second moving arm retains its actual differentiated row. If a wide child contains
that arm but not both derivative sites, the row lies in its opening lip or the moving end
lies in its closing lip. At the exact closing the measured reflection kills the multiplier. -/
theorem long_protected_second_lip (h : Coequal F G N) (S : ShorterLists h 0 b c d Fu)
    (growth : OffsetGrowth Fu 0 d b) (I : ItemOf F a w D)
    (pos : IsPositiveItem (wordX F) (wordY F) a (a + w)) (wide : b + c < w)
    {x T t u : ℕ} (Tbig : c < T) (t0 : 0 < t) (tb : t ≤ b) (ub : u < b)
    (shiftfit : c ≤ x + t)
    (row : a ≤ x + t - c ∧ x + t - c < a + w)
    (arm : (x + t - c) + T + u ≤ a + w)
    (priv : ((x + t - c : ℕ) : ZMod b) ≠ 0)
    (colpriv : ((x + T : ℕ) : ZMod b) ≠ c)
    (deepest : ¬ (a < x + T ∧ x + T < a + w)) :
    (x + T ≤ a ∧ 0 < x + t - c - a ∧ x + t - c - a < b) ∨
    (a + w < x + T ∧ a + w - ((x + t - c) + T + u) < c ∧
      ((x + t - c) + T + u = a + w →
        Fu u ((x : ZMod b) + T - c + u) + Fu u (((t : ZMod b) - c) + u) = 0)) := by
  obtain ⟨aligned, phase, -, -, -⟩ := long_item_alignment h S growth I pos wide
  have noaxis : x + t - c ≠ a := by
    intro eq
    exact priv (by rw [eq, (ZMod.natCast_eq_zero_iff _ _).2 aligned])
  have last : ((a + w : ℕ) : ZMod b) = c := by
    rw [Nat.cast_add, (ZMod.natCast_eq_zero_iff _ _).2 aligned, zero_add, phase]
  have noclose : x + T ≠ a + w := by
    intro eq
    exact colpriv (by rw [eq, last])
  by_cases left : x + T ≤ a
  · exact Or.inl ⟨left, by omega, by omega⟩
  · refine Or.inr ⟨by omega, by omega, ?_⟩
    intro boundary
    have axis : (x : ZMod b) + T + ((t : ZMod b) - c) + u = c := by
      have eq := congrArg (Nat.cast : ℕ → ZMod b) boundary
      rw [Nat.cast_add, Nat.cast_add, Nat.cast_sub shiftfit, Nat.cast_add, last] at eq
      linear_combination eq
    exact long_second_axis_multiplier h S ub axis

/-- A first-arm clip is transported without changing its protected column. At the exact
opening the multiplier vanishes; otherwise the near-end transfer is applied to the actual
strict interval in the child. -/
theorem long_protected_first_transfer (h : Coequal F G N) (S : ShorterLists h 0 b c d Fu)
    (growth : OffsetGrowth Fu 0 d b) (I : ItemOf F a w D)
    (pos : IsPositiveItem (wordX F) (wordY F) a (a + w)) (wide : b + c < w)
    {x T t u : ℕ} (Tbig : c < T) (t0 : 0 < t) (tb : t ≤ b)
    (ux : u ≤ x) (shiftfit : c ≤ x + t)
    (col : a < x + T ∧ x + T < a + w) (arm : a ≤ x - u)
    (priv : ((x + t - c : ℕ) : ZMod b) ≠ 0)
    (deepest : ¬ (a < x + t - c ∧ x + t - c < a + w)) :
    (Fu u ((x : ZMod b) + ((t : ZMod b) - c)) - Fu u (((t : ZMod b) - c) + u)) *
        ent (cM h.left h.span_left) (x - u) (N - (x + T)) =
    (Fu u ((x : ZMod b) + ((t : ZMod b) - c)) - Fu u (((t : ZMod b) - c) + u)) *
        domEntry (b + c) F h.left (x - u) (x + T) := by
  have step := S.step
  have db := Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne b)) S.dvd
  have lip := long_protected_first_lip h S growth I pos wide Tbig t0 tb ux shiftfit
    col arm priv deepest
  by_cases boundary : x - u = a
  · have aligned := (long_item_alignment h S growth I pos wide).1
    have axis : (x : ZMod b) = u := by
      have eq : x = a + u := by omega
      rw [eq, Nat.cast_add, (ZMod.natCast_eq_zero_iff _ _).2 aligned, zero_add]
    rw [long_first_axis_multiplier axis, zero_mul, zero_mul]
  let p := x - u - a
  let q := x + T - a
  have p0 : 0 < p := by dsimp [p]; omega
  have pq : p < q := by dsimp [p, q]; omega
  have qw : q < w := by dsimp [q]; omega
  have near : p < b ∨ w - q < b := by
    rcases lip with ⟨-, opening, -⟩ | ⟨-, -, closing⟩
    · left
      dsimp [p]
      omega
    · right
      dsimp [q]
      omega
  have high : c < q - p := by dsimp [p, q]; omega
  have transfer := long_kernel_near_domEntry h S growth I pos wide p0 pq qw near high
  rw [show a + p = x - u by dsimp [p]; omega,
    show a + q = x + T by dsimp [q]; omega] at transfer
  rw [transfer]

/-- A second-arm clip is transported without changing its protected row. A landing on the
actual terminal is killed by the reflected measured multiplier, rather than replacing the
terminal entry by a zero. -/
theorem long_protected_second_transfer (h : Coequal F G N) (S : ShorterLists h 0 b c d Fu)
    (growth : OffsetGrowth Fu 0 d b) (I : ItemOf F a w D)
    (pos : IsPositiveItem (wordX F) (wordY F) a (a + w)) (wide : b + c < w)
    {x T t u : ℕ} (Tbig : c < T) (t0 : 0 < t) (tb : t ≤ b) (ub : u < b)
    (shiftfit : c ≤ x + t)
    (row : a ≤ x + t - c ∧ x + t - c < a + w)
    (arm : (x + t - c) + T + u ≤ a + w)
    (priv : ((x + t - c : ℕ) : ZMod b) ≠ 0)
    (colpriv : ((x + T : ℕ) : ZMod b) ≠ c)
    (deepest : ¬ (a < x + T ∧ x + T < a + w)) :
    (Fu u ((x : ZMod b) + T - c + u) + Fu u (((t : ZMod b) - c) + u)) *
        ent (cM h.left h.span_left) (x + t - c) (N - ((x + t - c) + T + u)) =
    (Fu u ((x : ZMod b) + T - c + u) + Fu u (((t : ZMod b) - c) + u)) *
        domEntry (b + c) F h.left (x + t - c) ((x + t - c) + T + u) := by
  have step := S.step
  have db := Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne b)) S.dvd
  have lip := long_protected_second_lip h S growth I pos wide Tbig t0 tb ub shiftfit
    row arm priv colpriv deepest
  by_cases boundary : (x + t - c) + T + u = a + w
  · obtain ⟨aligned, phase, -, -, -⟩ := long_item_alignment h S growth I pos wide
    have last : ((a + w : ℕ) : ZMod b) = c := by
      rw [Nat.cast_add, (ZMod.natCast_eq_zero_iff _ _).2 aligned, zero_add, phase]
    have axis : (x : ZMod b) + T + ((t : ZMod b) - c) + u = c := by
      have eq := congrArg (Nat.cast : ℕ → ZMod b) boundary
      rw [Nat.cast_add, Nat.cast_add, Nat.cast_sub shiftfit, Nat.cast_add, last] at eq
      linear_combination eq
    rw [long_second_axis_multiplier h S ub axis, zero_mul, zero_mul]
  let p := x + t - c - a
  let q := (x + t - c) + T + u - a
  have aligned := (long_item_alignment h S growth I pos wide).1
  have noaxis : x + t - c ≠ a := by
    intro eq
    exact priv (by rw [eq, (ZMod.natCast_eq_zero_iff _ _).2 aligned])
  have p0 : 0 < p := by dsimp [p]; omega
  have pq : p < q := by dsimp [p, q]; omega
  have qw : q < w := by dsimp [q]; omega
  have near : p < b ∨ w - q < b := by
    rcases lip with ⟨-, -, opening⟩ | ⟨-, closing, -⟩
    · exact Or.inl opening
    · right
      dsimp [q]
      omega
  have high : c < q - p := by dsimp [p, q]; omega
  have transfer := long_kernel_near_domEntry h S growth I pos wide p0 pq qw near high
  rw [show a + p = x + t - c by dsimp [p]; omega,
    show a + q = (x + t - c) + T + u by dsimp [q]; omega] at transfer
  rw [transfer]

/-- The first weighted arm of a high test is the canonical arm in the same derivative
domain. The column is the literal `x+T`: if a wider child covers it, that very column is
strictly inside the child and the clipped-lip transfer applies. -/
theorem long_protected_first (h : Coequal F G N) (S : ShorterLists h 0 b c d Fu)
    (growth : OffsetGrowth Fu 0 d b) {x T t u : ℕ}
    (Tbig : c < T) (t0 : 0 < t) (tb : t ≤ b) (ux : u ≤ x)
    (shiftfit : c ≤ x + t)
    (priv : ((x + t - c : ℕ) : ZMod b) ≠ 0)
    (colpriv : ((x + T : ℕ) : ZMod b) ≠ c)
    (deepest : ∀ a w, IsPositiveItem (wordX F) (wordY F) a (a + w) →
      a + w < span F → b + c < w →
      ¬ (a < x + t - c ∧ x + t - c < a + w ∧ a < x + T ∧ x + T < a + w)) :
    (Fu u ((x : ZMod b) + ((t : ZMod b) - c)) - Fu u (((t : ZMod b) - c) + u)) *
        ent (cM h.left h.span_left) (x - u) (N - (x + T)) =
    (Fu u ((x : ZMod b) + ((t : ZMod b) - c)) - Fu u (((t : ZMod b) - c) + u)) *
        domEntry (b + c) F h.left (x - u) (x + T) := by
  classical
  by_cases has : ∃ a w, Wide F (b + c) (x - u) (x + T) a w
  · obtain ⟨a, w, W⟩ := has
    let I := itemWord_spec h.left W.1 W.2.1
    have phase := (long_item_alignment h S growth I W.1 W.2.2.1)
    have last : ((a + w : ℕ) : ZMod b) = c := by
      rw [Nat.cast_add, (ZMod.natCast_eq_zero_iff _ _).2 phase.1, zero_add, phase.2.1]
    have noclose : x + T ≠ a + w := by
      intro eq
      exact colpriv (by rw [eq, last])
    have col : a < x + T ∧ x + T < a + w := by
      have lower := W.2.2.2.1
      have upper := W.2.2.2.2
      omega
    have notboth : ¬ (a < x + t - c ∧ x + t - c < a + w) := by
      intro inside
      exact deepest a w W.1 W.2.1 W.2.2.1 ⟨inside.1, inside.2, col.1, col.2⟩
    exact long_protected_first_transfer h S growth I W.1 W.2.2.1 Tbig t0 tb ux shiftfit
      col W.2.2.2.1 priv notboth
  · rw [domEntry_root h.left h.span_left (fun a w W => has ⟨a, w, W⟩)]

/-- The second weighted arm of a high test is the canonical arm in the same derivative
domain. The row `x+t-c` is protected even when the moving endpoint meets a child's terminal. -/
theorem long_protected_second (h : Coequal F G N) (S : ShorterLists h 0 b c d Fu)
    (growth : OffsetGrowth Fu 0 d b) {x T t u : ℕ}
    (Tbig : c < T) (t0 : 0 < t) (tb : t ≤ b) (ub : u < b)
    (shiftfit : c ≤ x + t)
    (priv : ((x + t - c : ℕ) : ZMod b) ≠ 0)
    (colpriv : ((x + T : ℕ) : ZMod b) ≠ c)
    (deepest : ∀ a w, IsPositiveItem (wordX F) (wordY F) a (a + w) →
      a + w < span F → b + c < w →
      ¬ (a < x + t - c ∧ x + t - c < a + w ∧ a < x + T ∧ x + T < a + w)) :
    (Fu u ((x : ZMod b) + T - c + u) + Fu u (((t : ZMod b) - c) + u)) *
        ent (cM h.left h.span_left) (x + t - c) (N - ((x + t - c) + T + u)) =
    (Fu u ((x : ZMod b) + T - c + u) + Fu u (((t : ZMod b) - c) + u)) *
        domEntry (b + c) F h.left (x + t - c) ((x + t - c) + T + u) := by
  classical
  by_cases has : ∃ a w, Wide F (b + c) (x + t - c) ((x + t - c) + T + u) a w
  · obtain ⟨a, w, W⟩ := has
    let I := itemWord_spec h.left W.1 W.2.1
    have aligned := (long_item_alignment h S growth I W.1 W.2.2.1).1
    have noopen : x + t - c ≠ a := by
      intro eq
      exact priv (by rw [eq, (ZMod.natCast_eq_zero_iff _ _).2 aligned])
    have row : a ≤ x + t - c ∧ x + t - c < a + w := by
      have lower := W.2.2.2.1
      have upper := W.2.2.2.2
      omega
    have notboth : ¬ (a < x + T ∧ x + T < a + w) := by
      intro inside
      exact deepest a w W.1 W.2.1 W.2.2.1 ⟨by omega, row.2, inside.1, inside.2⟩
    exact long_protected_second_transfer h S growth I W.1 W.2.2.1 Tbig t0 tb ub shiftfit
      row W.2.2.2.2 priv colpriv notboth
  · rw [domEntry_root h.left h.span_left (fun a w W => has ⟨a, w, W⟩)]

/-- One non-grid summand of `PairIdentAt` for two tests in the same deepest derivative
domain. Both protected columns and both protected rows stay at their original positions.
No comparison at a higher reach is assumed. -/
theorem long_protected_pair_summand (h : Coequal F G N) (S : ShorterLists h 0 b c d Fu)
    (growth : OffsetGrowth Fu 0 d b) {x y T t u : ℕ}
    (Tbig : c < T) (t0 : 0 < t) (tb : t ≤ b) (ub : u < b)
    (ux : u ≤ x) (uy : u ≤ y) (fitx : c ≤ x + t) (fity : c ≤ y + t)
    (same : (x : ZMod b) = y)
    (privx : ((x + t - c : ℕ) : ZMod b) ≠ 0)
    (colx : ((x + T : ℕ) : ZMod b) ≠ c)
    (deepx : ∀ a w, IsPositiveItem (wordX F) (wordY F) a (a + w) →
      a + w < span F → b + c < w →
      ¬ (a < x + t - c ∧ x + t - c < a + w ∧ a < x + T ∧ x + T < a + w))
    (deepy : ∀ a w, IsPositiveItem (wordX F) (wordY F) a (a + w) →
      a + w < span F → b + c < w →
      ¬ (a < y + t - c ∧ y + t - c < a + w ∧ a < y + T ∧ y + T < a + w)) :
    let A := Fu u ((x : ZMod b) + ((t : ZMod b) - c)) - Fu u (((t : ZMod b) - c) + u)
    let B := Fu u ((x : ZMod b) + T - c + u) + Fu u (((t : ZMod b) - c) + u)
    A * (ent (cM h.left h.span_left) (x - u) (N - (x + T)) -
      ent (cM h.left h.span_left) (y - u) (N - (y + T))) +
    B * (ent (cM h.left h.span_left) (x + t - c) (N - ((x + t - c) + T + u)) -
      ent (cM h.left h.span_left) (y + t - c) (N - ((y + t - c) + T + u))) =
    A * (domEntry (b + c) F h.left (x - u) (x + T) -
      domEntry (b + c) F h.left (y - u) (y + T)) +
    B * (domEntry (b + c) F h.left (x + t - c) ((x + t - c) + T + u) -
      domEntry (b + c) F h.left (y + t - c) ((y + t - c) + T + u)) := by
  have privy : ((y + t - c : ℕ) : ZMod b) ≠ 0 := by
    intro bad
    apply privx
    rw [Nat.cast_sub fity, Nat.cast_add] at bad
    rw [Nat.cast_sub fitx, Nat.cast_add, same]
    exact bad
  have coly : ((y + T : ℕ) : ZMod b) ≠ c := by
    intro bad
    apply colx
    simp only [Nat.cast_add] at bad ⊢
    rwa [same]
  have e₁ := long_protected_first h S growth Tbig t0 tb ux fitx privx colx deepx
  have e₂ := long_protected_first h S growth Tbig t0 tb uy fity privy coly deepy
  have e₃ := long_protected_second h S growth Tbig t0 tb ub fitx privx colx deepx
  have e₄ := long_protected_second h S growth Tbig t0 tb ub fity privy coly deepy
  rw [← same] at e₂ e₄
  dsimp only
  linear_combination e₁ - e₂ + e₃ - e₄

/-- The complete measured-grade moving sum for a pair in one deepest derivative domain.
This is the non-grid branch of the moving sum in `PairIdentAt`; it keeps the same two
placements in every term, including the zeroth grade. -/
theorem long_protected_pair_sum (h : Coequal F G N) (S : ShorterLists h 0 b c d Fu)
    (growth : OffsetGrowth Fu 0 d b) {x y T t : ℕ}
    (Tbig : c < T) (t0 : 0 < t) (tb : t ≤ b)
    (bx : b ≤ x) (by' : b ≤ y) (fitx : c ≤ x + t) (fity : c ≤ y + t)
    (same : (x : ZMod b) = y)
    (privx : ((x + t - c : ℕ) : ZMod b) ≠ 0)
    (colx : ((x + T : ℕ) : ZMod b) ≠ c)
    (deepx : ∀ a w, IsPositiveItem (wordX F) (wordY F) a (a + w) →
      a + w < span F → b + c < w →
      ¬ (a < x + t - c ∧ x + t - c < a + w ∧ a < x + T ∧ x + T < a + w))
    (deepy : ∀ a w, IsPositiveItem (wordX F) (wordY F) a (a + w) →
      a + w < span F → b + c < w →
      ¬ (a < y + t - c ∧ y + t - c < a + w ∧ a < y + T ∧ y + T < a + w)) :
    let A := fun u => Fu u ((x : ZMod b) + ((t : ZMod b) - c)) -
      Fu u (((t : ZMod b) - c) + u)
    let B := fun u => Fu u ((x : ZMod b) + T - c + u) +
      Fu u (((t : ZMod b) - c) + u)
    let P := fun z u => ent (cM h.left h.span_left) (z - u) (N - (z + T))
    let Q := fun z u => ent (cM h.left h.span_left) (z + t - c)
      (N - ((z + t - c) + T + u))
    let C := fun z u => domEntry (b + c) F h.left (z - u) (z + T)
    let D := fun z u => domEntry (b + c) F h.left (z + t - c)
      ((z + t - c) + T + u)
    (∑ u ∈ Finset.range b, (A u * (P x u - P y u) + B u * (Q x u - Q y u))) =
      ∑ u ∈ Finset.range b, (A u * (C x u - C y u) + B u * (D x u - D y u)) := by
  dsimp only
  refine Finset.sum_congr rfl fun u hu => ?_
  have ub := Finset.mem_range.mp hu
  exact long_protected_pair_summand h S growth Tbig t0 tb ub (by omega) (by omega)
    fitx fity same privx colx deepx deepy

end SkewExistenceAyb.Offsets
