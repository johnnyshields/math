/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Offsets.LongTestDomains
import SkewExistenceAyb.Offsets.LongGridColumnWrap

/-!
# Domain-invariant mixed-fiber arms

A change of the deepest derivative domain does not change a protected physical endpoint.
Each arm is read in its own actual domain and then compared in the root canonical array.
-/

namespace SkewExistenceAyb.Offsets

open SkewExistenceAyb.Columns SkewExistenceAyb.FullDiagonal SkewExistenceAyb.Placements
  SkewGluing SkewRestorationClock.Words Finset

variable {F G : Diagram} {N b c d : ℕ} [NeZero b] [NeZero d]
  {Fu : ℕ → ZMod b → HField}

omit [NeZero b] [NeZero d] in
/-- A strict local interval is the same canonical interval on the root word. -/
theorem LongTestDomain.shifted_inside {h : Coequal F G N} {a l : ℕ} {D D' : Diagram}
    (H : LongTestDomain h b c d Fu a l D D') {p q : ℕ} (pq : p < q) (ql : q ≤ l) :
    shifted (b + c) h a p q = domEntry (b + c) D H.pair.left p q := by
  have := H.fit
  unfold shifted
  rw [ite_eq_left (by omega), show ((a : ℤ) + p).toNat = a + p by omega,
    show ((a : ℤ) + q).toNat = a + q by omega]
  exact H.inside p q pq ql

omit [NeZero b] [NeZero d] in
/-- A local interval extending across the opening is zero on the root, not a new child. -/
theorem LongTestDomain.shifted_left {h : Coequal F G N} {a l : ℕ} {D D' : Diagram}
    (H : LongTestDomain h b c d Fu a l D D') {p q : ℤ}
    (p0 : p < 0) (q0 : 0 < q) (pq : p < q) : shifted (b + c) h a p q = 0 := by
  unfold shifted
  split_ifs with fit
  · exact H.cross _ _ (by omega) (by omega) (Or.inl ⟨by omega, by omega⟩)
  · rfl

omit [NeZero b] [NeZero d] in
/-- A local interval extending across the closing is zero on the root, while an entry
at the closing itself is deliberately not covered by this crossing statement. -/
theorem LongTestDomain.shifted_right {h : Coequal F G N} {a l : ℕ} {D D' : Diagram}
    (H : LongTestDomain h b c d Fu a l D D') {p q : ℤ}
    (pl : p < l) (lq : (l : ℤ) < q) (pq : p < q) : shifted (b + c) h a p q = 0 := by
  unfold shifted
  split_ifs with fit
  · have := H.fit
    exact H.cross _ _ (by omega) (by omega) (Or.inr ⟨by omega, by omega⟩)
  · rfl

omit [NeZero b] [NeZero d] in
/-- A positive local row arm is the inherited measured profile whenever its actual input
and output are fitted. This requires no `b`-wide margin inside the selected domain. -/
theorem LongTestDomain.arm_open_fitted {h : Coequal F G N} {a l : ℕ} {D D' : Diagram}
    (H : LongTestDomain h b c d Fu a l D D') {i u : ℕ}
    (u0 : 0 < u) (ub : u < b) (i0 : 0 < i) (il : i ≤ l)
    (input : u ≤ i + c) (output : i + c < l + u) :
    (H.pair.turn.board (0 + c) H.lists.reach).arm u i = Fu u i := by
  change armF (ent H.pair.turn.xM) l (0 + c) u i = _
  rw [armF, ite_eq_left (by omega)]
  exact H.lists.lists u ub i i0 (by omega) (by omega) (by omega) il

/-- A positive local closing arm is the reflected measured profile whenever its actual
partner is fitted. A grid contact is not assigned a value at an unfitted partner. -/
theorem LongTestDomain.arm_close_fitted {h : Coequal F G N} {a l : ℕ} {D D' : Diagram}
    (H : LongTestDomain h b c d Fu a l D D') {j u : ℕ}
    (u0 : 0 < u) (ub : u < b) (j0 : 0 < j) (jl : j < l)
    (input : u ≤ l - j + c) (output : c < j + u) :
    (H.pair.turn.board (0 + c) H.lists.reach).arm u (l - j) =
      -Fu u ((j : ZMod b) - c + u) := by
  have value := H.arm_open_fitted u0 ub (i := l - j) (by omega) (by omega) input (by omega)
  have phase := (long_item_measurements H.pair H.lists).1
  have arg : ((l - j : ℕ) : ZMod b) = (u : ZMod b) - (0 : ℕ) - ((j : ZMod b) - c + u) := by
    rw [Nat.cast_sub (by omega), phase]
    push_cast
    ring
  rw [value, arg, H.lists.reflect u ub]


/-- A true grid column strictly inside a measured domain has a full `b` of room to its
terminal. This is divisibility of the actual two positions, not a relocated surrogate. -/
theorem LongTestDomain.grid_column_margin {h : Coequal F G N} {a l : ℕ} {D D' : Diagram}
    (H : LongTestDomain h b c d Fu a l D D') {J : ℕ}
    (Jl : J < l) (grid : (J : ZMod b) = c) : J + b ≤ l := by
  have phase := (long_item_measurements H.pair H.lists).1
  have div : b ∣ l - J := by
    apply (ZMod.natCast_eq_zero_iff _ _).1
    rw [Nat.cast_sub Jl.le, phase, grid, sub_self]
  have lower := Nat.le_of_dvd (by omega : 0 < l - J) div
  omega

omit [NeZero d] in
/-- At a positive grade a true nonzero grid column has a fitted positive output
coordinate; no extra `c<J+u` placement premise is needed. -/
theorem LongTestDomain.grid_column_output {h : Coequal F G N} {a l : ℕ} {D D' : Diagram}
    (H : LongTestDomain h b c d Fu a l D D') {J u : ℕ}
    (u0 : 0 < u) (grid : (J : ZMod b) = c) : c < J + u := by
  have b0 := Nat.pos_of_ne_zero (NeZero.ne b)
  have db := Nat.le_of_dvd b0 H.lists.dvd
  have step := H.lists.step
  have cb : c < b := by omega
  by_contra! bad
  have jb : J < b := by omega
  have e := congrArg ZMod.val grid
  rw [ZMod.val_natCast_of_lt jb, ZMod.val_natCast_of_lt cb] at e
  omega

/-- Both actual moving terms of a positive grade equal the displayed profile-weighted
terms when their real local partners are fitted. At `t+u=c` the two moving entries
coincide, so the unmeasured `K` arm cancels jointly rather than being assigned a value. -/
theorem LongTestDomain.measured_moving {h : Coequal F G N} {a l : ℕ} {D D' : Diagram}
    (H : LongTestDomain h b c d Fu a l D D')
    {z : ℤ} {I J T t u : ℕ} (_Tc : c < T) (t0 : 0 < t) (tb : t ≤ b)
    (u0 : 0 < u) (ub : u < b)
    (I0 : 0 < I) (Il : I < l) (J0 : 0 < J) (Jl : J < l)
    (ei : (I : ℤ) = z + t - c) (_ej : (J : ℤ) = z + T)
    (grid : (J : ZMod b) = c)
    (rowIn : u ≤ I + c) (rowOut : I + c < l + u)
    (colIn : u ≤ l - J + c) (colOut : c < J + u) :
    let B := H.pair.turn.board (0 + c) H.lists.reach
    (B.arm u I + B.arm u (l - t)) * B.ent (z - u) J -
      (B.arm u (l - J) + B.arm u (l - t)) * B.ent I ((J : ℤ) + t - c + u) =
    (Fu u (I : ZMod b) - Fu u ((t : ZMod b) - c + u)) * B.ent (z - u) J +
      (Fu u ((J : ZMod b) - c + u) + Fu u ((t : ZMod b) - c + u)) *
        B.ent I ((J : ℤ) + t - c + u) := by
  let B := H.pair.turn.board (0 + c) H.lists.reach
  have start := H.arm_open_fitted u0 ub I0 Il.le rowIn rowOut
  have ending := H.arm_close_fitted u0 ub J0 Jl colIn colOut
  change (B.arm u I + B.arm u (l - t)) * B.ent (z - u) J -
      (B.arm u (l - J) + B.arm u (l - t)) * B.ent I ((J : ℤ) + t - c + u) =
    (Fu u (I : ZMod b) - Fu u ((t : ZMod b) - c + u)) * B.ent (z - u) J +
      (Fu u ((J : ZMod b) - c + u) + Fu u ((t : ZMod b) - c + u)) *
        B.ent I ((J : ℤ) + t - c + u)
  rw [start, ending]
  by_cases axis : t + u = c
  · have joint : B.ent I ((J : ℤ) + t - c + u) = B.ent (z - u) J := by
      congr 1 <;> omega
    have targ : (t : ZMod b) - c + u = 0 := by
      have e := congrArg (Nat.cast : ℕ → ZMod b) axis
      push_cast at e
      linear_combination e
    have jarg : (J : ZMod b) - c + u = u := by rw [grid]; ring
    have reflected : Fu u (u : ZMod b) = -Fu u 0 := by
      simpa using H.lists.reflect u ub (0 : ZMod b)
    rw [joint, targ, jarg, reflected]
    ring
  · have lists := (natural_domains H.pair H.lists).1
    have shifted := lists.arm_close u ub t t0 (by have := H.room; omega)
      (by simpa only [Nat.zero_add] using axis) (by omega)
    rw [shifted]
    simp only [Nat.zero_add]
    ring

/-- The physical positive-grade moving identity needs no local fit premise. A strict
grid column has an actual `b`-margin, and when the row input is before the domain the
first moving entry is a genuine padded zero. -/
theorem LongTestDomain.measured_moving_all {h : Coequal F G N} {a l : ℕ} {D D' : Diagram}
    (H : LongTestDomain h b c d Fu a l D D')
    {z : ℤ} {I J T t u : ℕ} (Tc : c < T) (t0 : 0 < t) (tb : t ≤ b)
    (u0 : 0 < u) (ub : u < b)
    (I0 : 0 < I) (Il : I < l) (J0 : 0 < J) (Jl : J < l)
    (ei : (I : ℤ) = z + t - c) (ej : (J : ℤ) = z + T)
    (grid : (J : ZMod b) = c) :
    let B := H.pair.turn.board (0 + c) H.lists.reach
    (B.arm u I + B.arm u (l - t)) * B.ent (z - u) J -
      (B.arm u (l - J) + B.arm u (l - t)) * B.ent I ((J : ℤ) + t - c + u) =
    (Fu u (I : ZMod b) - Fu u ((t : ZMod b) - c + u)) * B.ent (z - u) J +
      (Fu u ((J : ZMod b) - c + u) + Fu u ((t : ZMod b) - c + u)) *
        B.ent I ((J : ℤ) + t - c + u) := by
  let B := H.pair.turn.board (0 + c) H.lists.reach
  have margin := H.grid_column_margin Jl grid
  have rowOut : I + c < l + u := by omega
  have colIn : u ≤ l - J + c := by omega
  have colOut := H.grid_column_output u0 grid
  by_cases rowIn : u ≤ I + c
  · exact H.measured_moving Tc t0 tb u0 ub I0 Il J0 Jl ei ej grid rowIn rowOut colIn colOut
  have outside : I + c < u := by omega
  have zneg : z - u < 0 := by omega
  have lists := (natural_domains H.pair H.lists).1
  have firstzero : B.ent (z - u) J = 0 := by
    have e := lists.neg (z - u) (T + u) zneg
    have stop : z - u + (T + u : ℕ) = J := by push_cast; omega
    rwa [stop] at e
  have endarm := H.arm_close_fitted u0 ub J0 Jl colIn colOut
  have axis : t + u ≠ c := by omega
  have shiftarm := lists.arm_close u ub t t0 (by have := H.room; omega)
    (by simpa only [Nat.zero_add] using axis) (by omega)
  change (B.arm u I + B.arm u (l - t)) * B.ent (z - u) J -
      (B.arm u (l - J) + B.arm u (l - t)) * B.ent I ((J : ℤ) + t - c + u) =
    (Fu u (I : ZMod b) - Fu u ((t : ZMod b) - c + u)) * B.ent (z - u) J +
      (Fu u ((J : ZMod b) - c + u) + Fu u ((t : ZMod b) - c + u)) *
        B.ent I ((J : ℤ) + t - c + u)
  rw [firstzero, endarm, shiftarm]
  simp only [mul_zero, zero_add]
  ring

omit [NeZero d] in
/-- The leading row arm is measured at a private strict row when its actual output fits;
no artificial `b`-margin at the row is required. -/
theorem LongTestDomain.leading_open {h : Coequal F G N} {a l : ℕ} {D D' : Diagram}
    (H : LongTestDomain h b c d Fu a l D D') {I : ℕ}
    (I0 : 0 < I) (Il : I ≤ l) (output : I + c < l) (rowpriv : (I : ZMod b) ≠ 0) :
    (H.pair.turn.board (0 + c) H.lists.reach).arm 0 I = Fu 0 I := by
  change armF (ent H.pair.turn.xM) l (0 + c) 0 I = _
  rw [armF, ite_eq_left (by omega)]
  exact H.lists.lists 0 (Nat.pos_of_ne_zero (NeZero.ne b)) I I0 (by omega) (by omega)
    (fun _ div => rowpriv ((ZMod.natCast_eq_zero_iff _ _).2 div)) Il

/-- For a fitted grid test the leading row output is strictly inside the real derivative
domain. The full `b`-margin is derived from the two physical grid phases. -/
theorem LongTestDomain.leading_row_fits {h : Coequal F G N} {a l : ℕ} {D D' : Diagram}
    (H : LongTestDomain h b c d Fu a l D D')
    {z : ℤ} {I J T t : ℕ} (Tc : c < T) (tb : t ≤ b) (Jl : J < l)
    (ei : (I : ℤ) = z + t - c) (ej : (J : ℤ) = z + T)
    (grid : (J : ZMod b) = c) : I + c < l := by
  have margin := H.grid_column_margin Jl grid
  omega

/-- The two actual leading first-family arms read their measured profiles at a private
row and nonexceptional fixed direction. Their input/output fit follows from the actual
grid-column margin. -/
theorem LongTestDomain.leading_coefficient {h : Coequal F G N} {a l : ℕ} {D D' : Diagram}
    (H : LongTestDomain h b c d Fu a l D D')
    {z : ℤ} {I J T t : ℕ} (Tc : c < T) (t0 : 0 < t) (tb : t ≤ b)
    (I0 : 0 < I) (Il : I < l) (Jl : J < l)
    (ei : (I : ℤ) = z + t - c) (ej : (J : ℤ) = z + T)
    (rowpriv : (I : ZMod b) ≠ 0) (grid : (J : ZMod b) = c)
    (tphase : (t : ZMod b) ≠ c) :
    let B := H.pair.turn.board (0 + c) H.lists.reach
    B.arm 0 I + B.arm 0 (l - t) = Fu 0 (I : ZMod b) - Fu 0 ((t : ZMod b) - c) := by
  let B := H.pair.turn.board (0 + c) H.lists.reach
  have output := H.leading_row_fits Tc tb Jl ei ej grid
  have open_ := H.leading_open I0 Il.le output rowpriv
  have lists := (natural_domains H.pair H.lists).1
  have neq : t + 0 ≠ 0 + c := by
    intro eq
    apply tphase
    congr 1
    omega
  have close := lists.arm_close 0 (Nat.pos_of_ne_zero (NeZero.ne b)) t t0
    (by have := H.room; omega) neq (fun _ => tphase)
  change B.arm 0 I + B.arm 0 (l - t) = _
  rw [open_, close]
  simp only [Nat.zero_add, Nat.cast_zero, add_zero, sub_eq_add_neg]

/-- The first moving family, weighted by its measured multiplier, is invariant under
changing the actual strict derivative domain. The protected closing `J` is not moved.
A longer-child terminal at `J` is kept as a separate physical case. -/
theorem LongTestDomain.first_weighted {h : Coequal F G N} {a l : ℕ} {D D' : Diagram}
    (H : LongTestDomain h b c d Fu a l D D') (growth : OffsetGrowth Fu 0 d b)
    {z : ℤ} {I J T t u : ℕ} (Tc : c < T) (t0 : 0 < t) (tb : t ≤ b)
    (I0 : 0 < I) (_Il : I < l) (J0 : 0 < J) (Jl : J < l)
    (ei : (I : ℤ) = z + t - c) (ej : (J : ℤ) = z + T)
    (rowpriv : (I : ZMod b) ≠ 0)
    (nonterminal : ∀ p w, IsPositiveItem (wordX D) (wordY D) p (p + w) →
      p + w < span D → b + c < w → J ≠ p + w)
    (small : Smallest D (b + c) l I J) :
    let B := H.pair.turn.board (0 + c) H.lists.reach
    (Fu u (I : ZMod b) - Fu u ((t : ZMod b) - c + u)) * B.ent (z - u) J =
    (Fu u (I : ZMod b) - Fu u ((t : ZMod b) - c + u)) *
      shifted (b + c) h a (z - u) J := by
  let B := H.pair.turn.board (0 + c) H.lists.reach
  have lists := (natural_domains H.pair H.lists).1
  change (Fu u (I : ZMod b) - Fu u ((t : ZMod b) - c + u)) * B.ent (z - u) J = _
  by_cases neg : z - u < 0
  · have zero := lists.neg (z - u) (T + u) neg
    have stop : z - u + (T + u : ℕ) = J := by push_cast; omega
    rw [stop] at zero
    rw [zero, H.shifted_left neg (by exact_mod_cast J0) (by omega), mul_zero]
  have nonneg : 0 ≤ z := by omega
  let x := z.toNat
  have xz : (x : ℤ) = z := Int.toNat_of_nonneg nonneg
  have ux : u ≤ x := by omega
  have fit : c ≤ x + t := by omega
  have Ieq : I = x + t - c := by omega
  have Jeq : J = x + T := by omega
  have rp : ((x + t - c : ℕ) : ZMod b) ≠ 0 := by rwa [← Ieq]
  have nt : ∀ p w, IsPositiveItem (wordX D) (wordY D) p (p + w) →
      p + w < span D → b + c < w → x + T ≠ p + w := by
    intro p w pos proper wide
    rw [← Jeq]
    exact nonterminal p w pos proper wide
  have deep : ∀ p w, IsPositiveItem (wordX D) (wordY D) p (p + w) →
      p + w < span D → b + c < w →
      ¬ (p < x + t - c ∧ x + t - c < p + w ∧ p < x + T ∧ x + T < p + w) := by
    simpa only [← Ieq, ← Jeq] using H.deepest small
  have localEq := long_nonterminal_first H.pair H.lists growth Tc t0 tb ux fit rp nt deep
  have board : B.ent (z - u) J =
      ent (cM H.pair.left H.pair.span_left) (x - u) (l - (x + T)) := by
    have e := lists.ent (T + u) (x - u)
    have p : ((x - u : ℕ) : ℤ) = z - u := by omega
    have q : x - u + (T + u) = J := by omega
    rw [p, q, entryAt_eq H.pair.left H.pair.span_left (by omega),
      show x - u + (T + u) = x + T by omega] at e
    exact e
  have moved : shifted (b + c) h a (z - u) J =
      domEntry (b + c) D H.pair.left (x - u) (x + T) := by
    have e := H.shifted_inside (p := x - u) (q := x + T) (by omega) (by omega)
    have p : ((x - u : ℕ) : ℤ) = z - u := by omega
    have q : (((x + T : ℕ) : ℤ)) = J := by omega
    rwa [p, q] at e
  have profile : (I : ZMod b) = (x : ZMod b) + t - c := by
    rw [Ieq, Nat.cast_sub fit, Nat.cast_add]
  rw [board, moved, profile]
  have e : (x : ZMod b) + t - c = x + ((t : ZMod b) - c) := by ring
  rw [e]
  exact localEq

/-- The second moving family, weighted by its measured multiplier, reads the same
canonical interval in any selected strict derivative domain. The private row `I` is
retained; a clipped closing uses its actual root crossing. -/
theorem LongTestDomain.second_weighted {h : Coequal F G N} {a l : ℕ} {D D' : Diagram}
    (H : LongTestDomain h b c d Fu a l D D') (growth : OffsetGrowth Fu 0 d b)
    {z : ℤ} {I J T t u : ℕ} (Tc : c < T) (t0 : 0 < t) (tb : t ≤ b) (ub : u < b)
    (I0 : 0 < I) (Il : I < l) (_J0 : 0 < J) (_Jl : J < l)
    (ei : (I : ℤ) = z + t - c) (ej : (J : ℤ) = z + T)
    (rowpriv : (I : ZMod b) ≠ 0) (grid : (J : ZMod b) = c)
    (small : Smallest D (b + c) l I J) :
    let B := H.pair.turn.board (0 + c) H.lists.reach
    (Fu u ((J : ZMod b) - c + u) + Fu u ((t : ZMod b) - c + u)) *
        B.ent I ((J : ℤ) + t - c + u) =
    (Fu u ((J : ZMod b) - c + u) + Fu u ((t : ZMod b) - c + u)) *
        shifted (b + c) h a I ((J : ℤ) + t - c + u) := by
  let B := H.pair.turn.board (0 + c) H.lists.reach
  let q := I + T + u
  have qeq : ((J : ℤ) + t - c + u) = (q : ℤ) := by dsimp [q]; omega
  have Iq : I < q := by dsimp [q]; omega
  have lists := (natural_domains H.pair H.lists).1
  change (Fu u ((J : ZMod b) - c + u) + Fu u ((t : ZMod b) - c + u)) *
      B.ent I ((J : ℤ) + t - c + u) = _
  rw [qeq]
  by_cases ql : q ≤ l
  · have board : B.ent I (q : ℤ) = ent (cM H.pair.left H.pair.span_left) I (l - q) := by
      have e := lists.ent (T + u) I
      have qe : I + (T + u) = q := by dsimp [q]; omega
      rw [qe, entryAt_eq H.pair.left H.pair.span_left (by omega), qe] at e
      exact e
    have moved : shifted (b + c) h a I q = domEntry (b + c) D H.pair.left I q :=
      H.shifted_inside Iq ql
    rw [show ((I : ℕ) : ℤ) = I by rfl, board, moved]
    by_cases zneg : z < 0
    · have db := Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne b)) H.lists.dvd
      have step := H.lists.step
      have ib : I < b := by omega
      have e := long_near_domEntry H.pair H.lists growth (x := I) (j := q) (Or.inl ib)
      rw [e]
    · have nonneg : 0 ≤ z := by omega
      let x := z.toNat
      have xz : (x : ℤ) = z := Int.toNat_of_nonneg nonneg
      have fit : c ≤ x + t := by omega
      have Ieq : I = x + t - c := by omega
      have Jeq : J = x + T := by omega
      have rp : ((x + t - c : ℕ) : ZMod b) ≠ 0 := by rwa [← Ieq]
      have gd : ((x + T : ℕ) : ZMod b) = c := by rwa [← Jeq]
      have deep : ∀ p w, IsPositiveItem (wordX D) (wordY D) p (p + w) →
          p + w < span D → b + c < w →
          ¬ (p < x + t - c ∧ x + t - c < p + w ∧ p < x + T ∧ x + T < p + w) := by
        simpa only [← Ieq, ← Jeq] using H.deepest small
      have localEq := long_grid_positive_second H.pair H.lists growth Tc t0 tb ub fit rp gd deep
      rw [← Ieq] at localEq
      have coeff : (J : ZMod b) = (x : ZMod b) + T := by rw [Jeq, Nat.cast_add]
      rw [coeff]
      exact localEq
  · have boardzero : B.ent I (q : ℤ) = 0 := by
      have e := lists.ent (T + u) I
      have qe : I + (T + u) = q := by dsimp [q]; omega
      rw [qe, entryAt, ite_eq_right (by omega)] at e
      exact e
    have shiftedzero : shifted (b + c) h a I (q : ℤ) = 0 :=
      H.shifted_right (by exact_mod_cast Il) (by omega) (by omega)
    rw [boardzero, shiftedzero, mul_zero]

/-- A physical second-arm interval has the same root coordinates in every selected
domain, even when its moving end passes that domain's true terminal. -/
theorem LongTestDomain.second_global {h : Coequal F G N} {a l : ℕ} {D D' : Diagram}
    (H : LongTestDomain h b c d Fu a l D D') (growth : OffsetGrowth Fu 0 d b)
    {z : ℤ} {X I J T t u : ℕ} (Tc : c < T) (t0 : 0 < t) (tb : t ≤ b) (ub : u < b)
    (I0 : 0 < I) (Il : I < l) (J0 : 0 < J) (Jl : J < l)
    (ei : (I : ℤ) = z + t - c) (ej : (J : ℤ) = z + T)
    (placement : (a : ℤ) + z = X) (fit : c ≤ X + t)
    (rowpriv : (I : ZMod b) ≠ 0) (grid : (J : ZMod b) = c)
    (small : Smallest D (b + c) l I J) :
    let B := H.pair.turn.board (0 + c) H.lists.reach
    (Fu u ((J : ZMod b) - c + u) + Fu u ((t : ZMod b) - c + u)) *
      B.ent I ((J : ℤ) + t - c + u) =
    (Fu u ((J : ZMod b) - c + u) + Fu u ((t : ZMod b) - c + u)) *
      domEntry (b + c) F h.left (X + t - c) (X + t - c + T + u) := by
  have eq := H.second_weighted growth (u := u) Tc t0 tb ub I0 Il J0 Jl ei ej rowpriv grid small
  let p := X + t - c
  let q := p + T + u
  have placeI : (a : ℤ) + I = p := by dsimp [p]; omega
  have placeJ : (a : ℤ) + ((J : ℤ) + t - c + u) = q := by dsimp [q, p]; omega
  have global : shifted (b + c) h a I ((J : ℤ) + t - c + u) =
      domEntry (b + c) F h.left p q := by
    unfold shifted
    by_cases fits : q ≤ N
    · rw [placeI, placeJ, ite_eq_left (by omega), Int.toNat_natCast, Int.toNat_natCast]
    · have pd : p ≤ N := by have := H.fit; omega
      have outside : domEntry (b + c) F h.left p q = 0 := by
        rw [domEntry_root h.left h.span_left (fun r w W => by
          have := h.span_left ▸ W.2.1
          have := W.2.2.2.2
          omega), Nat.sub_eq_zero_of_le (by omega)]
        exact ent_cM_col_zero h.left h.span_left _
      rw [outside, ite_eq_right (by rw [placeJ]; omega)]
  dsimp only at eq ⊢
  rw [global] at eq
  exact eq

/-- The actual unweighted leading second entry at a grid column has one canonical
reading when the selected local start is nonnegative and the direction is off the
exceptional phase. A clipped terminal is handled by its true crossing. -/
theorem LongTestDomain.leading_second_global {h : Coequal F G N} {a l : ℕ}
    {D D' : Diagram} (H : LongTestDomain h b c d Fu a l D D')
    (growth : OffsetGrowth Fu 0 d b) {z : ℤ} {X I J T t : ℕ}
    (Tc : c < T) (t0 : 0 < t) (tb : t ≤ b) (zn : 0 ≤ z)
    (I0 : 0 < I) (Il : I < l) (_J0 : 0 < J) (_Jl : J < l)
    (ei : (I : ℤ) = z + t - c) (ej : (J : ℤ) = z + T)
    (placement : (a : ℤ) + z = X) (fitX : c ≤ X + t)
    (rowpriv : (I : ZMod b) ≠ 0) (grid : (J : ZMod b) = c)
    (tphase : (t : ZMod b) ≠ c) (small : Smallest D (b + c) l I J) :
    let B := H.pair.turn.board (0 + c) H.lists.reach
    B.ent I ((J : ℤ) + t - c) =
      domEntry (b + c) F h.left (X + t - c) (X + t - c + T) := by
  let B := H.pair.turn.board (0 + c) H.lists.reach
  let x := z.toNat
  have xz : (x : ℤ) = z := Int.toNat_of_nonneg zn
  have fit : c ≤ x + t := by omega
  have Ieq : I = x + t - c := by omega
  have Jeq : J = x + T := by omega
  have rp : ((x + t - c : ℕ) : ZMod b) ≠ 0 := by rwa [← Ieq]
  have gd : ((x + T : ℕ) : ZMod b) = c := by rwa [← Jeq]
  have deep : ∀ p w, IsPositiveItem (wordX D) (wordY D) p (p + w) →
      p + w < span D → b + c < w →
      ¬ (p < x + t - c ∧ x + t - c < p + w ∧ p < x + T ∧ x + T < p + w) := by
    simpa only [← Ieq, ← Jeq] using H.deepest small
  have localEq := long_grid_moving_entry H.pair H.lists growth Tc t0 tb fit rp gd tphase deep
  rw [← Ieq] at localEq
  let q := I + T
  have qeq : ((J : ℤ) + t - c) = (q : ℤ) := by dsimp [q]; omega
  have lists := (natural_domains H.pair H.lists).1
  have shiftedEq : B.ent I ((J : ℤ) + t - c) =
      shifted (b + c) h a I ((J : ℤ) + t - c) := by
    rw [qeq]
    by_cases ql : q ≤ l
    · have board : B.ent I (q : ℤ) = ent (cM H.pair.left H.pair.span_left) I (l - q) := by
        have e := lists.ent T I
        rw [show I + T = q by rfl, entryAt_eq H.pair.left H.pair.span_left (by omega)] at e
        exact e
      rw [board, H.shifted_inside (by dsimp [q]; omega) ql]
      exact localEq
    · have boardzero : B.ent I (q : ℤ) = 0 := by
        have e := lists.ent T I
        rw [show I + T = q by rfl, entryAt, ite_eq_right (by dsimp [q] at *; omega)] at e
        exact e
      rw [boardzero, H.shifted_right (by exact_mod_cast Il) (by omega) (by dsimp [q]; omega)]
  let p := X + t - c
  let Q := p + T
  have placeI : (a : ℤ) + I = p := by dsimp [p]; omega
  have placeJ : (a : ℤ) + ((J : ℤ) + t - c) = Q := by dsimp [Q, p]; omega
  have global : shifted (b + c) h a I ((J : ℤ) + t - c) =
      domEntry (b + c) F h.left p Q := by
    unfold shifted
    by_cases fits : Q ≤ N
    · rw [placeI, placeJ, ite_eq_left (by omega), Int.toNat_natCast, Int.toNat_natCast]
    · have outside : domEntry (b + c) F h.left p Q = 0 := by
        rw [domEntry_root h.left h.span_left (fun r w W => by
          have := h.span_left ▸ W.2.1
          have := W.2.2.2.2
          omega), Nat.sub_eq_zero_of_le (by omega)]
        exact ent_cM_col_zero h.left h.span_left _
      rw [outside, ite_eq_right (by rw [placeJ]; omega)]
  change B.ent I ((J : ℤ) + t - c) = _
  exact shiftedEq.trans global

/-- At a fitted physical placement the retained first arm reads one root canonical
interval, irrespective of which actual deepest domain was selected for this direction. -/
theorem LongTestDomain.first_global {h : Coequal F G N} {a l : ℕ} {D D' : Diagram}
    (H : LongTestDomain h b c d Fu a l D D') (growth : OffsetGrowth Fu 0 d b)
    {z : ℤ} {X I J T t u : ℕ} (Tc : c < T) (t0 : 0 < t) (tb : t ≤ b)
    (I0 : 0 < I) (Il : I < l) (J0 : 0 < J) (Jl : J < l)
    (ei : (I : ℤ) = z + t - c) (ej : (J : ℤ) = z + T)
    (placement : (a : ℤ) + z = X) (Xu : u ≤ X) (Xend : X + T ≤ N)
    (rowpriv : (I : ZMod b) ≠ 0)
    (nonterminal : ∀ p w, IsPositiveItem (wordX D) (wordY D) p (p + w) →
      p + w < span D → b + c < w → J ≠ p + w)
    (small : Smallest D (b + c) l I J) :
    let B := H.pair.turn.board (0 + c) H.lists.reach
    (Fu u (I : ZMod b) - Fu u ((t : ZMod b) - c + u)) * B.ent (z - u) J =
    (Fu u (I : ZMod b) - Fu u ((t : ZMod b) - c + u)) *
      domEntry (b + c) F h.left (X - u) (X + T) := by
  have eq := H.first_weighted growth Tc t0 tb I0 Il J0 Jl ei ej rowpriv nonterminal small (u := u)
  have global : shifted (b + c) h a (z - u) J = domEntry (b + c) F h.left (X - u) (X + T) := by
    unfold shifted
    have start : (a : ℤ) + (z - u) = ((X - u : ℕ) : ℤ) := by omega
    have stop : (a : ℤ) + J = ((X + T : ℕ) : ℤ) := by omega
    rw [start, stop, ite_eq_left (by omega), Int.toNat_natCast, Int.toNat_natCast]
  dsimp only at eq ⊢
  rwa [global] at eq

/-- Every high-grade arm vanishes on an actual deepest derivative board, including when
its local start is negative. The high tail is proved per selected domain and therefore
survives arbitrary jumps of the domain along a fiber. -/
theorem LongTestDomain.tail_arms_zero {h : Coequal F G N} {a l : ℕ} {D D' : Diagram}
    (H : LongTestDomain h b c d Fu a l D D') (growth : OffsetGrowth Fu 0 d b)
    {z : ℤ} {I J T t u : ℕ} (Tc : c < T) (t0 : 0 < t) (tb : t ≤ b) (ub : b ≤ u)
    (I0 : 0 < I) (_Il : I < l) (J0 : 0 < J) (Jl : J < l)
    (ei : (I : ℤ) = z + t - c) (ej : (J : ℤ) = z + T)
    (rowpriv : (I : ZMod b) ≠ 0)
    (nonterminal : ∀ p w, IsPositiveItem (wordX D) (wordY D) p (p + w) →
      p + w < span D → b + c < w → J ≠ p + w)
    (small : Smallest D (b + c) l I J) :
    let B := H.pair.turn.board (0 + c) H.lists.reach
    B.arms z T t I J u = 0 := by
  let B := H.pair.turn.board (0 + c) H.lists.reach
  have lists := (natural_domains H.pair H.lists).1
  by_cases neg : z < 0
  · have b0 := Nat.pos_of_ne_zero (NeZero.ne b)
    have db := Nat.le_of_dvd b0 H.lists.dvd
    have step := H.lists.step
    have ib : I < b := by omega
    have big : b + c < T + u := by omega
    have first : B.ent (z - u) J = 0 := by
      have e := lists.neg (z - u) (T + u) (by omega)
      have stop : z - u + (T + u : ℕ) = J := by push_cast; omega
      rwa [stop] at e
    let q := I + T + u
    have stop : ((J : ℤ) + t - c + u) = (q : ℤ) := by dsimp [q]; omega
    have second : B.ent I (q : ℤ) = 0 := by
      have e := lists.ent (T + u) I
      have qe : I + (T + u) = q := by dsimp [q]; omega
      rw [qe] at e
      by_cases fit : I + (T + u) ≤ l
      · have canon := long_canonical_large H.pair.left H.pair.span_left (x := I) (T := T + u) big
        rw [show I + (T + u) = q by dsimp [q]; omega,
          long_near_domEntry H.pair H.lists growth (x := I) (j := q) (Or.inl ib)] at canon
        rw [entryAt_eq H.pair.left H.pair.span_left fit, qe, canon] at e
        exact e
      · rw [entryAt, ite_eq_right fit] at e
        exact e
    have openzero : B.ent ((t : ℤ) - T - u) t = 0 := by
      unfold Board.ent cint
      exact ite_eq_right (by omega)
    have closezero : B.ent ((B.l : ℤ) - t) ((B.l : ℤ) - t + T + u) = 0 := by
      unfold Board.ent cint
      exact ite_eq_right (by omega)
    change B.arms z T t I J u = 0
    unfold Board.arms
    have be : B.e = c := by change 0 + c = c; omega
    rw [be]
    rw [first, stop, second, openzero, closezero]
    ring
  · have zn : 0 ≤ z := by omega
    let x := z.toNat
    have xz : (x : ℤ) = z := Int.toNat_of_nonneg zn
    have fit : c ≤ x + t := by omega
    have Ieq : I = x + t - c := by omega
    have Jeq : J = x + T := by omega
    have rp : ((x + t - c : ℕ) : ZMod b) ≠ 0 := by rwa [← Ieq]
    have nt : ∀ p w, IsPositiveItem (wordX D) (wordY D) p (p + w) →
        p + w < span D → b + c < w → x + T ≠ p + w := by
      intro p w pos proper wide
      rw [← Jeq]
      exact nonterminal p w pos proper wide
    have deep : ∀ p w, IsPositiveItem (wordX D) (wordY D) p (p + w) →
        p + w < span D → b + c < w →
        ¬ (p < x + t - c ∧ x + t - c < p + w ∧ p < x + T ∧ x + T < p + w) := by
      simpa only [← Ieq, ← Jeq] using H.deepest small
    have tail := short_high_tail_arms_zero H.pair H.lists growth Tc t0 tb ub fit (by omega)
      rp nt deep
    dsimp only at tail
    change B.arms z T t I J u = 0
    rwa [Ieq, Jeq, ← xz]

omit [NeZero b] [NeZero d] in
/-- The local tested row has its actual global residue, since each physical domain offset
is aligned modulo `b`. -/
theorem LongTestDomain.test_row_residue {h : Coequal F G N} {a l : ℕ} {D D' : Diagram}
    (H : LongTestDomain h b c d Fu a l D D') {z : ℤ} {X I t : ℕ}
    (ei : (I : ℤ) = z + t - c) (placement : (a : ℤ) + z = X) :
    (I : ZMod b) = (X : ZMod b) + t - c := by
  have cast := congrArg (Int.cast : ℤ → ZMod b) ei
  have root := congrArg (Int.cast : ℤ → ZMod b) placement
  have az : (a : ZMod b) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 H.offset
  push_cast at cast root
  rw [az, zero_add] at root
  rw [cast, root]

omit [NeZero b] [NeZero d] in
/-- The protected local column retains the residue of its physical global column. -/
theorem LongTestDomain.test_column_residue {h : Coequal F G N} {a l : ℕ} {D D' : Diagram}
    (H : LongTestDomain h b c d Fu a l D D') {z : ℤ} {X J T : ℕ}
    (ej : (J : ℤ) = z + T) (placement : (a : ℤ) + z = X) :
    (J : ZMod b) = (X : ZMod b) + T := by
  have cast := congrArg (Int.cast : ℤ → ZMod b) ej
  have root := congrArg (Int.cast : ℤ → ZMod b) placement
  have az : (a : ZMod b) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 H.offset
  push_cast at cast root
  rw [az, zero_add] at root
  rw [cast, root]

/-- Two independently selected actual domains have the same weighted first-arm
difference as the root canonical array, retaining their two physical columns. -/
theorem long_fiber_pair_first
    {h : Coequal F G N} {a₁ l₁ a₂ l₂ : ℕ} {D₁ D₁' D₂ D₂' : Diagram}
    (H₁ : LongTestDomain h b c d Fu a₁ l₁ D₁ D₁')
    (H₂ : LongTestDomain h b c d Fu a₂ l₂ D₂ D₂')
    (growth : OffsetGrowth Fu 0 d b)
    {z₁ z₂ : ℤ} {X Y I₁ J₁ I₂ J₂ T t u : ℕ}
    (Tc : c < T) (t0 : 0 < t) (tb : t ≤ b)
    (I₁0 : 0 < I₁) (I₁l : I₁ < l₁) (J₁0 : 0 < J₁) (J₁l : J₁ < l₁)
    (I₂0 : 0 < I₂) (I₂l : I₂ < l₂) (J₂0 : 0 < J₂) (J₂l : J₂ < l₂)
    (ei₁ : (I₁ : ℤ) = z₁ + t - c) (ej₁ : (J₁ : ℤ) = z₁ + T)
    (ei₂ : (I₂ : ℤ) = z₂ + t - c) (ej₂ : (J₂ : ℤ) = z₂ + T)
    (place₁ : (a₁ : ℤ) + z₁ = X) (place₂ : (a₂ : ℤ) + z₂ = Y)
    (Xu : u ≤ X) (Yu : u ≤ Y) (Xend : X + T ≤ N) (Yend : Y + T ≤ N)
    (same : (X : ZMod b) = Y)
    (rp₁ : (I₁ : ZMod b) ≠ 0) (rp₂ : (I₂ : ZMod b) ≠ 0)
    (nt₁ : ∀ p w, IsPositiveItem (wordX D₁) (wordY D₁) p (p + w) →
      p + w < span D₁ → b + c < w → J₁ ≠ p + w)
    (nt₂ : ∀ p w, IsPositiveItem (wordX D₂) (wordY D₂) p (p + w) →
      p + w < span D₂ → b + c < w → J₂ ≠ p + w)
    (sm₁ : Smallest D₁ (b + c) l₁ I₁ J₁) (sm₂ : Smallest D₂ (b + c) l₂ I₂ J₂) :
    let B₁ := H₁.pair.turn.board (0 + c) H₁.lists.reach
    let B₂ := H₂.pair.turn.board (0 + c) H₂.lists.reach
    let A := Fu u ((X : ZMod b) + t - c) - Fu u ((t : ZMod b) - c + u)
    A * (B₁.ent (z₁ - u) J₁ - B₂.ent (z₂ - u) J₂) =
      A * (domEntry (b + c) F h.left (X - u) (X + T) -
        domEntry (b + c) F h.left (Y - u) (Y + T)) := by
  have e₁ := H₁.first_global growth Tc t0 tb I₁0 I₁l J₁0 J₁l ei₁ ej₁
    place₁ Xu Xend rp₁ nt₁ sm₁
  have e₂ := H₂.first_global growth Tc t0 tb I₂0 I₂l J₂0 J₂l ei₂ ej₂
    place₂ Yu Yend rp₂ nt₂ sm₂
  have r₁ := H₁.test_row_residue ei₁ place₁
  have r₂ := H₂.test_row_residue ei₂ place₂
  dsimp only at e₁ e₂ ⊢
  rw [r₁] at e₁
  rw [r₂, ← same] at e₂
  linear_combination e₁ - e₂

/-- Two independently selected mixed-test domains have zero weighted second-arm
difference at a previously compared higher reach. The real private rows remain fixed. -/
theorem long_fiber_pair_second
    {h : Coequal F G N} {a₁ l₁ a₂ l₂ : ℕ} {D₁ D₁' D₂ D₂' : Diagram}
    (H₁ : LongTestDomain h b c d Fu a₁ l₁ D₁ D₁')
    (H₂ : LongTestDomain h b c d Fu a₂ l₂ D₂ D₂')
    (S : ShorterLists h 0 b c d Fu) (growth : OffsetGrowth Fu 0 d b)
    {z₁ z₂ : ℤ} {X Y I₁ J₁ I₂ J₂ T t u : ℕ}
    (Tc : c < T) (t0 : 0 < t) (tb : t ≤ b) (ub : u < b)
    (I₁0 : 0 < I₁) (I₁l : I₁ < l₁) (J₁0 : 0 < J₁) (J₁l : J₁ < l₁)
    (I₂0 : 0 < I₂) (I₂l : I₂ < l₂) (J₂0 : 0 < J₂) (J₂l : J₂ < l₂)
    (ei₁ : (I₁ : ℤ) = z₁ + t - c) (ej₁ : (J₁ : ℤ) = z₁ + T)
    (ei₂ : (I₂ : ℤ) = z₂ + t - c) (ej₂ : (J₂ : ℤ) = z₂ + T)
    (place₁ : (a₁ : ℤ) + z₁ = X) (place₂ : (a₂ : ℤ) + z₂ = Y)
    (fitX : c ≤ X + t) (fitY : c ≤ Y + t)
    (wyX : InWindow N b T X) (wyY : InWindow N b T Y)
    (same : (X : ZMod b) = Y)
    (rp₁ : (I₁ : ZMod b) ≠ 0) (rp₂ : (I₂ : ZMod b) ≠ 0)
    (grid₁ : (J₁ : ZMod b) = c) (grid₂ : (J₂ : ZMod b) = c)
    (globalpriv : ((X + t - c : ℕ) : ZMod d) ≠ 0)
    (sm₁ : Smallest D₁ (b + c) l₁ I₁ J₁) (sm₂ : Smallest D₂ (b + c) l₂ I₂ J₂)
    (higher : PrivCompared S.dvd N c
      (fun U z => domEntry (b + c) F h.left z (z + U)) (T + u)) :
    let B₁ := H₁.pair.turn.board (0 + c) H₁.lists.reach
    let B₂ := H₂.pair.turn.board (0 + c) H₂.lists.reach
    let A := Fu u ((X : ZMod b) + T - c + u) + Fu u ((t : ZMod b) - c + u)
    A * (B₁.ent I₁ ((J₁ : ℤ) + t - c + u) -
      B₂.ent I₂ ((J₂ : ℤ) + t - c + u)) = 0 := by
  have e₁ := H₁.second_global growth Tc t0 tb ub I₁0 I₁l J₁0 J₁l ei₁ ej₁
    place₁ fitX rp₁ grid₁ sm₁
  have e₂ := H₂.second_global growth Tc t0 tb ub I₂0 I₂l J₂0 J₂l ei₂ ej₂
    place₂ fitY rp₂ grid₂ sm₂
  have j₁ := H₁.test_column_residue ej₁ place₁
  have j₂ := H₂.test_column_residue ej₂ place₂
  have sameRow : ((X + t - c : ℕ) : ZMod b) = ((Y + t - c : ℕ) : ZMod b) := by
    rw [Nat.cast_sub fitX, Nat.cast_sub fitY, Nat.cast_add, Nat.cast_add, same]
  have rowb : ((X + t - c : ℕ) : ZMod b) ≠ 0 := by
    intro zero
    apply globalpriv
    exact (ZMod.natCast_eq_zero_iff _ _).2
      (S.dvd.trans ((ZMod.natCast_eq_zero_iff _ _).1 zero))
  have b0 := Nat.pos_of_ne_zero (NeZero.ne b)
  have db := Nat.le_of_dvd b0 S.dvd
  have step := S.step
  have eq := higher _ _ (by have := wyX.2; omega) (by have := wyY.2; omega)
    sameRow rowb (Or.inl globalpriv)
  dsimp only at e₁ e₂ eq ⊢
  simp only [← Nat.add_assoc] at eq
  rw [j₁] at e₁
  rw [j₂, ← same] at e₂
  rw [eq] at e₁
  linear_combination e₁ - e₂

omit [NeZero b] [NeZero d] in
/-- A nonzero physical target lies inside its selected domain, and its actual tested
column cannot be a wide child's terminal. The zero-target case is deliberately separate. -/
theorem LongTestDomain.retained_nonterminal {h : Coequal F G N} {a l : ℕ} {D D' : Diagram}
    (H : LongTestDomain h b c d Fu a l D D') {z : ℤ} {X J T : ℕ}
    (T0 : 0 < T) (J0 : 0 < J) (Jl : J < l) (ej : (J : ℤ) = z + T)
    (placement : (a : ℤ) + z = X) (Xend : X + T ≤ N)
    (retained : domEntry (b + c) F h.left X (X + T) ≠ 0) :
    0 ≤ z ∧ ∀ p w, IsPositiveItem (wordX D) (wordY D) p (p + w) →
      p + w < span D → b + c < w → J ≠ p + w := by
  have global : shifted (b + c) h a z J = domEntry (b + c) F h.left X (X + T) := by
    unfold shifted
    have stop : (a : ℤ) + J = ((X + T : ℕ) : ℤ) := by omega
    rw [placement, stop, ite_eq_left (by omega), Int.toNat_natCast, Int.toNat_natCast]
  have zn : 0 ≤ z := by
    by_contra! neg
    apply retained
    rw [← global, H.shifted_left neg (by exact_mod_cast J0) (by omega)]
  let x := z.toNat
  have xz : (x : ℤ) = z := Int.toNat_of_nonneg zn
  have xJ : x < J := by omega
  have inside := H.shifted_inside (p := x) (q := J) xJ Jl.le
  have xread : domEntry (b + c) D H.pair.left x J =
      domEntry (b + c) F h.left X (X + T) := by
    rw [xz, global] at inside
    exact inside.symm
  refine ⟨zn, ?_⟩
  intro p w pos proper wide eq
  let I := itemWord_spec H.pair.left pos proper
  have zero := long_grid_long_terminal_target H.pair.left I pos wide (x := x) (by omega)
  rw [← eq] at zero
  exact retained (xread.symm.trans zero)

omit [NeZero b] [NeZero d] in
/-- Privacy of the actual global row implies privacy of its selected local row. -/
theorem LongTestDomain.local_row_private {h : Coequal F G N} {a l : ℕ} {D D' : Diagram}
    (H : LongTestDomain h b c d Fu a l D D') (S : ShorterLists h 0 b c d Fu)
    {z : ℤ} {X I t : ℕ} (ei : (I : ℤ) = z + t - c)
    (placement : (a : ℤ) + z = X) (fit : c ≤ X + t)
    (globalpriv : ((X + t - c : ℕ) : ZMod d) ≠ 0) :
    (I : ZMod b) ≠ 0 := by
  intro zero
  apply globalpriv
  have localEq := H.test_row_residue ei placement
  have e := congrArg (ZMod.castHom S.dvd (ZMod d)) localEq
  simp only [map_natCast, map_add, map_sub] at e
  have zeroD : (I : ZMod d) = 0 := (ZMod.natCast_eq_zero_iff _ _).2
    (S.dvd.trans ((ZMod.natCast_eq_zero_iff _ _).1 zero))
  rw [zeroD] at e
  rw [Nat.cast_sub fit, Nat.cast_add]
  exact e.symm

/-- On a high test whose direction is below its reach, the actual leading ordered arm
is the measured increment times the physical canonical target. The grid-column arm is
left actual until its moving entry is proved zero by the real contact. -/
theorem LongTestDomain.leading_ordered_global {h : Coequal F G N} {a l : ℕ}
    {D D' E : Diagram} {a₀ l₀ : ℕ}
    (H : LongTestDomain h b c d Fu a l D D') (S : ShorterLists h 0 b c d Fu)
    (growth : OffsetGrowth Fu 0 d b)
    (I₀ : ItemOf F a₀ l₀ E)
    (pos₀ : IsPositiveItem (wordX F) (wordY F) a₀ (a₀ + l₀))
    (wide₀ : b + c < l₀) (left : 2 * b ≤ a₀) (right : a₀ + l₀ + 2 * b ≤ N)
    {z : ℤ} {X I J T t : ℕ} (Tc : c < T) (t0 : 0 < t) (tb : t ≤ b) (tT : t < T)
    (I0 : 0 < I) (Il : I < l) (J0 : 0 < J) (Jl : J < l)
    (ei : (I : ℤ) = z + t - c) (ej : (J : ℤ) = z + T)
    (placement : (a : ℤ) + z = X) (fitX : c ≤ X + t)
    (window : InWindow N b T X) (grid : ((X + T : ℕ) : ZMod b) = c)
    (rowpriv : (I : ZMod b) ≠ 0) (globalpriv : ((X + t - c : ℕ) : ZMod d) ≠ 0)
    (tphase : (t : ZMod d) ≠ c)
    (retained : domEntry (b + c) F h.left X (X + T) ≠ 0)
    (nonterminal : ∀ p w, IsPositiveItem (wordX D) (wordY D) p (p + w) →
      p + w < span D → b + c < w → J ≠ p + w)
    (small : Smallest D (b + c) l I J)
    (two : ∀ v v', InWindow N b T v → InWindow N b T v' → (v : ZMod b) = v' →
      (v : ZMod d) ≠ 0 → (v : ZMod d) + T ≠ c →
      domEntry (b + c) F h.left v (v + T) =
        domEntry (b + c) F h.left v' (v' + T)) :
    let B := H.pair.turn.board (0 + c) H.lists.reach
    B.arms z T t I J 0 =
      (Fu 0 ((X : ZMod b) + t - c) - Fu 0 ((t : ZMod b) - c)) *
        domEntry (b + c) F h.left X (X + T) := by
  let B := H.pair.turn.board (0 + c) H.lists.reach
  have localgrid : (J : ZMod b) = c := by
    rw [H.test_column_residue ej placement]
    simpa only [Nat.cast_add] using grid
  have tphaseb : (t : ZMod b) ≠ c := by
    intro eq
    apply tphase
    have cast := congrArg (ZMod.castHom S.dvd (ZMod d)) eq
    simpa only [map_natCast] using cast
  have zn := (H.retained_nonterminal (by omega : 0 < T) J0 Jl ej placement
    (by have := window.2; omega) retained).1
  have moving := H.leading_second_global growth Tc t0 tb zn I0 Il J0 Jl ei ej placement fitX
    rowpriv localgrid tphaseb small
  have contact := long_grid_contact h S growth I₀ pos₀ wide₀ left right Tc t0 tb window
    grid globalpriv tphase two
  have contactzero : domEntry (b + c) F h.left (X + t - c) (X + t - c + T) = 0 := by
    change (fun V z => domEntry (b + c) F h.left z (z + V)) T (X + t - c) =
      gridFix (fun V z => domEntry (b + c) F h.left z (z + V)) T 0 t at contact
    have fixedzero : gridFix (fun V z => domEntry (b + c) F h.left z (z + V)) T 0 t = 0 := by
      unfold gridFix
      exact ite_eq_right (by omega)
    simpa only [fixedzero] using contact
  have movingzero : B.ent I ((J : ℤ) + t - c) = 0 := moving.trans contactzero
  have coef := H.leading_coefficient Tc t0 tb I0 Il Jl ei ej rowpriv localgrid tphaseb
  have residue := H.test_row_residue ei placement
  have first := H.first_global growth (u := 0) Tc t0 tb I0 Il J0 Jl ei ej placement
    (by omega) (by have := window.2; omega) rowpriv nonterminal small
  have openzero : B.ent ((t : ℤ) - T) t = 0 := by
    unfold Board.ent cint
    exact ite_eq_right (by omega)
  have closezero : B.ent ((B.l : ℤ) - t) ((B.l : ℤ) - t + T) = 0 := by
    unfold Board.ent cint
    exact ite_eq_right (by omega)
  change B.arms z T t I J 0 = _
  unfold Board.arms
  have be : B.e = c := by change 0 + c = c; omega
  have blen : B.l = l := rfl
  rw [blen] at closezero
  rw [be, blen]
  simp only [Nat.cast_zero, sub_zero, add_zero]
  rw [movingzero, openzero, closezero]
  simp only [mul_zero, sub_zero, add_zero]
  rw [coef, residue]
  dsimp only at first
  rw [residue] at first
  simp only [Nat.cast_zero, add_zero, sub_zero] at first
  exact first

/-- A pair of actual strict first-arm readings at one physical direction. The domains,
offsets, and local coordinates may vary with the direction; nonterminal columns are
recorded as geometry, not as an assumed kernel identity. -/
structure LongFiberFirstPlacement (h : Coequal F G N) (b c d : ℕ)
    (Fu : ℕ → ZMod b → HField) (X Y T t : ℕ) where
  a₁ : ℕ
  l₁ : ℕ
  D₁ : Diagram
  D₁' : Diagram
  H₁ : LongTestDomain h b c d Fu a₁ l₁ D₁ D₁'
  a₂ : ℕ
  l₂ : ℕ
  D₂ : Diagram
  D₂' : Diagram
  H₂ : LongTestDomain h b c d Fu a₂ l₂ D₂ D₂'
  z₁ : ℤ
  z₂ : ℤ
  I₁ : ℕ
  J₁ : ℕ
  I₂ : ℕ
  J₂ : ℕ
  I₁0 : 0 < I₁
  I₁l : I₁ < l₁
  J₁0 : 0 < J₁
  J₁l : J₁ < l₁
  I₂0 : 0 < I₂
  I₂l : I₂ < l₂
  J₂0 : 0 < J₂
  J₂l : J₂ < l₂
  ei₁ : (I₁ : ℤ) = z₁ + t - c
  ej₁ : (J₁ : ℤ) = z₁ + T
  ei₂ : (I₂ : ℤ) = z₂ + t - c
  ej₂ : (J₂ : ℤ) = z₂ + T
  place₁ : (a₁ : ℤ) + z₁ = X
  place₂ : (a₂ : ℤ) + z₂ = Y
  rp₁ : (I₁ : ZMod b) ≠ 0
  rp₂ : (I₂ : ZMod b) ≠ 0
  nt₁ : ∀ p w, IsPositiveItem (wordX D₁) (wordY D₁) p (p + w) →
    p + w < span D₁ → b + c < w → J₁ ≠ p + w
  nt₂ : ∀ p w, IsPositiveItem (wordX D₂) (wordY D₂) p (p + w) →
    p + w < span D₂ → b + c < w → J₂ ≠ p + w
  sm₁ : Smallest D₁ (b + c) l₁ I₁ J₁
  sm₂ : Smallest D₂ (b + c) l₂ I₂ J₂

/-- The actual paired first-arm term at the given measured grade and direction. -/
noncomputable def LongFiberFirstPlacement.term {h : Coequal F G N}
    {X Y T t : ℕ} (P : LongFiberFirstPlacement h b c d Fu X Y T t)
    (u : ℕ) (r : ZMod b) : HField :=
  let B₁ := P.H₁.pair.turn.board (0 + c) P.H₁.lists.reach
  let B₂ := P.H₂.pair.turn.board (0 + c) P.H₂.lists.reach
  (Fu u ((X : ZMod b) + r) - Fu u (r + u)) *
    (B₁.ent (P.z₁ - u) P.J₁ - B₂.ent (P.z₂ - u) P.J₂)

/-- The actual paired second-arm term at the given measured grade and direction. -/
noncomputable def LongFiberFirstPlacement.secondTerm {h : Coequal F G N}
    {X Y T t : ℕ} (P : LongFiberFirstPlacement h b c d Fu X Y T t)
    (u : ℕ) (r : ZMod b) : HField :=
  let B₁ := P.H₁.pair.turn.board (0 + c) P.H₁.lists.reach
  let B₂ := P.H₂.pair.turn.board (0 + c) P.H₂.lists.reach
  (Fu u ((X : ZMod b) + T - c + u) + Fu u (r + u)) *
    (B₁.ent P.I₁ ((P.J₁ : ℤ) + t - c + u) -
      B₂.ent P.I₂ ((P.J₂ : ℤ) + t - c + u))

/-- The actual paired moving part of the two selected physical ordered equations. -/
noncomputable def LongFiberFirstPlacement.actualMoving {h : Coequal F G N}
    {X Y T t : ℕ} (P : LongFiberFirstPlacement h b c d Fu X Y T t) (u : ℕ) : HField :=
  let B₁ := P.H₁.pair.turn.board (0 + c) P.H₁.lists.reach
  let B₂ := P.H₂.pair.turn.board (0 + c) P.H₂.lists.reach
  ((B₁.arm u P.I₁ + B₁.arm u (P.l₁ - t)) * B₁.ent (P.z₁ - u) P.J₁ -
    (B₁.arm u (P.l₁ - P.J₁) + B₁.arm u (P.l₁ - t)) *
      B₁.ent P.I₁ ((P.J₁ : ℤ) + t - c + u)) -
  ((B₂.arm u P.I₂ + B₂.arm u (P.l₂ - t)) * B₂.ent (P.z₂ - u) P.J₂ -
    (B₂.arm u (P.l₂ - P.J₂) + B₂.arm u (P.l₂ - t)) *
      B₂.ent P.I₂ ((P.J₂ : ℤ) + t - c + u))

/-- At every positive measured grade, the physical paired moving part is the invariant
profile-weighted pair. Actual missing-row cases are padded, and the wrapping-axis `K`
value is canceled jointly. -/
theorem LongFiberFirstPlacement.measured_eq {h : Coequal F G N}
    {X Y T u : ℕ} (S : ShorterLists h 0 b c d Fu) (r : ZMod b)
    (P : LongFiberFirstPlacement h b c d Fu X Y T (longGridDirection c r))
    (Tc : c < T) (u0 : 0 < u) (ub : u < b)
    (same : (X : ZMod b) = Y) (grid : ((X + T : ℕ) : ZMod b) = c) :
    P.actualMoving u = P.term u r + P.secondTerm u r := by
  have dir := long_grid_direction (b := b) S.width r
  have ir₁ := P.H₁.test_row_residue P.ei₁ P.place₁
  have ir₂ := P.H₂.test_row_residue P.ei₂ P.place₂
  have jr₁ := P.H₁.test_column_residue P.ej₁ P.place₁
  have jr₂ := P.H₂.test_column_residue P.ej₂ P.place₂
  have g : (X : ZMod b) + T = c := by simpa only [Nat.cast_add] using grid
  have grid₁ : (P.J₁ : ZMod b) = c := by rw [jr₁, g]
  have grid₂ : (P.J₂ : ZMod b) = c := by rw [jr₂, ← same, g]
  have one := P.H₁.measured_moving_all Tc dir.1 dir.2.1 u0 ub P.I₁0 P.I₁l P.J₁0 P.J₁l
    P.ei₁ P.ej₁ grid₁
  have two := P.H₂.measured_moving_all Tc dir.1 dir.2.1 u0 ub P.I₂0 P.I₂l P.J₂0 P.J₂l
    P.ei₂ P.ej₂ grid₂
  dsimp only [LongFiberFirstPlacement.actualMoving, LongFiberFirstPlacement.term,
    LongFiberFirstPlacement.secondTerm]
  dsimp only at one two
  rw [ir₁, jr₁, dir.2.2] at one
  rw [ir₂, jr₂, dir.2.2, ← same] at two
  have shift : (r + (c : ZMod b)) - c + u = r + u := by ring
  have iarg : (X : ZMod b) + (r + (c : ZMod b)) - c = X + r := by ring
  rw [shift, iarg] at one two
  linear_combination one - two

/-- The complete actual paired ordered-arm term for one selected direction. -/
noncomputable def LongFiberFirstPlacement.orderedTerm {h : Coequal F G N}
    {X Y T t : ℕ} (P : LongFiberFirstPlacement h b c d Fu X Y T t) (u : ℕ) : HField :=
  let B₁ := P.H₁.pair.turn.board (0 + c) P.H₁.lists.reach
  let B₂ := P.H₂.pair.turn.board (0 + c) P.H₂.lists.reach
  B₁.arms P.z₁ T t P.I₁ P.J₁ u - B₂.arms P.z₂ T t P.I₂ P.J₂ u

/-- The two actual fixed-arm differences, retained separately from the moving part. -/
noncomputable def LongFiberFirstPlacement.actualFixed {h : Coequal F G N}
    {X Y T t : ℕ} (P : LongFiberFirstPlacement h b c d Fu X Y T t) (u : ℕ) : HField :=
  let B₁ := P.H₁.pair.turn.board (0 + c) P.H₁.lists.reach
  let B₂ := P.H₂.pair.turn.board (0 + c) P.H₂.lists.reach
  (B₁.arm u (P.l₁ - P.J₁) * B₁.ent ((t : ℤ) - T - u) t -
    B₁.arm u P.I₁ * B₁.ent ((P.l₁ : ℤ) - t) ((P.l₁ : ℤ) - t + T + u)) -
  (B₂.arm u (P.l₂ - P.J₂) * B₂.ent ((t : ℤ) - T - u) t -
    B₂.arm u P.I₂ * B₂.ent ((P.l₂ : ℤ) - t) ((P.l₂ : ℤ) - t + T + u))

omit [NeZero b] [NeZero d] in
/-- The actual ordered term is exactly its moving part plus its retained fixed part. -/
theorem LongFiberFirstPlacement.ordered_decomposition {h : Coequal F G N}
    {X Y T t : ℕ} (P : LongFiberFirstPlacement h b c d Fu X Y T t) (u : ℕ) :
    P.orderedTerm u = P.actualMoving u + P.actualFixed u := by
  dsimp only [LongFiberFirstPlacement.orderedTerm, LongFiberFirstPlacement.actualMoving,
    LongFiberFirstPlacement.actualFixed, Board.arms, Coequal.board, Nat.zero_add]
  ring_nf

omit [NeZero b] [NeZero d] in
/-- When the adjusted reach passes the actual direction, both fixed entries are padded
zeros on each selected board; no fixed-arm comparison is assumed. -/
theorem LongFiberFirstPlacement.fixed_zero {h : Coequal F G N}
    {X Y T t : ℕ} (P : LongFiberFirstPlacement h b c d Fu X Y T t) (u : ℕ)
    (above : t < T + u) : P.actualFixed u = 0 := by
  let B₁ := P.H₁.pair.turn.board (0 + c) P.H₁.lists.reach
  let B₂ := P.H₂.pair.turn.board (0 + c) P.H₂.lists.reach
  have left₁ : B₁.ent ((t : ℤ) - T - u) t = 0 := by
    unfold Board.ent cint
    exact ite_eq_right (by omega)
  have left₂ : B₂.ent ((t : ℤ) - T - u) t = 0 := by
    unfold Board.ent cint
    exact ite_eq_right (by omega)
  have right₁ : B₁.ent ((P.l₁ : ℤ) - t) ((P.l₁ : ℤ) - t + T + u) = 0 := by
    unfold Board.ent cint
    change (if 0 ≤ (P.l₁ : ℤ) - t ∧ 0 ≤ (P.l₁ : ℤ) - ((P.l₁ : ℤ) - t + T + u)
      then _ else 0) = 0
    exact ite_eq_right (by omega)
  have right₂ : B₂.ent ((P.l₂ : ℤ) - t) ((P.l₂ : ℤ) - t + T + u) = 0 := by
    unfold Board.ent cint
    change (if 0 ≤ (P.l₂ : ℤ) - t ∧ 0 ≤ (P.l₂ : ℤ) - ((P.l₂ : ℤ) - t + T + u)
      then _ else 0) = 0
    exact ite_eq_right (by omega)
  change (B₁.arm u (P.l₁ - P.J₁) * B₁.ent ((t : ℤ) - T - u) t -
    B₁.arm u P.I₁ * B₁.ent ((P.l₁ : ℤ) - t) ((P.l₁ : ℤ) - t + T + u)) -
    (B₂.arm u (P.l₂ - P.J₂) * B₂.ent ((t : ℤ) - T - u) t -
    B₂.arm u P.I₂ * B₂.ent ((P.l₂ : ℤ) - t) ((P.l₂ : ℤ) - t + T + u)) = 0
  rw [left₁, left₂, right₁, right₂]
  ring

/-- Every high-grade paired ordered term vanishes on each actual selected domain pair,
even if the pair changes with the direction. -/
theorem LongFiberFirstPlacement.tail_zero {h : Coequal F G N}
    {X Y T u : ℕ} (S : ShorterLists h 0 b c d Fu)
    (growth : OffsetGrowth Fu 0 d b) (r : ZMod b)
    (P : LongFiberFirstPlacement h b c d Fu X Y T (longGridDirection c r))
    (Tc : c < T) (ub : b ≤ u) : P.orderedTerm u = 0 := by
  have dir := long_grid_direction (b := b) S.width r
  have z₁ := P.H₁.tail_arms_zero growth Tc dir.1 dir.2.1 ub
    P.I₁0 P.I₁l P.J₁0 P.J₁l P.ei₁ P.ej₁ P.rp₁ P.nt₁ P.sm₁
  have z₂ := P.H₂.tail_arms_zero growth Tc dir.1 dir.2.1 ub
    P.I₂0 P.I₂l P.J₂0 P.J₂l P.ei₂ P.ej₂ P.rp₂ P.nt₂ P.sm₂
  dsimp only [LongFiberFirstPlacement.orderedTerm]
  rw [z₁, z₂, sub_self]

/-- Each independently selected pair satisfies the complete actual ordered equation;
its high tail truncates to the uniform measured cutoff `b`. -/
theorem LongFiberFirstPlacement.ordered_sum_zero {h : Coequal F G N}
    {X Y T : ℕ} (S : ShorterLists h 0 b c d Fu)
    (growth : OffsetGrowth Fu 0 d b) (r : ZMod b)
    (P : LongFiberFirstPlacement h b c d Fu X Y T (longGridDirection c r))
    (Tc : c < T) (same : (X : ZMod b) = Y) :
    ∑ u ∈ Finset.range b, P.orderedTerm u = 0 := by
  let t := longGridDirection c r
  let U := c + max P.l₁ P.l₂ + 1
  let B₁ := P.H₁.pair.turn.board (0 + c) P.H₁.lists.reach
  let B₂ := P.H₂.pair.turn.board (0 + c) P.H₂.lists.reach
  have dir := long_grid_direction (b := b) S.width r
  have zsame : ((P.z₁ : ℤ) : ZMod b) = P.z₂ := by
    have e₁ := congrArg (Int.cast : ℤ → ZMod b) P.place₁
    have e₂ := congrArg (Int.cast : ℤ → ZMod b) P.place₂
    have a₁ : (P.a₁ : ZMod b) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 P.H₁.offset
    have a₂ : (P.a₂ : ZMod b) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 P.H₂.offset
    push_cast at e₁ e₂
    rw [a₁, zero_add] at e₁
    rw [a₂, zero_add] at e₂
    exact e₁.trans (same.trans e₂.symm)
  have eq := P.H₁.test_ordered_equal P.H₂ growth Tc dir.1 dir.2.1
    P.I₁0 P.I₁l P.J₁0 P.J₁l P.I₂0 P.I₂l P.J₂0 P.J₂l P.ei₁ P.ej₁ P.ei₂ P.ej₂
    zsame (fun _ => P.rp₁)
  dsimp only at eq
  have bU : b ≤ U := by dsimp [U]; have := P.H₁.room; omega
  have tail₁ : ∀ u, b ≤ u → B₁.arms P.z₁ T t P.I₁ P.J₁ u = 0 := by
    intro u ub
    exact P.H₁.tail_arms_zero growth Tc dir.1 dir.2.1 ub
      P.I₁0 P.I₁l P.J₁0 P.J₁l P.ei₁ P.ej₁ P.rp₁ P.nt₁ P.sm₁
  have tail₂ : ∀ u, b ≤ u → B₂.arms P.z₂ T t P.I₂ P.J₂ u = 0 := by
    intro u ub
    exact P.H₂.tail_arms_zero growth Tc dir.1 dir.2.1 ub
      P.I₂0 P.I₂l P.J₂0 P.J₂l P.ei₂ P.ej₂ P.rp₂ P.nt₂ P.sm₂
  have tr₁ : (∑ u ∈ Finset.range U, B₁.arms P.z₁ T t P.I₁ P.J₁ u) =
      ∑ u ∈ Finset.range b, B₁.arms P.z₁ T t P.I₁ P.J₁ u := by
    refine (Finset.sum_subset (Finset.range_mono bU) fun u _ notin => ?_).symm
    exact tail₁ u (by rw [Finset.mem_range] at notin; omega)
  have tr₂ : (∑ u ∈ Finset.range U, B₂.arms P.z₂ T t P.I₂ P.J₂ u) =
      ∑ u ∈ Finset.range b, B₂.arms P.z₂ T t P.I₂ P.J₂ u := by
    refine (Finset.sum_subset (Finset.range_mono bU) fun u _ notin => ?_).symm
    exact tail₂ u (by rw [Finset.mem_range] at notin; omega)
  change (∑ u ∈ Finset.range U, B₁.arms P.z₁ T t P.I₁ P.J₁ u) =
    ∑ u ∈ Finset.range U, B₂.arms P.z₂ T t P.I₂ P.J₂ u at eq
  rw [tr₁, tr₂] at eq
  dsimp only [LongFiberFirstPlacement.orderedTerm]
  rw [Finset.sum_sub_distrib, eq, sub_self]

/-- At the leading grade of a high mixed test, an actual independently selected domain
pair reads exactly the common physical canonical target difference. -/
theorem LongFiberFirstPlacement.leading_ordered_global {h : Coequal F G N}
    {X Y T : ℕ} (S : ShorterLists h 0 b c d Fu)
    (growth : OffsetGrowth Fu 0 d b) (place : LongInterval F N b c d)
    (r : ZMod b) (q : ZMod d) (P : LongFiberFirstPlacement h b c d Fu X Y T (longGridDirection c r))
    (Tb : b ≤ T) (wyX : InWindow N b T X) (wyY : InWindow N b T Y)
    (same : (X : ZMod b) = Y) (grid : ((X + T : ℕ) : ZMod b) = c)
    (fiber : ZMod.castHom S.dvd (ZMod d) r = q) (q0 : q ≠ 0)
    (qne : q ≠ -(c : ZMod d)) (active : q ≠ -(X : ZMod d))
    (retainedX : domEntry (b + c) F h.left X (X + T) ≠ 0)
    (retainedY : domEntry (b + c) F h.left Y (Y + T) ≠ 0)
    (two : ∀ v v', InWindow N b T v → InWindow N b T v' → (v : ZMod b) = v' →
      (v : ZMod d) ≠ 0 → (v : ZMod d) + T ≠ c →
      domEntry (b + c) F h.left v (v + T) =
        domEntry (b + c) F h.left v' (v' + T)) :
    P.orderedTerm 0 = (Fu 0 ((X : ZMod b) + r) - Fu 0 r) *
      (domEntry (b + c) F h.left X (X + T) -
        domEntry (b + c) F h.left Y (Y + T)) := by
  have b0 := Nat.pos_of_ne_zero (NeZero.ne b)
  have db := Nat.le_of_dvd b0 S.dvd
  have step := S.step
  have Tc : c < T := by omega
  have dir := long_grid_direction (b := b) S.width r
  have tlt := wrap_direction_lt h S q qne r fiber
  have tT : longGridDirection c r < T := by omega
  have mapped := congrArg (ZMod.castHom S.dvd (ZMod d)) dir.2.2
  simp only [map_natCast, map_add, fiber] at mapped
  have tphase : (longGridDirection c r : ZMod d) ≠ c := by
    intro eq
    apply q0
    linear_combination eq - mapped
  have fitX : c ≤ X + longGridDirection c r := by have := wyX.1; omega
  have fitY : c ≤ Y + longGridDirection c r := by have := wyY.1; omega
  have rpX : ((X + longGridDirection c r - c : ℕ) : ZMod d) ≠ 0 := by
    have phase : ((X + longGridDirection c r - c : ℕ) : ZMod d) = (X : ZMod d) + q := by
      rw [Nat.cast_sub fitX, Nat.cast_add, mapped]
      ring
    rw [phase]
    intro zero
    exact active (by linear_combination zero)
  have sameD := congrArg (ZMod.castHom S.dvd (ZMod d)) same
  simp only [map_natCast] at sameD
  have rpY : ((Y + longGridDirection c r - c : ℕ) : ZMod d) ≠ 0 := by
    intro zero
    apply rpX
    rw [Nat.cast_sub fitY, Nat.cast_add] at zero
    rw [Nat.cast_sub fitX, Nat.cast_add, sameD]
    exact zero
  have gridY : ((Y + T : ℕ) : ZMod b) = c := by
    rw [Nat.cast_add, ← same, ← Nat.cast_add]
    exact grid
  obtain ⟨a₀, l₀, pos₀, proper₀, _, left, right, width⟩ := place
  let I₀ := itemWord_spec h.left pos₀ (by rw [h.span_left]; exact proper₀)
  have wide₀ : b + c < l₀ := width.elim (fun w => by omega) (fun w => by have := w.2.1; omega)
  have one := P.H₁.leading_ordered_global S growth I₀ pos₀ wide₀ left right Tc dir.1 dir.2.1 tT
    P.I₁0 P.I₁l P.J₁0 P.J₁l P.ei₁ P.ej₁ P.place₁ fitX wyX grid P.rp₁ rpX tphase
    retainedX P.nt₁ P.sm₁ two
  have other := P.H₂.leading_ordered_global S growth I₀ pos₀ wide₀ left right Tc dir.1 dir.2.1 tT
    P.I₂0 P.I₂l P.J₂0 P.J₂l P.ei₂ P.ej₂ P.place₂ fitY wyY gridY P.rp₂ rpY tphase
    retainedY P.nt₂ P.sm₂ two
  dsimp only at one other ⊢
  rw [dir.2.2] at one other
  have iarg : (X : ZMod b) + (r + (c : ZMod b)) - c = X + r := by ring
  have karg : (r + (c : ZMod b)) - c = r := by ring
  rw [iarg, karg] at one
  rw [← same, iarg, karg] at other
  dsimp only [LongFiberFirstPlacement.orderedTerm]
  rw [one, other]
  ring

/-- A fiber of full-period lifts of an actual smaller-grid direction. -/
def longTestFiber {h : Coequal F G N} (S : ShorterLists h 0 b c d Fu) (q : ZMod d) :
    Finset (ZMod b) :=
  Finset.univ.filter (fun r => ZMod.castHom S.dvd (ZMod d) r = q)

variable {h : Coequal F G N}

/-- If both physical targets are nonzero, strict selection produces an actual first-arm
placement for every lift of an active fiber. The selected domains may jump with the lift;
their local starts, tested sites, and nonterminal conditions are all derived. -/
theorem long_fiber_actual_first_family (S : ShorterLists h 0 b c d Fu)
    (growth : OffsetGrowth Fu 0 d b) (place : LongInterval F N b c d)
    {X Y T : ℕ} (Tc : c < T)
    (wyX : InWindow N b T X) (wyY : InWindow N b T Y)
    (same : (X : ZMod b) = Y) (q : ZMod d) (active : q ≠ -(X : ZMod d))
    (retainedX : domEntry (b + c) F h.left X (X + T) ≠ 0)
    (retainedY : domEntry (b + c) F h.left Y (Y + T) ≠ 0) :
    Nonempty (∀ r : {r // r ∈ longTestFiber S q},
      LongFiberFirstPlacement h b c d Fu X Y T (longGridDirection c r.val)) := by
  classical
  have b0 := Nat.pos_of_ne_zero (NeZero.ne b)
  have db := Nat.le_of_dvd b0 S.dvd
  have step := S.step
  have c0 := S.width
  have each : ∀ r : {r // r ∈ longTestFiber S q},
      Nonempty (LongFiberFirstPlacement h b c d Fu X Y T (longGridDirection c r.val)) := by
    intro r
    have fr : ZMod.castHom S.dvd (ZMod d) r.val = q := by
      exact (Finset.mem_filter.mp r.property).2
    let t := longGridDirection c r.val
    have dir := long_grid_direction (b := b) S.width r.val
    have tpos : 0 < t := dir.1
    have tb : t ≤ b := dir.2.1
    have fitX : c ≤ X + t := by have := wyX.1; omega
    have fitY : c ≤ Y + t := by have := wyY.1; omega
    have globalRow : ((X + t - c : ℕ) : ZMod d) ≠ 0 := by
      have phase : ((X + t - c : ℕ) : ZMod d) = (X : ZMod d) + q := by
        have cast := congrArg (ZMod.castHom S.dvd (ZMod d)) dir.2.2
        simp only [map_natCast, map_add, fr] at cast
        rw [Nat.cast_sub fitX, Nat.cast_add, cast]
        ring
      rw [phase]
      intro bad
      exact active (by linear_combination bad)
    have sameD := congrArg (ZMod.castHom S.dvd (ZMod d)) same
    simp only [map_natCast] at sameD
    have globalRowY : ((Y + t - c : ℕ) : ZMod d) ≠ 0 := by
      intro zero
      apply globalRow
      rw [Nat.cast_sub fitY, Nat.cast_add] at zero
      rw [Nat.cast_sub fitX, Nat.cast_add, sameD]
      exact zero
    obtain ⟨a₁, l₁, D₁, D₁', a₂, l₂, D₂, D₂', H₁, H₂, z₁, z₂, z₁eq, z₂eq,
      zsame, i₁0, i₁l, j₁0, j₁l, i₂0, i₂l, j₂0, j₂l, ei₁, ej₁, ei₂, ej₂, sm₁, sm₂⟩ :=
      exists_long_test_pair h S growth place (x₁ := X) (x₂ := Y) (T := T) (t := t) fitX fitY
        (by have := wyX.1; omega) (by have := wyX.2; omega)
        (by have := wyX.1; omega) (by have := wyX.2; omega)
        (by have := wyY.1; omega) (by have := wyY.2; omega)
        (by have := wyY.1; omega) (by have := wyY.2; omega) same
    have place₁ : (a₁ : ℤ) + z₁ = X := by omega
    have place₂ : (a₂ : ℤ) + z₂ = Y := by omega
    have nt₁ := H₁.retained_nonterminal (by omega : 0 < T) j₁0 j₁l ej₁ place₁
      (by have := wyX.2; omega) retainedX
    have nt₂ := H₂.retained_nonterminal (by omega : 0 < T) j₂0 j₂l ej₂ place₂
      (by have := wyY.2; omega) retainedY
    have rp₁ := H₁.local_row_private S ei₁ place₁ fitX globalRow
    have rp₂ := H₂.local_row_private S ei₂ place₂ fitY globalRowY
    exact ⟨{
      a₁ := a₁, l₁ := l₁, D₁ := D₁, D₁' := D₁', H₁ := H₁
      a₂ := a₂, l₂ := l₂, D₂ := D₂, D₂' := D₂', H₂ := H₂
      z₁ := z₁, z₂ := z₂
      I₁ := X + t - c - a₁, J₁ := X + T - a₁
      I₂ := Y + t - c - a₂, J₂ := Y + T - a₂
      I₁0 := i₁0, I₁l := i₁l, J₁0 := j₁0, J₁l := j₁l
      I₂0 := i₂0, I₂l := i₂l, J₂0 := j₂0, J₂l := j₂l
      ei₁ := ei₁, ej₁ := ej₁, ei₂ := ei₂, ej₂ := ej₂
      place₁ := place₁, place₂ := place₂
      rp₁ := rp₁, rp₂ := rp₂, nt₁ := nt₁.2, nt₂ := nt₂.2
      sm₁ := sm₁, sm₂ := sm₂ }⟩
  exact ⟨fun r => Classical.choice (each r)⟩

/-- The lost first-arm mean is invariant under changing both actual derivative domains
from lift to lift. The proof transports each real weighted arm separately to the same
root canonical pair before applying the fiber permutation. -/
theorem long_fiber_lost_first_mean (S : ShorterLists h 0 b c d Fu)
    (growth : OffsetGrowth Fu 0 d b) {X Y T u : ℕ}
    (Tc : c < T) (u0 : 0 < u) (ub : u < b)
    (wyX : InWindow N b T X) (wyY : InWindow N b T Y)
    (same : (X : ZMod b) = Y) (lost : (X : ZMod d) = u) (q : ZMod d)
    (P : ∀ r : {r // r ∈ longTestFiber S q},
      LongFiberFirstPlacement h b c d Fu X Y T (longGridDirection c r.val)) :
    (∑ r ∈ (longTestFiber S q).attach,
      let A := Fu u ((X : ZMod b) + r.val) - Fu u (r.val + u)
      let Z := P r
      let B₁ := Z.H₁.pair.turn.board (0 + c) Z.H₁.lists.reach
      let B₂ := Z.H₂.pair.turn.board (0 + c) Z.H₂.lists.reach
      A * (B₁.ent (Z.z₁ - u) Z.J₁ - B₂.ent (Z.z₂ - u) Z.J₂)) = 0 := by
  classical
  let R := longTestFiber S q
  have Xu : u ≤ X := by have := wyX.1; omega
  have Yu : u ≤ Y := by have := wyY.1; omega
  have Xend : X + T ≤ N := by have := wyX.2; omega
  have Yend : Y + T ≤ N := by have := wyY.2; omega
  have each : ∀ r : {r // r ∈ R},
      let A := Fu u ((X : ZMod b) + r.val) - Fu u (r.val + u)
      let Z := P r
      let B₁ := Z.H₁.pair.turn.board (0 + c) Z.H₁.lists.reach
      let B₂ := Z.H₂.pair.turn.board (0 + c) Z.H₂.lists.reach
      A * (B₁.ent (Z.z₁ - u) Z.J₁ - B₂.ent (Z.z₂ - u) Z.J₂) =
        A * (domEntry (b + c) F h.left (X - u) (X + T) -
          domEntry (b + c) F h.left (Y - u) (Y + T)) := by
    intro r
    let Z := P r
    have dir := long_grid_direction (b := b) S.width r.val
    have eq := long_fiber_pair_first Z.H₁ Z.H₂ growth (u := u) Tc dir.1 dir.2.1
      Z.I₁0 Z.I₁l Z.J₁0 Z.J₁l Z.I₂0 Z.I₂l Z.J₂0 Z.J₂l Z.ei₁ Z.ej₁ Z.ei₂ Z.ej₂
      Z.place₁ Z.place₂ Xu Yu Xend Yend same Z.rp₁ Z.rp₂ Z.nt₁ Z.nt₂ Z.sm₁ Z.sm₂
    dsimp only at eq ⊢
    rw [dir.2.2] at eq
    have step : ((r.val + (c : ZMod b)) - c) = r.val := by ring
    rw [show (X : ZMod b) + (r.val + (c : ZMod b)) - c = X + r.val by ring,
      step] at eq
    exact eq
  have mean := long_grid_lost_coefficient_mean h S (u := u) (X : ZMod b) q
    (by simpa only [map_natCast] using lost)
  change (∑ r ∈ R.attach, _) = 0
  calc
    (∑ r ∈ R.attach, _) =
        ∑ r ∈ R.attach,
          (Fu u ((X : ZMod b) + r.val) - Fu u (r.val + u)) *
            (domEntry (b + c) F h.left (X - u) (X + T) -
              domEntry (b + c) F h.left (Y - u) (Y + T)) := by
      exact Finset.sum_congr rfl fun r _ => each r
    _ = (∑ r ∈ R, (Fu u ((X : ZMod b) + r) - Fu u (r + u))) *
          (domEntry (b + c) F h.left (X - u) (X + T) -
            domEntry (b + c) F h.left (Y - u) (Y + T)) := by
      rw [Finset.sum_mul]
      exact Finset.sum_attach R (fun r : ZMod b =>
        (Fu u ((X : ZMod b) + r) - Fu u (r + u)) *
          (domEntry (b + c) F h.left (X - u) (X + T) -
            domEntry (b + c) F h.left (Y - u) (Y + T)))
    _ = 0 := by rw [show (∑ r ∈ R, (Fu u ((X : ZMod b) + r) - Fu u (r + u))) = 0 from mean,
      zero_mul]

/-- At a nonlost grade, each real selected first-arm pair is killed by the already
compared higher reach; no fixed pair of derivative domains is required. -/
theorem long_fiber_nonlost_first_each (S : ShorterLists h 0 b c d Fu)
    (growth : OffsetGrowth Fu 0 d b) {X Y T u : ℕ}
    (Tc : c < T) (ub : u < b)
    (wyX : InWindow N b T X) (wyY : InWindow N b T Y)
    (same : (X : ZMod b) = Y) (nonlost : (X : ZMod d) ≠ u) (q : ZMod d)
    (P : ∀ r : {r // r ∈ longTestFiber S q},
      LongFiberFirstPlacement h b c d Fu X Y T (longGridDirection c r.val))
    (higher : PrivCompared S.dvd N c
      (fun U z => domEntry (b + c) F h.left z (z + U)) (T + u)) :
    ∀ r : {r // r ∈ longTestFiber S q}, (P r).term u r.val = 0 := by
  have Xu : u ≤ X := by have := wyX.1; omega
  have Yu : u ≤ Y := by have := wyY.1; omega
  have Xend : X + T ≤ N := by have := wyX.2; omega
  have Yend : Y + T ≤ N := by have := wyY.2; omega
  have diffSame : ((X - u : ℕ) : ZMod b) = ((Y - u : ℕ) : ZMod b) := by
    rw [Nat.cast_sub Xu, Nat.cast_sub Yu, same]
  have dp : ((X - u : ℕ) : ZMod d) ≠ 0 := by
    rw [Nat.cast_sub Xu, sub_ne_zero]
    exact nonlost
  have bp : ((X - u : ℕ) : ZMod b) ≠ 0 := by
    intro zero
    apply dp
    exact (ZMod.natCast_eq_zero_iff _ _).2
      (S.dvd.trans ((ZMod.natCast_eq_zero_iff _ _).1 zero))
  have eq := higher _ _ (by have := wyX.2; omega) (by have := wyY.2; omega)
    diffSame bp (Or.inl dp)
  dsimp only at eq
  rw [show X - u + (T + u) = X + T by omega,
    show Y - u + (T + u) = Y + T by omega] at eq
  intro r
  let Z := P r
  have dir := long_grid_direction (b := b) S.width r.val
  have transfer := long_fiber_pair_first Z.H₁ Z.H₂ growth (u := u) Tc dir.1 dir.2.1
    Z.I₁0 Z.I₁l Z.J₁0 Z.J₁l Z.I₂0 Z.I₂l Z.J₂0 Z.J₂l Z.ei₁ Z.ej₁ Z.ei₂ Z.ej₂
    Z.place₁ Z.place₂ Xu Yu Xend Yend same Z.rp₁ Z.rp₂ Z.nt₁ Z.nt₂ Z.sm₁ Z.sm₂
  dsimp only [LongFiberFirstPlacement.term]
  dsimp only at transfer
  rw [dir.2.2] at transfer
  have shift : (r.val + (c : ZMod b)) - c + u = r.val + u := by ring
  rw [show (X : ZMod b) + (r.val + (c : ZMod b)) - c = X + r.val by ring, shift] at transfer
  rw [transfer, eq, sub_self, mul_zero]

/-- On an active mixed-column fiber, every selected pair has zero weighted second-arm
difference at a previously compared higher reach. Domains may vary independently with
the lift, and the real private row is retained in each. -/
theorem long_fiber_second_each (S : ShorterLists h 0 b c d Fu)
    (growth : OffsetGrowth Fu 0 d b) {X Y T u : ℕ}
    (Tc : c < T) (ub : u < b)
    (wyX : InWindow N b T X) (wyY : InWindow N b T Y)
    (same : (X : ZMod b) = Y) (grid : ((X + T : ℕ) : ZMod b) = c)
    (q : ZMod d) (active : q ≠ -(X : ZMod d))
    (P : ∀ r : {r // r ∈ longTestFiber S q},
      LongFiberFirstPlacement h b c d Fu X Y T (longGridDirection c r.val))
    (higher : PrivCompared S.dvd N c
      (fun U z => domEntry (b + c) F h.left z (z + U)) (T + u)) :
    ∀ r : {r // r ∈ longTestFiber S q}, (P r).secondTerm u r.val = 0 := by
  intro r
  let Z := P r
  let t := longGridDirection c r.val
  have fr : ZMod.castHom S.dvd (ZMod d) r.val = q := (Finset.mem_filter.mp r.property).2
  have dir := long_grid_direction (b := b) S.width r.val
  have db := Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne b)) S.dvd
  have step := S.step
  have fitX : c ≤ X + t := by have := wyX.1; omega
  have fitY : c ≤ Y + t := by have := wyY.1; omega
  have globalpriv : ((X + t - c : ℕ) : ZMod d) ≠ 0 := by
    have phase : ((X + t - c : ℕ) : ZMod d) = (X : ZMod d) + q := by
      have cast := congrArg (ZMod.castHom S.dvd (ZMod d)) dir.2.2
      simp only [map_natCast, map_add, fr] at cast
      rw [Nat.cast_sub fitX, Nat.cast_add, cast]
      ring
    rw [phase]
    intro zero
    exact active (by linear_combination zero)
  have g : (X : ZMod b) + T = c := by simpa only [Nat.cast_add] using grid
  have g₁ : (Z.J₁ : ZMod b) = c := by rw [Z.H₁.test_column_residue Z.ej₁ Z.place₁, g]
  have g₂ : (Z.J₂ : ZMod b) = c := by
    rw [Z.H₂.test_column_residue Z.ej₂ Z.place₂, ← same, g]
  have eq := long_fiber_pair_second Z.H₁ Z.H₂ S growth Tc dir.1 dir.2.1 ub
    Z.I₁0 Z.I₁l Z.J₁0 Z.J₁l Z.I₂0 Z.I₂l Z.J₂0 Z.J₂l Z.ei₁ Z.ej₁ Z.ei₂ Z.ej₂
    Z.place₁ Z.place₂ fitX fitY wyX wyY same Z.rp₁ Z.rp₂ g₁ g₂ globalpriv Z.sm₁ Z.sm₂ higher
  dsimp only [LongFiberFirstPlacement.secondTerm]
  dsimp only at eq
  rw [dir.2.2] at eq
  have shift : (r.val + (c : ZMod b)) - c + u = r.val + u := by ring
  rw [shift] at eq
  exact eq


/-- The complete paired physical moving contribution has zero fiber mean even if the
selected domain pair changes at every lift. Missing local inputs and the wrapping-axis
multiplier are handled on the actual boards. -/
theorem long_fiber_actual_moving_mean (S : ShorterLists h 0 b c d Fu)
    (growth : OffsetGrowth Fu 0 d b) {X Y T u : ℕ}
    (Tc : c < T) (u0 : 0 < u) (ub : u < b)
    (wyX : InWindow N b T X) (wyY : InWindow N b T Y)
    (same : (X : ZMod b) = Y) (grid : ((X + T : ℕ) : ZMod b) = c)
    (q : ZMod d) (active : q ≠ -(X : ZMod d))
    (P : ∀ r : {r // r ∈ longTestFiber S q},
      LongFiberFirstPlacement h b c d Fu X Y T (longGridDirection c r.val))
    (higher : PrivCompared S.dvd N c
      (fun U z => domEntry (b + c) F h.left z (z + U)) (T + u)) :
    (∑ r ∈ (longTestFiber S q).attach, (P r).actualMoving u) = 0 := by
  have first : (∑ r ∈ (longTestFiber S q).attach, (P r).term u r.val) = 0 := by
    by_cases lost : (X : ZMod d) = u
    · simpa only [LongFiberFirstPlacement.term] using
        long_fiber_lost_first_mean S growth Tc u0 ub wyX wyY same lost q P
    · exact Finset.sum_eq_zero fun r _ =>
        long_fiber_nonlost_first_each S growth Tc ub wyX wyY same lost q P higher r
  have second : (∑ r ∈ (longTestFiber S q).attach, (P r).secondTerm u r.val) = 0 :=
    Finset.sum_eq_zero fun r _ =>
      long_fiber_second_each S growth Tc ub wyX wyY same grid q active P higher r
  calc
    (∑ r ∈ (longTestFiber S q).attach, (P r).actualMoving u) =
        ∑ r ∈ (longTestFiber S q).attach, ((P r).term u r.val + (P r).secondTerm u r.val) := by
      refine Finset.sum_congr rfl fun r _ => ?_
      exact (P r).measured_eq S r.val Tc u0 ub same grid
    _ = 0 := by rw [Finset.sum_add_distrib, first, second, add_zero]

/-- At a positive grade with `b≤T+u`, the complete actual ordered-arm sum vanishes on
independently selected domains. The fixed entries are genuine padded zeros because the
produced active fiber avoids the `-c` direction class. -/
theorem long_fiber_actual_ordered_mean (S : ShorterLists h 0 b c d Fu)
    (growth : OffsetGrowth Fu 0 d b) {X Y T u : ℕ}
    (Tc : c < T) (u0 : 0 < u) (ub : u < b) (adjusted : b ≤ T + u)
    (wyX : InWindow N b T X) (wyY : InWindow N b T Y)
    (same : (X : ZMod b) = Y) (grid : ((X + T : ℕ) : ZMod b) = c)
    (q : ZMod d) (active : q ≠ -(X : ZMod d)) (qne : q ≠ -(c : ZMod d))
    (P : ∀ r : {r // r ∈ longTestFiber S q},
      LongFiberFirstPlacement h b c d Fu X Y T (longGridDirection c r.val))
    (higher : PrivCompared S.dvd N c
      (fun U z => domEntry (b + c) F h.left z (z + U)) (T + u)) :
    (∑ r ∈ (longTestFiber S q).attach, (P r).orderedTerm u) = 0 := by
  have moving := long_fiber_actual_moving_mean S growth Tc u0 ub wyX wyY same grid q active P higher
  calc
    (∑ r ∈ (longTestFiber S q).attach, (P r).orderedTerm u) =
        ∑ r ∈ (longTestFiber S q).attach, (P r).actualMoving u := by
      refine Finset.sum_congr rfl fun r _ => ?_
      have fr : ZMod.castHom S.dvd (ZMod d) r.val = q := (Finset.mem_filter.mp r.property).2
      have tlt := wrap_direction_lt h S q qne r.val fr
      rw [(P r).ordered_decomposition, (P r).fixed_zero u (by omega), add_zero]
    _ = 0 := moving

/-- For two nonzero physical mixed targets at `T≥b`, the measured hypotheses produce
an active moving fiber, select actual deepest domains independently for every lift, and
prove equality of the two canonical targets. -/
theorem long_fiber_high_compared_nonzero (S : ShorterLists h 0 b c d Fu)
    (growth : OffsetGrowth Fu 0 d b) (place : LongInterval F N b c d)
    {X Y T : ℕ} (Tc : c < T) (Tb : b ≤ T)
    (wyX : InWindow N b T X) (wyY : InWindow N b T Y)
    (same : (X : ZMod b) = Y) (grid : ((X + T : ℕ) : ZMod b) = c)
    (startpriv : (X : ZMod d) ≠ 0)
    (retainedX : domEntry (b + c) F h.left X (X + T) ≠ 0)
    (retainedY : domEntry (b + c) F h.left Y (Y + T) ≠ 0)
    (two : ∀ v v', InWindow N b T v → InWindow N b T v' → (v : ZMod b) = v' →
      (v : ZMod d) ≠ 0 → (v : ZMod d) + T ≠ c →
      domEntry (b + c) F h.left v (v + T) =
        domEntry (b + c) F h.left v' (v' + T))
    (higher : ∀ u, 0 < u → u < b →
      PrivCompared S.dvd N c (fun U z => domEntry (b + c) F h.left z (z + U)) (T + u)) :
    domEntry (b + c) F h.left X (X + T) = domEntry (b + c) F h.left Y (Y + T) := by
  classical
  have priv : ZMod.castHom S.dvd (ZMod d) (X : ZMod b) ≠ 0 := by
    simpa only [map_natCast] using startpriv
  obtain ⟨q, q0, active, qc, r₀, fr₀, moved⟩ := wrap_exists_moving_fiber h S (X : ZMod b) priv
  have active' : q ≠ -(X : ZMod d) := by simpa only [map_natCast] using active
  obtain ⟨P⟩ := long_fiber_actual_first_family S growth place Tc wyX wyY same q
    active' retainedX retainedY
  let R := longTestFiber S q
  let f := fun u : ℕ => ∑ r ∈ R.attach, (P r).orderedTerm u
  have total : (∑ u ∈ Finset.range b, f u) = 0 := by
    dsimp only [f]
    rw [Finset.sum_comm]
    exact Finset.sum_eq_zero fun r _ => (P r).ordered_sum_zero S growth r.val Tc same
  have b0 := Nat.pos_of_ne_zero (NeZero.ne b)
  have positive : (∑ u ∈ Finset.range (b - 1), f (u + 1)) = 0 := by
    refine Finset.sum_eq_zero fun u hu => ?_
    have u0 : 0 < u + 1 := by omega
    have ub : u + 1 < b := by have := Finset.mem_range.mp hu; omega
    exact long_fiber_actual_ordered_mean S growth Tc u0 ub (by omega) wyX wyY same grid q
      active' qc P (higher _ u0 ub)
  have bs : b - 1 + 1 = b := by omega
  rw [← bs, Finset.sum_range_succ', positive, zero_add] at total
  have leadzero : (∑ r ∈ R.attach, (P r).orderedTerm 0) = 0 := total
  have leadEq : ∀ r : {r // r ∈ R},
      (P r).orderedTerm 0 = (Fu 0 ((X : ZMod b) + r.val) - Fu 0 r.val) *
        (domEntry (b + c) F h.left X (X + T) -
          domEntry (b + c) F h.left Y (Y + T)) := by
    intro r
    have fr : ZMod.castHom S.dvd (ZMod d) r.val = q := (Finset.mem_filter.mp r.property).2
    exact (P r).leading_ordered_global S growth place r.val q Tb wyX wyY same grid fr q0 qc
      active' retainedX retainedY two
  have canonicalSum : (∑ r ∈ R.attach,
      (Fu 0 ((X : ZMod b) + r.val) - Fu 0 r.val) *
        (domEntry (b + c) F h.left X (X + T) -
          domEntry (b + c) F h.left Y (Y + T))) = 0 := by
    rw [← Finset.sum_congr rfl (fun r _ => leadEq r)]
    exact leadzero
  obtain ⟨L, lists, -⟩ := shorter_lists S
  have lead : ∀ z : ZMod b, Fu 0 z = L (ZMod.castHom S.dvd (ZMod d) z) := fun z =>
    lists.leading z
  let δ := Fu 0 ((X : ZMod b) + r₀) - Fu 0 r₀
  have δne : δ ≠ 0 := sub_ne_zero.mpr moved
  have constant : ∀ r : {r // r ∈ R}, Fu 0 ((X : ZMod b) + r.val) - Fu 0 r.val = δ := by
    intro r
    have fr : ZMod.castHom S.dvd (ZMod d) r.val = q := (Finset.mem_filter.mp r.property).2
    dsimp [δ]
    simp only [lead, map_add, fr, fr₀]
  have factored : (R.attach.card : HField) * (δ *
      (domEntry (b + c) F h.left X (X + T) - domEntry (b + c) F h.left Y (Y + T))) = 0 := by
    have e : (∑ r ∈ R.attach,
        (Fu 0 ((X : ZMod b) + r.val) - Fu 0 r.val) *
          (domEntry (b + c) F h.left X (X + T) - domEntry (b + c) F h.left Y (Y + T))) =
        (R.attach.card : HField) * (δ *
          (domEntry (b + c) F h.left X (X + T) - domEntry (b + c) F h.left Y (Y + T))) := by
      rw [Finset.sum_congr rfl (fun r _ => by rw [constant r]), Finset.sum_const, nsmul_eq_mul]
    exact e.symm.trans canonicalSum
  have cardne : (R.attach.card : HField) ≠ 0 := by
    have nonempty : R.Nonempty := ⟨r₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fr₀⟩⟩
    exact Nat.cast_ne_zero.mpr (by simpa only [Finset.card_attach] using nonempty.card_pos.ne')
  exact sub_eq_zero.mp
    ((mul_eq_zero.mp ((mul_eq_zero.mp factored).resolve_left cardne)).resolve_left δne)

end SkewExistenceAyb.Offsets
