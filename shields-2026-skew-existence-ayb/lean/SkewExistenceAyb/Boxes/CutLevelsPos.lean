/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Boxes.CutLevels

/-!
# The level arguments of `lem:two-cuts` at positive remainder

The deductions from `eq:cut-difference` in the proof of `lem:two-cuts` for `c > 0`: the
differences `D` of the individual entries vanish, both when `B 0 = 0` and when `B 0 ≠ 0`.  The
identities are hypotheses here (`PosCutData`); **they are not derived from the matrices**, and
`lem:two-cuts` is not proved.

* `cut_differences_vanish_zero`: the case `B 0 = 0`.
* `progression_vanishes`: the recurrence at `B 0 ≠ 0` with a terminal zero, outside the
  alternating ratio.
* `cut_differences_vanish_ne`: the case `B 0 ≠ 0`, from the relation on the row phase `c`.

**Differs from the paper's route.**  At `B 0 = 0` the increments are paired after one comparison,
`c - x ≡ 0`.
-/

namespace SkewExistenceAyb.Boxes

open Function Finset

variable {K : Type*} [Field K] [CharZero K]

/-- The data of `eq:cut-difference` at `0 < c < b`: `B` has least period `b` and is odd about `c`;
`D` lives on the positions of `[1, R)` with both endpoints private, is symmetric under the turn
`x ↦ R - x`, and satisfies both identities, the step `h = b` being available at `T > 0`.  Here
`R = N - b - T` with `N ≡ c` modulo `b`. -/
structure PosCutData (b c T R : ℕ) (B : ZMod b → K) (D : ℕ → K) : Prop where
  c_pos : 0 < c
  c_lt : c < b
  T_lt : T < b
  least : ∀ p, Periodic B p → p = 0
  odd : ∀ i, B (c - i) = -B i
  long : 3 * b + c < R
  turnR : (R : ZMod b) = c - T
  support : ∀ x : ℕ, D x ≠ 0 → 0 < x ∧ x < R ∧ (x : ZMod b) ≠ 0 ∧ (x : ZMod b) + T ≠ c
  turn : ∀ x : ℕ, D x ≠ 0 → D (R - x) ≠ 0
  diagonal : ∀ x : ℕ, (B x + B ((x : ZMod b) + T)) * D x = 0
  step : ∀ x h : ℕ, 0 < x → (x : ZMod b) ≠ 0 → (x : ZMod b) + T ≠ c → 0 < h →
    h < b ∨ (h = b ∧ 0 < T) → x + h < R → (x : ZMod b) + h ≠ 0 →
    (B ((x : ZMod b) + h) - B h) * D x + (B ((x : ZMod b) + T) + B h) * D (x + h) = 0

omit [CharZero K] [Field K] in
/-- A set closed under a translation and containing it contains zero. -/
private theorem zero_of_closed {G : Type*} [AddCommGroup G] [Finite G] (S : G → Prop) (t : G)
    (h : ∀ j, S j → S (j + t)) (st : S t) : S 0 := by
  have it : ∀ m : ℕ, S (t + m • t) := by
    intro m
    induction m with
    | zero => simpa using st
    | succ m ih =>
      rw [succ_nsmul, ← add_assoc]
      exact h _ ih
  have e : t + (addOrderOf t - 1) • t = 0 := by
    rw [← succ_nsmul', Nat.sub_add_cancel (addOrderOf_pos t), addOrderOf_nsmul_eq_zero]
  exact e ▸ it _

omit [CharZero K] [Field K] in
/-- A set closed under a translation is closed under its inverse. -/
private theorem back_of_closed {G : Type*} [AddCommGroup G] [Finite G] (S : G → Prop) (t : G)
    (h : ∀ j, S j → S (j + t)) (j : G) (hj : S (j + t)) : S j := by
  have it : ∀ m : ℕ, S (j + t + m • t) := by
    intro m
    induction m with
    | zero => simpa using hj
    | succ m ih =>
      rw [succ_nsmul, ← add_assoc]
      exact h _ ih
  have e : j + t + (addOrderOf t - 1) • t = j := by
    rw [add_assoc, ← succ_nsmul', Nat.sub_add_cancel (addOrderOf_pos t),
      addOrderOf_nsmul_eq_zero, add_zero]
  exact e ▸ it _

/-- In a finite cycle, two elements generating disjoint subgroups lie in the subgroup of their
sum. -/
private theorem mem_of_disjoint {b : ℕ} [NeZero b] (r s : ZMod b)
    (dis : ∀ j, j ∈ AddSubgroup.zmultiples r → j ∈ AddSubgroup.zmultiples s → j = 0) :
    ∃ k : ℕ, k • (r + s) = r := by
  set a := addOrderOf r with ha
  set n := addOrderOf s with hn
  have a0 : 0 < a := addOrderOf_pos r
  have n0 : 0 < n := addOrderOf_pos s
  have cop : Nat.Coprime a n := by
    by_contra c
    obtain ⟨q, qp, qa, qn⟩ := Nat.Prime.not_coprime_iff_dvd.1 c
    have : Fact q.Prime := ⟨qp⟩
    have oa : addOrderOf ((a / q) • r) = q := by
      rw [addOrderOf_nsmul_of_dvd (Nat.div_pos (Nat.le_of_dvd a0 qa) qp.pos).ne'
        (Nat.div_dvd_of_dvd qa), ← ha, Nat.div_div_self qa a0.ne']
    have os : addOrderOf ((n / q) • s) = q := by
      rw [addOrderOf_nsmul_of_dvd (Nat.div_pos (Nat.le_of_dvd n0 qn) qp.pos).ne'
        (Nat.div_dvd_of_dvd qn), ← hn, Nat.div_div_self qn n0.ne']
    set u := (a / q) • r with hu
    set w := (n / q) • s with hw
    -- the elements killed by `q` are the multiples of `u`
    classical
    have sub : (univ.filter fun z : ZMod b => q • z = 0)
        = (range q).image fun k => k • u := by
      symm
      refine eq_of_subset_of_card_le (fun z hz => ?_) ?_
      · obtain ⟨k, -, rfl⟩ := mem_image.1 hz
        rw [mem_filter]
        refine ⟨mem_univ _, ?_⟩
        rw [smul_comm, ← oa, addOrderOf_nsmul_eq_zero, smul_zero]
      · rw [card_image_of_injOn, card_range]
        · exact IsAddCyclic.card_nsmul_eq_zero_le qp.pos
        · intro k1 h1 k2 h2 e
          rw [coe_range, Set.mem_Iio] at h1 h2
          exact nsmul_injOn_Iio_addOrderOf (x := u) (by rwa [Set.mem_Iio, oa])
            (by rwa [Set.mem_Iio, oa]) e
    have wm : w ∈ (range q).image fun k => k • u := by
      rw [← sub, mem_filter]
      exact ⟨mem_univ _, by rw [← os, addOrderOf_nsmul_eq_zero]⟩
    obtain ⟨k, -, e⟩ := mem_image.1 wm
    have : w = 0 := by
      refine dis w ?_ (nsmul_mem (AddSubgroup.mem_zmultiples s) _)
      rw [← e]
      exact nsmul_mem (nsmul_mem (AddSubgroup.mem_zmultiples r) _) _
    rw [this, addOrderOf_zero] at os
    exact qp.one_lt.ne os
  obtain ⟨k, kn, ka⟩ := Nat.chineseRemainder cop 1 0
  refine ⟨k, ?_⟩
  have h1 : k • r = r := by
    conv_rhs => rw [← one_nsmul r]
    exact nsmul_eq_nsmul_iff_modEq.2 kn
  have h2 : k • s = 0 := by
    rw [← addOrderOf_dvd_iff_nsmul_eq_zero, ← hn]
    exact Nat.modEq_zero_iff_dvd.1 ka
  rw [nsmul_add, h1, h2, add_zero]

/-- **No difference survives at `B 0 = 0`** (`lem:two-cuts`). -/
theorem cut_differences_vanish_zero {b c T R : ℕ} [NeZero b] {B : ZMod b → K} {D : ℕ → K}
    (H : PosCutData b c T R B D) (B0 : B 0 = 0) : ∀ x, D x = 0 := by
  have long := H.long
  have cp := H.c_pos
  have cb := H.c_lt
  have b0 := NeZero.pos b
  have two : ∀ v : K, v = -v → v = 0 := fun v e => by
    have : (2 : K) * v = 0 := by linear_combination e
    exact (mul_eq_zero.1 this).resolve_left two_ne_zero
  have level : ∀ x, D x ≠ 0 → B ((x : ZMod b) + T) = -B x := fun x hx => by
    have := (mul_eq_zero.1 (H.diagonal x)).resolve_right hx
    linear_combination this
  have vp : ∀ j : ZMod b, j ≠ 0 → 0 < j.val := fun j j0 =>
    Nat.pos_of_ne_zero fun e => j0 ((ZMod.val_eq_zero j).1 e)
  -- a step from a position below `2 b`, by a nonzero residue
  have stepr : ∀ y : ℕ, y < 2 * b → D y ≠ 0 → ∀ j : ZMod b, j ≠ 0 → (y : ZMod b) + j ≠ 0 →
      (B (y + j) - B j) * D y + (-B y + B j) * D (y + j.val) = 0 := by
    intro y yb hy j j0 land
    obtain ⟨y0, -, y1, y2⟩ := H.support y hy
    have jv := vp j j0
    have jb := ZMod.val_lt j
    have e := H.step y j.val y0 y1 y2 jv (Or.inl jb) (by omega) (by rwa [ZMod.natCast_zmod_val])
    rwa [ZMod.natCast_zmod_val, level y hy] at e
  -- an active residue with a nonzero level has a representative below `b`
  have down : ∀ x, D x ≠ 0 → B x ≠ 0 → ∃ y, y < b ∧ D y ≠ 0 ∧ (y : ZMod b) = x := by
    intro x
    induction x using Nat.strong_induction_on with
    | _ x ih =>
      intro hx hB
      obtain ⟨x0, xR, x1, x2⟩ := H.support x hx
      rcases lt_or_ge x b with c' | c'
      · exact ⟨x, c', hx, rfl⟩
      have xb : x ≠ b := fun e => x1 (by rw [e, ZMod.natCast_self])
      have e : ((x - b : ℕ) : ZMod b) = x := by
        rw [Nat.cast_sub c', ZMod.natCast_self, sub_zero]
      have T0 : 0 < T := by
        refine Nat.pos_of_ne_zero fun t => hB (two _ ?_)
        have := level x hx
        rwa [t, Nat.cast_zero, add_zero] at this
      have s := H.step (x - b) b (by omega) (e.symm ▸ x1) (e.symm ▸ x2) b0
        (Or.inr ⟨rfl, T0⟩) (by omega) (by rw [ZMod.natCast_self, add_zero, e]; exact x1)
      rw [ZMod.natCast_self, add_zero, e, B0, sub_zero, add_zero, level x hx,
        Nat.sub_add_cancel c'] at s
      have : B x * (D (x - b) - D x) = 0 := by linear_combination s
      have same := sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left hB)
      obtain ⟨y, yb, hy, ey⟩ := ih (x - b) (by omega) (same ▸ hx) (by rwa [e])
      exact ⟨y, yb, hy, ey.trans e⟩
  -- no active position has a nonzero level
  have nonzero : ∀ x, D x ≠ 0 → B x = 0 := by
    intro x0 hx0
    by_contra ne0
    obtain ⟨y, yb, hy, ey⟩ := down x0 hx0 ne0
    have vne : B y ≠ 0 := by rwa [ey]
    obtain ⟨y0, -, y1, y2⟩ := H.support y hy
    set r : ZMod b := (y : ZMod b) with hr
    set v := B r with hv
    -- the level `v` with zero adjoined is invariant by an active residue of level `v`
    have inv : ∀ z : ℕ, z < 2 * b → D z ≠ 0 → ∀ j : ZMod b, j ≠ 0 → B j = B z →
        (z : ZMod b) + j ≠ 0 → B (z + j) = B z := by
      intro z zb hz j j0 ej land
      have s := stepr z zb hz j j0 land
      rw [ej, neg_add_cancel, zero_mul, add_zero] at s
      exact sub_eq_zero.1 ((mul_eq_zero.1 s).resolve_right hz)
    have closedv : ∀ z : ℕ, z < 2 * b → D z ≠ 0 → B z ≠ 0 → ∀ j : ZMod b,
        (j = 0 ∨ B j = B z) → (j + z = 0 ∨ B (j + z) = B z) := by
      intro z zb hz zne j hj
      rcases hj with rfl | hj
      · exact Or.inr (by rw [zero_add])
      by_cases land : j + (z : ZMod b) = 0
      · exact Or.inl land
      have j0 : j ≠ 0 := fun e => zne (by rw [← hj, e, B0])
      exact Or.inr (by rw [add_comm]; exact inv z zb hz j j0 hj (by rwa [add_comm]))
    have T_v := closedv y (by omega) hy vne
    have mults : ∀ z : ℕ, z < 2 * b → D z ≠ 0 → B z ≠ 0 → ∀ k : ℕ,
        k • (z : ZMod b) = 0 ∨ B (k • (z : ZMod b)) = B z := by
      intro z zb hz zne k
      induction k with
      | zero => exact Or.inl (zero_nsmul _)
      | succ k ih =>
        rw [succ_nsmul]
        exact closedv z zb hz zne _ ih
    have zm : ∀ z : ℕ, z < 2 * b → D z ≠ 0 → B z ≠ 0 → ∀ j ∈ AddSubgroup.zmultiples (z : ZMod b),
        j = 0 ∨ B j = B z := by
      intro z zb hz zne j hj
      rw [← mem_multiples_iff_mem_zmultiples] at hj
      obtain ⟨k, rfl⟩ := AddSubmonoid.mem_multiples_iff j _ |>.1 hj
      exact mults z zb hz zne k
    -- a second nonzero level is impossible
    have one : ∀ z : ℕ, z < b → D z ≠ 0 → B z ≠ 0 → B z = v := by
      intro z zb hz zne
      by_contra wv
      obtain ⟨z0, -, z1, z2⟩ := H.support z hz
      set s : ZMod b := (z : ZMod b) with hs
      set w := B s with hw
      have s0 : s ≠ 0 := z1
      have dis : ∀ j, j ∈ AddSubgroup.zmultiples r → j ∈ AddSubgroup.zmultiples s → j = 0 := by
        intro j jr js
        rcases zm y (by omega) hy vne j jr with a | a
        · exact a
        rcases zm z (by omega) hz zne j js with a' | a'
        · exact a'
        exact absurd (a'.symm.trans a) wv
      obtain ⟨k, kr⟩ := mem_of_disjoint r s dis
      have rs0 : r + s ≠ 0 := by
        intro e
        rw [e, nsmul_zero] at kr
        exact y1 kr.symm
      have nv : B (r + s) ≠ v := by
        intro e
        have : r + s = 0 ∨ B (r + s) = v := Or.inr e
        have := back_of_closed (fun j => j = 0 ∨ B j = v) r T_v s (by rwa [add_comm])
        rcases this with a | a
        · exact s0 a
        · exact wv a
      have nw : B (r + s) ≠ w := by
        intro e
        have T_w := closedv z (by omega) hz zne
        have : r + s = 0 ∨ B (r + s) = w := Or.inr e
        rcases back_of_closed (fun j => j = 0 ∨ B j = w) s T_w r this with a | a
        · exact y1 a
        · exact wv (a.symm)
      have sv := vp s s0
      have sb := ZMod.val_lt s
      have e1 := stepr y (by omega) hy s s0 rs0
      have Dz : D (y + s.val) ≠ 0 := by
        intro d
        rw [d, mul_zero, add_zero] at e1
        exact nw (sub_eq_zero.1 ((mul_eq_zero.1 e1).resolve_right hy))
      have cz : ((y + s.val : ℕ) : ZMod b) = r + s := by
        rw [Nat.cast_add, ZMod.natCast_zmod_val]
      by_cases u0 : B (r + s) = 0
      · -- the zero level is invariant by `r + s`
        have zT : B (r + s + T) = 0 := by
          have := level _ Dz
          rwa [cz, u0, neg_zero] at this
        have zinv : ∀ j : ZMod b, B j = 0 → B (j + (r + s)) = 0 := by
          intro j jz
          by_cases j0 : j = 0
          · rw [j0, zero_add, u0]
          by_cases land : (r + s) + j = 0
          · rw [add_comm, land, B0]
          have e := stepr (y + s.val) (by omega) Dz j j0 (by rwa [cz])
          rw [cz, jz, sub_zero, add_zero, u0, neg_zero, zero_mul, add_zero] at e
          rw [add_comm]
          exact (mul_eq_zero.1 e).resolve_right Dz
        have zk : ∀ i : ℕ, B (i • (r + s)) = 0 := by
          intro i
          induction i with
          | zero => rw [zero_nsmul, B0]
          | succ i ih =>
            rw [succ_nsmul]
            exact zinv _ ih
        exact vne (hv ▸ kr ▸ zk k)
      · -- a nonzero level at `r + s` would be both `v` and another
        have zne' : B ((y + s.val : ℕ) : ZMod b) ≠ 0 := by rwa [cz]
        have zb' : y + s.val < 2 * b := by omega
        have := mults _ zb' Dz zne' k
        rw [cz, kr] at this
        rcases this with a | a
        · exact y1 a
        · exact nv a.symm
    -- every level is preserved
    have other : ∀ h : ZMod b, ¬(h = 0 ∨ B h = v) → B (r + h) = B h := by
      intro h hh
      have h0 : h ≠ 0 := fun e => hh (Or.inl e)
      have hv' : B h ≠ v := fun e => hh (Or.inr e)
      have land : r + h ≠ 0 := by
        intro e
        refine hh (back_of_closed (fun j => j = 0 ∨ B j = v) r T_v h ?_)
        exact Or.inl (by rwa [add_comm])
      have e1 := stepr y (by omega) hy h h0 land
      have hb := ZMod.val_lt h
      have cz : ((y + h.val : ℕ) : ZMod b) = r + h := by
        rw [Nat.cast_add, ZMod.natCast_zmod_val]
      by_contra ne
      have Dz : D (y + h.val) ≠ 0 := by
        intro d
        rw [d, mul_zero, add_zero] at e1
        exact ne (sub_eq_zero.1 ((mul_eq_zero.1 e1).resolve_right hy))
      have uv : B (r + h) ≠ 0 → B (r + h) = v := by
        intro u0
        obtain ⟨z, zb, hz, ez⟩ := down _ Dz (by rwa [cz])
        rw [cz] at ez
        have := one z zb hz (by rwa [ez])
        rwa [ez] at this
      by_cases u0 : B (r + h) = 0
      swap
      · exact hh (back_of_closed (fun j => j = 0 ∨ B j = v) r T_v h
          (Or.inr (by rw [add_comm]; exact uv u0)))
      have zT : B (r + h + T) = 0 := by
        have := level _ Dz
        rwa [cz, u0, neg_zero] at this
      have Bmr : -r = 0 ∨ B (-r) = v :=
        back_of_closed (fun j => j = 0 ∨ B j = v) r T_v (-r) (Or.inl (neg_add_cancel r))
      have mr0 : -r ≠ 0 := neg_ne_zero.2 y1
      have e2 := stepr (y + h.val) (by omega) Dz (-r) mr0 (by
        rw [cz]
        intro c'
        exact h0 (by linear_combination c'))
      rw [cz, show r + h + -r = h by ring, u0, neg_zero, zero_add,
        Bmr.resolve_left mr0] at e2
      have D2 : D (y + h.val + (-r).val) ≠ 0 := by
        intro d
        rw [d, mul_zero, add_zero] at e2
        exact hv' (sub_eq_zero.1 ((mul_eq_zero.1 e2).resolve_right Dz))
      have c2 : ((y + h.val + (-r).val : ℕ) : ZMod b) = h := by
        rw [Nat.cast_add, cz, ZMod.natCast_zmod_val]
        ring
      have Bh : B h = 0 := by
        by_contra w0
        obtain ⟨z, zb, hz, ez⟩ := down _ D2 (by rwa [c2])
        rw [c2] at ez
        have := one z zb hz (by rwa [ez])
        rw [ez] at this
        exact hv' this
      exact ne (by rw [u0, Bh])
    -- the increments are at `0` and `-r` only
    have inc : ∀ h : ZMod b, h ≠ 0 → h ≠ -r → B (r + h) = B h := by
      intro h h0 hr'
      by_cases hh : h = 0 ∨ B h = v
      swap
      · exact other h hh
      have Bh := hh.resolve_left h0
      rcases T_v h hh with a | a
      · exact absurd (eq_neg_of_add_eq_zero_left a) hr'
      · rw [add_comm, a, Bh]
    have at0 : B (r + 0) - B 0 = v := by rw [add_zero, B0, sub_zero]
    have pair : B (r + (c - r)) - B (c - r) = v := by
      have a := H.odd 0
      have a' := H.odd r
      rw [sub_zero, B0, neg_zero] at a
      rw [add_sub_cancel, a, a', ← hv]
      ring
    by_cases c1 : (c : ZMod b) - r = 0
    · have : (c : ZMod b) = r := sub_eq_zero.1 c1
      have a := H.odd 0
      rw [sub_zero, B0, neg_zero, this] at a
      exact vne (hv ▸ a)
    by_cases c2 : (c : ZMod b) - r = -r
    · have c0 : (c : ZMod b) = 0 := by linear_combination c2
      have := Nat.eq_zero_of_dvd_of_lt ((ZMod.natCast_eq_zero_iff c b).1 c0) cb
      omega
    rw [inc _ c1 c2, sub_self] at pair
    exact vne pair.symm
  -- the zero level
  intro x
  by_contra hx
  have Bx := nonzero x hx
  obtain ⟨y, hy, yR, By'⟩ : ∃ y, D y ≠ 0 ∧ 2 * y ≤ R ∧ B y = 0 := by
    obtain ⟨x0, xR, -, -⟩ := H.support x hx
    by_cases c' : 2 * x ≤ R
    · exact ⟨x, hx, c', Bx⟩
    refine ⟨R - x, H.turn x hx, by omega, ?_⟩
    have e : ((R - x : ℕ) : ZMod b) = c - ((x : ZMod b) + T) := by
      rw [Nat.cast_sub xR.le, H.turnR]; ring
    rw [e, H.odd, level x hx, Bx, neg_zero, neg_zero]
  have ByT : B ((y : ZMod b) + T) = 0 := by rw [level y hy, By', neg_zero]
  obtain ⟨y0, -, y1, y2⟩ := H.support y hy
  have steps : ∀ j : ZMod b, j ≠ 0 → (y : ZMod b) + j ≠ 0 →
      (B (y + j) - B j) * D y + B j * D (y + j.val) = 0 := by
    intro j j0 land
    have jv := vp j j0
    have jb := ZMod.val_lt j
    have e := H.step y j.val y0 y1 y2 jv (Or.inl jb) (by omega) (by rwa [ZMod.natCast_zmod_val])
    rwa [ZMod.natCast_zmod_val, ByT, zero_add] at e
  have zfwd : ∀ j : ZMod b, B j = 0 → B (j + y) = 0 := by
    intro j hj
    by_cases j0 : j = 0
    · rw [j0, zero_add, By']
    by_cases land : (y : ZMod b) + j = 0
    · rw [add_comm, land, B0]
    have e := steps j j0 land
    rw [hj, sub_zero, zero_mul, add_zero] at e
    rw [add_comm]
    exact (mul_eq_zero.1 e).resolve_right hy
  refine y1 (H.least y fun j => ?_)
  by_cases hj : B j = 0
  · rw [zfwd j hj, hj]
  have j0 : j ≠ 0 := fun e => hj (by rw [e, B0])
  have nz : B (j + y) ≠ 0 := fun e => hj (back_of_closed (fun a => B a = 0) _ zfwd j e)
  have land : (y : ZMod b) + j ≠ 0 := fun e => nz (by rw [add_comm, e, B0])
  have e := steps j j0 land
  have dead : D (y + j.val) = 0 := by
    by_contra d
    have := nonzero _ d
    rw [Nat.cast_add, ZMod.natCast_zmod_val, add_comm] at this
    exact nz this
  rw [dead, mul_zero, add_zero, add_comm] at e
  exact sub_eq_zero.1 ((mul_eq_zero.1 e).resolve_right hy)

/-- **The recurrence at `B 0 ≠ 0`.**  Let the only roots of unity of `K` be `±1`, let
`d_j = s_j - s_{j+1}` satisfy `(β - b₀) d_j + 2 b₀ d_{j+1} = 0` with `β ≠ 3 b₀`, and let `s`
vanish at `0` and at some `J ≥ 1`.  Then every difference vanishes. -/
theorem progression_vanishes (units : ∀ z : K, ∀ n : ℕ, 0 < n → z ^ n = 1 → z = 1 ∨ z = -1)
    {β b₀ : K} (b0 : b₀ ≠ 0) (alt : β ≠ 3 * b₀) {M J : ℕ} (J1 : 0 < J) (JM : J ≤ M)
    (s : ℕ → K) (s0 : s 0 = 0) (sJ : s J = 0)
    (rec_ : ∀ j < M, (β - b₀) * (s j - s (j + 1)) + 2 * b₀ * (s (j + 1) - s (j + 2)) = 0) :
    ∀ j ≤ M, s j - s (j + 1) = 0 := by
  set ρ : K := -(β - b₀) / (2 * b₀) with hρ
  have two : (2 : K) * b₀ ≠ 0 := mul_ne_zero two_ne_zero b0
  have geo : ∀ j ≤ M, s j - s (j + 1) = ρ ^ j * (s 0 - s 1) := by
    intro j
    induction j with
    | zero => intro _; rw [pow_zero, one_mul]
    | succ j ih =>
      intro jM
      have r := rec_ j (by omega)
      have : s (j + 1) - s (j + 2) = ρ * (s j - s (j + 1)) := by
        rw [hρ, div_mul_eq_mul_div, eq_div_iff two]
        linear_combination r
      rw [this, ih (by omega), pow_succ]
      ring
  have sum : (∑ j ∈ range J, ρ ^ j) * (s 0 - s 1) = 0 := by
    rw [sum_mul, show ∑ j ∈ range J, ρ ^ j * (s 0 - s 1)
        = ∑ j ∈ range J, (s j - s (j + 1)) from
      sum_congr rfl fun j hj => (geo j (by rw [mem_range] at hj; omega)).symm,
      sum_range_sub', s0, sJ, sub_zero]
  have d0 : s 0 - s 1 = 0 := by
    by_contra ne
    have z := (mul_eq_zero.1 sum).resolve_right ne
    have pow : ρ ^ J = 1 := by
      have := geom_sum_mul ρ J
      rw [z, zero_mul] at this
      exact sub_eq_zero.1 this.symm
    rcases units ρ J J1 pow with e | e
    · rw [e] at z
      simp only [one_pow, sum_const, card_range, nsmul_eq_mul, mul_one] at z
      exact J1.ne' (Nat.cast_eq_zero.1 z)
    · refine alt ?_
      rw [hρ, div_eq_iff two] at e
      linear_combination -e
  intro j jM
  rw [geo j jM, d0, mul_zero]

/-- **No difference survives at `B 0 ≠ 0`** (`lem:two-cuts`).  `crow` is what the recurrence and
its turn give on the row phase `c`: the differences there vanish unless `B (-T) = 3 B 0`, and
alternate in that case. -/
theorem cut_differences_vanish_ne {b c T R : ℕ} [NeZero b] {B : ZMod b → K} {D : ℕ → K}
    (H : PosCutData b c T R B D) (B0 : B 0 ≠ 0)
    (crow0 : B (-(T : ZMod b)) ≠ 3 * B 0 → ∀ k, c + k * b < R → D (c + k * b) = 0)
    (crow1 : B (-(T : ZMod b)) = 3 * B 0 → ∀ k, c + (k + 1) * b < R →
      D (c + (k + 1) * b) = -D (c + k * b)) : ∀ x, D x = 0 := by
  have long := H.long
  have cp := H.c_pos
  have cb := H.c_lt
  have Tb := H.T_lt
  have b0 := NeZero.pos b
  set v := B 0 with hv
  have vp : ∀ j : ZMod b, j ≠ 0 → 0 < j.val := fun j j0 =>
    Nat.pos_of_ne_zero fun e => j0 ((ZMod.val_eq_zero j).1 e)
  have level : ∀ x, D x ≠ 0 → B ((x : ZMod b) + T) = -B x := fun x hx => by
    have := (mul_eq_zero.1 (H.diagonal x)).resolve_right hx
    linear_combination this
  have c0 : (c : ZMod b) ≠ 0 := fun e => by
    have := Nat.eq_zero_of_dvd_of_lt ((ZMod.natCast_eq_zero_iff c b).1 e) cb
    omega
  have Bc : B c = -v := by
    have := H.odd 0
    rwa [sub_zero] at this
  -- the rows of phase `c` vanish
  have crows : ∀ k, c + k * b < R → D (c + k * b) = 0 := by
    by_cases alt : B (-(T : ZMod b)) = 3 * v
    swap
    · exact crow0 alt
    have alt' := crow1 alt
    have Dc : D c = 0 := by
      by_contra Dc
      have three : (3 : K) ≠ 0 := by norm_num
      have T0 : 0 < T := by
        refine Nat.pos_of_ne_zero fun t => B0 ?_
        have : v = 3 * v := by
          have := alt
          rwa [t, Nat.cast_zero, neg_zero] at this
        have : (2 : K) * v = 0 := by linear_combination -this
        exact (mul_eq_zero.1 this).resolve_left two_ne_zero
      have allc : ∀ k, c + k * b < R → D (c + k * b) ≠ 0 := by
        intro k
        induction k with
        | zero => intro _; simpa using Dc
        | succ k ih =>
          intro hk
          rw [alt' k hk]
          refine neg_ne_zero.2 (ih ?_)
          have : (k + 1) * b = k * b + b := by ring
          omega
      have BcT : B ((c : ZMod b) + T) = -(3 * v) := by
        have := H.odd (-(T : ZMod b))
        rwa [sub_neg_eq_add, alt] at this
      -- the private increments are `0` or `-2 v`
      have priv : ∀ a : ZMod b, a ≠ 0 → a + T ≠ c →
          B (a + T) - B a = 0 ∨ B (a + T) - B a = -(2 * v) := by
        intro a a0 aT
        by_cases δ0 : B (a + T) - B a = 0
        · exact Or.inl δ0
        refine Or.inr ?_
        set y := a.val with hy
        have yv := vp a a0
        have yb := ZMod.val_lt a
        have ya : (y : ZMod b) = a := ZMod.natCast_zmod_val a
        obtain ⟨h, k, h0, hb, hc, yh⟩ : ∃ h k : ℕ, 0 < h ∧ h ≤ b ∧ k ≤ 1 ∧
            y + h = c + k * b := by
          rcases lt_or_ge y c with d | d
          · exact ⟨c - y, 0, by omega, by omega, by omega, by omega⟩
          · exact ⟨b + c - y, 1, by omega, by omega, le_rfl, by omega⟩
        have kb : k * b ≤ b := le_trans (Nat.mul_le_mul_right b hc) (by rw [one_mul])
        have kb1 : (k + 1) * b = k * b + b := by ring
        have cyh : (y : ZMod b) + h = c := by
          rw [← Nat.cast_add, yh, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, mul_zero,
            add_zero]
        have Bh : B h = -B a := by
          have e : (h : ZMod b) = c - a := by rw [← ya]; linear_combination cyh
          rw [e, H.odd]
        have D0 := allc k (by omega)
        have D1 := alt' k (by omega)
        have yne : (y : ZMod b) ≠ 0 := by rwa [ya]
        have yT : (y : ZMod b) + T ≠ c := by rwa [ya]
        have hk : h < b ∨ (h = b ∧ 0 < T) := by
          rcases hb.lt_or_eq with d | d
          exacts [Or.inl d, Or.inr ⟨d, T0⟩]
        have s1 := H.step y h yv yne yT h0 hk (by omega) (by rw [cyh]; exact c0)
        rw [cyh, Bc, Bh, ya, yh] at s1
        have yb' : ((y + b : ℕ) : ZMod b) = a := by
          rw [Nat.cast_add, ZMod.natCast_self, add_zero, ya]
        have s2 := H.step (y + b) h (by omega) (by rwa [yb']) (by rwa [yb']) h0 hk (by omega)
          (by rw [yb', ← ya, cyh]; exact c0)
        rw [yb', ← ya, cyh, Bc, Bh, ya,
          show y + b + h = c + (k + 1) * b by rw [kb1]; omega, D1] at s2
        have Dy : D y ≠ 0 := by
          intro d
          rw [d, mul_zero, zero_add, ← sub_eq_add_neg] at s1
          exact δ0 ((mul_eq_zero.1 s1).resolve_right D0)
        have Bav : -v - -B a ≠ 0 := by
          intro e
          rw [e, zero_mul, zero_add, ← sub_eq_add_neg] at s1
          exact δ0 ((mul_eq_zero.1 s1).resolve_right D0)
        have Dyb : D (y + b) = -D y := by
          have : (-v - -B a) * (D (y + b) + D y) = 0 := by linear_combination s1 + s2
          exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.1 this).resolve_left Bav)
        have s3 := H.step y b yv yne yT b0 (Or.inr ⟨rfl, T0⟩) (by omega)
          (by rw [ZMod.natCast_self, add_zero]; exact yne)
        rw [ZMod.natCast_self, add_zero, ya, ← hv, Dyb] at s3
        have : (B a - B (a + T) - 2 * v) * D y = 0 := by linear_combination s3
        have := (mul_eq_zero.1 this).resolve_right Dy
        linear_combination -this
      -- the value opposite to the closing
      have cTv : T ≠ c → B ((c : ZMod b) - T) = 3 * v := by
        intro Tc
        have cT : (c : ZMod b) + T ≠ c := by
          intro e
          have : (T : ZMod b) = 0 := by linear_combination e
          have := Nat.eq_zero_of_dvd_of_lt ((ZMod.natCast_eq_zero_iff T b).1 this) Tb
          omega
        have e : ((c + (b - T) : ℕ) : ZMod b) = (c : ZMod b) - T := by
          rw [Nat.cast_add, Nat.cast_sub Tb.le, ZMod.natCast_self]
          ring
        have cT' : (c : ZMod b) - T ≠ 0 := by
          intro z
          have : (c : ZMod b) = T := sub_eq_zero.1 z
          rw [ZMod.natCast_eq_natCast_iff] at this
          exact Tc (this.eq_of_lt_of_lt cb Tb).symm
        have s := H.step c (b - T) cp c0 cT (by omega) (Or.inl (by omega)) (by omega)
          (by rw [← Nat.cast_add, e]; exact cT')
        have eT : ((b - T : ℕ) : ZMod b) = -(T : ZMod b) := by
          rw [Nat.cast_sub Tb.le, ZMod.natCast_self, zero_sub]
        rw [eT, ← sub_eq_add_neg, alt, BcT, neg_add_cancel, zero_mul, add_zero] at s
        have := (mul_eq_zero.1 s).resolve_right Dc
        exact sub_eq_zero.1 this
      -- the increments have sum zero
      have total : ∑ a : ZMod b, (B (a + T) - B a) = 0 := by
        rw [sum_sub_distrib, show ∑ a : ZMod b, B (a + T) = ∑ a : ZMod b, B a from
          Equiv.sum_comp (Equiv.addRight (T : ZMod b)) B, sub_self]
      have at0 : B (0 + T) - B 0 = -B ((c : ZMod b) - T) - v := by
        have := H.odd ((c : ZMod b) - T)
        rw [sub_sub_cancel] at this
        rw [zero_add, this]
      have atc : B ((c : ZMod b) - T + T) - B ((c : ZMod b) - T)
          = -B ((c : ZMod b) - T) - v := by
        rw [sub_add_cancel, Bc]
        ring
      have val : T ≠ c → -B ((c : ZMod b) - T) - v = -(4 * v) := fun Tc => by
        rw [cTv Tc]; ring
      have valc : T = c → -B ((c : ZMod b) - T) - v = -(2 * v) := fun Tc => by
        rw [Tc, sub_self, ← hv]; ring
      have nat : ∀ a : ZMod b, ∃ k : ℕ, B (a + T) - B a = -(2 * v) * k := by
        intro a
        by_cases a0 : a = 0
        · rw [a0, at0]
          by_cases Tc : T = c
          · exact ⟨1, by rw [valc Tc]; push_cast; ring⟩
          · exact ⟨2, by rw [val Tc]; push_cast; ring⟩
        by_cases aT : a + T = c
        · have e : a = (c : ZMod b) - T := by rw [← aT]; ring
          rw [e, atc]
          by_cases Tc : T = c
          · exact ⟨1, by rw [valc Tc]; push_cast; ring⟩
          · exact ⟨2, by rw [val Tc]; push_cast; ring⟩
        rcases priv a a0 aT with p | p
        · exact ⟨0, by rw [p, Nat.cast_zero, mul_zero]⟩
        · exact ⟨1, by rw [p, Nat.cast_one, mul_one]⟩
      choose κ hκ using nat
      have κ0 : κ 0 ≠ 0 := by
        intro z
        have a := hκ 0
        rw [z, Nat.cast_zero, mul_zero, at0] at a
        by_cases Tc : T = c
        · rw [valc Tc, neg_eq_zero] at a
          exact B0 ((mul_eq_zero.1 a).resolve_left two_ne_zero)
        · rw [val Tc, neg_eq_zero] at a
          exact B0 ((mul_eq_zero.1 a).resolve_left (by norm_num))
      rw [sum_congr rfl fun a _ => hκ a, ← mul_sum, ← Nat.cast_sum] at total
      have := (mul_eq_zero.1 total).resolve_left (neg_ne_zero.2 (mul_ne_zero two_ne_zero B0))
      rw [Nat.cast_eq_zero, sum_eq_zero_iff] at this
      exact κ0 (this 0 (mem_univ _))
    intro k
    induction k with
    | zero => intro _; simpa using Dc
    | succ k ih =>
      intro hk
      rw [alt' k hk, ih (by
        have : (k + 1) * b = k * b + b := by ring
        omega), neg_zero]
  -- the rows of phase `c` carry nothing at any position below `R`
  have crow : ∀ z : ℕ, z < R → (z : ZMod b) = c → D z = 0 := by
    intro z zR zc
    rw [ZMod.natCast_eq_natCast_iff] at zc
    have m : z % b = c := by rw [zc, Nat.mod_eq_of_lt cb]
    have e : c + (z / b) * b = z := by
      rw [← m]; exact Nat.mod_add_div' z b
    have := crows (z / b) (by rw [e]; exact zR)
    rwa [e] at this
  -- an active position, turned into the lower half
  have half : ∀ x, D x ≠ 0 → ∃ y, D y ≠ 0 ∧ 2 * y ≤ R := by
    intro x hx
    obtain ⟨x0, xR, -, -⟩ := H.support x hx
    by_cases c' : 2 * x ≤ R
    · exact ⟨x, hx, c'⟩
    exact ⟨R - x, H.turn x hx, by omega⟩
  intro x
  by_contra hx
  obtain ⟨y, hy, yR⟩ := half x hx
  obtain ⟨y0, -, y1, y2⟩ := H.support y hy
  have yc : (y : ZMod b) ≠ c := fun e => hy (crow y (by omega) e)
  -- hence its level is `v`
  have By' : B y = v ∧ 0 < T := by
    set j : ZMod b := c - y with hj
    have j0 : j ≠ 0 := sub_ne_zero.2 (Ne.symm yc)
    have jv := vp j j0
    have jb := ZMod.val_lt j
    have land : (y : ZMod b) + j = c := by rw [hj]; ring
    have s := H.step y j.val y0 y1 y2 jv (Or.inl jb) (by omega)
      (by rw [ZMod.natCast_zmod_val, land]; exact c0)
    have Dz : D (y + j.val) = 0 := crow _ (by omega)
      (by rw [Nat.cast_add, ZMod.natCast_zmod_val, land])
    rw [ZMod.natCast_zmod_val, land, Dz, mul_zero, add_zero, Bc, hj, H.odd] at s
    have e : B y = v := by
      have := (mul_eq_zero.1 s).resolve_right hy
      linear_combination this
    refine ⟨e, Nat.pos_of_ne_zero fun t => B0 ?_⟩
    have := level y hy
    rw [t, Nat.cast_zero, add_zero, e] at this
    have : (2 : K) * v = 0 := by linear_combination this
    exact (mul_eq_zero.1 this).resolve_left two_ne_zero
  obtain ⟨By', T0⟩ := By'
  have ByT : B ((y : ZMod b) + T) = -v := by rw [level y hy, By']
  have steps : ∀ j : ZMod b, j ≠ 0 → (y : ZMod b) + j ≠ 0 →
      (B (y + j) - B j) * D y + (-v + B j) * D (y + j.val) = 0 := by
    intro j j0 land
    have jv := vp j j0
    have jb := ZMod.val_lt j
    have e := H.step y j.val y0 y1 y2 jv (Or.inl jb) (by omega) (by rwa [ZMod.natCast_zmod_val])
    rwa [ZMod.natCast_zmod_val, ByT] at e
  have fwd : ∀ j : ZMod b, B j = v → B (j + y) = v := by
    intro j hj
    by_cases j0 : j = 0
    · rw [j0, zero_add, By']
    by_cases land : (y : ZMod b) + j = 0
    · rw [add_comm, land]
    have e := steps j j0 land
    rw [hj, neg_add_cancel, zero_mul, add_zero] at e
    rw [add_comm]
    exact sub_eq_zero.1 ((mul_eq_zero.1 e).resolve_right hy)
  refine y1 (H.least y fun j => ?_)
  by_cases hj : B j = v
  · rw [fwd j hj, hj]
  have j0 : j ≠ 0 := fun e => hj (by rw [e])
  have land : (y : ZMod b) + j ≠ 0 := fun e => hj
    (back_of_closed (fun a => B a = v) _ fwd j (by rw [add_comm, e]))
  have e := steps j j0 land
  have dead : D (y + j.val) = 0 := by
    by_contra d
    -- an active position of another level is impossible
    have cz : ((y + j.val : ℕ) : ZMod b) = y + j := by
      rw [Nat.cast_add, ZMod.natCast_zmod_val]
    obtain ⟨z0, zR, z1, z2⟩ := H.support _ d
    have jb := ZMod.val_lt j
    obtain ⟨z, hz, zR', Bz⟩ : ∃ z, D z ≠ 0 ∧ 2 * z ≤ R ∧ B z = B (y + j) := by
      by_cases c' : 2 * (y + j.val) ≤ R
      · exact ⟨_, d, c', by rw [cz]⟩
      refine ⟨R - (y + j.val), H.turn _ d, by omega, ?_⟩
      have e' : ((R - (y + j.val) : ℕ) : ZMod b) = c - (((y + j.val : ℕ) : ZMod b) + T) := by
        rw [Nat.cast_sub zR.le, H.turnR]; ring
      rw [e', H.odd, level _ d, neg_neg, cz]
    obtain ⟨w0, -, w1, w2⟩ := H.support z hz
    have zc : (z : ZMod b) ≠ c := fun e' => hz (crow z (by omega) e')
    set i : ZMod b := c - z with hi
    have i0 : i ≠ 0 := sub_ne_zero.2 (Ne.symm zc)
    have iv := vp i i0
    have ib := ZMod.val_lt i
    have land' : (z : ZMod b) + i = c := by rw [hi]; ring
    have s := H.step z i.val w0 w1 w2 iv (Or.inl ib) (by omega)
      (by rw [ZMod.natCast_zmod_val, land']; exact c0)
    have Dz : D (z + i.val) = 0 := crow _ (by omega)
      (by rw [Nat.cast_add, ZMod.natCast_zmod_val, land'])
    rw [ZMod.natCast_zmod_val, land', Dz, mul_zero, add_zero, Bc, hi, H.odd] at s
    have zv : B z = v := by
      have := (mul_eq_zero.1 s).resolve_right hz
      linear_combination this
    exact hj (back_of_closed (fun a => B a = v) _ fwd j (by rw [add_comm, ← Bz, zv]))
  rw [dead, mul_zero, add_zero, add_comm] at e
  exact sub_eq_zero.1 ((mul_eq_zero.1 e).resolve_right hy)

/-- Instances of `PosCutData` with a nonzero cycle, one with `B 0 = 0` and one with `B 0 ≠ 0`;
both have `D = 0`, as the conclusions require. -/
theorem posCutData_satisfiable :
    (∃ B : ZMod 5 → ℚ, B 0 = 0 ∧ B ≠ 0 ∧ PosCutData 5 2 0 22 B (fun _ => 0)) ∧
      ∃ B : ZMod 3 → ℚ, B 0 ≠ 0 ∧ PosCutData 3 1 0 13 B (fun _ => 0) := by
  constructor
  · set z : ZMod 5 → ℤ := fun i => if i = 3 then 1 else if i = 4 then -1 else 0 with hz
    have z0 : z 0 = 0 := by decide
    have z3 : z 3 = 1 := by decide
    refine ⟨fun i => z i, by simp [z0], fun c => ?_, ?_⟩
    · have := congrFun c 3
      rw [z3] at this
      exact one_ne_zero this
    refine
      { c_pos := by omega, c_lt := by omega, T_lt := by omega, long := by omega
        turnR := by decide
        support := fun _ h => absurd rfl h
        turn := fun _ h => absurd rfl h
        diagonal := fun _ => mul_zero _
        step := fun _ _ _ _ _ _ _ _ _ => by simp
        least := fun p hp => ?_
        odd := fun i => ?_ }
    · have k : ∀ p : ZMod 5, (∀ y, z (y + p) = z y) → p = 0 := by decide
      exact k p fun y => Int.cast_injective (α := ℚ) (hp y)
    · have k : ∀ i : ZMod 5, z (((2 : ℕ) : ZMod 5) - i) = -z i := by decide
      simp only [k, Int.cast_neg]
  · set z : ZMod 3 → ℤ := fun i => if i = 0 then 1 else if i = 1 then -1 else 0 with hz
    have z0 : z 0 = 1 := by decide
    refine ⟨fun i => z i, by simp [z0], ?_⟩
    refine
      { c_pos := by omega, c_lt := by omega, T_lt := by omega, long := by omega
        turnR := by decide
        support := fun _ h => absurd rfl h
        turn := fun _ h => absurd rfl h
        diagonal := fun _ => mul_zero _
        step := fun _ _ _ _ _ _ _ _ _ => by simp
        least := fun p hp => ?_
        odd := fun i => ?_ }
    · have k : ∀ p : ZMod 3, (∀ y, z (y + p) = z y) → p = 0 := by decide
      exact k p fun y => Int.cast_injective (α := ℚ) (hp y)
    · have k : ∀ i : ZMod 3, z (((1 : ℕ) : ZMod 3) - i) = -z i := by decide
      simp only [k, Int.cast_neg]

end SkewExistenceAyb.Boxes
