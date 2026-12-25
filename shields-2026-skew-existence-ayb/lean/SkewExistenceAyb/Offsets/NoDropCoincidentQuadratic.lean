/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Offsets.NoDropCoincidentArrivalWindow
import SkewExistenceAyb.Placements.Quadratic

/-! The actual `2H` quadratic convolution on both anchored ordered tests. -/

namespace SkewExistenceAyb.Offsets

open SkewExistenceAyb SkewExistenceAyb.Placements SkewExistenceAyb.FullDiagonal
  SkewExistenceAyb.OneShort SkewGluing SkewRestorationClock.Words Finset

/-- An actually fitted arm is read from the raw list; the coincident class is
required to be off-grid. -/
theorem coincident_fitted_physical_arm {F B : Diagram} {N H b c d u i : ℕ}
    {h : Coequal F B N} {Fu : ℕ → ZMod b → HField}
    (S : ShorterLists h H b c d Fu) (ub : u < b) (i0 : 0 < i)
    (lo : u ≤ H + c + i) (hi : i + (H + c) < N + u) (iN : i ≤ N)
    (off : u = H → ¬b ∣ i) :
    (h.turn.board (H + c) S.reach).arm u i = Fu u i := by
  change armF (ent h.turn.xM) N (H + c) u i = _
  rw [armF, ite_eq_left (by omega)]
  exact S.lists u ub i i0 lo hi off iN

/-- All three physical legs and their positive mates fit at every quadratic
grade. At the omitted grade H the actual residues are `a+t`, `-a`, `-t`. -/
theorem anchored_quadratic_fitted_arms {F B : Diagram} {N H Q b c d L : ℕ}
    [NeZero b] {h : Coequal F B N} {Fu : ℕ → ZMod b → HField}
    (S : ShorterLists h H b c d Fu) (H0 : 0 < H) (bQ : b ≤ Q)
    (room : 2 * Q + 3 * b + c ≤ N) (HL : H < L) (Lb : L ∣ b)
    (a t : ZMod b) (a0 : a ≠ 0) (t0 : t ≠ 0) (ht : t ∈ Slab.H b L)
    (out : a + t ≠ 0) :
    let D := h.turn.board (H + c) S.reach
    let y := b + a.val
    let y' := 2 * b + a.val
    2 * H < b ∧ ∀ u, u ≤ 2 * H →
      0 < N + u - (H + c) - (y + t.val) ∧
      0 < N + u - (H + c) - (y' + t.val) ∧
      0 < N + u - (H + c) - (N - (y + c)) ∧
      0 < N + u - (H + c) - (N - (y' + c)) ∧
      0 < N + u - (H + c) - (N - (c + t.val)) ∧
      D.arm u (y + t.val) = Fu u (a + t) ∧
      D.arm u (y' + t.val) = Fu u (a + t) ∧
      D.arm u (N - (y + c)) = Fu u (-a) ∧
      D.arm u (N - (y' + c)) = Fu u (-a) ∧
      D.arm u (N - (c + t.val)) = Fu u (-t) := by
  have b0 := Nat.pos_of_ne_zero (NeZero.ne b)
  have av := ZMod.val_lt a
  have tv := ZMod.val_lt t
  have tv0 : 0 < t.val := Nat.pos_of_ne_zero ((ZMod.val_eq_zero t).not.mpr t0)
  have tdiv : L ∣ t.val := (Slab.mem_H_nat (b := b) Lb t.val).1 (by
    simpa only [ZMod.natCast_zmod_val] using ht)
  have Lt : L ≤ t.val := Nat.le_of_dvd tv0 tdiv
  have L0 : 0 < L := by omega
  have twoL : 2 * L ≤ b := reduced_pitch_two_periods L0 Lb (by omega)
  have twoH : 2 * H < b := by omega
  have Nphase : (N : ZMod b) = c := by
    have e := (ZMod.natCast_eq_zero_iff _ _).2 S.span.2
    rwa [Nat.cast_sub S.span.1, sub_eq_zero] at e
  let y := b + a.val
  let y' := 2 * b + a.val
  have cy : (y : ZMod b) = a := by
    dsimp [y]
    simp only [Nat.cast_add, ZMod.natCast_self, zero_add, ZMod.natCast_zmod_val]
  have cy' : (y' : ZMod b) = a := by
    dsimp [y']
    simp only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, mul_zero, zero_add,
      ZMod.natCast_zmod_val]
  have yfit : y + c + t.val < N := by dsimp [y]; omega
  have y'fit : y' + c + t.val < N := by dsimp [y']; omega
  have A : ((y + t.val : ℕ) : ZMod b) = a + t := by
    simp only [Nat.cast_add, cy, ZMod.natCast_zmod_val]
  have A' : ((y' + t.val : ℕ) : ZMod b) = a + t := by
    simp only [Nat.cast_add, cy', ZMod.natCast_zmod_val]
  have B : ((N - (y + c) : ℕ) : ZMod b) = -a := by
    rw [Nat.cast_sub (by omega), Nat.cast_add, Nphase, cy]
    ring
  have B' : ((N - (y' + c) : ℕ) : ZMod b) = -a := by
    rw [Nat.cast_sub (by omega), Nat.cast_add, Nphase, cy']
    ring
  have K : ((N - (c + t.val) : ℕ) : ZMod b) = -t := by
    rw [Nat.cast_sub (by omega), Nat.cast_add, Nphase, ZMod.natCast_zmod_val]
    ring
  refine ⟨twoH, ?_⟩
  intro u uH
  have ub : u < b := by omega
  have offA : ¬b ∣ y + t.val := fun dv => out (A.symm.trans ((ZMod.natCast_eq_zero_iff _ _).2 dv))
  have offA' : ¬b ∣ y' + t.val := fun dv => out (A'.symm.trans ((ZMod.natCast_eq_zero_iff _ _).2 dv))
  have offB : ¬b ∣ N - (y + c) := fun dv => (neg_ne_zero.mpr a0)
    (B.symm.trans ((ZMod.natCast_eq_zero_iff _ _).2 dv))
  have offB' : ¬b ∣ N - (y' + c) := fun dv => (neg_ne_zero.mpr a0)
    (B'.symm.trans ((ZMod.natCast_eq_zero_iff _ _).2 dv))
  have offK : ¬b ∣ N - (c + t.val) := fun dv => (neg_ne_zero.mpr t0)
    (K.symm.trans ((ZMod.natCast_eq_zero_iff _ _).2 dv))
  have pA := coincident_fitted_physical_arm S ub (i := y + t.val) (by dsimp [y]; omega)
    (by omega) (by omega) (by omega) (fun _ => offA)
  have pA' := coincident_fitted_physical_arm S ub (i := y' + t.val) (by dsimp [y']; omega)
    (by omega) (by omega) (by omega) (fun _ => offA')
  have pB := coincident_fitted_physical_arm S ub (i := N - (y + c)) (by omega)
    (by omega) (by omega) (by omega) (fun _ => offB)
  have pB' := coincident_fitted_physical_arm S ub (i := N - (y' + c)) (by omega)
    (by omega) (by omega) (by omega) (fun _ => offB')
  have pK := coincident_fitted_physical_arm S ub (i := N - (c + t.val)) (by omega)
    (by omega) (by omega) (by omega) (fun _ => offK)
  rw [A] at pA
  rw [A'] at pA'
  rw [B] at pB
  rw [B'] at pB'
  rw [K] at pK
  exact ⟨by omega, by omega, by omega, by omega, by omega, pA, pA', pB, pB', pK⟩

/-- Both exponents of every actual arm are strictly positive throughout the
quadratic range, including the fixed K leg. -/
theorem anchored_quadratic_positive_exponents {F B : Diagram} {N H Q b c d L : ℕ}
    [NeZero b] {h : Coequal F B N} {Fu : ℕ → ZMod b → HField}
    (S : ShorterLists h H b c d Fu) (H0 : 0 < H) (bQ : b ≤ Q)
    (room : 2 * Q + 3 * b + c ≤ N) (HL : H < L) (Lb : L ∣ b)
    (a t : ZMod b) (a0 : a ≠ 0) (t0 : t ≠ 0) (ht : t ∈ Slab.H b L)
    (out : a + t ≠ 0) :
    let y := b + a.val
    let y' := 2 * b + a.val
    ∀ u, u ≤ 2 * H →
      0 < y + t.val ∧ 0 < y' + t.val ∧
      0 < N - (y + c) ∧ 0 < N - (y' + c) ∧ 0 < N - (c + t.val) ∧
      0 < N + u - (H + c) - (y + t.val) ∧
      0 < N + u - (H + c) - (y' + t.val) ∧
      0 < N + u - (H + c) - (N - (y + c)) ∧
      0 < N + u - (H + c) - (N - (y' + c)) ∧
      0 < N + u - (H + c) - (N - (c + t.val)) := by
  have b0 := Nat.pos_of_ne_zero (NeZero.ne b)
  have av := ZMod.val_lt a
  have tv := ZMod.val_lt t
  have fitted := anchored_quadratic_fitted_arms S H0 bQ room HL Lb a t a0 t0 ht out
  dsimp only at fitted ⊢
  intro u uH
  obtain ⟨p1, p2, p3, p4, p5, _⟩ := fitted.2 u uH
  refine ⟨by omega, by omega, by omega, by omega, by omega, p1, p2, p3, p4, p5⟩

/-- The full quadratic difference is zero: the genuine grade convolution is
`2H`, and each of its three physical arms agrees at both placements. -/
theorem anchored_coincident_quadratic_zero {F B : Diagram} {N H Q b c d L : ℕ}
    [NeZero b] {h : Coequal F B N} {Fu : ℕ → ZMod b → HField}
    (S : ShorterLists h H b c d Fu) (H0 : 0 < H) (bQ : b ≤ Q)
    (room : 2 * Q + 3 * b + c ≤ N) (HL : H < L) (Lb : L ∣ b)
    (a t : ZMod b) (a0 : a ≠ 0) (t0 : t ≠ 0) (ht : t ∈ Slab.H b L)
    (out : a + t ≠ 0) : coincidentQuadraticDifference S a t.val = 0 := by
  let D := h.turn.board (H + c) S.reach
  let y := b + a.val
  let y' := 2 * b + a.val
  have b0 := Nat.pos_of_ne_zero (NeZero.ne b)
  have av := ZMod.val_lt a
  have tv := ZMod.val_lt t
  have fitted := anchored_quadratic_fitted_arms S H0 bQ room HL Lb a t a0 t0 ht out
  dsimp only at fitted
  have yfit : y + c + t.val < N := by dsimp [y]; omega
  have y'fit : y' + c + t.val < N := by dsimp [y']; omega
  have first := D.quadPart_eq_arms
    (a := y + t.val) (b := N - (y + c)) (k := N - (c + t.val)) (m := 2 * H)
    (by change (y + t.val) + (N - (y + c)) + (N - (c + t.val)) +
        2 * (H + c) = 2 * N + 2 * H; omega)
  have second := D.quadPart_eq_arms
    (a := y' + t.val) (b := N - (y' + c)) (k := N - (c + t.val)) (m := 2 * H)
    (by change (y' + t.val) + (N - (y' + c)) + (N - (c + t.val)) +
        2 * (H + c) = 2 * N + 2 * H; omega)
  change quadPart D.X (y + t.val) (N - (y + c)) (N - (c + t.val)) -
    quadPart D.X (y' + t.val) (N - (y' + c)) (N - (c + t.val)) = 0
  rw [first, second, neg_sub_neg, sub_eq_zero]
  apply Finset.sum_congr rfl
  intro u hu
  have uH : u ≤ 2 * H := by have := Finset.mem_range.mp hu; omega
  have vH : 2 * H - u ≤ 2 * H := Nat.sub_le _ _
  obtain ⟨_, _, _, _, _, Au, Au', Bu, Bu', Ku⟩ := fitted.2 u uH
  obtain ⟨_, _, _, _, _, Av, Av', Bv, Bv', Kv⟩ := fitted.2 (2 * H - u) vH
  rw [Au, Au', Bu, Bu', Bv, Bv']

/-- The anchored finite consumer now needs only the lower and higher arm sums;
the whole quadratic family is paid on every nonzero actual L-shift. -/
theorem anchored_coincident_grade_without_quadratic {F B : Diagram} {N H Q b c d L : ℕ}
    [NeZero b] [NeZero d] {h : Coequal F B N} {Fu : ℕ → ZMod b → HField}
    (S : ShorterLists h H b c d Fu) (H0 : 0 < H)
    (headF : NaturalHead F N Q c b) (headRF : NaturalHead (rotate F) N Q c b)
    (headB : NaturalHead B N Q c b) (headRB : NaturalHead (rotate B) N Q c b)
    (bQ : b ≤ Q) (dvd : b ∣ Q) (room : 2 * Q + 3 * b + c ≤ N)
    (shortF : ShortItems F (b + c)) (shortRB : ShortItems (rotate B) (b + c))
    (growth : OffsetGrowth Fu H d b) (HL : H < L) (Lb : L ∣ b)
    (a : ZMod b) (ha : a ∈ Slab.H b L) (a0 : a ≠ 0)
    (changed : anchoredCoincidentArrival h b c a a ≠ 0)
    (low : ∀ t ∈ Slab.H b L, t ≠ 0 → a + t ≠ 0 →
      ∑ u ∈ range H, coincidentArmDifference S a t.val u = 0)
    (high : ∀ t ∈ Slab.H b L, t ≠ 0 → a + t ≠ 0 →
      ∑ u ∈ Ico (H + 1) (N + (H + c) + 1), coincidentArmDifference S a t.val u = 0) :
    ∀ t ∈ Slab.H b L, Fu H (a + t) = Fu H t := by
  apply anchored_coincident_grade_from_ordered S H0 headF headRF headB headRB bQ dvd room
    shortF shortRB growth HL Lb a ha a0 changed low high
  intro t ht t0 out
  exact anchored_coincident_quadratic_zero S H0 bQ room HL Lb a t a0 t0 ht out

end SkewExistenceAyb.Offsets
