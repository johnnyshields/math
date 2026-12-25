/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Offsets.NoDropCoincidentQuadratic

/-! The actual high-arm differences on the anchored coincident tests. -/

namespace SkewExistenceAyb.Offsets

open SkewExistenceAyb SkewExistenceAyb.Placements SkewExistenceAyb.FullDiagonal
  SkewExistenceAyb.OneShort SkewGluing SkewRestorationClock.Words Finset

/-- A nonnegative actual board interval, including one past the board end,
is exactly the correspondingly padded physical entry. -/
theorem coincident_board_entryAt {F B : Diagram} {N H b c d z T : ℕ}
    {h : Coequal F B N} {Fu : ℕ → ZMod b → HField}
    (S : ShorterLists h H b c d Fu) :
    (h.turn.board (H + c) S.reach).ent z (z + T : ℕ) = entryAt h.left h.span_left T z := by
  by_cases fit : z + T ≤ N
  · have e := TwoCapsTranslatedContact.board_entry_actual h.turn S.reach
      (i := z) (j := z + T) fit
    have eqL : h.turn.left = h.left := Subsingleton.elim _ _
    have eqS : h.turn.span_left = h.span_left := Subsingleton.elim _ _
    rw [eqL, eqS] at e
    rw [entryAt_eq h.left h.span_left fit]
    exact e
  · unfold Board.ent cint entryAt
    change (if 0 ≤ (z : ℤ) ∧ 0 ≤ (N : ℤ) - (z + T : ℕ) then _ else 0) = _
    rw [ite_eq_right (by omega), ite_eq_right fit]

/-- The two fixed families at every grade at least b are truly padded zeros:
their first coordinate lies before the word and their last endpoint lies after it. -/
theorem coincident_high_fixed_padding {F B : Diagram} {N H b c d : ℕ}
    [NeZero b] {h : Coequal F B N} {Fu : ℕ → ZMod b → HField}
    (S : ShorterLists h H b c d Fu) (t : ZMod b)
    (tfit : H + t.val < b) {u : ℕ} (ub : b ≤ u) :
    let D := h.turn.board (H + c) S.reach
    D.ent ((c + t.val : ℤ) - ((c : ℤ) - H) - u) (c + t.val : ℕ) = 0 ∧
    D.ent ((N : ℤ) - (c + t.val : ℕ))
      ((N : ℤ) - (c + t.val : ℕ) + ((c : ℤ) - H) + u) = 0 := by
  dsimp only
  have b0 := Nat.pos_of_ne_zero (NeZero.ne b)
  constructor <;> unfold Board.ent cint <;>
    simp only [show (h.turn.board (H + c) S.reach).l = N from rfl] <;>
    rw [ite_eq_right (by omega)]

/-- In the measured high band, all five multipliers are real fitted list samples.
The two moving-row multipliers agree, as do the two reflected-column multipliers. -/
theorem coincident_mid_high_multipliers {F B : Diagram} {N H Q b c d : ℕ}
    [NeZero b] {h : Coequal F B N} {Fu : ℕ → ZMod b → HField}
    (S : ShorterLists h H b c d Fu) (bQ : b ≤ Q)
    (room : 2 * Q + 3 * b + c ≤ N) (a t : ZMod b)
    {u : ℕ} (Hu : H < u) (ub : u < b) :
    let D := h.turn.board (H + c) S.reach
    let y := b + a.val
    let y' := 2 * b + a.val
    D.arm u (y + t.val) = Fu u (a + t) ∧
      D.arm u (y' + t.val) = Fu u (a + t) ∧
      D.arm u (N - (y + c)) = Fu u (-a) ∧
      D.arm u (N - (y' + c)) = Fu u (-a) ∧
      D.arm u (N - (c + t.val)) = Fu u (-t) := by
  have b0 := Nat.pos_of_ne_zero (NeZero.ne b)
  have av := ZMod.val_lt a
  have tv := ZMod.val_lt t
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
  have fit : y + c + t.val < N := by dsimp [y]; omega
  have fit' : y' + c + t.val < N := by dsimp [y']; omega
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
  have pA := coincident_fitted_physical_arm S ub (i := y + t.val) (by dsimp [y]; omega)
    (by omega) (by omega) (by omega) (fun eq => by omega)
  have pA' := coincident_fitted_physical_arm S ub (i := y' + t.val) (by dsimp [y']; omega)
    (by omega) (by omega) (by omega) (fun eq => by omega)
  have pB := coincident_fitted_physical_arm S ub (i := N - (y + c)) (by omega)
    (by omega) (by omega) (by omega) (fun eq => by omega)
  have pB' := coincident_fitted_physical_arm S ub (i := N - (y' + c)) (by omega)
    (by omega) (by omega) (by omega) (fun eq => by omega)
  have pK := coincident_fitted_physical_arm S ub (i := N - (c + t.val)) (by omega)
    (by omega) (by omega) (by omega) (fun eq => by omega)
  rw [A] at pA
  rw [A'] at pA'
  rw [B] at pB
  rw [B'] at pB'
  rw [K] at pK
  exact ⟨pA, pA', pB, pB', pK⟩

/-- At `H<u<b`, both moving weights on the two actual anchored tests agree
by the paid high-reach comparison; the first uses its private closing, the
second its private opening. -/
theorem coincident_mid_high_moving_weights {F B : Diagram} {N H Q b c d : ℕ}
    [NeZero b] [NeZero d] {h : Coequal F B N} {Fu : ℕ → ZMod b → HField}
    (S : ShorterLists h H b c d Fu)
    (headF : NaturalHead F N Q c b) (headRF : NaturalHead (rotate F) N Q c b)
    (bQ : b ≤ Q) (dvd : b ∣ Q) (room : 2 * Q + 3 * b + c ≤ N)
    (short : ShortItems F (b + c)) (growth : OffsetGrowth Fu H d b)
    (a t : ZMod b) (a0 : a ≠ 0) (out : a + t ≠ 0)
    {u : ℕ} (Hu : H < u) (ub : u < b) :
    let D := h.turn.board (H + c) S.reach
    let y := b + a.val
    let y' := 2 * b + a.val
    D.ent ((y : ℤ) + H - u) (y + c : ℕ) =
        D.ent ((y' : ℤ) + H - u) (y' + c : ℕ) ∧
    D.ent (y + t.val : ℕ) ((y + c : ℤ) + (c + t.val : ℕ) - (H + c : ℕ) + u) =
        D.ent (y' + t.val : ℕ) ((y' + c : ℤ) + (c + t.val : ℕ) - (H + c : ℕ) + u) := by
  let D := h.turn.board (H + c) S.reach
  let y := b + a.val
  let y' := 2 * b + a.val
  let R := c + u - H
  let z := y + H - u
  let z' := y' + H - u
  let w := y + t.val
  let w' := y' + t.val
  have b0 := Nat.pos_of_ne_zero (NeZero.ne b)
  have db := Nat.le_of_dvd b0 S.dvd
  have step := S.step
  have av := ZMod.val_lt a
  have tv := ZMod.val_lt t
  have cb : c < b := by omega
  have Rc : c < R := by dsimp [R]; omega
  have z_end : z + R = y + c := by dsimp [z, R, y]; omega
  have z'_end : z' + R = y' + c := by dsimp [z', R, y']; omega
  have z_shift : z' = z + b := by dsimp [z', z, y', y]; omega
  have w_shift : w' = w + b := by dsimp [w', w, y', y]; omega
  have cy : (y : ZMod b) = a := by
    dsimp [y]
    simp only [Nat.cast_add, ZMod.natCast_self, zero_add, ZMod.natCast_zmod_val]
  have zwSame : (z : ZMod b) = z' := by
    rw [z_shift, Nat.cast_add, ZMod.natCast_self, add_zero]
  have wwSame : (w : ZMod b) = w' := by
    calc
      (w : ZMod b) = ((w + b : ℕ) : ZMod b) := by
        simp only [Nat.cast_add, ZMod.natCast_self, add_zero]
      _ = (w' : ZMod b) := by rw [w_shift]
  have wClass : (w : ZMod b) = a + t := by
    dsimp [w]
    simp only [Nat.cast_add, cy, ZMod.natCast_zmod_val]
  have zPrivate : OffGrid c R (z : ZMod b) := by
    right
    intro eq
    apply a0
    rw [← Nat.cast_add, z_end, Nat.cast_add, cy] at eq
    exact add_right_cancel (by simpa only [zero_add] using eq)
  have wPrivate : OffGrid c R (w : ZMod b) := Or.inl (by rw [wClass]; exact out)
  have large := large_of_shortItems h.left h.span_left short
  have reloc := pairReloc_of_heads h.left h.span_left headF headRF bQ dvd cb room
  have high := natural_compared_growth h S headF headRF bQ dvd room large growth dvd_rfl R Rc
  have firstEq := compared_any (dvd_refl b) reloc large Rc (OffGrid c R) high.1
    (z := z) (z' := z') (by dsimp [z, y]; omega) (by dsimp [z', y']; omega) zwSame zPrivate
  have secondEq := compared_any (dvd_refl b) reloc large Rc (OffGrid c R) high.1
    (z := w) (z' := w') (by dsimp [w, y]; omega) (by dsimp [w', y']; omega) wwSame wPrivate
  have zInt : ((y : ℤ) + H - u) = (z : ℤ) := by dsimp [z, y]; omega
  have z'Int : ((y' : ℤ) + H - u) = (z' : ℤ) := by dsimp [z', y']; omega
  have wEnd : ((y + c : ℕ) : ℤ) + (c + t.val : ℕ) - (H + c : ℕ) + u =
      ((w + R : ℕ) : ℤ) := by dsimp [w, R]; omega
  have w'End : ((y' + c : ℕ) : ℤ) + (c + t.val : ℕ) - (H + c : ℕ) + u =
      ((w' + R : ℕ) : ℤ) := by dsimp [w', R]; omega
  dsimp only
  change D.ent ((y : ℤ) + H - u) (y + c : ℕ) =
      D.ent ((y' : ℤ) + H - u) (y' + c : ℕ) ∧
    D.ent (w : ℕ) ((y + c : ℕ) + (c + t.val : ℕ) - (H + c : ℕ) + u : ℤ) =
      D.ent (w' : ℕ) ((y' + c : ℕ) + (c + t.val : ℕ) - (H + c : ℕ) + u : ℤ)
  constructor
  · rw [zInt, z'Int, ← z_end, ← z'_end]
    exact (coincident_board_entryAt (z := z) (T := R) S).trans
      (firstEq.trans (coincident_board_entryAt (z := z') (T := R) S).symm)
  · rw [wEnd, w'End]
    exact (coincident_board_entryAt (z := w) (T := R) S).trans
      (secondEq.trans (coincident_board_entryAt (z := w') (T := R) S).symm)

/-- Every high grade below b cancels on the two actual ordered tests, including
both fixed families. -/
theorem coincident_mid_high_arm_zero {F B : Diagram} {N H Q b c d : ℕ}
    [NeZero b] [NeZero d] {h : Coequal F B N} {Fu : ℕ → ZMod b → HField}
    (S : ShorterLists h H b c d Fu)
    (headF : NaturalHead F N Q c b) (headRF : NaturalHead (rotate F) N Q c b)
    (bQ : b ≤ Q) (dvd : b ∣ Q) (room : 2 * Q + 3 * b + c ≤ N)
    (short : ShortItems F (b + c)) (growth : OffsetGrowth Fu H d b)
    (a t : ZMod b) (a0 : a ≠ 0) (out : a + t ≠ 0)
    {u : ℕ} (Hu : H < u) (ub : u < b) :
    coincidentArmDifference S a t.val u = 0 := by
  have M := coincident_mid_high_multipliers S bQ room a t Hu ub
  have W := coincident_mid_high_moving_weights S headF headRF bQ dvd room short growth a t a0 out Hu ub
  dsimp only at M W
  obtain ⟨A, A', B, B', K⟩ := M
  unfold coincidentArmDifference Board.armsZ
  dsimp only
  simp only [show (h.turn.board (H + c) S.reach).l = N from rfl,
    show (h.turn.board (H + c) S.reach).e = H + c from rfl]
  rw [A, A', B, B', K]
  simp only [Nat.cast_add] at W ⊢
  rw [W.1, W.2]
  ring

/-- A nonzero L-multiple has a true representative between the two L margins. -/
theorem coincident_nonzero_subgroup_bounds {b L : ℕ} [NeZero b]
    (Lb : L ∣ b) {r : ZMod b} (hr : r ∈ Slab.H b L) (r0 : r ≠ 0) :
    L ≤ r.val ∧ r.val + L ≤ b := by
  have b0 := Nat.pos_of_ne_zero (NeZero.ne b)
  have rpos : 0 < r.val := Nat.pos_of_ne_zero ((ZMod.val_eq_zero r).not.mpr r0)
  have rlt := ZMod.val_lt r
  have div : L ∣ r.val := (Slab.mem_H_nat (b := b) Lb r.val).1 (by
    simpa only [ZMod.natCast_zmod_val] using hr)
  have lo := Nat.le_of_dvd rpos div
  have hi := Nat.le_of_dvd (by omega : 0 < b - r.val) (Nat.dvd_sub Lb div)
  omega

/-- At or above b the actual first moving weight is zero. If its start is
negative it is padded; otherwise it compares with a genuine head-cut crossing. -/
theorem coincident_high_first_weight_zero {F B : Diagram} {N H Q b c d L : ℕ}
    [NeZero b] [NeZero d] {h : Coequal F B N} {Fu : ℕ → ZMod b → HField}
    (S : ShorterLists h H b c d Fu)
    (headF : NaturalHead F N Q c b) (headRF : NaturalHead (rotate F) N Q c b)
    (bQ : b ≤ Q) (dvd : b ∣ Q) (room : 2 * Q + 3 * b + c ≤ N)
    (short : ShortItems F (b + c)) (growth : OffsetGrowth Fu H d b)
    (HL : H < L) (Lb : L ∣ b) (a : ZMod b) (a0 : a ≠ 0) (ha : a ∈ Slab.H b L)
    {y u : ℕ} (yFit : y + c < N) (yClass : (y : ZMod b) = a)
    (ub : b ≤ u) :
    (h.turn.board (H + c) S.reach).ent ((y : ℤ) + H - u) (y + c : ℕ) = 0 := by
  let D := h.turn.board (H + c) S.reach
  have b0 := Nat.pos_of_ne_zero (NeZero.ne b)
  have db := Nat.le_of_dvd b0 S.dvd
  have step := S.step
  have cb : c < b := by omega
  have margins := coincident_nonzero_subgroup_bounds Lb ha a0
  by_cases neg : (y : ℤ) + H - u < 0
  · change D.ent ((y : ℤ) + H - u) (y + c : ℕ) = 0
    unfold Board.ent cint
    rw [ite_eq_right (by omega)]
  have fitStart : u ≤ y + H := by omega
  let z := y + H - u
  let R := c + u - H
  have zInt : ((y : ℤ) + H - u) = (z : ℤ) := by dsimp [z]; omega
  have endEq : z + R = y + c := by dsimp [z, R]; omega
  have zN : z + c < N := by dsimp [z]; omega
  have Rc : c < R := by dsimp [R]; omega
  have priv : (z : ZMod b) ≠ 0 ∨ (z : ZMod b) + R ≠ c := by
    right
    intro eq
    apply a0
    rw [← Nat.cast_add, endEq, Nat.cast_add, yClass] at eq
    exact add_right_cancel (by simpa only [zero_add] using eq)
  have zero : entryAt h.left h.span_left R z = 0 := by
    by_cases largeR : b ≤ R
    · exact (natural_vanishing h S headF headRF bQ dvd room short growth largeR zN priv).1
    have smallR : R < b := by omega
    let ref := Q + a.val + H - u
    have refNonneg : u ≤ Q + a.val + H := by dsimp [R] at smallR; omega
    have refStart : ref ≤ Q - 1 := by dsimp [ref]; omega
    have refEnd : ref + R = Q + a.val + c := by dsimp [ref, R]; omega
    have refN : ref + c < N := by dsimp [ref]; omega
    have same : (z : ZMod b) = ref := by
      have Qzero : (Q : ZMod b) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 dvd
      dsimp [z, ref]
      rw [Nat.cast_sub fitStart, Nat.cast_sub refNonneg]
      simp only [Nat.cast_add, yClass, Qzero, ZMod.natCast_zmod_val, zero_add]
    have large := large_of_shortItems h.left h.span_left short
    have reloc := pairReloc_of_heads h.left h.span_left headF headRF bQ dvd cb room
    have cmp := (natural_compared_growth h S headF headRF bQ dvd room large growth dvd_rfl R Rc).1
    have equal := compared_any (dvd_refl b) reloc large Rc (OffGrid c R) cmp zN refN same priv
    have refZero : entryAt h.left h.span_left R ref = 0 := by
      rw [entryAt_eq h.left h.span_left (by rw [refEnd]; omega), refEnd]
      have cut : IsCut F (Q - 1) := ⟨by rw [h.span_left]; omega, headF.cut_before⟩
      exact cM_eq_zero_of_cut h.left h.span_left cut refStart (by omega) (by omega)
    exact equal.trans refZero
  change D.ent ((y : ℤ) + H - u) (y + c : ℕ) = 0
  rw [zInt, ← endEq]
  exact (coincident_board_entryAt (z := z) (T := R) S).trans zero

/-- At or above b the second moving weight also vanishes. In the short
remaining band it is compared to the true pre-head cut at the actual target
residue; beyond that band the paid high-reach vanishing applies. -/
theorem coincident_high_second_weight_zero {F B : Diagram} {N H Q b c d L : ℕ}
    [NeZero b] [NeZero d] {h : Coequal F B N} {Fu : ℕ → ZMod b → HField}
    (S : ShorterLists h H b c d Fu)
    (headF : NaturalHead F N Q c b) (headRF : NaturalHead (rotate F) N Q c b)
    (bQ : b ≤ Q) (dvd : b ∣ Q) (room : 2 * Q + 3 * b + c ≤ N)
    (short : ShortItems F (b + c)) (growth : OffsetGrowth Fu H d b)
    (HL : H < L) (Lb : L ∣ b) (a t : ZMod b)
    (ha : a ∈ Slab.H b L) (ht : t ∈ Slab.H b L) (out : a + t ≠ 0)
    {y u : ℕ} (yFit : y + t.val + c < N) (yClass : (y : ZMod b) = a)
    (ub : b ≤ u) :
    (h.turn.board (H + c) S.reach).ent (y + t.val : ℕ)
      ((y + c : ℤ) + (c + t.val : ℕ) - (H + c : ℕ) + u) = 0 := by
  let D := h.turn.board (H + c) S.reach
  let z := y + t.val
  let R := c + u - H
  have b0 := Nat.pos_of_ne_zero (NeZero.ne b)
  have db := Nat.le_of_dvd b0 S.dvd
  have step := S.step
  have cb : c < b := by omega
  have tVal := ZMod.val_lt t
  have rBound := coincident_nonzero_subgroup_bounds Lb (add_mem ha ht) out
  have Rc : c < R := by dsimp [R]; omega
  have zN : z + c < N := by dsimp [z]; omega
  have zClass : (z : ZMod b) = a + t := by
    dsimp [z]
    simp only [Nat.cast_add, yClass, ZMod.natCast_zmod_val]
  have priv : (z : ZMod b) ≠ 0 ∨ (z : ZMod b) + R ≠ c :=
    Or.inl (by rw [zClass]; exact out)
  have zero : entryAt h.left h.span_left R z = 0 := by
    by_cases largeR : b ≤ R
    · exact (natural_vanishing h S headF headRF bQ dvd room short growth largeR zN priv).1
    have smallR : R < b := by omega
    let ref := Q - b + (a + t).val
    have refStart : ref ≤ Q - 1 := by dsimp [ref]; have := ZMod.val_lt (a + t); omega
    have refEnd : Q - 1 < ref + R := by dsimp [ref, R]; omega
    have refN : ref + c < N := by dsimp [ref]; have := ZMod.val_lt (a + t); omega
    have same : (z : ZMod b) = ref := by
      have Qzero : ((Q - b : ℕ) : ZMod b) = 0 :=
        (ZMod.natCast_eq_zero_iff _ _).2 (Nat.dvd_sub dvd dvd_rfl)
      rw [zClass]
      dsimp [ref]
      simp only [Nat.cast_add, Qzero, zero_add, ZMod.natCast_zmod_val]
    have large := large_of_shortItems h.left h.span_left short
    have reloc := pairReloc_of_heads h.left h.span_left headF headRF bQ dvd cb room
    have cmp := (natural_compared_growth h S headF headRF bQ dvd room large growth dvd_rfl R Rc).1
    have equal := compared_any (dvd_refl b) reloc large Rc (OffGrid c R) cmp zN refN same priv
    have refFit : ref + R ≤ N := by
      have rv := ZMod.val_lt (a + t)
      dsimp [ref]
      omega
    have refZero : entryAt h.left h.span_left R ref = 0 := by
      rw [entryAt_eq h.left h.span_left refFit]
      have cut : IsCut F (Q - 1) := ⟨by rw [h.span_left]; omega, headF.cut_before⟩
      exact cM_eq_zero_of_cut h.left h.span_left cut refStart refEnd refFit
    exact equal.trans refZero
  have endEq : ((y + c : ℕ) : ℤ) + (c + t.val : ℕ) - (H + c : ℕ) + u =
      ((z + R : ℕ) : ℤ) := by dsimp [z, R]; omega
  simp only [Nat.cast_add] at endEq ⊢
  rw [endEq]
  exact (coincident_board_entryAt (z := z) (T := R) S).trans zero

/-- Every high grade at or beyond b is zero on each actual board test:
both moving weights vanish and both fixed weights are padded zero. -/
theorem coincident_high_tail_single_zero {F B : Diagram} {N H Q b c d L : ℕ}
    [NeZero b] [NeZero d] {h : Coequal F B N} {Fu : ℕ → ZMod b → HField}
    (S : ShorterLists h H b c d Fu)
    (headF : NaturalHead F N Q c b) (headRF : NaturalHead (rotate F) N Q c b)
    (bQ : b ≤ Q) (dvd : b ∣ Q) (room : 2 * Q + 3 * b + c ≤ N)
    (short : ShortItems F (b + c)) (growth : OffsetGrowth Fu H d b)
    (HL : H < L) (Lb : L ∣ b) (a t : ZMod b)
    (a0 : a ≠ 0) (ha : a ∈ Slab.H b L) (ht : t ∈ Slab.H b L) (out : a + t ≠ 0)
    (tfit : H + t.val < b) {y u : ℕ}
    (yFit : y + t.val + c < N) (yClass : (y : ZMod b) = a) (ub : b ≤ u) :
    (h.turn.board (H + c) S.reach).armsZ ((y : ℤ) + H) ((c : ℤ) - H)
      (c + t.val) (y + t.val) (y + c) u = 0 := by
  have W1 := coincident_high_first_weight_zero S headF headRF bQ dvd room short growth
    HL Lb a a0 ha (y := y) (u := u) (by omega) yClass ub
  have W2 := coincident_high_second_weight_zero S headF headRF bQ dvd room short growth
    HL Lb a t ha ht out (y := y) (u := u) yFit yClass ub
  have fixed := coincident_high_fixed_padding S t tfit ub
  dsimp only at fixed
  unfold Board.armsZ
  simp only [show (h.turn.board (H + c) S.reach).l = N from rfl,
    show (h.turn.board (H + c) S.reach).e = H + c from rfl]
  simp only [Nat.cast_add] at W1 W2 fixed ⊢
  rw [W1, W2, fixed.1, fixed.2]
  ring

/-- The full anchored high-arm sum is paid pointwise on the true physical
subgroup, including the narrow band just beyond b. -/
theorem anchored_coincident_high_sum_zero {F B : Diagram} {N H Q b c d L : ℕ}
    [NeZero b] [NeZero d] {h : Coequal F B N} {Fu : ℕ → ZMod b → HField}
    (S : ShorterLists h H b c d Fu)
    (headF : NaturalHead F N Q c b) (headRF : NaturalHead (rotate F) N Q c b)
    (bQ : b ≤ Q) (dvd : b ∣ Q) (room : 2 * Q + 3 * b + c ≤ N)
    (short : ShortItems F (b + c)) (growth : OffsetGrowth Fu H d b)
    (HL : H < L) (Lb : L ∣ b) (a t : ZMod b)
    (a0 : a ≠ 0) (ha : a ∈ Slab.H b L) (t0 : t ≠ 0) (ht : t ∈ Slab.H b L)
    (out : a + t ≠ 0) :
    ∑ u ∈ Ico (H + 1) (N + (H + c) + 1), coincidentArmDifference S a t.val u = 0 := by
  have b0 := Nat.pos_of_ne_zero (NeZero.ne b)
  have av := ZMod.val_lt a
  have tv := ZMod.val_lt t
  have tfit := coincident_subgroup_shift_fit HL Lb ht t0
  let y := b + a.val
  let y' := 2 * b + a.val
  have cy : (y : ZMod b) = a := by
    dsimp [y]
    simp only [Nat.cast_add, ZMod.natCast_self, zero_add, ZMod.natCast_zmod_val]
  have cy' : (y' : ZMod b) = a := by
    dsimp [y']
    simp only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, mul_zero, zero_add,
      ZMod.natCast_zmod_val]
  have fit : y + t.val + c < N := by dsimp [y]; omega
  have fit' : y' + t.val + c < N := by dsimp [y']; omega
  apply Finset.sum_eq_zero
  intro u hu
  have bounds := Finset.mem_Ico.mp hu
  by_cases low : u < b
  · exact coincident_mid_high_arm_zero S headF headRF bQ dvd room short growth a t a0 out
      (by omega) low
  · have ub : b ≤ u := by omega
    have first := coincident_high_tail_single_zero S headF headRF bQ dvd room short growth
      HL Lb a t a0 ha ht out tfit fit cy ub
    have second := coincident_high_tail_single_zero S headF headRF bQ dvd room short growth
      HL Lb a t a0 ha ht out tfit fit' cy' ub
    change (h.turn.board (H + c) S.reach).armsZ ((y : ℤ) + H) ((c : ℤ) - H)
      (c + t.val) (y + t.val) (y + c) u -
        (h.turn.board (H + c) S.reach).armsZ ((y' : ℤ) + H) ((c : ℤ) - H)
          (c + t.val) (y' + t.val) (y' + c) u = 0
    rw [first, second, sub_self]

/-- With the actual high and quadratic sums paid, only the lower-arm cancellation
remains in the anchored coincident-grade consumer. -/
theorem anchored_coincident_grade_lower_only {F B : Diagram} {N H Q b c d L : ℕ}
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
      ∑ u ∈ range H, coincidentArmDifference S a t.val u = 0) :
    ∀ t ∈ Slab.H b L, Fu H (a + t) = Fu H t := by
  apply anchored_coincident_grade_without_quadratic S H0 headF headRF headB headRB bQ dvd room
    shortF shortRB growth HL Lb a ha a0 changed low
  intro t ht t0 out
  exact anchored_coincident_high_sum_zero S headF headRF bQ dvd room shortF growth HL Lb
    a t a0 ha t0 ht out

end SkewExistenceAyb.Offsets
