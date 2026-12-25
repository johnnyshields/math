/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Offsets.NoDropCoincidentNegativePassage
import SkewExistenceAyb.Offsets.NoDropCoincidentNegativeReach

/-! Signed comparisons inside actual private slabs. -/

namespace SkewExistenceAyb.Offsets

open SkewExistenceAyb SkewExistenceAyb.Placements SkewExistenceAyb.FullDiagonal
  SkewExistenceAyb.Slab SkewExistenceAyb.OneShort SkewGluing SkewRestorationClock.Words Finset Matrix

/-- The subgroup margin pays the first signed strict-fit gate. -/
theorem negative_first_subgroup_strict_fit {b L H c u : ℕ} [NeZero b]
    (Lb : L ∣ b) (HL : H < L) (a : ZMod b) (a0 : a ≠ 0)
    (ha : a ∈ Slab.H b L) (negative : c + u < H) :
    a.val + (H - (c + u)) < b - c := by
  have margin := coincident_nonzero_subgroup_bounds Lb ha a0
  omega

/-- An aligned pair of slab origins has actual free-or-leaf signed windows,
provided its second private slab fits in the word. -/
theorem natural_signed_aligned_pair {F B : Diagram} {N H Q b c d m : ℕ}
    [NeZero b] [NeZero d] (h : Coequal F B N) {Fu : ℕ → ZMod b → HField}
    (S : ShorterLists h H b c d Fu)
    (head : NaturalHead F N Q c b) (headRot : NaturalHead (rotate F) N Q c b)
    (bQ : b ≤ Q) (dvd : b ∣ Q) (room : 2 * Q + 3 * b + c ≤ N)
    (short : ShortItems F (b + c)) (growth : OffsetGrowth Fu H d b)
    (mb : b ∣ m) (fit : m + b + c + (b - c - 1) + c < N) :
    ∃ (ref : Window h.left h.span_left c (b - c - 1)),
      Nonempty (SignedRootSlab (d := d) h ref (m + c)) ∧
      Nonempty (SignedRootSlab (d := d) h ref (m + b + c)) := by
  have b0 := Nat.pos_of_ne_zero (NeZero.ne b)
  have db := Nat.le_of_dvd b0 S.dvd
  have step := S.step
  obtain ⟨cut0, cut1⟩ := natural_initial_slab_cuts h S head headRot bQ dvd room short growth
  let ref : Window h.left h.span_left c (b - c - 1) :=
    ⟨by omega, sep_of_isCut h.left h.span_left cut0,
      (show c + (b - c - 1) = b - 1 by omega).symm ▸
        sep_of_isCut h.left h.span_left cut1⟩
  have mz : (m : ZMod b) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 mb
  have phase1 : ((m + c : ℕ) : ZMod b) = c := by rw [Nat.cast_add, mz, zero_add]
  have phase2 : ((m + b + c : ℕ) : ZMod b) = c := by
    simp only [Nat.cast_add, mz, ZMod.natCast_self, zero_add]
  have at1 := natural_root_slab_at_of_phase h S head headRot bQ dvd room short growth
    phase1 (by omega)
  have at2 := natural_root_slab_at_of_phase h S head headRot bQ dvd room short growth
    phase2 fit
  exact ⟨ref, natural_signed_root_slab_at h S head headRot bQ dvd room short growth ref at1,
    natural_signed_root_slab_at h S head headRot bQ dvd room short growth ref at2⟩

/-- For a nonzero subgroup phase the first strict gate is automatic. Its
unique corner is at the original phase, and the factorization degenerates:
one mixed factor is the first weight itself. -/
theorem negative_first_subgroup_corner_degenerates {F B : Diagram}
    {N H Q b c d L u : ℕ} [NeZero b] [NeZero d]
    (h : Coequal F B N) {Fu : ℕ → ZMod b → HField}
    (S : ShorterLists h H b c d Fu)
    (head : NaturalHead F N Q c b) (headRot : NaturalHead (rotate F) N Q c b)
    (bQ : b ≤ Q) (dvd : b ∣ Q) (room : 2 * Q + 3 * b + c ≤ N)
    (short : ShortItems F (b + c)) (growth : OffsetGrowth Fu H d b)
    (Lb : L ∣ b) (dL : d ∣ L) (HL : H < L)
    (a t : ZMod b) (a0 : a ≠ 0) (ha : a ∈ Slab.H b L)
    (negative : c + u < H) (changed : offSubgroupFirstWeight S a t u ≠ 0) :
    ∃ (ref : Window h.left h.span_left c (b - c - 1))
      (P : SignedRootSlab (d := d) h ref (b + c))
      (R : SignedRootSlab (d := d) h ref (2 * b + c))
      (i j x y : Fin (b - c - 1)),
      i.val = a.val + (H - (c + u)) - 1 ∧ j.val = a.val - 1 ∧
      c + 1 + x.val = a.val ∧ y = j ∧
      offSubgroupFirstWeight S a t u = (wK P.window - wK R.window) i j ∧
      (wK P.window - wK R.window) i y = offSubgroupFirstWeight S a t u ∧
      (wK P.window - wK R.window) x y ≠ 0 := by
  have b0 := Nat.pos_of_ne_zero (NeZero.ne b)
  have db := Nat.le_of_dvd b0 S.dvd
  have step := S.step
  have margins := coincident_nonzero_subgroup_bounds Lb ha a0
  have av := ZMod.val_lt a
  have adiv : d ∣ a.val := dL.trans ((Slab.mem_H_nat (b := b) Lb a.val).1
    (by simpa only [ZMod.natCast_zmod_val] using ha))
  have fit := negative_first_subgroup_strict_fit Lb HL a a0 ha negative
  let k := H - (c + u)
  have k0 : 0 < k := by dsimp [k]; omega
  obtain ⟨ref, ⟨P⟩, ⟨R⟩⟩ :=
    natural_signed_aligned_pair h S head headRot bQ dvd room short growth
      (m := b) (dvd_refl b) (by omega)
  rw [← two_mul] at R
  let i : Fin (b - c - 1) := ⟨a.val + k - 1, by dsimp [k] at *; omega⟩
  let j : Fin (b - c - 1) := ⟨a.val - 1, by omega⟩
  let z := b + a.val
  let z' := 2 * b + a.val
  have f1 := TwoCapsTranslatedContact.board_entry_actual h.turn S.reach
    (i := z + c + k) (j := z + c) (by dsimp [z]; omega)
  have f2 := TwoCapsTranslatedContact.board_entry_actual h.turn S.reach
    (i := z' + c + k) (j := z' + c) (by dsimp [z']; omega)
  have eqL : h.turn.left = h.left := Subsingleton.elim _ _
  have eqS : h.turn.span_left = h.span_left := Subsingleton.elim _ _
  rw [eqL, eqS] at f1 f2
  have row1 : ((z : ℤ) + H - u) = (z + c + k : ℕ) := by dsimp [k]; omega
  have row2 : ((z' : ℤ) + H - u) = (z' + c + k : ℕ) := by dsimp [k]; omega
  have p := P.read i j
  have r := R.read i j
  have p1 : b + c + 1 + i.val = z + c + k := by dsimp [i, z]; omega
  have p2 : 2 * b + c + 1 + i.val = z' + c + k := by dsimp [i, z']; omega
  have q1 : b + c + 1 + j.val = z + c := by dsimp [j, z]; omega
  have q2 : 2 * b + c + 1 + j.val = z' + c := by dsimp [j, z']; omega
  rw [p1, q1] at p
  rw [p2, q2] at r
  have read : offSubgroupFirstWeight S a t u = (wK P.window - wK R.window) i j := by
    change (h.turn.board (H + c) S.reach).ent ((z : ℤ) + H - u) (z + c : ℕ) -
      (h.turn.board (H + c) S.reach).ent ((z' : ℤ) + H - u) (z' + c : ℕ) = _
    rw [row1, row2, f1, f2, p, r, Matrix.sub_apply]
  have ne : (wK P.window - wK R.window) i j ≠ 0 := by rw [← read]; exact changed
  have adjusted : i.val + c - j.val = H - u := by dsimp [i, j, k]; omega
  obtain ⟨x, y, xy, grid, left, right, factor, corner, mixed1, mixed2, unique⟩ :=
    signed_root_slab_corner P R ne (by dsimp [i, j]; omega) (by rw [adjusted]; omega)
  have lo : a.val ≤ c + 1 + x.val := by dsimp [j] at left; omega
  have hi : c + 1 + x.val < a.val + d := by dsimp [i, k] at right; omega
  have phase : c + 1 + x.val = a.val := by
    by_contra neq
    have div : d ∣ (c + 1 + x.val) - a.val := Nat.dvd_sub grid adiv
    have lower := Nat.le_of_dvd (by omega : 0 < (c + 1 + x.val) - a.val) div
    omega
  have yj : y = j := by
    apply Fin.ext
    dsimp [j]
    omega
  refine ⟨ref, P, R, i, j, x, y, rfl, rfl, phase, yj, read, ?_, corner⟩
  rw [yj, ← read]

/-- The actual second negative weight is read on aligned real slabs when its
two reversed endpoints lie in one strict private slab. -/
theorem negative_second_actual_slabs {F B : Diagram} {N H Q b c d u : ℕ}
    [NeZero b] [NeZero d] (h : Coequal F B N) {Fu : ℕ → ZMod b → HField}
    (S : ShorterLists h H b c d Fu)
    (head : NaturalHead F N Q c b) (headRot : NaturalHead (rotate F) N Q c b)
    (bQ : b ≤ Q) (dvd : b ∣ Q) (room : 2 * Q + 3 * b + c ≤ N)
    (short : ShortItems F (b + c)) (growth : OffsetGrowth Fu H d b)
    (a t : ZMod b) (negative : c + u < H)
    (sameSlab : c + (H - (c + u)) < (a + t).val) :
    ∃ (m : ℕ) (ref : Window h.left h.span_left c (b - c - 1))
      (P : SignedRootSlab (d := d) h ref (m + c))
      (R : SignedRootSlab (d := d) h ref (m + b + c))
      (i j : Fin (b - c - 1)),
      i.val = (a + t).val - c - 1 ∧
      j.val = (a + t).val - (H - (c + u)) - c - 1 ∧
      i.val + c - j.val = H - u ∧ j.val ≤ i.val + c ∧
      offSubgroupSecondWeight S a t u = (wK P.window - wK R.window) i j := by
  have b0 := Nat.pos_of_ne_zero (NeZero.ne b)
  have db := Nat.le_of_dvd b0 S.dvd
  have step := S.step
  have av := ZMod.val_lt a
  have tv := ZMod.val_lt t
  have rv := ZMod.val_lt (a + t)
  let z := b + a.val + t.val
  let z' := 2 * b + a.val + t.val
  let k := H - (c + u)
  let r := (a + t).val
  let m := z - r
  have k0 : 0 < k := by dsimp [k]; omega
  have zclass : (z : ZMod b) = a + t := by
    dsimp [z]
    simp only [Nat.cast_add, ZMod.natCast_self, zero_add, ZMod.natCast_zmod_val]
  have rem : z % b = r := by
    have v := congrArg ZMod.val zclass
    simpa only [ZMod.val_natCast] using v
  have mb : b ∣ m := by dsimp [m]; rw [← rem]; exact Nat.dvd_sub_mod z
  have mr : m + r = z := by dsimp [m, r, z]; omega
  have mz' : m + b + r = z' := by dsimp [z, z'] at mr ⊢; omega
  have fit : m + b + c + (b - c - 1) + c < N := by dsimp [m, z]; omega
  obtain ⟨ref, ⟨P⟩, ⟨R⟩⟩ :=
    natural_signed_aligned_pair h S head headRot bQ dvd room short growth mb fit
  let i : Fin (b - c - 1) := ⟨r - c - 1, by dsimp [r]; omega⟩
  let j : Fin (b - c - 1) := ⟨r - k - c - 1, by dsimp [r, k]; omega⟩
  refine ⟨m, ref, P, R, i, j, rfl, rfl, ?_, ?_, ?_⟩
  · dsimp [i, j, k] at *; omega
  · dsimp [i, j] at *; omega
  have first := TwoCapsTranslatedContact.board_entry_actual h.turn S.reach
    (i := z) (j := z - k) (by dsimp [z]; omega)
  have second := TwoCapsTranslatedContact.board_entry_actual h.turn S.reach
    (i := z') (j := z' - k) (by dsimp [z']; omega)
  have eqL : h.turn.left = h.left := Subsingleton.elim _ _
  have eqS : h.turn.span_left = h.span_left := Subsingleton.elim _ _
  rw [eqL, eqS] at first second
  have p := P.read i j
  have q := R.read i j
  have p1 : m + c + 1 + i.val = z := by dsimp [i, r] at *; omega
  have p2 : m + b + c + 1 + i.val = z' := by dsimp [i, r] at *; omega
  have q1 : m + c + 1 + j.val = z - k := by dsimp [j, r, k] at *; omega
  have q2 : m + b + c + 1 + j.val = z' - k := by dsimp [j, r, k] at *; omega
  rw [p1, q1] at p
  rw [p2, q2] at q
  have col1 : (((b + a.val + c : ℕ) : ℤ) + (c + t.val : ℕ) -
      (H + c : ℕ) + u) = (z - k : ℕ) := by dsimp [z, k]; omega
  have col2 : (((2 * b + a.val + c : ℕ) : ℤ) + (c + t.val : ℕ) -
      (H + c : ℕ) + u) = (z' - k : ℕ) := by dsimp [z', k]; omega
  simp only [Nat.cast_add] at col1 col2
  change (h.turn.board (H + c) S.reach).ent (z : ℕ)
      (((b + a.val + c : ℕ) : ℤ) + (c + t.val : ℕ) - (H + c : ℕ) + u) -
    (h.turn.board (H + c) S.reach).ent (z' : ℕ)
      (((2 * b + a.val + c : ℕ) : ℤ) + (c + t.val : ℕ) - (H + c : ℕ) + u) = _
  simp only [Nat.cast_add] at first second ⊢
  rw [col1, col2, first, second, p, q, Matrix.sub_apply]

/-- A nonzero second signed weight factors through the unique actual changed
corner in its adjusted interval; the two mixed differences remain explicit. -/
theorem negative_second_factors_through_corner {F B : Diagram} {N H Q b c d u : ℕ}
    [NeZero b] [NeZero d] (h : Coequal F B N) {Fu : ℕ → ZMod b → HField}
    (S : ShorterLists h H b c d Fu)
    (head : NaturalHead F N Q c b) (headRot : NaturalHead (rotate F) N Q c b)
    (bQ : b ≤ Q) (dvd : b ∣ Q) (room : 2 * Q + 3 * b + c ≤ N)
    (short : ShortItems F (b + c)) (growth : OffsetGrowth Fu H d b)
    (a t : ZMod b) (negative : c + u < H)
    (sameSlab : c + (H - (c + u)) < (a + t).val)
    (changed : offSubgroupSecondWeight S a t u ≠ 0) :
    ∃ (m : ℕ) (ref : Window h.left h.span_left c (b - c - 1))
      (P : SignedRootSlab (d := d) h ref (m + c))
      (R : SignedRootSlab (d := d) h ref (m + b + c))
      (i j x y : Fin (b - c - 1)),
      i.val = (a + t).val - c - 1 ∧
      j.val = (a + t).val - (H - (c + u)) - c - 1 ∧
      y.val = x.val + c ∧ d ∣ c + 1 + x.val ∧
      (a + t).val - (H - u) ≤ c + 1 + x.val ∧ c + 1 + x.val ≤ (a + t).val ∧
      offSubgroupSecondWeight S a t u * (wK P.window - wK R.window) x y =
        (wK P.window - wK R.window) i y * (wK P.window - wK R.window) x j ∧
      (wK P.window - wK R.window) x y ≠ 0 ∧
      (wK P.window - wK R.window) i y ≠ 0 ∧
      (wK P.window - wK R.window) x j ≠ 0 ∧
      ∀ x' : Fin (b - c - 1), d ∣ c + 1 + x'.val →
        j.val ≤ x'.val + c → x'.val ≤ i.val → x' = x := by
  obtain ⟨m, ref, P, R, i, j, iv, jv, adjusted, nonneg, read⟩ :=
    negative_second_actual_slabs h S head headRot bQ dvd room short growth a t negative sameSlab
  have step := S.step
  have small : i.val + c - j.val < d := by rw [adjusted]; omega
  have ne : (wK P.window - wK R.window) i j ≠ 0 := by rw [← read]; exact changed
  obtain ⟨x, y, xy, grid, left, right, factor, corner, mixed1, mixed2, unique⟩ :=
    signed_root_slab_corner P R ne nonneg small
  have lower : (a + t).val - (H - u) ≤ c + 1 + x.val := by omega
  have upper : c + 1 + x.val ≤ (a + t).val := by omega
  refine ⟨m, ref, P, R, i, j, x, y, iv, jv, xy, grid, lower, upper, ?_,
    corner, mixed1, mixed2, unique⟩
  rw [read]
  exact factor

/-- A negative second-arm multiplier vanishes when its actual start phase is
in the joint lower-period subgroup. This is a subgroup zero, not grade-H
invariance and not a class-sum conclusion. -/
theorem negative_second_multiplier_of_start_period {F B : Diagram}
    {N H b c d L u : ℕ} [NeZero b] {h : Coequal F B N}
    {Fu : ℕ → ZMod b → HField} (S : ShorterLists h H b c d Fu)
    (a t : ZMod b) (uH : u < H) (perA : Function.Periodic (Fu u) a)
    (groupEq : EarlierPeriodSubgroup (H := H) Fu = Slab.H b L)
    (start : a + t + u - H ∈ Slab.H b L) :
    coincidentShiftedProfile Fu H u t = 0 := by
  have period : Function.Periodic (Fu u) (a + t + u - H) := by
    have mem : a + t + u - H ∈ EarlierPeriodSubgroup (H := H) Fu := by
      rw [groupEq]
      exact start
    exact mem u uH
  have zero := coincident_lower_zero_class S uH
  have z : Fu u (a + t + u - H) = 0 := by
    have e := period 0
    simpa only [zero_add, zero] using e
  have v := perA (t + u - H)
  have eq : (t + u - H) + a = a + t + u - H := by ring
  unfold coincidentShiftedProfile
  rw [eq, z] at v
  exact v.symm

/-- When the same-slab gate fails, the true second weight remains the
difference of its two physical signed entries; no cut-zero is substituted. -/
theorem negative_second_straddling_exact {F B : Diagram}
    {N H Q b c d u : ℕ} [NeZero b] {h : Coequal F B N}
    {Fu : ℕ → ZMod b → HField} (S : ShorterLists h H b c d Fu)
    (bQ : b ≤ Q) (room : 2 * Q + 3 * b + c ≤ N) (a t : ZMod b)
    (negative : c + u < H)
    (straddle : ¬ c + (H - (c + u)) < (a + t).val) :
    (a + t).val ≤ H - u ∧
      let y := b + a.val
      let y' := 2 * b + a.val
      let k := H - (c + u)
      offSubgroupSecondWeight S a t u =
        ent (cM h.left h.span_left) (y + t.val) (N - (y + t.val - k)) -
        ent (cM h.left h.span_left) (y' + t.val) (N - (y' + t.val - k)) := by
  constructor
  · omega
  · exact (off_subgroup_negative_reach_physical S bQ room a t negative).2

/-- The exact minimum-principle consumption for a same-slab second weight.
The two premises are explicitly physical: changed corners lie in the earlier
subgroup, and a nonzero mixed entry is priced at its adjusted length. -/
theorem negative_second_multiplier_of_physical_minimum {F B : Diagram}
    {N H Q b c d L u : ℕ} [NeZero b] [NeZero d]
    (h : Coequal F B N) {Fu : ℕ → ZMod b → HField}
    (S : ShorterLists h H b c d Fu)
    (head : NaturalHead F N Q c b) (headRot : NaturalHead (rotate F) N Q c b)
    (bQ : b ≤ Q) (dvd : b ∣ Q) (room : 2 * Q + 3 * b + c ≤ N)
    (short : ShortItems F (b + c)) (growth : OffsetGrowth Fu H d b)
    (a t : ZMod b) (ha : a ∈ Slab.H b L) (tOutside : t ∉ Slab.H b L)
    (perA : Function.Periodic (Fu u) a) (negative : c + u < H)
    (sameSlab : c + (H - (c + u)) < (a + t).val)
    (changed : offSubgroupSecondWeight S a t u ≠ 0)
    (cornerOnL : ∀ m q, q < b →
      ent (cM h.left h.span_left) (m + q) (N - (m + q + c)) ≠
        ent (cM h.left h.span_left) (m + b + q) (N - (m + b + q + c)) →
      (q : ZMod b) ∈ Slab.H b L)
    (minimum : ∀ m q, q < b → (a + t).val - (H - u) ≤ q → q ≤ (a + t).val →
      ent (cM h.left h.span_left) (m + q)
          (N - (m + ((a + t).val - (H - u)) + c)) ≠
        ent (cM h.left h.span_left) (m + b + q)
          (N - (m + b + ((a + t).val - (H - u)) + c)) →
      H ≤ q - ((a + t).val - (H - u)) + delayAt Fu (a + t + u - H)) :
    coincidentShiftedProfile Fu H u t = 0 := by
  have step := S.step
  have b0 := Nat.pos_of_ne_zero (NeZero.ne b)
  have db := Nat.le_of_dvd b0 S.dvd
  have rv := ZMod.val_lt (a + t)
  have uH : u < H := by omega
  obtain ⟨m, ref, P, R, i, j, x, y, iv, jv, xy, grid, lower, upper,
    factor, corner, mixed1, mixed2, unique⟩ :=
    negative_second_factors_through_corner h S head headRot bQ dvd room short growth
      a t negative sameSlab changed
  let q := c + 1 + x.val
  let z := (a + t).val - (H - u)
  have qb : q < b := by dsimp [q]; have := x.isLt; omega
  have qlo : z ≤ q := lower
  have qhi : q ≤ (a + t).val := upper
  have pCorner := P.read x y
  have rCorner := R.read x y
  have prc : m + c + 1 + x.val = m + q := by dsimp [q]; omega
  have rrc : m + b + c + 1 + x.val = m + b + q := by dsimp [q]; omega
  have pcc : m + c + 1 + y.val = m + q + c := by dsimp [q]; omega
  have rcc : m + b + c + 1 + y.val = m + b + q + c := by dsimp [q]; omega
  rw [prc, pcc] at pCorner
  rw [rrc, rcc] at rCorner
  have physicalCorner :
      ent (cM h.left h.span_left) (m + q) (N - (m + q + c)) ≠
        ent (cM h.left h.span_left) (m + b + q) (N - (m + b + q + c)) := by
    intro eq
    apply corner
    rw [Matrix.sub_apply, sub_eq_zero]
    exact pCorner.symm.trans (eq.trans rCorner)
  have qL := cornerOnL m q qb physicalCorner
  have qlt : q < (a + t).val := by
    by_contra bad
    have eq : q = (a + t).val := by omega
    have sumMem : a + t ∈ Slab.H b L := by
      simpa only [eq, ZMod.natCast_zmod_val] using qL
    have tmem := (Slab.H b L).sub_mem sumMem ha
    exact tOutside (by simpa only [add_sub_cancel_left] using tmem)
  have pMixed := P.read x j
  have rMixed := R.read x j
  have pmcol : m + c + 1 + j.val = m + z + c := by dsimp [z]; omega
  have rmcol : m + b + c + 1 + j.val = m + b + z + c := by dsimp [z]; omega
  rw [prc, pmcol] at pMixed
  rw [rrc, rmcol] at rMixed
  have physicalMixed :
      ent (cM h.left h.span_left) (m + q) (N - (m + z + c)) ≠
        ent (cM h.left h.span_left) (m + b + q) (N - (m + b + z + c)) := by
    intro eq
    apply mixed2
    rw [Matrix.sub_apply, sub_eq_zero]
    exact pMixed.symm.trans (eq.trans rMixed)
  have priced := minimum m q qb qlo qhi physicalMixed
  have delay : u + 1 ≤ delayAt Fu (a + t + u - H) := by dsimp [z] at *; omega
  have period := ((le_delayAt (show u + 1 ≤ b by omega)).1 delay) u (by omega)
  have blank := coincident_lower_zero_class S uH
  have startZero : Fu u (a + t + u - H) = 0 := by
    have v := period 0
    simpa only [zero_add, blank] using v
  have v := perA (t + u - H)
  have eq : t + u - H + a = a + t + u - H := by ring
  unfold coincidentShiftedProfile
  rw [eq, startZero] at v
  exact v.symm

end SkewExistenceAyb.Offsets
