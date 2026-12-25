/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Offsets.NoDropChangingCornerLeaf
import SkewExistenceAyb.Offsets.NoDropCoincidentOffOrbit

/-! Actual slab windows and signed reads for the lower first arm. -/

namespace SkewExistenceAyb.Offsets

open SkewExistenceAyb SkewExistenceAyb.Placements SkewExistenceAyb.FullDiagonal
  SkewExistenceAyb.Slab SkewExistenceAyb.OneShort SkewGluing SkewRestorationClock.Words Finset Matrix
open PowerSeries (coeff)

/-- The local block reads an entire strict private leaf slab, including
below-diagonal entries. No ambient cut is asserted inside the leaf. -/
theorem natural_leaf_intrinsic_signed_kernel {F G E : Diagram}
    {N H Q b c d a : ℕ} [NeZero b] [NeZero d]
    (h : Coequal F G N) {Fu : ℕ → ZMod b → HField}
    (S : ShorterLists h H b c d Fu)
    (head : NaturalHead F N Q c b) (headRot : NaturalHead (rotate F) N Q c b)
    (bQ : b ≤ Q) (dvd : b ∣ Q) (room : 2 * Q + 3 * b + c ≤ N)
    (short : ShortItems F (b + c)) (growth : OffsetGrowth Fu H d b)
    (I : ItemOf F a (b + c) E) {x j : ℕ}
    (xb : x < b) (cj : c < j) (jb : j < b) :
    ent (cM h.left h.span_left) (a + x) (N - (a + j)) =
      ent (cM I.connected I.span_eq) x (b + c - j) := by
  obtain ⟨-, nu, mu⟩ := natural_leaf_gauges_below_step h S head headRot bQ dvd room short growth I
  let y := b + c - j
  have y0 : 0 < y := by dsimp [y]; omega
  have yb : y < b := by dsimp [y]; omega
  rw [show a + j = a + (b + c) - y by dsimp [y]; omega,
    I.local_block h.left h.span_left (by omega) (by omega)]
  rw [sum_eq_single_of_mem x (mem_range.mpr (Nat.lt_succ_self _))]
  · rw [sum_eq_single_of_mem y (mem_range.mpr (Nat.lt_succ_self _))]
    · rw [Nat.sub_self, Nat.sub_self, PowerSeries.coeff_zero_eq_constantCoeff_apply,
        PowerSeries.coeff_zero_eq_constantCoeff_apply, (constantCoeff_nu I h.left).1,
        (constantCoeff_nu I h.left).2, one_mul, one_mul, ite_eq_right, sub_zero]
      exact fun e => (Nat.ne_of_gt y0) e.2
    · intro q hq qy
      have hqp := mem_range.mp hq
      rw [mu _ (by omega) (by omega), mul_zero, zero_mul]
  · intro p hp px
    have hp' := mem_range.mp hp
    exact sum_eq_zero fun q _ => by rw [nu _ (by omega) (by omega), zero_mul, zero_mul]

/-- A physical root slab together with its inclusive signed read, in its own
root or leaf word. -/
structure SignedRootSlab {F B : Diagram} {N b c d : ℕ} (h : Coequal F B N)
    (ref : Window h.left h.span_left c (b - c - 1)) (s : ℕ) where
  A : Diagram
  hA : IsConnectedSkew A
  L : ℕ
  spanA : span A = L
  start : ℕ
  window : Window hA spanA start (b - c - 1)
  units : CommonUnits h.left hA (b - c - 1)
  visible : CornersOnly ref window c d (c + 1)
  read : ∀ x y : Fin (b - c - 1),
    ent (cM h.left h.span_left) (s + 1 + x.val) (N - (s + 1 + y.val)) =
      wK window x y

/-- Construct the real free or intrinsic-leaf window, with both signed
coordinates transported by low gauges rather than an ambient leaf cut. -/
theorem natural_signed_root_slab_at {F B : Diagram} {N H Q b c d s : ℕ}
    [NeZero b] [NeZero d] (h : Coequal F B N) {Fu : ℕ → ZMod b → HField}
    (S : ShorterLists h H b c d Fu)
    (head : NaturalHead F N Q c b) (headRot : NaturalHead (rotate F) N Q c b)
    (bQ : b ≤ Q) (dvd : b ∣ Q) (room : 2 * Q + 3 * b + c ≤ N)
    (short : ShortItems F (b + c)) (growth : OffsetGrowth Fu H d b)
    (ref : Window h.left h.span_left c (b - c - 1))
    (atS : RootSlabAt F N b c s) : Nonempty (SignedRootSlab (d := d) h ref s) := by
  have b0 := Nat.pos_of_ne_zero (NeZero.ne b)
  have db := Nat.le_of_dvd b0 S.dvd
  have step := S.step
  rcases atS with ⟨phase, fit, free⟩ | ⟨a, E, es, I⟩
  · have refFree := natural_initial_leaf_boundaries_free h S head headRot bQ dvd room short growth
    have allFree : FreeTwoSlabBoundaries F N b c c s := by
      intro k which
      rcases which with h | h | h | h
      · exact refFree k (Or.inl h)
      · exact refFree k (Or.inr h)
      · exact free k (Or.inl h)
      · exact free k (Or.inr h)
    obtain ⟨w0, w, vis⟩ :=
      natural_free_slab_corners h S head headRot bQ dvd room short growth rfl phase (by omega) fit allFree
    have eq : w0 = ref := Subsingleton.elim _ _
    subst w0
    exact ⟨⟨F, h.left, N, h.span_left, s, w, ⟨fun _ _ => rfl, fun _ _ => rfl⟩,
      vis, fun _ _ => rfl⟩⟩
  · obtain ⟨w0, w, U, vis⟩ := natural_leaf_slab_corners h S head headRot bQ dvd room short growth I
    have eq : w0 = ref := Subsingleton.elim _ _
    subst w0
    refine ⟨⟨E, I.connected, b + c, I.span_eq, c, w, U, vis, ?_⟩⟩
    intro x y
    change ent (cM h.left h.span_left) (s + 1 + x.val) _ =
      ent (cM I.connected I.span_eq) (c + 1 + x.val) _
    have ex := natural_leaf_intrinsic_signed_kernel h S head headRot bQ dvd room short growth I
      (x := c + 1 + x.val) (j := c + 1 + y.val)
      (by have := x.isLt; omega) (by omega) (by have := y.isLt; omega)
    rw [es]
    simpa only [Nat.add_assoc] using ex

/-- Two signed physical slabs have common units and differ visibly only at
the measured corners; their lower entries therefore obey the same corner
factorization, without assuming equality of the two slabs. -/
theorem signed_root_slab_corner {F B : Diagram} {N b c d s s' : ℕ}
    {h : Coequal F B N} {ref : Window h.left h.span_left c (b - c - 1)}
    (P : SignedRootSlab (d := d) h ref s) (R : SignedRootSlab (d := d) h ref s')
    {i j : Fin (b - c - 1)}
    (ne : (wK P.window - wK R.window) i j ≠ 0)
    (nonneg : j.val ≤ i.val + c) (small : i.val + c - j.val < d) :
    ∃ x y : Fin (b - c - 1), y.val = x.val + c ∧ d ∣ c + 1 + x.val ∧
      j.val ≤ x.val + c ∧ x.val ≤ i.val ∧
      (wK P.window - wK R.window) i j * (wK P.window - wK R.window) x y =
        (wK P.window - wK R.window) i y * (wK P.window - wK R.window) x j ∧
      (wK P.window - wK R.window) x y ≠ 0 ∧
      (wK P.window - wK R.window) i y ≠ 0 ∧
      (wK P.window - wK R.window) x j ≠ 0 ∧
      ∀ x' : Fin (b - c - 1), d ∣ c + 1 + x'.val →
        j.val ≤ x'.val + c → x'.val ≤ i.val → x' = x := by
  have vis : CornersOnly P.window R.window c d (c + 1) := by
    intro i j ij ne
    by_cases same : wK ref i j = wK P.window i j
    · apply R.visible i j ij
      rw [Matrix.sub_apply, sub_ne_zero]
      intro eq
      apply ne
      rw [Matrix.sub_apply, sub_eq_zero]
      exact same.symm.trans eq
    · exact P.visible i j ij (by rw [Matrix.sub_apply, sub_ne_zero]; exact same)
  let U : CommonUnits P.hA R.hA (b - c - 1) :=
    ⟨fun k hk => (P.units.left k hk).symm.trans (R.units.left k hk),
      fun k hk => (P.units.right k hk).symm.trans (R.units.right k hk)⟩
  exact (Slab.slab_corner P.window R.window U vis ne).2 nonneg small

/-- The first negative-reach weight is read in two genuine free-or-leaf slabs.
The additional inequality is the exact strict-slab fit, not a global assumption
that all lower entries or all masks agree. -/
theorem negative_first_actual_slabs {F B : Diagram} {N H Q b c d u : ℕ}
    [NeZero b] [NeZero d] (h : Coequal F B N) {Fu : ℕ → ZMod b → HField}
    (S : ShorterLists h H b c d Fu)
    (head : NaturalHead F N Q c b) (headRot : NaturalHead (rotate F) N Q c b)
    (bQ : b ≤ Q) (dvd : b ∣ Q) (room : 2 * Q + 3 * b + c ≤ N)
    (short : ShortItems F (b + c)) (growth : OffsetGrowth Fu H d b)
    (a t : ZMod b) (a0 : a ≠ 0) (negative : c + u < H)
    (strictFit : a.val + (H - (c + u)) < b - c) :
    ∃ (ref : Window h.left h.span_left c (b - c - 1))
      (P : SignedRootSlab (d := d) h ref (b + c))
      (R : SignedRootSlab (d := d) h ref (2 * b + c))
      (i j : Fin (b - c - 1)),
      i.val + c - j.val = H - u ∧ j.val ≤ i.val + c ∧
      offSubgroupFirstWeight S a t u = (wK P.window - wK R.window) i j := by
  have b0 := Nat.pos_of_ne_zero (NeZero.ne b)
  have db := Nat.le_of_dvd b0 S.dvd
  have step := S.step
  have av := ZMod.val_lt a
  have av0 : 0 < a.val := by
    have valne : a.val ≠ 0 := fun z => a0 ((ZMod.val_eq_zero a).1 z)
    omega
  let k := H - (c + u)
  have k0 : 0 < k := by dsimp [k]; omega
  obtain ⟨cut0, cut1⟩ := natural_initial_slab_cuts h S head headRot bQ dvd room short growth
  let ref : Window h.left h.span_left c (b - c - 1) :=
    ⟨by omega, sep_of_isCut h.left h.span_left cut0,
      (show c + (b - c - 1) = b - 1 by omega).symm ▸
        sep_of_isCut h.left h.span_left cut1⟩
  have phase1 : ((b + c : ℕ) : ZMod b) = c := by
    simp only [Nat.cast_add, ZMod.natCast_self, zero_add]
  have phase2 : ((2 * b + c : ℕ) : ZMod b) = c := by
    simp only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, mul_zero, zero_add]
  have at1 := natural_root_slab_at_of_phase h S head headRot bQ dvd room short growth
    phase1 (by omega)
  have at2 := natural_root_slab_at_of_phase h S head headRot bQ dvd room short growth
    phase2 (by omega)
  obtain ⟨P⟩ := natural_signed_root_slab_at h S head headRot bQ dvd room short growth ref at1
  obtain ⟨R⟩ := natural_signed_root_slab_at h S head headRot bQ dvd room short growth ref at2
  let i : Fin (b - c - 1) := ⟨a.val + k - 1, by dsimp [k] at *; omega⟩
  let j : Fin (b - c - 1) := ⟨a.val - 1, by omega⟩
  refine ⟨ref, P, R, i, j, ?_, ?_, ?_⟩
  · dsimp [i, j, k]; omega
  · dsimp [i, j]; omega
  let y := b + a.val
  let y' := 2 * b + a.val
  have f1 := TwoCapsTranslatedContact.board_entry_actual h.turn S.reach
    (i := y + c + k) (j := y + c) (by dsimp [y]; omega)
  have f2 := TwoCapsTranslatedContact.board_entry_actual h.turn S.reach
    (i := y' + c + k) (j := y' + c) (by dsimp [y']; omega)
  have eqL : h.turn.left = h.left := Subsingleton.elim _ _
  have eqS : h.turn.span_left = h.span_left := Subsingleton.elim _ _
  rw [eqL, eqS] at f1 f2
  have row1 : ((y : ℤ) + H - u) = (y + c + k : ℕ) := by dsimp [k]; omega
  have row2 : ((y' : ℤ) + H - u) = (y' + c + k : ℕ) := by dsimp [k]; omega
  have read1 := P.read i j
  have read2 := R.read i j
  have r1 : b + c + 1 + i.val = y + c + k := by dsimp [i, y]; omega
  have r2 : 2 * b + c + 1 + i.val = y' + c + k := by dsimp [i, y']; omega
  have c1 : b + c + 1 + j.val = y + c := by dsimp [j, y]; omega
  have c2 : 2 * b + c + 1 + j.val = y' + c := by dsimp [j, y']; omega
  rw [r1, c1] at read1
  rw [r2, c2] at read2
  change (h.turn.board (H + c) S.reach).ent ((y : ℤ) + H - u) (y + c : ℕ) -
      (h.turn.board (H + c) S.reach).ent ((y' : ℤ) + H - u) (y' + c : ℕ) = _
  rw [row1, row2, f1, f2, read1, read2, Matrix.sub_apply]

/-- A nonzero first negative-reach weight factors through the unique genuine
changed corner in the fitted interval. The two other factors are retained. -/
theorem negative_first_factors_through_actual_corner {F B : Diagram} {N H Q b c d u : ℕ}
    [NeZero b] [NeZero d] (h : Coequal F B N) {Fu : ℕ → ZMod b → HField}
    (S : ShorterLists h H b c d Fu)
    (head : NaturalHead F N Q c b) (headRot : NaturalHead (rotate F) N Q c b)
    (bQ : b ≤ Q) (dvd : b ∣ Q) (room : 2 * Q + 3 * b + c ≤ N)
    (short : ShortItems F (b + c)) (growth : OffsetGrowth Fu H d b)
    (a t : ZMod b) (a0 : a ≠ 0) (negative : c + u < H)
    (strictFit : a.val + (H - (c + u)) < b - c)
    (changed : offSubgroupFirstWeight S a t u ≠ 0) :
    ∃ (ref : Window h.left h.span_left c (b - c - 1))
      (P : SignedRootSlab (d := d) h ref (b + c))
      (R : SignedRootSlab (d := d) h ref (2 * b + c))
      (i j x y : Fin (b - c - 1)),
      i.val + c - j.val = H - u ∧ y.val = x.val + c ∧
      d ∣ c + 1 + x.val ∧ j.val ≤ x.val + c ∧ x.val ≤ i.val ∧
      offSubgroupFirstWeight S a t u * (wK P.window - wK R.window) x y =
        (wK P.window - wK R.window) i y * (wK P.window - wK R.window) x j ∧
      (wK P.window - wK R.window) x y ≠ 0 ∧
      (wK P.window - wK R.window) i y ≠ 0 ∧
      (wK P.window - wK R.window) x j ≠ 0 ∧
      ent (cM h.left h.span_left) (b + c + 1 + x.val)
        (N - (b + c + 1 + x.val + c)) ≠
      ent (cM h.left h.span_left) (2 * b + c + 1 + x.val)
        (N - (2 * b + c + 1 + x.val + c)) ∧
      ∀ x' : Fin (b - c - 1), d ∣ c + 1 + x'.val →
        j.val ≤ x'.val + c → x'.val ≤ i.val → x' = x := by
  obtain ⟨ref, P, R, i, j, adjusted, nonneg, read⟩ :=
    negative_first_actual_slabs h S head headRot bQ dvd room short growth a t a0 negative strictFit
  have step := S.step
  have small : i.val + c - j.val < d := by rw [adjusted]; omega
  have ne : (wK P.window - wK R.window) i j ≠ 0 := by rw [← read]; exact changed
  obtain ⟨x, y, xy, grid, left, right, factor, corner, mixed1, mixed2, unique⟩ :=
    signed_root_slab_corner P R ne nonneg small
  have physicalCorner :
      ent (cM h.left h.span_left) (b + c + 1 + x.val)
        (N - (b + c + 1 + x.val + c)) ≠
      ent (cM h.left h.span_left) (2 * b + c + 1 + x.val)
        (N - (2 * b + c + 1 + x.val + c)) := by
    have p := P.read x y
    have r := R.read x y
    rw [xy] at p r
    intro eq
    have eq' : ent (cM h.left h.span_left) (b + c + 1 + x.val)
        (N - (b + c + 1 + (x.val + c))) =
      ent (cM h.left h.span_left) (2 * b + c + 1 + x.val)
        (N - (2 * b + c + 1 + (x.val + c))) := by
      simpa only [Nat.add_assoc] using eq
    apply corner
    rw [Matrix.sub_apply, sub_eq_zero]
    exact p.symm.trans (eq'.trans r)
  refine ⟨ref, P, R, i, j, x, y, adjusted, xy, grid, left, right, ?_,
    corner, mixed1, mixed2, physicalCorner, unique⟩
  rw [read]
  exact factor

end SkewExistenceAyb.Offsets
