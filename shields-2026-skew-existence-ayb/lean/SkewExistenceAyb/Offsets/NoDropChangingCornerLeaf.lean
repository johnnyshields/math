/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: the intrinsic leaf boundary cuts use the common-prefix calculation
-- in Offsets.NaturalLeafGauges.natural_leaf_slab_corners.
import SkewExistenceAyb.Offsets.NoDropChangingCornerCuts
import SkewExistenceAyb.Offsets.NaturalLeafGauges

/-! Actual free and intrinsic leaf slabs on the same initial reference. -/

namespace SkewExistenceAyb.Offsets

open SkewExistenceAyb SkewExistenceAyb.Induction SkewExistenceAyb.Layers SkewExistenceAyb.Top
  SkewExistenceAyb.Placements SkewExistenceAyb.FullDiagonal
  SkewExistenceAyb.Slab SkewExistenceAyb.OneShort SkewGluing SkewRestorationClock.Words Finset Matrix
open PowerSeries (coeff)

/-- A real slab, either in the root word or inside an actual leaf. `rootStart` is
its physical start, and `read` is its verified inclusive-upper kernel transport. -/
structure RootSlabPlacement {F B : Diagram} {N b c d : ℕ} (h : Coequal F B N)
    (ref : Window h.left h.span_left c (b - c - 1)) where
  A : Diagram
  hA : IsConnectedSkew A
  L : ℕ
  spanA : span A = L
  start : ℕ
  rootStart : ℕ
  window : Window hA spanA start (b - c - 1)
  leftCut : IsCut A start
  rightCut : IsCut A (start + (b - c - 1))
  strict : start + (b - c - 1) < L
  phase : (rootStart : ZMod b) = c
  units : CommonUnits h.left hA (b - c - 1)
  visible : CornersOnly ref window c d (c + 1)
  read : ∀ x y : Fin (b - c - 1), x ≤ y →
    ent (cM h.left h.span_left) (rootStart + 1 + x.val)
      (N - (rootStart + 1 + y.val)) = wK window x y

/-- For the actual calibrated leaf, both boundaries of its intrinsic private slab
are real cuts. The proof compares its genuine low input with the initial word. -/
theorem natural_leaf_actual_slab_cuts {F B E : Diagram} {N H Q b c d a : ℕ}
    [NeZero b] [NeZero d] (h : Coequal F B N) {Fu : ℕ → ZMod b → HField}
    (S : ShorterLists h H b c d Fu)
    (head : NaturalHead F N Q c b) (headRot : NaturalHead (rotate F) N Q c b)
    (bQ : b ≤ Q) (dvd : b ∣ Q) (room : 2 * Q + 3 * b + c ≤ N)
    (short : ShortItems F (b + c)) (growth : OffsetGrowth Fu H d b)
    (I : ItemOf F a (b + c) E) : IsCut E c ∧ IsCut E (b - 1) := by
  have b0 := Nat.pos_of_ne_zero (NeZero.ne b)
  have db := Nat.le_of_dvd b0 S.dvd
  have step := S.step
  obtain ⟨cut0, cut1⟩ := natural_initial_slab_cuts h S head headRot bQ dvd room short growth
  obtain ⟨_, nu, mu⟩ := natural_leaf_gauges_below_step h S head headRot bQ dvd room short growth I
  have units := commonUnits_item (g := b) (n := b) I h.left nu mu le_rfl
  obtain ⟨L, Lb, _, _, words⟩ := exists_common_prefix (g := b) h.left I.connected
    h.span_left I.span_eq (by omega) (by omega) (fun k hk => (units.left k hk).symm)
  have height : ∀ k < b, heightB E k = heightB F k := by
    intro k kb
    unfold heightB wordHeight
    exact sum_congr rfl fun j hj => by
      have w := words j (by have := mem_range.mp hj; omega)
      rw [w.1, w.2]
  exact ⟨⟨by rw [I.span_eq]; omega, (height c (by omega)).trans cut0.2⟩,
    ⟨by rw [I.span_eq]; omega, (height (b - 1) (by omega)).trans cut1.2⟩⟩

/-- An actual leaf supplies a real intrinsic slab and a verified root entry read. -/
theorem natural_leaf_root_slab {F B E : Diagram} {N H Q b c d a : ℕ}
    [NeZero b] [NeZero d] (h : Coequal F B N) {Fu : ℕ → ZMod b → HField}
    (S : ShorterLists h H b c d Fu)
    (head : NaturalHead F N Q c b) (headRot : NaturalHead (rotate F) N Q c b)
    (bQ : b ≤ Q) (dvd : b ∣ Q) (room : 2 * Q + 3 * b + c ≤ N)
    (short : ShortItems F (b + c)) (growth : OffsetGrowth Fu H d b)
    (I : ItemOf F a (b + c) E)
    (ref : Window h.left h.span_left c (b - c - 1)) :
    ∃ P : RootSlabPlacement (d := d) h ref, P.A = E ∧ P.start = c ∧ P.rootStart = a + c := by
  have b0 := Nat.pos_of_ne_zero (NeZero.ne b)
  have db := Nat.le_of_dvd b0 S.dvd
  have step := S.step
  obtain ⟨w0, w, U, vis⟩ := natural_leaf_slab_corners h S head headRot bQ dvd room short growth I
  have eq : w0 = ref := Subsingleton.elim _ _
  subst w0
  have cuts := natural_leaf_actual_slab_cuts h S head headRot bQ dvd room short growth I
  have div := (natural_leaf_gauges_below_step h S head headRot bQ dvd room short growth I).1
  refine ⟨{
    A := E
    hA := I.connected
    L := b + c
    spanA := I.span_eq
    start := c
    rootStart := a + c
    window := w
    leftCut := cuts.1
    rightCut := by simpa only [show c + (b - c - 1) = b - 1 by omega] using cuts.2
    strict := by omega
    phase := by rw [Nat.cast_add, (ZMod.natCast_eq_zero_iff _ _).2 div, zero_add]
    units := U
    visible := vis
    read := ?_ }, rfl, rfl, rfl⟩
  intro x y xy
  have val : x.val ≤ y.val := xy
  change ent (cM h.left h.span_left) (a + c + 1 + x.val) _ =
    ent (cM I.connected I.span_eq) (c + 1 + x.val) _
  have e := natural_leaf_intrinsic_kernel h S head headRot bQ dvd room short growth I
    (x := c + 1 + x.val) (j := c + 1 + y.val) (by omega) (by omega) (by have := y.isLt; omega)
  simpa only [Nat.add_assoc] using e

/-- The actual initial reference boundaries cannot be crossed by an aligned leaf. -/
theorem natural_initial_leaf_boundaries_free {F B : Diagram} {N H Q b c d : ℕ}
    [NeZero b] [NeZero d] (h : Coequal F B N) {Fu : ℕ → ZMod b → HField}
    (S : ShorterLists h H b c d Fu)
    (head : NaturalHead F N Q c b) (headRot : NaturalHead (rotate F) N Q c b)
    (bQ : b ≤ Q) (dvd : b ∣ Q) (room : 2 * Q + 3 * b + c ≤ N)
    (short : ShortItems F (b + c)) (growth : OffsetGrowth Fu H d b) :
    ∀ k, k = c ∨ k = c + (b - c - 1) → ∀ a, a + (b + c) < N →
      a ≤ k → k < a + (b + c) →
      ¬IsPositiveItem (wordX F) (wordY F) a (a + (b + c)) := by
  have b0 := Nat.pos_of_ne_zero (NeZero.ne b)
  have db := Nat.le_of_dvd b0 S.dvd
  have step := S.step
  intro k side a fit ak _ pos
  obtain ⟨E, I⟩ := exists_itemOf h.left pos (by rw [h.span_left]; exact fit)
  rw [Nat.add_sub_cancel_left] at I
  have div := (natural_leaf_gauges_below_step h S head headRot bQ dvd room short growth I).1
  have lower := Nat.le_of_dvd pos.one_le div
  rcases side with rfl | rfl <;> omega

/-- A genuine free root slab supplies the same common reference and direct entry read. -/
theorem natural_free_root_slab {F B : Diagram} {N H Q b c d s : ℕ}
    [NeZero b] [NeZero d] (h : Coequal F B N) {Fu : ℕ → ZMod b → HField}
    (S : ShorterLists h H b c d Fu)
    (head : NaturalHead F N Q c b) (headRot : NaturalHead (rotate F) N Q c b)
    (bQ : b ≤ Q) (dvd : b ∣ Q) (room : 2 * Q + 3 * b + c ≤ N)
    (short : ShortItems F (b + c)) (growth : OffsetGrowth Fu H d b)
    (phase : (s : ZMod b) = c) (fit : s + (b - c - 1) + c < N)
    (free : ∀ k, k = s ∨ k = s + (b - c - 1) → ∀ a, a + (b + c) < N →
      a ≤ k → k < a + (b + c) →
        ¬IsPositiveItem (wordX F) (wordY F) a (a + (b + c)))
    (ref : Window h.left h.span_left c (b - c - 1)) :
    ∃ P : RootSlabPlacement (d := d) h ref, P.A = F ∧ P.start = s ∧ P.rootStart = s := by
  have b0 := Nat.pos_of_ne_zero (NeZero.ne b)
  have db := Nat.le_of_dvd b0 S.dvd
  have step := S.step
  have refFree := natural_initial_leaf_boundaries_free h S head headRot bQ dvd room short growth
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
  have cuts := natural_free_slab_cuts h S head headRot bQ dvd room short growth phase fit free
  refine ⟨{
    A := F
    hA := h.left
    L := N
    spanA := h.span_left
    start := s
    rootStart := s
    window := w
    leftCut := cuts.1
    rightCut := cuts.2
    strict := by omega
    phase := phase
    units := ⟨fun _ _ => rfl, fun _ _ => rfl⟩
    visible := vis
    read := ?_ }, rfl, rfl, rfl⟩
  intro x y xy
  rfl

/-- A physical root slab is either genuinely free at both boundaries or is
the strict private slab of a genuine `b+c` leaf. -/
def RootSlabAt (A : Diagram) (N b c s : ℕ) : Prop :=
  (((s : ZMod b) = c) ∧ s + (b - c - 1) + c < N ∧
    (∀ k, k = s ∨ k = s + (b - c - 1) → ∀ a, a + (b + c) < N →
      a ≤ k → k < a + (b + c) →
        ¬IsPositiveItem (wordX A) (wordY A) a (a + (b + c)))) ∨
  ∃ (a : ℕ) (E : Diagram), s = a + c ∧ ItemOf A a (b + c) E

/-- Every fitted c-phase slab is either genuinely free or is the private slab of
the actual aligned leaf crossing one of its boundaries. -/
theorem natural_root_slab_at_of_phase {F B : Diagram} {N H Q b c d s : ℕ}
    [NeZero b] [NeZero d] (h : Coequal F B N) {Fu : ℕ → ZMod b → HField}
    (S : ShorterLists h H b c d Fu)
    (head : NaturalHead F N Q c b) (headRot : NaturalHead (rotate F) N Q c b)
    (bQ : b ≤ Q) (dvd : b ∣ Q) (room : 2 * Q + 3 * b + c ≤ N)
    (short : ShortItems F (b + c)) (growth : OffsetGrowth Fu H d b)
    (phase : (s : ZMod b) = c) (fit : s + (b - c - 1) + c < N) :
    RootSlabAt F N b c s := by
  classical
  have b0 := Nat.pos_of_ne_zero (NeZero.ne b)
  have db := Nat.le_of_dvd b0 S.dvd
  have step := S.step
  have cb : c < b := by omega
  have modval : s % b = c := by
    have e := congrArg ZMod.val phase
    simpa only [ZMod.val_natCast, ZMod.val_natCast_of_lt cb] using e
  have cs : c ≤ s := by rw [← modval]; exact Nat.mod_le _ _
  have sDiv : b ∣ s - c := by
    apply (ZMod.natCast_eq_zero_iff _ _).1
    rw [Nat.cast_sub cs, phase, sub_self]
  by_cases free : ∀ k, k = s ∨ k = s + (b - c - 1) →
      ∀ a, a + (b + c) < N → a ≤ k → k < a + (b + c) →
        ¬IsPositiveItem (wordX F) (wordY F) a (a + (b + c))
  · exact Or.inl ⟨phase, fit, free⟩
  · push Not at free
    obtain ⟨k, side, a, afit, ak, ka, item⟩ := free
    obtain ⟨E, I⟩ := exists_itemOf h.left item (by rw [h.span_left]; exact afit)
    rw [Nat.add_sub_cancel_left] at I
    have aDiv := (natural_leaf_gauges_below_step h S head headRot bQ dvd room short growth I).1
    have boundA : a ≤ s - c + (b - 1) := by rcases side with rfl | rfl <;> omega
    have boundS : s - c < a + b := by rcases side with rfl | rfl <;> omega
    have ae : a = s - c := by
      rcases lt_trichotomy a (s - c) with lt | eq | gt
      · have div : b ∣ (s - c) - a := Nat.dvd_sub sDiv aDiv
        have lower := Nat.le_of_dvd (by omega : 0 < (s - c) - a) div
        omega
      · exact eq
      · have div : b ∣ a - (s - c) := Nat.dvd_sub aDiv sDiv
        have lower := Nat.le_of_dvd (by omega : 0 < a - (s - c)) div
        omega
    exact Or.inr ⟨a, E, by omega, I⟩

/-- Both alternatives build the same-root reference placement, retaining the
actual root coordinate. -/
theorem natural_root_slab_at {F B : Diagram} {N H Q b c d s : ℕ}
    [NeZero b] [NeZero d] (h : Coequal F B N) {Fu : ℕ → ZMod b → HField}
    (S : ShorterLists h H b c d Fu)
    (head : NaturalHead F N Q c b) (headRot : NaturalHead (rotate F) N Q c b)
    (bQ : b ≤ Q) (dvd : b ∣ Q) (room : 2 * Q + 3 * b + c ≤ N)
    (short : ShortItems F (b + c)) (growth : OffsetGrowth Fu H d b)
    (ref : Window h.left h.span_left c (b - c - 1))
    (atS : RootSlabAt F N b c s) :
    ∃ P : RootSlabPlacement (d := d) h ref, P.rootStart = s := by
  rcases atS with ⟨phase, fit, free⟩ | ⟨a, E, eq, item⟩
  · obtain ⟨P, _, _, start⟩ :=
      natural_free_root_slab h S head headRot bQ dvd room short growth phase fit free ref
    exact ⟨P, start⟩
  · obtain ⟨P, _, _, start⟩ :=
      natural_leaf_root_slab h S head headRot bQ dvd room short growth item ref
    exact ⟨P, start.trans eq.symm⟩

/-- Two actual free-or-leaf placements compared against the same physical
initial slab have cuts in their own words, and their real root entries are
classified by those cut-to-cut corners. -/
theorem root_slab_changing_corner_classified {F B : Diagram} {N b c d : ℕ}
    (h : Coequal F B N) (c0 : 0 < c) (cd : c < d)
    (ref : Window h.left h.span_left c (b - c - 1))
    (P R : RootSlabPlacement (d := d) h ref)
    (x : Fin (b - c - 1)) (xc : x.val + c < b - c - 1)
    (changed : ent (cM h.left h.span_left) (P.rootStart + 1 + x.val)
        (N - (P.rootStart + 1 + x.val + c)) ≠
      ent (cM h.left h.span_left) (R.rootStart + 1 + x.val)
        (N - (R.rootStart + 1 + x.val + c))) :
    d ∣ c + 1 + x.val ∧
      IsCut P.A (P.start + x.val) ∧ IsCut P.A (P.start + 1 + x.val + c) ∧
      IsCut R.A (R.start + x.val) ∧ IsCut R.A (R.start + 1 + x.val + c) ∧
      NegativeMonicCorner ⟨c, c0⟩
        (ent (cM h.left h.span_left) (P.rootStart + 1 + x.val)
          (N - (P.rootStart + 1 + x.val + c))) ∧
      NegativeMonicCorner ⟨c, c0⟩
        (ent (cM h.left h.span_left) (R.rootStart + 1 + x.val)
          (N - (R.rootStart + 1 + x.val + c))) := by
  let y : Fin (b - c - 1) := ⟨x.val + c, xc⟩
  have xy : y.val = x.val + c := rfl
  have xyOrd : x ≤ y := by change x.val ≤ y.val; omega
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
  have rev : CornersOnly R.window P.window c d (c + 1) := by
    intro i j ij ne
    apply vis i j ij
    rw [Matrix.sub_apply, sub_ne_zero] at ne ⊢
    exact ne.symm
  have selfP : CornersOnly P.window P.window c d (c + 1) := by
    intro i j ij nz
    exact (nz (by simp)).elim
  have selfR : CornersOnly R.window R.window c d (c + 1) := by
    intro i j ij nz
    exact (nz (by simp)).elim
  let U : CommonUnits P.hA R.hA (b - c - 1) :=
    ⟨fun k hk => (P.units.left k hk).symm.trans (R.units.left k hk),
      fun k hk => (P.units.right k hk).symm.trans (R.units.right k hk)⟩
  have pRoot : ent (cM h.left h.span_left) (P.rootStart + 1 + x.val)
      (N - (P.rootStart + 1 + x.val + c)) = wK P.window x y := by
    simpa only [xy, ← Nat.add_assoc] using P.read x y xyOrd
  have rRoot : ent (cM h.left h.span_left) (R.rootStart + 1 + x.val)
      (N - (R.rootStart + 1 + x.val + c)) = wK R.window x y := by
    simpa only [xy, ← Nat.add_assoc] using R.read x y xyOrd
  have ne : wK P.window x y ≠ wK R.window x y := by
    intro eq
    exact changed (pRoot.trans (eq.trans rRoot.symm))
  have nonzero : (wK P.window - wK R.window) x y ≠ 0 := by
    rw [Matrix.sub_apply, sub_ne_zero]
    exact ne
  have grid := (vis x y xyOrd nonzero).2
  have pc := Slab.corner_cuts P.window R.window U cd vis P.leftCut P.rightCut
    R.leftCut R.rightCut xy grid ne P.window selfP rev P.leftCut P.rightCut
  have rc := Slab.corner_cuts P.window R.window U cd vis P.leftCut P.rightCut
    R.leftCut R.rightCut xy grid ne R.window vis selfR R.leftCut R.rightCut
  have pBefore : IsCut P.A (P.start + 1 + x.val - 1) := by
    simpa only [show P.start + 1 + x.val - 1 = P.start + x.val by omega] using pc.1
  have rBefore : IsCut R.A (R.start + 1 + x.val - 1) := by
    simpa only [show R.start + 1 + x.val - 1 = R.start + x.val by omega] using rc.1
  have pAfter : IsCut P.A (P.start + 1 + x.val + c) := by
    simpa only [xy, Nat.add_assoc] using pc.2
  have rAfter : IsCut R.A (R.start + 1 + x.val + c) := by
    simpa only [xy, Nat.add_assoc] using rc.2
  have pm := negative_monic_of_actual_cuts P.hA P.spanA (i := P.start + 1 + x.val)
    (by omega) c0 (by have := P.strict; omega) pBefore pAfter
  have rm := negative_monic_of_actual_cuts R.hA R.spanA (i := R.start + 1 + x.val)
    (by omega) c0 (by have := R.strict; omega) rBefore rAfter
  have pRead : ent (cM h.left h.span_left) (P.rootStart + 1 + x.val)
      (N - (P.rootStart + 1 + x.val + c)) =
      ent (cM P.hA P.spanA) (P.start + 1 + x.val) (P.L - (P.start + 1 + x.val + c)) := by
    simpa only [wK, Matrix.of_apply, xy, ← Nat.add_assoc] using pRoot
  have rRead : ent (cM h.left h.span_left) (R.rootStart + 1 + x.val)
      (N - (R.rootStart + 1 + x.val + c)) =
      ent (cM R.hA R.spanA) (R.start + 1 + x.val) (R.L - (R.start + 1 + x.val + c)) := by
    simpa only [wK, Matrix.of_apply, xy, ← Nat.add_assoc] using rRoot
  exact ⟨grid, pc.1, pAfter, rc.1, rAfter, pRead.symm ▸ pm, rRead.symm ▸ rm⟩

/-- Two actual free-or-leaf placements on each real heading, matched at the two
physical starts, yield the raw changing-corner zero. The cuts are in each
placement's own word, not promoted to cuts of a surrounding leaf. -/
theorem two_headings_root_slab_changing_zero {F B : Diagram} {N H b c d : ℕ}
    [NeZero b] {h : Coequal F B N} {Fu : ℕ → ZMod b → HField}
    (S : ShorterLists h H b c d Fu) (H0 : 0 < H) (cd : c < d)
    (refF : Window h.left h.span_left c (b - c - 1))
    (refB : Window h.rot.swap.left h.rot.swap.span_left c (b - c - 1))
    (P R : RootSlabPlacement (d := d) h refF)
    (P' R' : RootSlabPlacement (d := d) h.rot.swap refB)
    (pStart : P'.rootStart = P.rootStart) (rStart : R'.rootStart = R.rootStart)
    (x : Fin (b - c - 1)) (xc : x.val + c < b - c - 1)
    (wi : InWindow N b c (P.rootStart + 1 + x.val))
    (wj : InWindow N b c (R.rootStart + 1 + x.val))
    (changed : ent (cM h.left h.span_left) (P.rootStart + 1 + x.val)
        (N - (P.rootStart + 1 + x.val + c)) ≠
      ent (cM h.left h.span_left) (R.rootStart + 1 + x.val)
        (N - (R.rootStart + 1 + x.val + c))) :
    let i := P.rootStart + 1 + x.val
    IsCut P.A (P.start + x.val) ∧ IsCut P.A (P.start + 1 + x.val + c) ∧
      IsCut R.A (R.start + x.val) ∧ IsCut R.A (R.start + 1 + x.val + c) ∧
      IsCut P'.A (P'.start + x.val) ∧ IsCut P'.A (P'.start + 1 + x.val + c) ∧
      IsCut R'.A (R'.start + x.val) ∧ IsCut R'.A (R'.start + 1 + x.val + c) ∧
      d ∣ c + 1 + x.val ∧ Fu H i = 0 ∧
      ent h.turn.xM i (N - (i + c)) = 0 ∧
      ent h.rot.swap.turn.xM i (N - (i + c)) = 0 := by
  dsimp only
  let i := P.rootStart + 1 + x.val
  let j := R.rootStart + 1 + x.val
  have b0 := Nat.pos_of_ne_zero (NeZero.ne b)
  have step := S.step
  have db := Nat.le_of_dvd b0 S.dvd
  have cx : 0 < c + 1 + x.val ∧ c + 1 + x.val < b := by have := x.isLt; omega
  have same : (i : ZMod b) = j := by
    dsimp [i, j]
    simp only [Nat.cast_add, Nat.cast_one, P.phase, R.phase]
  have off : (i : ZMod b) ≠ 0 := by
    have nonzero : ((c + 1 + x.val : ℕ) : ZMod b) ≠ 0 := by
      intro eq
      have div := (ZMod.natCast_eq_zero_iff _ _).1 eq
      have := Nat.le_of_dvd cx.1 div
      omega
    intro eq
    apply nonzero
    simpa only [i, Nat.cast_add, Nat.cast_one, P.phase] using eq
  have opi : ¬b ∣ i := fun dv => off ((ZMod.natCast_eq_zero_iff _ _).2 dv)
  have opj : ¬b ∣ j := fun dv => off (same.trans ((ZMod.natCast_eq_zero_iff _ _).2 dv))
  have reads := coincident_two_board_real_reads S H0 (i := i) (j := j)
    (by have := wi.1; omega) (by have := wj.1; omega)
    (by have := wi.2; omega) (by have := wj.2; omega) opi opj same
  have diff := reads.1.trans reads.2.1.symm
  rw [h.turn.ent_xM, h.turn.ent_xM] at diff
  have eqF : h.left = h.turn.left := Subsingleton.elim _ _
  have eqFS : h.span_left = h.turn.span_left := Subsingleton.elim _ _
  have eqB : h.rot.swap.left = h.turn.right := Subsingleton.elim _ _
  have eqBS : h.rot.swap.span_left = h.turn.span_right := Subsingleton.elim _ _
  have changedB : ent (cM h.rot.swap.left h.rot.swap.span_left) (P'.rootStart + 1 + x.val)
        (N - (P'.rootStart + 1 + x.val + c)) ≠
      ent (cM h.rot.swap.left h.rot.swap.span_left) (R'.rootStart + 1 + x.val)
        (N - (R'.rootStart + 1 + x.val + c)) := by
    rw [pStart, rStart, eqB, eqBS]
    intro eq
    apply changed
    change ent (cM h.left h.span_left) i (N - (i + c)) =
      ent (cM h.left h.span_left) j (N - (j + c))
    rw [eqF, eqFS]
    linear_combination -diff + eq
  have f := root_slab_changing_corner_classified h S.width cd refF P R x xc changed
  have r := root_slab_changing_corner_classified h.rot.swap S.width cd refB P' R' x xc changedB
  have iF := f.2.2.2.2.2.1
  have jF := f.2.2.2.2.2.2
  have iB := r.2.2.2.2.2.1
  have jB := r.2.2.2.2.2.2
  rw [pStart, eqB, eqBS] at iB
  rw [rStart, eqB, eqBS] at jB
  rw [eqF, eqFS] at iF jF
  have raw : ent h.turn.xM i (N - (i + c)) = 0 := by
    by_contra nonzero
    have ne : ent (cM h.turn.right h.turn.span_right) i (N - (i + c)) -
        ent (cM h.turn.left h.turn.span_left) i (N - (i + c)) ≠ 0 := by
      rwa [← h.turn.ent_xM]
    have unique := negative_monic_corner_difference_unique ⟨c, S.width⟩ iB iF jB jF diff ne
    apply changed
    change ent (cM h.left h.span_left) i (N - (i + c)) =
      ent (cM h.left h.span_left) j (N - (j + c))
    rw [eqF, eqFS]
    exact unique.2
  have z : Fu H i = 0 := reads.1.symm.trans raw
  exact ⟨f.2.1, f.2.2.1, f.2.2.2.1, f.2.2.2.2.1,
    r.2.1, r.2.2.1, r.2.2.2.1, r.2.2.2.2.1, f.1,
    z, raw, by rw [reads.2.2.1, z, neg_zero]⟩

/-- For any actual free-or-leaf pair on both physical headings, including mixed and
both-leaf cases, the changing corner has the raw coincident-grade zero. -/
theorem natural_mixed_leaf_changing_zero {F B : Diagram} {N H Q b c d : ℕ}
    [NeZero b] [NeZero d] {h : Coequal F B N} {Fu : ℕ → ZMod b → HField}
    (S : ShorterLists h H b c d Fu) (H0 : 0 < H)
    (headF : NaturalHead F N Q c b) (headRF : NaturalHead (rotate F) N Q c b)
    (headB : NaturalHead B N Q c b) (headRB : NaturalHead (rotate B) N Q c b)
    (bQ : b ≤ Q) (dvd : b ∣ Q) (room : 2 * Q + 3 * b + c ≤ N)
    (shortF : ShortItems F (b + c)) (shortRB : ShortItems (rotate B) (b + c))
    (growth : OffsetGrowth Fu H d b) {s s' : ℕ}
    (pF : RootSlabAt F N b c s) (rF : RootSlabAt F N b c s')
    (pB : RootSlabAt (rotate B) N b c s) (rB : RootSlabAt (rotate B) N b c s')
    (x : Fin (b - c - 1)) (xc : x.val + c < b - c - 1)
    (wi : InWindow N b c (s + 1 + x.val)) (wj : InWindow N b c (s' + 1 + x.val))
    (changed : ent (cM h.left h.span_left) (s + 1 + x.val)
        (N - (s + 1 + x.val + c)) ≠
      ent (cM h.left h.span_left) (s' + 1 + x.val)
        (N - (s' + 1 + x.val + c))) :
    ∃ (refF : Window h.left h.span_left c (b - c - 1))
      (refB : Window h.rot.swap.left h.rot.swap.span_left c (b - c - 1))
      (P R : RootSlabPlacement (d := d) h refF)
      (P' R' : RootSlabPlacement (d := d) h.rot.swap refB),
      P.rootStart = s ∧ R.rootStart = s' ∧ P'.rootStart = s ∧ R'.rootStart = s' ∧
      IsCut P.A (P.start + x.val) ∧ IsCut P.A (P.start + 1 + x.val + c) ∧
      IsCut R.A (R.start + x.val) ∧ IsCut R.A (R.start + 1 + x.val + c) ∧
      IsCut P'.A (P'.start + x.val) ∧ IsCut P'.A (P'.start + 1 + x.val + c) ∧
      IsCut R'.A (R'.start + x.val) ∧ IsCut R'.A (R'.start + 1 + x.val + c) ∧
      d ∣ c + 1 + x.val ∧ d < b ∧ Fu H (s + 1 + x.val) = 0 ∧
      ent h.turn.xM (s + 1 + x.val) (N - (s + 1 + x.val + c)) = 0 ∧
      ent h.rot.swap.turn.xM (s + 1 + x.val) (N - (s + 1 + x.val + c)) = 0 := by
  have b0 := Nat.pos_of_ne_zero (NeZero.ne b)
  have db := Nat.le_of_dvd b0 S.dvd
  have step := S.step
  have cd : c < d := by omega
  have endn : c + (b - c - 1) = b - 1 := by omega
  have cutsF := natural_initial_slab_cuts h S headF headRF bQ dvd room shortF growth
  let refF : Window h.left h.span_left c (b - c - 1) :=
    ⟨by have := h.span_left ▸ cutsF.2.1; omega, sep_of_isCut _ _ cutsF.1,
      by rw [endn]; exact sep_of_isCut _ _ cutsF.2⟩
  have SR := shorter_lists_rotated_swapped h S
  have growthR := offsetGrowth_neg growth
  have headRRB : NaturalHead (rotate (rotate B)) N Q c b := by simpa only [rotate_rotate] using headB
  have cutsB := natural_initial_slab_cuts h.rot.swap SR headRB headRRB bQ dvd room shortRB growthR
  let refB : Window h.rot.swap.left h.rot.swap.span_left c (b - c - 1) :=
    ⟨by have := h.rot.swap.span_left ▸ cutsB.2.1; omega, sep_of_isCut _ _ cutsB.1,
      by rw [endn]; exact sep_of_isCut _ _ cutsB.2⟩
  obtain ⟨P, Pstart⟩ := natural_root_slab_at h S headF headRF bQ dvd room shortF growth refF pF
  obtain ⟨R, Rstart⟩ := natural_root_slab_at h S headF headRF bQ dvd room shortF growth refF rF
  obtain ⟨P', Pstart'⟩ :=
    natural_root_slab_at h.rot.swap SR headRB headRRB bQ dvd room shortRB growthR refB pB
  obtain ⟨R', Rstart'⟩ :=
    natural_root_slab_at h.rot.swap SR headRB headRRB bQ dvd room shortRB growthR refB rB
  have pEq : P'.rootStart = P.rootStart := Pstart'.trans Pstart.symm
  have rEq : R'.rootStart = R.rootStart := Rstart'.trans Rstart.symm
  have wi' : InWindow N b c (P.rootStart + 1 + x.val) := by simpa only [Pstart] using wi
  have wj' : InWindow N b c (R.rootStart + 1 + x.val) := by simpa only [Rstart] using wj
  have change' : ent (cM h.left h.span_left) (P.rootStart + 1 + x.val)
        (N - (P.rootStart + 1 + x.val + c)) ≠
      ent (cM h.left h.span_left) (R.rootStart + 1 + x.val)
        (N - (R.rootStart + 1 + x.val + c)) := by simpa only [Pstart, Rstart] using changed
  have result := two_headings_root_slab_changing_zero S H0 cd refF refB P R P' R'
    pEq rEq x xc wi' wj' change'
  refine ⟨refF, refB, P, R, P', R', Pstart, Rstart, Pstart', Rstart',
    result.1, result.2.1, result.2.2.1, result.2.2.2.1,
    result.2.2.2.2.1, result.2.2.2.2.2.1, result.2.2.2.2.2.2.1,
    result.2.2.2.2.2.2.2.1, result.2.2.2.2.2.2.2.2.1, ?_, ?_, ?_, ?_⟩
  · have bound := Nat.le_of_dvd (by omega : 0 < c + 1 + x.val)
      result.2.2.2.2.2.2.2.2.1
    have := x.isLt
    omega
  · simpa only [Pstart, Nat.cast_add, Nat.cast_one] using result.2.2.2.2.2.2.2.2.2.1
  · simpa only [Pstart] using result.2.2.2.2.2.2.2.2.2.2.1
  · simpa only [Pstart] using result.2.2.2.2.2.2.2.2.2.2.2

/-- Under the explicit two-heading short-item bounds, every fitted phase has its
actual free-or-leaf placement; no separate placement classification is assumed. -/
theorem natural_phased_changing_corner_zero {F B : Diagram} {N H Q b c d : ℕ}
    [NeZero b] [NeZero d] {h : Coequal F B N} {Fu : ℕ → ZMod b → HField}
    (S : ShorterLists h H b c d Fu) (H0 : 0 < H)
    (headF : NaturalHead F N Q c b) (headRF : NaturalHead (rotate F) N Q c b)
    (headB : NaturalHead B N Q c b) (headRB : NaturalHead (rotate B) N Q c b)
    (bQ : b ≤ Q) (dvd : b ∣ Q) (room : 2 * Q + 3 * b + c ≤ N)
    (shortF : ShortItems F (b + c)) (shortRB : ShortItems (rotate B) (b + c))
    (growth : OffsetGrowth Fu H d b) {s s' : ℕ}
    (ph : (s : ZMod b) = c) (ph' : (s' : ZMod b) = c)
    (fit : s + (b - c - 1) + c < N) (fit' : s' + (b - c - 1) + c < N)
    (x : Fin (b - c - 1)) (xc : x.val + c < b - c - 1)
    (wi : InWindow N b c (s + 1 + x.val)) (wj : InWindow N b c (s' + 1 + x.val))
    (changed : ent (cM h.left h.span_left) (s + 1 + x.val)
        (N - (s + 1 + x.val + c)) ≠
      ent (cM h.left h.span_left) (s' + 1 + x.val)
        (N - (s' + 1 + x.val + c))) :
    d < b ∧ Fu H (s + 1 + x.val) = 0 ∧
      ent h.turn.xM (s + 1 + x.val) (N - (s + 1 + x.val + c)) = 0 ∧
      ent h.rot.swap.turn.xM (s + 1 + x.val) (N - (s + 1 + x.val + c)) = 0 := by
  have pF := natural_root_slab_at_of_phase h S headF headRF bQ dvd room shortF growth ph fit
  have rF := natural_root_slab_at_of_phase h S headF headRF bQ dvd room shortF growth ph' fit'
  have SR := shorter_lists_rotated_swapped h S
  have growthR := offsetGrowth_neg growth
  have headRRB : NaturalHead (rotate (rotate B)) N Q c b := by simpa only [rotate_rotate] using headB
  have pB := natural_root_slab_at_of_phase h.rot.swap SR headRB headRRB bQ dvd room shortRB growthR ph fit
  have rB := natural_root_slab_at_of_phase h.rot.swap SR headRB headRRB bQ dvd room shortRB growthR ph' fit'
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, db, zero, raw, opp⟩ :=
    natural_mixed_leaf_changing_zero S H0 headF headRF headB headRB bQ dvd room shortF shortRB
      growth pF rF pB rB x xc wi wj changed
  exact ⟨db, zero, raw, opp⟩

/-- On the same selected reduced witness, the two-heading short-item bounds
supply every fitted free-or-leaf placement in the strict private slab. -/
theorem selected_reduced_phased_changing_zero {F B : Diagram} {m c n Q t q₀ : ℕ}
    {h : Coequal F B (m + c)} (FM : FirstMarkBelow (m + c)) (OB : OrientedBelow (m + c))
    (pair : IsNonrotationPair F B) (c0 : 0 < c) (nm : n < m) (lose : TwoReadingsLose F B)
    (data : Entry h m n Q t Q q₀)
    (interior : ∃ a, Q < a ∧ a < m - Q ∧ diagList (ent h.xM) m a ≠ 0)
    (gcd : AddSubgroup.closure (Function.support (intList (diagList (ent h.xM) m))) =
      AddSubgroup.zmultiples (Q : ℤ)) :
    ∃ (X' Y' : ℕ → ℕ → HField) (φ : PowerSeries HField) (d : ℕ) (G : ℤ → HField)
      (b : ℕ) (Fu : ℕ → ZMod b → HField),
      Changed (ent h.xM) (ent h.turn.xM) X' Y' ∧
      TopLists (m : ℤ) Q d ((m - n : ℕ) : ℤ) Q G
        (boxX X' m φ) (boxY Y' m φ (m - n)) ∧ b ∣ Q ∧
      (b < Q → ShorterLists h (m - n) b c d Fu ∧ OffsetGrowth Fu (m - n) d b ∧
        (ShortItems F (b + c) → ShortItems (rotate B) (b + c) →
          ∀ (s s' : ℕ), (s : ZMod b) = c → (s' : ZMod b) = c →
            s + (b - c - 1) + c < m + c → s' + (b - c - 1) + c < m + c →
            ∀ (x : Fin (b - c - 1)), x.val + c < b - c - 1 →
              InWindow (m + c) b c (s + 1 + x.val) →
              InWindow (m + c) b c (s' + 1 + x.val) →
              ent (cM h.left h.span_left) (s + 1 + x.val) (m + c - (s + 1 + x.val + c)) ≠
                ent (cM h.left h.span_left) (s' + 1 + x.val) (m + c - (s' + 1 + x.val + c)) →
              d < b ∧ Fu (m - n) (s + 1 + x.val) = 0 ∧
                ent h.turn.xM (s + 1 + x.val) (m + c - (s + 1 + x.val + c)) = 0 ∧
                ent h.rot.swap.turn.xM (s + 1 + x.val)
                  (m + c - (s + 1 + x.val + c)) = 0)) := by
  obtain ⟨X', Y', φ, d, G, b, Fu, ch, TL, bQ, projected, selected⟩ :=
    selected_reduced_four_natural_heads FM OB pair c0 (by omega) lose data interior gcd
  refine ⟨X', Y', φ, d, G, b, Fu, ch, TL, bQ, ?_⟩
  intro small
  obtain ⟨S, growth, half, headF, headB, headRF, headRB⟩ := selected small
  refine ⟨S, growth, ?_⟩
  have b0 : 0 < b := Nat.pos_of_dvd_of_pos bQ data.lag_pos
  have d0 : 0 < d := by have := S.step; omega
  let : NeZero b := ⟨Nat.ne_of_gt b0⟩
  let : NeZero d := ⟨Nat.ne_of_gt d0⟩
  have ble : b ≤ Q := Nat.le_of_dvd data.lag_pos bQ
  have five : 5 * Q ≤ m := by have f := TL.five; exact_mod_cast f
  have room : 2 * Q + 3 * b + c ≤ m + c := by omega
  intro shortF shortRB s s' ph ph' fit fit' x xc wi wj changed
  exact natural_phased_changing_corner_zero S (by omega) headF headRF headB headRB ble bQ room
    shortF shortRB growth ph ph' fit fit' x xc wi wj changed

end SkewExistenceAyb.Offsets
