/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.History.WindowAllEndCalibration
import SkewExistenceAyb.Offsets.NaturalLeafGauges
import SkewExistenceAyb.FullDiagonal.CutWords

/-!
# Parent cuts and both full gauges of a physical leaf

The two slab cuts of a positive leaf are intrinsic cuts, not cuts in the
ambient positive item. Full gauges use separately placed natural reference
heads on the two readings, with their physical extent explicit.
-/

namespace SkewExistenceAyb.History

open Finset SkewGluing SkewRestorationClock.Words
open SkewExistenceAyb.Induction SkewExistenceAyb.Placements SkewExistenceAyb.FullDiagonal
open PowerSeries (coeff)

/-- A positive parent item has height strictly above one at every strict
interior position.  Hence no additional parent row can certify a cut before
`Q+b` inside a positive width-`b+c` item. -/
theorem positive_leaf_no_parent_before_b
    {F : Diagram} {Q b c : ℕ} (b0 : 0 < b)
    (pos : IsPositiveItem (wordX F) (wordY F) Q (Q + (b + c))) :
    ¬IsCut F (Q + b - 1) := by
  intro cut
  have height := cut.2
  have above := pos.above (Q + b - 1) (by omega) (by omega)
  change 1 < heightB F (Q + b - 1) at above
  omega

/-- In the `HasSingleLeaf` contract as currently stated, its parent cut
cannot coexist with a positive item at the same origin and width. -/
theorem positive_leaf_not_has_single_leaf
    {F : Diagram} (hF : IsConnectedSkew F) {Q b c : ℕ} (b0 : 0 < b)
    (pos : IsPositiveItem (wordX F) (wordY F) Q (Q + (b + c))) :
    ¬HasSingleLeaf F hF b c Q := by
  intro leaf
  exact positive_leaf_no_parent_before_b b0 pos leaf.2.2

/-- The other parent cut demanded by the same leaf contract is also strictly
inside a positive item and therefore cannot exist. -/
theorem positive_leaf_no_parent_after_c
    {F : Diagram} {Q b c : ℕ} (b0 : 0 < b)
    (pos : IsPositiveItem (wordX F) (wordY F) Q (Q + (b + c))) :
    ¬IsCut F (Q + c) := by
  intro cut
  have height := cut.2
  have above := pos.above (Q + c) (by omega) (by omega)
  change 1 < heightB F (Q + c) at above
  omega

/-- A `NaturalHead` with an after-cut at `Q+c` is therefore incompatible
with this positive holder at the same `Q`. -/
theorem positive_leaf_no_same_origin_natural_head
    {F : Diagram} {N Q b c : ℕ} (spanF : span F = N) (b0 : 0 < b)
    (pos : IsPositiveItem (wordX F) (wordY F) Q (Q + (b + c)))
    (head : NaturalHead F N Q c b) : False := by
  have cut : IsCut F (Q + c) := by
    exact ⟨by have := pos.lt; have := spanF; have := head.continuation; omega, head.cut_after⟩
  exact positive_leaf_no_parent_after_c b0 pos cut

/-- The high mixed comparison, actual opening/closing cuts, and the turned
natural continuation supply both gauges through `b-1`. -/
theorem one_period_leaf_full_gauges
    {F G E : Diagram} {N b c H Q t : ℕ} [NeZero b] {Fu : ℕ → ZMod b → HField}
    (h : Coequal F G N) (S : ShorterLists h H b c b Fu)
    (head : NaturalHead F N t c b) (turned : NaturalHead (rotate F) N t c b)
    (bt : b ≤ t) (aligned : b ∣ t) (room : 2 * t + 3 * b + c ≤ N)
    (short : ShortItems F (b + c)) (I : ItemOf F Q (b + c) E) :
    (∀ w, 0 < w → w < b → coeff w (I.nu h.left) = 0) ∧
      (∀ w, 0 < w → w < b → coeff w (I.mu h.left) = 0) := by
  obtain ⟨_, nu, mu⟩ := Offsets.natural_leaf_gauges_below_step h S head turned bt aligned room
    short OffsetGrowth.base I
  exact ⟨nu, mu⟩

/-- A faithful leaf-side contract: its two slab cuts live on the intrinsic
word `E`; its item boundary cuts live on the ambient parent `F`. -/
structure IntrinsicCalibratedLeaf
    {F E : Diagram} (hF : IsConnectedSkew F) (Q b c : ℕ)
    (I : ItemOf F Q (b + c) E) : Prop where
  positive : IsPositiveItem (wordX F) (wordY F) Q (Q + (b + c))
  nu_one : ∀ w, 0 < w → w < b → coeff w (I.nu hF) = 0
  mu_one : ∀ w, 0 < w → w < b → coeff w (I.mu hF) = 0
  intrinsic_after_c : IsCut E c
  intrinsic_before_b : IsCut E (b - 1)

/-- Actual high-row/turned comparison gives both full gauges; the existing
leaf-prefix provider gives cuts on the intrinsic leaf board.  The natural
reference heads are at their own origin `t`, not at the positive leaf's `Q`. -/
theorem intrinsic_calibrated_leaf_of_high_comparison
    {F G E : Diagram} {N b c H Q t : ℕ} [NeZero b] {Fu : ℕ → ZMod b → HField}
    (h : Coequal F G N) (S : ShorterLists h H b c b Fu)
    (head : NaturalHead F N t c b) (turned : NaturalHead (rotate F) N t c b)
    (bt : b ≤ t) (aligned : b ∣ t) (room : 2 * t + 3 * b + c ≤ N)
    (short : ShortItems F (b + c)) (I : ItemOf F Q (b + c) E)
    (pos : IsPositiveItem (wordX F) (wordY F) Q (Q + (b + c)))
    (initial : IsCut F c) (initialTurn : IsCut (rotate F) c) :
    IntrinsicCalibratedLeaf h.left Q b c I := by
  obtain ⟨nu, mu⟩ := one_period_leaf_full_gauges h S head turned bt aligned room short I
  obtain ⟨_, _, cutC, cutB⟩ := Offsets.leaf_calibrated_heads h S I pos initial initialTurn
  exact ⟨pos, nu, mu, cutC, cutB⟩

/-- At the actual cutoff-geometry origin `Q`, the admissible alternative to
the single positive item is a weak copy whose cuts are in the ambient word.
This constructor keeps the two placements separate. -/
theorem weak_copy_of_true_parent_cuts
    {F : Diagram} {Q b c : ℕ} (before : IsCut F (Q - 1))
    (after : IsCut F (Q + c)) (following : IsCut F (Q + b - 1)) :
    WeakCopy F b c Q := ⟨before, after, following⟩

/-- The natural reference's initial cuts are genuine parent-word cuts, in
contrast to the slab cuts inside an intrinsic positive leaf. -/
theorem reference_initial_slab_parent_cuts
    {F G : Diagram} {N b c H t : ℕ} [NeZero b] {Fu : ℕ → ZMod b → HField}
    (h : Coequal F G N) (S : ShorterLists h H b c b Fu)
    (head : NaturalHead F N t c b) (turned : NaturalHead (rotate F) N t c b)
    (bt : b ≤ t) (aligned : b ∣ t) (room : 2 * t + 3 * b + c ≤ N)
    (short : ShortItems F (b + c)) : IsCut F c ∧ IsCut F (b - 1) :=
  Offsets.natural_initial_slab_cuts h S head turned bt aligned room short OffsetGrowth.base

/-- A positive leaf and a parent weak copy at the same origin cannot be
identified; they are alternative placements. -/
theorem positive_leaf_not_same_origin_weak_copy
    {F : Diagram} {Q b c : ℕ} (b0 : 0 < b)
    (pos : IsPositiveItem (wordX F) (wordY F) Q (Q + (b + c))) :
    ¬WeakCopy F b c Q := by
  intro weak
  exact positive_leaf_no_parent_after_c b0 pos weak.after

/-- The actual natural reference continuation is separately located on its
own board, with the correct extent and actual translated stop. -/
theorem reference_head_following_cuts
    {F G : Diagram} {N b c t : ℕ} (h : Coequal F G N)
    (head : NaturalHead F N t c b) :
    ∃ L, c < L ∧ b ≤ L ∧ t + L ≤ N ∧
      IsCut F (L - 1) ∧ IsCut F (t + c) ∧ IsCut F (t + (L - 1)) ∧
      ∀ k, c < k → k < L → wordX F (t + k) = wordX F k ∧ wordY F (t + k) = wordY F k := by
  obtain ⟨L, stop⟩ := TwoCapsContinuationFit.exists_actual_stop head
  obtain ⟨after, translated⟩ := TwoCapsContinuationFit.actual_stopped_cuts h.span_left head
    stop.c_lt stop.fit stop.original_stop stop.words
  exact ⟨L, stop.c_lt, stop.b_le, stop.fit, stop.original_stop, after, translated, stop.words⟩

end SkewExistenceAyb.History
