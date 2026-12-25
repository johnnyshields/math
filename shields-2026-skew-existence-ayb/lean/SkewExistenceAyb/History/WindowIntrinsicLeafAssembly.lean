/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.History.WindowCalibratedLeaf

/-!
# A one-period end on distinct physical boards

The positive holder is an ambient item, its slab cuts are intrinsic, and
its reference head and real following extent are separate data.  This is a
checked companion to, not a redefinition of, the existing end contract.
-/

namespace SkewExistenceAyb.History

open Finset SkewGluing SkewRestorationClock.Words
open SkewExistenceAyb.Induction SkewExistenceAyb.Placements SkewExistenceAyb.FullDiagonal
open PowerSeries (coeff)

/-- Board-aware positive-leaf alternative: the two slab cuts belong to the
intrinsic leaf, while `ItemOf` supplies the parent's item-boundary cuts. -/
def HasIntrinsicSingleLeaf (F : Diagram) (hF : IsConnectedSkew F) (b c Q : ℕ) : Prop :=
  ∃ E, ∃ I : ItemOf F Q (b + c) E, IntrinsicCalibratedLeaf hF Q b c I

/-- Candidate companion to the end alternative; the longer and weak-copy
branches are unchanged.  This is not a claim of the full end theorem. -/
inductive IntrinsicEndAlternative (F : Diagram) (hF : IsConnectedSkew F) (b c Q Z : ℕ) : Prop where
  | longer : HasLongerInterval F hF b c Q → IntrinsicEndAlternative F hF b c Q Z
  | leaf : HasIntrinsicSingleLeaf F hF b c Q → IntrinsicEndAlternative F hF b c Q Z
  | copies : WeakCopy F b c Q → WeakCopy F b c Z → IntrinsicEndAlternative F hF b c Q Z

/-- A genuinely fitted open interval after the positive item's true closing.
`stop` is an actual ambient cut; no interior parent cut is inserted. -/
structure LeafSuccessorExtent (F : Diagram) (N Q b c stop : ℕ) : Prop where
  span_eq : span F = N
  next_slab_fits : Q + 2 * b - 1 < N
  opening_before_stop : Q + b + c < stop
  next_slab_before_stop : Q + 2 * b - 1 < stop
  stop_cut : IsCut F stop

/-- The leaf-board high comparison identifies the entire fitted strict
intrinsic slab triangle with its actual ambient leaf block. -/
theorem intrinsic_leaf_slab_comparison
    {F G E : Diagram} {N b c H Q t : ℕ} [NeZero b] {Fu : ℕ → ZMod b → HField}
    (h : Coequal F G N) (S : ShorterLists h H b c b Fu)
    (head : NaturalHead F N t c b) (turned : NaturalHead (rotate F) N t c b)
    (bt : b ≤ t) (aligned : b ∣ t) (room : 2 * t + 3 * b + c ≤ N)
    (short : ShortItems F (b + c)) (I : ItemOf F Q (b + c) E) :
    ∀ x j, c < x → x ≤ j → j < b →
      ent (cM h.left h.span_left) (Q + x) (N - (Q + j)) =
        ent (cM I.connected I.span_eq) x (b + c - j) := by
  intro x j cx xj jb
  exact Offsets.natural_leaf_intrinsic_kernel h S head turned bt aligned room short OffsetGrowth.base I
    cx xj jb

/-- The board-aware leaf and the reference head are genuinely distinct
placements; the positive item rules out a natural parent head at its origin. -/
theorem intrinsic_leaf_ne_reference
    {F : Diagram} {N Q b c t : ℕ} [NeZero b]
    (spanF : span F = N)
    (pos : IsPositiveItem (wordX F) (wordY F) Q (Q + (b + c)))
    (head : NaturalHead F N t c b) : Q ≠ t := by
  intro e
  subst t
  exact positive_leaf_no_same_origin_natural_head spanF (Nat.pos_of_ne_zero (NeZero.ne b)) pos head

/-- A true ambient end cut after the entire next slab supplies the successor
extent; a cut at the current leaf closing cannot be used as this witness. -/
theorem leaf_successor_of_later_cut {F : Diagram} {N Q b c stop : ℕ}
    (spanF : span F = N)
    (slab_fit : Q + 2 * b - 1 < N) (cut : IsCut F stop)
    (afterLeaf : Q + b + c < stop) (afterSlab : Q + 2 * b - 1 < stop) :
    LeafSuccessorExtent F N Q b c stop :=
  ⟨spanF, slab_fit, afterLeaf, afterSlab, cut⟩

/-- The leaf's own true closing is never a successor stop. -/
theorem leaf_closing_not_successor {F : Diagram} {N Q b c : ℕ} :
    ¬LeafSuccessorExtent F N Q b c (Q + b + c) := by
  intro h
  exact (Nat.lt_irrefl _) h.opening_before_stop

/-- With the terminal excess still inside the next slab, the required
post-slab extent already implies a genuine successor of the entire item. -/
theorem leaf_successor_extent_of_slab {F : Diagram} {N Q b c stop : ℕ}
    (spanF : span F = N) (cb : c < b) (slab_fit : Q + 2 * b - 1 < N)
    (cut : IsCut F stop) (after : Q + 2 * b - 1 < stop) :
    LeafSuccessorExtent F N Q b c stop := by
  have beforeLeaf : Q + b + c ≤ Q + 2 * b - 1 := by omega
  exact ⟨spanF, slab_fit, by omega, after, cut⟩

/-- One-period cutoff geometry, with the actual leaf-side calibrations, a
separate ambient reference and its true stopped continuation, the compared
intrinsic slab, and a separately supplied real successor extent. -/
theorem one_period_intrinsic_leaf_assembly
    (P : Parameters) {F G E : Diagram} (h : Coequal F G P.N)
    {b Q t K stop : ℕ} [NeZero b] {Fu : ℕ → ZMod b → HField}
    (bP : b ∣ P.p) (pK : P.p ∣ K) (bC : b ≤ P.C)
    (width : P.C + K = b + P.C % b)
    (S : ShorterLists h P.H b (P.C % b) b Fu)
    (head : NaturalHead F P.N t (P.C % b) b)
    (turned : NaturalHead (rotate F) P.N t (P.C % b) b)
    (bt : b ≤ t) (aligned : b ∣ t) (room : 2 * t + 3 * b + P.C % b ≤ P.N)
    (short : ShortItems F (b + P.C % b))
    (I : ItemOf F Q (b + P.C % b) E)
    (pos : IsPositiveItem (wordX F) (wordY F) Q (Q + (b + P.C % b)))
    (initial : IsCut F (P.C % b)) (initialTurn : IsCut (rotate F) (P.C % b))
    (successor : LeafSuccessorExtent F P.N Q b (P.C % b) stop) :
    K = 0 ∧ P.C = b + P.C % b ∧ 2 * b ≤ P.p ∧
    IntrinsicEndAlternative F h.left b (P.C % b) Q (P.m - Q - K) ∧
    Q ≠ t ∧ IsCut F (Q - 1) ∧ IsCut F (Q + (b + P.C % b)) ∧
    IsCut E (P.C % b) ∧ IsCut E (b - 1) ∧
    (∀ w, 0 < w → w < b → coeff w (I.nu h.left) = 0) ∧
    (∀ w, 0 < w → w < b → coeff w (I.mu h.left) = 0) ∧
    (∀ x j, P.C % b < x → x ≤ j → j < b →
      ent (cM h.left h.span_left) (Q + x) (P.N - (Q + j)) =
        ent (cM I.connected I.span_eq) x (b + P.C % b - j)) ∧
    (∃ L, P.C % b < L ∧ b ≤ L ∧ t + L ≤ P.N ∧
      IsCut F (L - 1) ∧ IsCut F (t + P.C % b) ∧ IsCut F (t + (L - 1)) ∧
      ∀ k, P.C % b < k → k < L →
        wordX F (t + k) = wordX F k ∧ wordY F (t + k) = wordY F k) ∧
    Q + 2 * b - 1 < P.N ∧ Q + (b + P.C % b) < stop ∧
      Q + 2 * b - 1 < stop ∧ IsCut F stop := by
  have b0 : 0 < b := Nat.pos_of_ne_zero (NeZero.ne b)
  obtain ⟨two, K0, widthC⟩ := one_period_holder_width P b0 bP pK bC width
  have leaf := intrinsic_calibrated_leaf_of_high_comparison h S head turned bt aligned room short
    I pos initial initialTurn
  have separate := intrinsic_leaf_ne_reference h.span_left pos head
  have slab := intrinsic_leaf_slab_comparison h S head turned bt aligned room short I
  have following := reference_head_following_cuts h head
  refine ⟨K0, widthC, two, .leaf ⟨E, I, leaf⟩, separate, I.cut_left, I.cut_right,
    leaf.intrinsic_after_c, leaf.intrinsic_before_b, leaf.nu_one, leaf.mu_one, slab, following,
    successor.next_slab_fits, by simpa [Nat.add_assoc] using successor.opening_before_stop,
    successor.next_slab_before_stop,
    successor.stop_cut⟩

/-- The one-period calibrated leaf has no parent weak-head cut at its own
opening; treating the intrinsic and ambient alternatives as the same is
therefore impossible. -/
theorem intrinsic_leaf_excludes_same_parent_weak
    {F E : Diagram} (hF : IsConnectedSkew F) {Q b c : ℕ} (b0 : 0 < b)
    {I : ItemOf F Q (b + c) E} (leaf : IntrinsicCalibratedLeaf hF Q b c I) :
    ¬WeakCopy F b c Q :=
  positive_leaf_not_same_origin_weak_copy b0 leaf.positive

end SkewExistenceAyb.History
