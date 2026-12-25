/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.History.WindowIntrinsicLeafSuccessor
import SkewExistenceAyb.Offsets.NaturalLeafSlabs
import SkewExistenceAyb.Slab.Window.Successor
import SkewExistenceAyb.Placements.CellSimultaneous

/-!
# The free successor of an intrinsic leaf

Every proper width-`b+c` item is aligned by the actual natural high
comparison.  The leaf's true parent closing and that alignment exclude a
straddling item at the next slab's far edge.
-/

namespace SkewExistenceAyb.History

open Finset SkewGluing SkewRestorationClock.Words
open SkewExistenceAyb.Induction SkewExistenceAyb.Placements SkewExistenceAyb.FullDiagonal

/-- The actual high comparison aligns every proper width-`b+c` item. -/
theorem successor_all_leaf_openings_aligned
    {F G : Diagram} {N b c H t : ℕ} [NeZero b] {Fu : ℕ → ZMod b → HField}
    (h : Coequal F G N) (S : ShorterLists h H b c b Fu)
    (head : NaturalHead F N t c b) (turned : NaturalHead (rotate F) N t c b)
    (bt : b ≤ t) (tdvd : b ∣ t) (room : 2 * t + 3 * b + c ≤ N)
    (short : ShortItems F (b + c)) :
    ∀ a, a + (b + c) < N → IsPositiveItem (wordX F) (wordY F) a (a + (b + c)) → b ∣ a := by
  intro a fit pos
  obtain ⟨E, item⟩ := exists_itemOf h.left pos (by rw [h.span_left]; exact fit)
  rw [Nat.add_sub_cancel_left] at item
  exact (Offsets.natural_leaf_gauges_below_step h S head turned bt tdvd room short OffsetGrowth.base item).1

/-- An aligned positive leaf cannot straddle the next slab's far edge:
it would also straddle the actual closing of the current leaf, or its
aligned opening would lie strictly between two consecutive multiples of `b`. -/
theorem successor_far_free_of_alignment
    {F E : Diagram} {N Q b c : ℕ} [NeZero b]
    (cb : c < b) (Qdvd : b ∣ Q)
    (I : ItemOf F Q (b + c) E)
    (aligned : ∀ a, a + (b + c) < N →
      IsPositiveItem (wordX F) (wordY F) a (a + (b + c)) → b ∣ a) :
    ∀ a, a + (b + c) < N → a ≤ Q + 2 * b - 1 →
      Q + 2 * b - 1 < a + (b + c) →
      ¬IsPositiveItem (wordX F) (wordY F) a (a + (b + c)) := by
  intro a fit af hf pos
  have cut : IsCut F (Q + b + c) := by simpa [Nat.add_assoc] using I.cut_right
  have aafter : Q + b + c < a := by
    by_contra notafter
    have above := pos.above (Q + b + c) (by omega) (by omega)
    change 1 < heightB F (Q + b + c) at above
    have eq := cut.2
    omega
  have ad := aligned a fit pos
  have base : b ∣ Q + b := dvd_add Qdvd dvd_rfl
  have gapDiv : b ∣ a - (Q + b) := Nat.dvd_sub ad base
  have gapPositive : 0 < a - (Q + b) := by omega
  have gapLarge := Nat.le_of_dvd gapPositive gapDiv
  omega

/-- Under the actual high-comparison hypotheses, no extra far-free
assumption is needed at the aligned positive leaf's successor. -/
theorem successor_far_free_from_measured_leaves
    {F G E : Diagram} {N Q b c H t : ℕ} [NeZero b] {Fu : ℕ → ZMod b → HField}
    (h : Coequal F G N) (S : ShorterLists h H b c b Fu)
    (head : NaturalHead F N t c b) (turned : NaturalHead (rotate F) N t c b)
    (bt : b ≤ t) (tdvd : b ∣ t) (room : 2 * t + 3 * b + c ≤ N)
    (short : ShortItems F (b + c)) (cb : c < b) (Qdvd : b ∣ Q)
    (I : ItemOf F Q (b + c) E) :
    ∀ a, a + (b + c) < N → a ≤ Q + 2 * b - 1 →
      Q + 2 * b - 1 < a + (b + c) →
      ¬IsPositiveItem (wordX F) (wordY F) a (a + (b + c)) :=
  successor_far_free_of_alignment cb Qdvd I
    (successor_all_leaf_openings_aligned h S head turned bt tdvd room short)

/-- The actual normalized free-slab family gives the next parent cut from
the leaf's real closing and measured alignment.  Only the provider's
explicit geometric fit beyond the next head remains. -/
theorem successor_far_cut_from_measured_leaves
    {F G E : Diagram} {N Q b c H t : ℕ} [NeZero b] {Fu : ℕ → ZMod b → HField}
    (h : Coequal F G N) (S : ShorterLists h H b c b Fu)
    (head : NaturalHead F N t c b) (turned : NaturalHead (rotate F) N t c b)
    (bt : b ≤ t) (tdvd : b ∣ t) (room : 2 * t + 3 * b + c ≤ N)
    (short : ShortItems F (b + c)) (cb : c < b) (Qdvd : b ∣ Q)
    (I : ItemOf F Q (b + c) E) (fit : Q + 2 * b - 1 + c < N) :
    IsCut F (Q + 2 * b - 1) :=
  leaf_next_cut_of_free_far h S head turned bt tdvd room short I cb Qdvd fit
    (successor_far_free_from_measured_leaves h S head turned bt tdvd room short cb Qdvd I)

/-- In the paper's natural margin `2Q+3b+c≤N`, the stronger fit required
by the measured free-slab provider follows physically. -/
theorem successor_strong_fit_of_owner_margin {N Q b c : ℕ} (b0 : 0 < b)
    (room : 2 * Q + 3 * b + c ≤ N) : Q + 2 * b - 1 + c < N := by omega

/-- Both true successor windows and the intrinsic slab follow from the
measured natural comparison, without a no-straddling or far-cut premise. -/
theorem measured_intrinsic_successor_windows
    {F G E : Diagram} {N Q b c H t : ℕ} [NeZero b] {Fu : ℕ → ZMod b → HField}
    (h : Coequal F G N) (S : ShorterLists h H b c b Fu)
    (head : NaturalHead F N t c b) (turned : NaturalHead (rotate F) N t c b)
    (bt : b ≤ t) (tdvd : b ∣ t) (room : 2 * t + 3 * b + c ≤ N)
    (short : ShortItems F (b + c)) (cb : c < b) (Qdvd : b ∣ Q)
    (I : ItemOf F Q (b + c) E) (leaf : IntrinsicCalibratedLeaf h.left Q b c I)
    (fit : Q + 2 * b - 1 + c < N) :
    IsCut F (Q + 2 * b - 1) ∧
      Slab.Window I.connected I.span_eq c (b - c - 1) ∧
      Slab.Window h.left h.span_left (Q + b + c) (b - c - 1) ∧
      (let hR := isConnectedSkew_rotate h.left
       let spanR : span (rotate F) = N := span_rotate.trans h.span_left
       Slab.Window hR spanR (N - 1 - (Q + 2 * b - 1)) (b - c - 1)) := by
  have cut := successor_far_cut_from_measured_leaves h S head turned bt tdvd room short cb Qdvd I fit
  have nextFit : Q + 2 * b - 1 < N := by omega
  exact ⟨cut, intrinsic_leaf_real_slab h.left cb I leaf,
    actual_leaf_next_slab_window h.left h.span_left cb I nextFit cut,
    actual_leaf_next_slab_window_turned h.left h.span_left cb I nextFit cut⟩

/-- The measured free-slab family supplies both masks and the entire
successor square, relative to the actual initial ambient slab.  No equality
of complete parent and leaf words is asserted. -/
theorem measured_successor_reference_square
    {F G E : Diagram} {N Q b c H t : ℕ} [NeZero b] {Fu : ℕ → ZMod b → HField}
    (h : Coequal F G N) (S : ShorterLists h H b c b Fu)
    (head : NaturalHead F N t c b) (turned : NaturalHead (rotate F) N t c b)
    (bt : b ≤ t) (tdvd : b ∣ t) (room : 2 * t + 3 * b + c ≤ N)
    (short : ShortItems F (b + c)) (cb : c < b) (Qdvd : b ∣ Q)
    (I : ItemOf F Q (b + c) E) (fit : Q + 2 * b - 1 + c < N) :
    ∃ (successor : Slab.Window h.left h.span_left (Q + b + c) (b - c - 1))
      (reference : Slab.Window h.left h.span_left c (b - c - 1)),
      Slab.wS successor = Slab.wS reference ∧ Slab.wP successor = Slab.wP reference ∧
      Slab.wK successor = Slab.wK reference := by
  have farFree := successor_far_free_from_measured_leaves h S head turned bt tdvd room short cb Qdvd I
  have near : IsCut F (Q + b + c) := by simpa [Nat.add_assoc] using I.cut_right
  have far := successor_far_cut_from_measured_leaves h S head turned bt tdvd room short cb Qdvd I fit
  have initial := (Offsets.least_step_initial_slab_cuts h S head turned bt tdvd room short)
  have endEq : Q + b + c + (b - c - 1) = Q + 2 * b - 1 := by omega
  have initEq : c + (b - c - 1) = b - 1 := by omega
  have phase : ((Q + b + c : ℕ) : ZMod b) = c := by
    have q0 : (Q : ZMod b) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 Qdvd
    simp [Nat.cast_add, q0]
  have fit0 : c + (b - c - 1) + c < N := by
    have step := S.step
    omega
  have fit1 : Q + b + c + (b - c - 1) + c < N := by omega
  have notCross : ∀ k, IsCut F k → ∀ a, a + (b + c) < N → a ≤ k →
      k < a + (b + c) → ¬IsPositiveItem (wordX F) (wordY F) a (a + (b + c)) := by
    intro k cut a aN ak ka pos
    have above := pos.above k ak ka
    change 1 < heightB F k at above
    have eq := cut.2
    omega
  have free : ∀ k, k = Q + b + c ∨ k = Q + b + c + (b - c - 1) ∨ k = c ∨
      k = c + (b - c - 1) → ∀ a, a + (b + c) < N → a ≤ k → k < a + (b + c) →
      ¬IsPositiveItem (wordX F) (wordY F) a (a + (b + c)) := by
    intro k cases a aN ak ka pos
    rcases cases with h | h | h | h
    · exact notCross k (h ▸ near) a aN ak ka pos
    · have cut : IsCut F k := by rw [h, endEq]; exact far
      exact notCross k cut a aN ak ka pos
    · exact notCross k (h ▸ initial.1) a aN ak ka pos
    · have cut : IsCut F k := by rw [h, initEq]; exact initial.2
      exact notCross k cut a aN ak ka pos
  obtain ⟨w, w', masks, tests⟩ := Offsets.least_step_free_slab_masks h S head turned bt tdvd room
    short OffsetGrowth.base phase (by simp) fit1 fit0 free
  have square := wK_congr w w' masks tests ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  exact ⟨w, w', masks, tests, square⟩

/-- The two calibrated gauges imply common lower units for the intrinsic
leaf and the actual parent through the whole tested step. -/
theorem intrinsic_leaf_common_units
    {F E : Diagram} {Q b c : ℕ} (hF : IsConnectedSkew F)
    (I : ItemOf F Q (b + c) E) (leaf : IntrinsicCalibratedLeaf hF Q b c I)
    (cb : c < b) :
    Slab.CommonUnits I.connected hF (b - c - 1) := by
  have units := Offsets.commonUnits_item (g := b) (n := b - c - 1) I hF leaf.nu_one leaf.mu_one (by omega)
  exact ⟨fun k hk => (units.left k hk).symm, fun k hk => (units.right k hk).symm⟩

/-- The intrinsic leaf slab is the measured ambient reference square; the
proof uses the actual leaf letters, both calibrated gauges and true cuts. -/
theorem measured_intrinsic_reference_square
    {F G E : Diagram} {N Q b c H t : ℕ} [NeZero b] {Fu : ℕ → ZMod b → HField}
    (h : Coequal F G N) (S : ShorterLists h H b c b Fu)
    (head : NaturalHead F N t c b) (turned : NaturalHead (rotate F) N t c b)
    (bt : b ≤ t) (tdvd : b ∣ t) (room : 2 * t + 3 * b + c ≤ N)
    (short : ShortItems F (b + c)) (cb : c < b)
    (I : ItemOf F Q (b + c) E) (leaf : IntrinsicCalibratedLeaf h.left Q b c I)
    (reference : Slab.Window h.left h.span_left c (b - c - 1)) :
    let inside := intrinsic_leaf_real_slab h.left cb I leaf
    Slab.wK inside = Slab.wK reference := by
  have refBound : c + (b - c - 1) < N := by
    have := S.step
    omega
  have leafBound : c + (b - c - 1) < b + c := by omega
  let inside := intrinsic_leaf_real_slab h.left cb I leaf
  apply Slab.Window.square_eq_of_letters inside reference leafBound refBound
    (intrinsic_leaf_common_units h.left I leaf cb)
  intro k k0 kn
  have kc : c < c + k := by omega
  have kb : c + k < b := by omega
  have words := Offsets.natural_leaf_slab_letters h S head turned bt tdvd room short I leaf.positive kc kb
  have ix := I.wordX_eq (c + k) (by omega)
  have iy := I.wordY_eq (c + k) (by omega)
  constructor
  · rw [ix]
    simpa [Nat.add_assoc] using words.2
  · rw [iy]
    simpa [Nat.add_assoc] using words.1

/-- The actual next slab has the same whole square as the intrinsic leaf
slab.  This is a comparison between separated windows on different boards,
not an identification of the parent with the leaf. -/
theorem measured_intrinsic_successor_square
    {F G E : Diagram} {N Q b c H t : ℕ} [NeZero b] {Fu : ℕ → ZMod b → HField}
    (h : Coequal F G N) (S : ShorterLists h H b c b Fu)
    (head : NaturalHead F N t c b) (turned : NaturalHead (rotate F) N t c b)
    (bt : b ≤ t) (tdvd : b ∣ t) (room : 2 * t + 3 * b + c ≤ N)
    (short : ShortItems F (b + c)) (cb : c < b) (Qdvd : b ∣ Q)
    (I : ItemOf F Q (b + c) E) (leaf : IntrinsicCalibratedLeaf h.left Q b c I)
    (fit : Q + 2 * b - 1 + c < N) :
    ∃ (successor : Slab.Window h.left h.span_left (Q + b + c) (b - c - 1)),
      Slab.wK (intrinsic_leaf_real_slab h.left cb I leaf) = Slab.wK successor := by
  obtain ⟨successor, reference, masks, tests, square⟩ :=
    measured_successor_reference_square h S head turned bt tdvd room short cb Qdvd I fit
  have leafRef := measured_intrinsic_reference_square h S head turned bt tdvd room short cb I leaf reference
  exact ⟨successor, leafRef.trans square.symm⟩

/-- Reflection of an arbitrary true parent window is antidiagonal, without
assuming the whole parent has a periodic slab decomposition. -/
theorem actual_successor_square_reflection
    {F : Diagram} {N start len : ℕ} (hF : IsConnectedSkew F) (spanF : span F = N)
    (w : Slab.Window hF spanF start len) (strict : start + len < N)
    (wr : Slab.Window (isConnectedSkew_rotate hF) (span_rotate.trans spanF)
      (N - 1 - (start + len)) len) :
    Slab.wK wr = Slab.Window.anti (Slab.wK w) := by
  ext x y
  have xi := x.isLt
  have yi := y.isLt
  have leftIndex : N - 1 - (start + len) + 1 + x.val =
      N - (start + 1 + (len - 1 - x.val)) := by omega
  have rightIndex : N - (N - 1 - (start + len) + 1 + y.val) =
      start + 1 + (len - 1 - y.val) := by omega
  change ent (cM (isConnectedSkew_rotate hF) (span_rotate.trans spanF))
      (N - 1 - (start + len) + 1 + x.val)
      (N - (N - 1 - (start + len) + 1 + y.val)) =
    ent (cM hF spanF) (start + 1 + (len - 1 - y.val))
      (N - (start + 1 + (len - 1 - x.val)))
  rw [leftIndex, rightIndex, cM_rotate_ent hF spanF]

/-- The true reflected successor square is the antidiagonal of the actual
intrinsic leaf slab, after the forward measured comparison. -/
theorem measured_reflected_intrinsic_successor
    {F G E : Diagram} {N Q b c H t : ℕ} [NeZero b] {Fu : ℕ → ZMod b → HField}
    (h : Coequal F G N) (S : ShorterLists h H b c b Fu)
    (head : NaturalHead F N t c b) (turned : NaturalHead (rotate F) N t c b)
    (bt : b ≤ t) (tdvd : b ∣ t) (room : 2 * t + 3 * b + c ≤ N)
    (short : ShortItems F (b + c)) (cb : c < b) (Qdvd : b ∣ Q)
    (I : ItemOf F Q (b + c) E) (leaf : IntrinsicCalibratedLeaf h.left Q b c I)
    (fit : Q + 2 * b - 1 + c < N) :
    ∃ (successor : Slab.Window h.left h.span_left (Q + b + c) (b - c - 1))
      (opposite : Slab.Window (isConnectedSkew_rotate h.left) (span_rotate.trans h.span_left)
        (N - 1 - (Q + 2 * b - 1)) (b - c - 1)),
      Slab.wK successor = Slab.wK (intrinsic_leaf_real_slab h.left cb I leaf) ∧
      Slab.wK opposite = Slab.Window.anti (Slab.wK (intrinsic_leaf_real_slab h.left cb I leaf)) := by
  obtain ⟨successor, eq⟩ := measured_intrinsic_successor_square h S head turned bt tdvd room short cb Qdvd I leaf fit
  have cut := successor_far_cut_from_measured_leaves h S head turned bt tdvd room short cb Qdvd I fit
  have nextFit : Q + 2 * b - 1 < N := by omega
  let opposite := actual_leaf_next_slab_window_turned h.left h.span_left cb I nextFit cut
  have endEq : Q + b + c + (b - c - 1) = Q + 2 * b - 1 := by omega
  have reflection := actual_successor_square_reflection h.left h.span_left successor (by omega)
    (show Slab.Window (isConnectedSkew_rotate h.left) (span_rotate.trans h.span_left)
      (N - 1 - (Q + b + c + (b - c - 1))) (b - c - 1) by
        rw [endEq]
        exact opposite)
  refine ⟨successor, opposite, eq.symm, ?_⟩
  ext x y
  have entry := congrFun (congrFun reflection x) y
  change ent (cM (isConnectedSkew_rotate h.left) (span_rotate.trans h.span_left))
      (N - 1 - (Q + 2 * b - 1) + 1 + x.val)
      (N - (N - 1 - (Q + 2 * b - 1) + 1 + y.val)) = _
  change ent (cM (isConnectedSkew_rotate h.left) (span_rotate.trans h.span_left))
      (N - 1 - (Q + b + c + (b - c - 1)) + 1 + x.val)
      (N - (N - 1 - (Q + b + c + (b - c - 1)) + 1 + y.val)) = _ at entry
  have coordinates :
      N - 1 - (Q + b + c + (b - c - 1)) + 1 + x.val =
        N - 1 - (Q + 2 * b - 1) + 1 + x.val := by omega
  have columns :
      N - (N - 1 - (Q + b + c + (b - c - 1)) + 1 + y.val) =
        N - (N - 1 - (Q + 2 * b - 1) + 1 + y.val) := by omega
  rw [coordinates, columns] at entry
  have square := congrFun (congrFun eq
    ⟨b - c - 1 - 1 - y.val, by omega⟩) ⟨b - c - 1 - 1 - x.val, by omega⟩
  exact entry.trans square.symm

end SkewExistenceAyb.History
