/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.History.WindowAllTerminalAssembly
import SkewExistenceAyb.History.Ends
import SkewExistenceAyb.History.Parameters
import SkewExistenceAyb.Offsets.LeafCalibration
import SkewExistenceAyb.Placements.TwoCapsContinuationFit

/-!
# One physical end at width `C mod b`

The two cycle contracts share the same actual table.  A physical leaf,
shorter-list bridge, cuts and natural continuation are separate geometric
inputs; no leaf or continuation is manufactured from cyclic periodicity.
-/

namespace SkewExistenceAyb.History

open Finset SkewGluing SkewRestorationClock.Words
open SkewExistenceAyb.Induction SkewExistenceAyb.Placements SkewExistenceAyb.Boxes
open PowerSeries (coeff)

/-- The one-period physical holder has no extra `p`-multiple overhang. -/
theorem one_period_holder_width (P : Parameters) {b K : ℕ}
    (b0 : 0 < b) (bp : b ∣ P.p) (pK : P.p ∣ K) (bC : b ≤ P.C)
    (width : P.C + K = b + P.C % b) :
    2 * b ≤ P.p ∧ K = 0 ∧ P.C = b + P.C % b := by
  obtain ⟨two, short | long⟩ := P.width_cases b0 bp pK bC
  · exact ⟨two, short.1, short.2⟩
  · omega

/-- Both period statements are read on the same actual table and only when
both physical starts are in the short interval. -/
theorem same_table_periodic_starts
    {X Y : ℕ → ℕ → HField} {n R s v τ a y P q γ L : ℕ}
    {f : ℕ → ZMod s → HField} {U T : ZMod q → HField}
    (lead : AllTerminalRegularFit X Y n R s v τ a y P q γ f U)
    (current : AllTerminalCurrentFit X Y n R s v τ y L q T) :
    (∀ i, R - y + 1 ≤ i → i + P ≤ R - 1 →
      table Y n v s τ (R - a) ((i + P : ℕ) : ℤ) = table Y n v s τ (R - a) (i : ℤ)) ∧
    (∀ i, R - y + 1 ≤ i → i + L ≤ R - 1 →
      table Y n v s τ 0 ((i + L : ℕ) : ℤ) = table Y n v s τ 0 (i : ℤ)) := by
  constructor
  · intro i st fi
    have r0 := (lead.leading_reads i st (by omega)).1
    have r1 := (lead.leading_reads (i + P) (by omega) fi).1
    rw [r0, r1]
    simpa only [Nat.cast_add] using lead.leading_period (i : ZMod q)
  · intro i st fi
    have r0 := (current.current_reads i st (by omega)).1
    have r1 := (current.current_reads (i + L) (by omega) fi).1
    rw [r0, r1]
    simpa only [Nat.cast_add] using current.earlier_period (i : ZMod q)

/-- An explicitly supplied shortening bridge transports the stopped period
to the measured profiles; it does not identify the bridge with the current
terminal table without this hypothesis. -/
theorem stopped_profile_period_from_bridge {b s : ℕ} (bs : b ∣ s)
    (Fu : ℕ → ZMod b → HField) (f : ℕ → ZMod s → HField)
    (bridge : ∀ u < b, ∀ z : ZMod s, f u z = Fu u (ZMod.castHom bs (ZMod b) z)) :
    ∀ u < b, Function.Periodic (f u) (b : ZMod s) := by
  intro u ub z
  have cast : ZMod.castHom bs (ZMod b) (z + (b : ZMod s)) = ZMod.castHom bs (ZMod b) z := by
    rw [map_add, map_natCast, ZMod.natCast_self, add_zero]
  rw [bridge u ub (z + b), bridge u ub z, cast]

/-- A real shorter-list bridge, positive leaf, and true two-sided initial
cuts produce an actual matched first piece and its cut intrinsic heads.  This
does not claim the unproved coefficients above `c` are calibrated. -/
theorem one_period_matched_leaf
    {F G E : Diagram} {N b c H Q : ℕ} [NeZero b] {Fu : ℕ → ZMod b → HField}
    (h : Coequal F G N) (S : ShorterLists h H b c b Fu)
    (I : ItemOf F Q (b + c) E)
    (pos : IsPositiveItem (wordX F) (wordY F) Q (Q + (b + c)))
    (first_cut : IsCut F c) (turn_cut : IsCut (rotate F) c) :
    (∃ E', Matched (D := E) (D' := E') h.turn Q (b + c) ∧
      IsPositiveItem (wordX (rotate G)) (wordY (rotate G)) Q (Q + (b + c))) ∧
    b ∣ Q ∧
    (∀ w, 0 < w → w ≤ c → coeff w (I.nu h.left) = 0) ∧
    (∀ w, 0 < w → w ≤ c → coeff w (I.mu h.left) = 0) ∧
    (∀ j ≤ c, wordX E j = wordX F j ∧ wordY E j = wordY F j) ∧
    (∀ j ≤ c, wordX (rotate E) j = wordX (rotate F) j ∧
      wordY (rotate E) j = wordY (rotate F) j) ∧
    IsCut E c ∧ IsCut E (b - 1) := by
  have reach : h.turn.ReachLE (H + c) := by
    intro i j iN jN below
    exact S.reach i j (by omega)
  have length : H + c < b + c := by have := S.step; omega
  obtain ⟨E', matched, positive⟩ := h.turn.reach_match_item reach I pos length
  obtain ⟨align, nu, mu⟩ := Offsets.leaf_calibration h S I pos
  obtain ⟨front, back, cutC, cutB⟩ := Offsets.leaf_calibrated_heads h S I pos first_cut turn_cut
  exact ⟨⟨E', matched, positive⟩, align, nu, mu, front, back, cutC, cutB⟩

/-- A real natural continuation supplies the parent cuts at both the head
and its actual stop, as well as the corresponding translated entries. -/
theorem actual_end_following_piece
    {F G : Diagram} {N Q c b : ℕ} (h : Coequal F G N)
    (I : ∃ E, ItemOf F Q (b + c) E) (head : NaturalHead F N Q c b) :
    ∃ L, c < L ∧ b ≤ L ∧ Q + L ≤ N ∧ IsCut F (Q - 1) ∧ IsCut F (Q + c) ∧
      IsCut F (L - 1) ∧ IsCut F (Q + (L - 1)) ∧
      (∀ k, c < k → k < L → wordX F (Q + k) = wordX F k ∧ wordY F (Q + k) = wordY F k) ∧
      (∀ x T, x < b → c < T → Q + x + T ≤ N →
        ent (cM h.left h.span_left) x (N - (x + T)) =
          ent (cM h.left h.span_left) (Q + x) (N - (Q + x + T))) := by
  obtain ⟨E, item⟩ := I
  obtain ⟨L, stop⟩ := TwoCapsContinuationFit.exists_actual_stop head
  obtain ⟨after, translated⟩ := TwoCapsContinuationFit.actual_stopped_cuts h.span_left head
    stop.c_lt stop.fit stop.original_stop stop.words
  refine ⟨L, stop.c_lt, stop.b_le, stop.fit, item.cut_left, after, stop.original_stop, translated,
    stop.words, ?_⟩
  intro x T xb cT fit
  exact relocate_open h.left h.span_left head xb cT fit

/-- The actually established part of the first end: a matched positive
leaf, both physical early gauges, and the two intrinsic cuts. -/
structure FirstMatchedEndPiece
    {F G E : Diagram} {N b c Q : ℕ} (h : Coequal F G N) (I : ItemOf F Q (b + c) E) : Prop where
  matched : ∃ E', Matched (D := E) (D' := E') h.turn Q (b + c) ∧
    IsPositiveItem (wordX (rotate G)) (wordY (rotate G)) Q (Q + (b + c))
  aligned : b ∣ Q
  nu_early : ∀ w, 0 < w → w ≤ c → coeff w (I.nu h.left) = 0
  mu_early : ∀ w, 0 < w → w ≤ c → coeff w (I.mu h.left) = 0
  initial_words : ∀ j ≤ c, wordX E j = wordX F j ∧ wordY E j = wordY F j
  turned_words : ∀ j ≤ c, wordX (rotate E) j = wordX (rotate F) j ∧
    wordY (rotate E) j = wordY (rotate F) j
  intrinsic_after : IsCut E c
  intrinsic_before : IsCut E (b - 1)

/-- A real stopped continuation with its four parent cuts and translated
strictly fitted entries. -/
def RealFollowingPiece {F G : Diagram} {N : ℕ} (h : Coequal F G N) (Q c b : ℕ) : Prop :=
  ∃ L, c < L ∧ b ≤ L ∧ Q + L ≤ N ∧ IsCut F (Q - 1) ∧ IsCut F (Q + c) ∧
    IsCut F (L - 1) ∧ IsCut F (Q + (L - 1)) ∧
    (∀ k, c < k → k < L → wordX F (Q + k) = wordX F k ∧ wordY F (Q + k) = wordY F k) ∧
    (∀ x T, x < b → c < T → Q + x + T ≤ N →
      ent (cM h.left h.span_left) x (N - (x + T)) =
        ent (cM h.left h.span_left) (Q + x) (N - (Q + x + T)))

/-- One actual matched end in the one-period physical-width case.  The
shorter-list/profile bridge, positive leaf, two initial cuts and real
continuation are explicit independent inputs; they are not inferred from the
two cyclic period contracts. -/
theorem one_period_end_from_same_table
    (P : Parameters) {F G E : Diagram} (h : Coequal F G P.N)
    {Q b K s R v τ y γ : ℕ} [NeZero b] [NeZero s]
    {X Y : ℕ → ℕ → HField} (_pre : Prepared h P.m Q P.p X Y)
    {f : ℕ → ZMod s → HField} {Fu : ℕ → ZMod b → HField}
    {U T : ZMod (Q / s) → HField}
    (lead : AllTerminalRegularFit X Y P.n R s v τ (P.m / s) y (P.p / s) (Q / s) γ f U)
    (current : AllTerminalCurrentFit X Y P.n R s v τ y
      (earlierGcd X R s (P.p / s)) (Q / s) T)
    (bP : b ∣ P.p) (pK : P.p ∣ K) (bC : b ≤ P.C)
    (width : P.C + K = b + P.C % b)
    (bs : b ∣ s) (vb : v < b)
    (read : OffJoint Y P.N P.n R P.e b f)
    (bridge : ∀ u < b, ∀ z : ZMod s, f u z = Fu u (ZMod.castHom bs (ZMod b) z))
    (S : ShorterLists h P.H b (P.C % b) b Fu)
    (I : ItemOf F Q (b + P.C % b) E)
    (pos : IsPositiveItem (wordX F) (wordY F) Q (Q + (b + P.C % b)))
    (first_cut : IsCut F (P.C % b)) (turn_cut : IsCut (rotate F) (P.C % b))
    (head : NaturalHead F P.N Q (P.C % b) b) :
    K = 0 ∧ P.C = b + P.C % b ∧ 2 * b ≤ P.p ∧
    (∀ x : ℤ, min 0 ((v : ℤ) - P.e) ≤ x → x ≤ max (P.N : ℤ) (P.n + v) →
      (x : ZMod s) ≠ 0 →
      cycleY Y P.n v x = Fu v (ZMod.castHom bs (ZMod b) (x : ZMod s))) ∧
    (∀ i, R - y + 1 ≤ i → i + P.p / s ≤ R - 1 →
      table Y P.n v s τ (R - P.m / s) ((i + P.p / s : ℕ) : ℤ) =
        table Y P.n v s τ (R - P.m / s) (i : ℤ)) ∧
    (∀ i, R - y + 1 ≤ i → i + earlierGcd X R s (P.p / s) ≤ R - 1 →
      table Y P.n v s τ 0 ((i + earlierGcd X R s (P.p / s) : ℕ) : ℤ) =
        table Y P.n v s τ 0 (i : ℤ)) ∧
    FirstMatchedEndPiece h I ∧ RealFollowingPiece h Q (P.C % b) b := by
  have b0 : 0 < b := Nat.pos_of_ne_zero (NeZero.ne b)
  obtain ⟨two, K0, widthC⟩ := one_period_holder_width P b0 bP pK bC width
  have readBridge : ∀ x : ℤ, min 0 ((v : ℤ) - P.e) ≤ x → x ≤ max (P.N : ℤ) (P.n + v) →
      (x : ZMod s) ≠ 0 →
      cycleY Y P.n v x = Fu v (ZMod.castHom bs (ZMod b) (x : ZMod s)) := by
    intro x lo hi off
    rw [read v vb x lo hi (Or.inl off), bridge v vb]
  obtain ⟨leadSteps, currentSteps⟩ := same_table_periodic_starts lead current
  obtain ⟨matched, align, nu, mu, front, back, cutC, cutB⟩ :=
    one_period_matched_leaf h S I pos first_cut turn_cut
  have firstEnd : FirstMatchedEndPiece h I := ⟨matched, align, nu, mu, front, back, cutC, cutB⟩
  have following : RealFollowingPiece h Q (P.C % b) b := actual_end_following_piece h ⟨E, I⟩ head
  exact ⟨K0, widthC, two, readBridge, leadSteps, currentSteps, firstEnd, following⟩

/-- The exact remaining data needed to promote the matched first piece to
the manuscript's full calibrated leaf: both gauges through `b-1` and the
actual parent cut before `b`. -/
theorem one_period_full_leaf_with_remaining_data
    {F G E : Diagram} {N b c H Q : ℕ} [NeZero b] {Fu : ℕ → ZMod b → HField}
    (h : Coequal F G N) (S : ShorterLists h H b c b Fu)
    (I : ItemOf F Q (b + c) E)
    (pos : IsPositiveItem (wordX F) (wordY F) Q (Q + (b + c)))
    (head : NaturalHead F N Q c b)
    (parent_before_b : IsCut F (Q + b - 1))
    (nu_rest : ∀ w, c < w → w < b → coeff w (I.nu h.left) = 0)
    (mu_rest : ∀ w, c < w → w < b → coeff w (I.mu h.left) = 0) :
    HasSingleLeaf F h.left b c Q := by
  obtain ⟨_, nu, mu⟩ := Offsets.leaf_calibration h S I pos
  obtain ⟨L, stop⟩ := TwoCapsContinuationFit.exists_actual_stop head
  have after := (TwoCapsContinuationFit.actual_stopped_cuts h.span_left head
    stop.c_lt stop.fit stop.original_stop stop.words).1
  refine ⟨⟨E, ⟨I, ?_, ?_⟩⟩, after, parent_before_b⟩
  · intro w w0 wb
    by_cases wc : w ≤ c
    · exact nu w w0 wc
    · exact nu_rest w (by omega) wb
  · intro w w0 wb
    by_cases wc : w ≤ c
    · exact mu w w0 wc
    · exact mu_rest w (by omega) wb

end SkewExistenceAyb.History
