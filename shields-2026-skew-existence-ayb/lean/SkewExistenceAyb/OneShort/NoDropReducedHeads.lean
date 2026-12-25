/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: the height transport in reduced_paid_stop_closes adapts
-- NoDropNaturalContinuation.continuation_of_real_stop to the reduced pitch.
import SkewExistenceAyb.OneShort.NoDropReducedRawLists
import SkewExistenceAyb.OneShort.NoDropSettledStop
import SkewExistenceAyb.OneShort.NoDropCutPresentContinuation
import SkewExistenceAyb.OneShort.NoDropLeastStepChart
import SkewExistenceAyb.Offsets.LongEndStrips

/-! Actual stopped overlaps at the selected reduced pitch. -/

namespace SkewExistenceAyb.OneShort

open SkewExistenceAyb SkewExistenceAyb.Induction SkewExistenceAyb.Layers
  SkewExistenceAyb.Top SkewExistenceAyb.Placements SkewExistenceAyb.FullDiagonal
  SkewExistenceAyb.Offsets SkewGluing SkewRestorationClock SkewRestorationClock.Words
open PowerSeries (coeff)

/-- A proper divisor of Q is at most half Q. -/
theorem reduced_pitch_two_periods {b Q : ℕ} (_b0 : 0 < b) (bQ : b ∣ Q) (small : b < Q) :
    2 * b ≤ Q := by
  obtain ⟨k, rfl⟩ := bQ
  have : 2 ≤ k := by
    by_contra bad
    have : k ≤ 1 := by omega
    have h := Nat.mul_le_mul_left b this
    omega
  have h := Nat.mul_le_mul_left b this
  omega

/-- A genuinely translated stopped cut at `b-1`, together with the independent initial cut,
closes every item opened before the reduced pitch. -/
theorem reduced_paid_stop_closes {A : Diagram} {N Q c b : ℕ}
    (spanA : span A = N) (b0 : 0 < b) (cb : c < b)
    (fit : Q + (b - 1) < N) (initial : IsCut A c) (head : IsCut A (Q + c))
    (stop : IsCut A (Q + (b - 1)))
    (translated : ∀ k, c < k → k < b → wordX A (Q + k) = wordX A k ∧
      wordY A (Q + k) = wordY A k) :
    IsCut A (b - 1) ∧
      ∀ a z, IsPositiveItem (wordX A) (wordY A) a z → a < b → z < b := by
  have height : ∀ k, c ≤ k → k < b → heightB A (Q + k) = heightB A k := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base =>
      intro _
      exact head.2.trans initial.2.symm
    | succ k hk ih =>
      intro kb
      have w := translated (k + 1) (by omega) kb
      rw [← Nat.add_assoc] at w
      change wordHeight (wordX A) (wordY A) (Q + (k + 1)) =
        wordHeight (wordX A) (wordY A) (k + 1)
      rw [show Q + (k + 1) = (Q + k) + 1 by omega, wordHeight_succ,
        wordHeight_succ, w.1, w.2]
      have prev := ih (by omega)
      change wordHeight (wordX A) (wordY A) (Q + k) = wordHeight (wordX A) (wordY A) k at prev
      rw [prev]
  have cut : IsCut A (b - 1) :=
    ⟨by rw [spanA]; omega, (height (b - 1) (by omega) (by omega)).symm.trans stop.2⟩
  refine ⟨cut, ?_⟩
  intro a z item ab
  by_contra bad
  have above := item.above (b - 1) (by omega) (by omega)
  have eq := cut.2
  change wordHeight (wordX A) (wordY A) (b - 1) = 1 at eq
  omega

/-- In the zero-displacement physical list case, every actual item opened before b
has width at most `b+c`, strictly below Q on a proper-pitch branch. -/
theorem reduced_zero_displacement_opening_width {F B : Diagram} {m Q b c d : ℕ}
    [NeZero b] [NeZero d] {h : Coequal F B (m + c)} {Fu : ℕ → ZMod b → HField}
    (SL : ShorterLists h 0 b c d Fu) (growth : OffsetGrowth Fu 0 d b)
    (bQ : b ∣ Q) (small : b < Q)
    {a z : ℕ} (item : IsPositiveItem (wordX F) (wordY F) a z)
    (zN : z < m + c) (ab : a < b) : z - a ≤ b + c ∧ b + c < Q := by
  have b0 := Nat.pos_of_ne_zero (NeZero.ne b)
  have d_le : d ≤ b := Nat.le_of_dvd b0 SL.dvd
  have step := SL.step
  have half := reduced_pitch_two_periods b0 bQ small
  exact ⟨(long_initial_piece_bound h SL growth item zN ab).1, by omega⟩

/-- The real stop, the paid within-word overlap, and the separate initial-cut alternative. -/
def ReducedHeadOverlap (F B : Diagram) (N Q c b : ℕ) : Prop :=
  ∃ e, b - 1 ≤ e ∧ c ≤ e ∧ e < Q + c ∧
    IsCut F (Q + e) ∧ IsCut B (Q + e) ∧
    (∀ k, c < k → k ≤ e →
      wordX F (Q + k) = wordX B (Q + k) ∧ wordY F (Q + k) = wordY B (Q + k)) ∧
    Caps.labels F Q c ⊆ Caps.labels F 0 c ∧ Caps.labels B Q c ⊆ Caps.labels B 0 c ∧
    (∀ k, c < k → k < b →
      (wordX F (Q + k) = wordX F k ∧ wordY F (Q + k) = wordY F k) ∧
      (wordX B (Q + k) = wordX B k ∧ wordY B (Q + k) = wordY B k)) ∧
    (IsCut F c ↔ IsCut B c) ∧
    ((IsCut F c ∧ IsCut B c) ∨
      ∃ a z, 1 ≤ a ∧ a ≤ c ∧ c < z ∧ z ≤ Q - 1 ∧
        IsPositiveItem (wordX F) (wordY F) a z ∧
        IsPositiveItem (wordX B) (wordY B) a z) ∧
    (∀ A, (A = F ∨ A = B) → IsCut A c → e = b - 1 → NaturalHead A N Q c b)

/-- The very same stopped union, retaining its low inputs and literal post-head words. -/
def ReducedHeadUnion {F B : Diagram} {N : ℕ} (h : Coequal F B N) (Q c b : ℕ) : Prop :=
  ∃ (e : ℕ) (W : Diagram) (hW : IsConnectedSkew W),
    b - 1 ≤ e ∧ e < Q + c ∧
    IsCut F (Q - 1) ∧ IsCut B (Q - 1) ∧
    IsCut F (Q + c) ∧ IsCut B (Q + c) ∧
    IsCut F (Q + e) ∧ IsCut B (Q + e) ∧
    Caps.labels F Q c ⊆ Caps.labels F 0 c ∧ Caps.labels B Q c ⊆ Caps.labels B 0 c ∧
    span W = e + 1 ∧
    (∀ k < b, uA hW k = uA h.left k) ∧
    (∀ k < b, uA hW k = uA h.right k) ∧
    ∀ k, c < k → k ≤ e →
      (wordX W k = wordX F (Q + k) ∧ wordY W k = wordY F (Q + k)) ∧
      (wordX W k = wordX B (Q + k) ∧ wordY W k = wordY B (Q + k))

/-- The cutoff-generic stopped union yields a complete natural head if the actual
stop is exactly `b-1` and the initial cut is real. Otherwise it exposes the true
crossing-item alternative without inventing a translated comparison at b. -/
theorem reduced_head_overlap_with_word {F B : Diagram} {N m Q c b : ℕ}
    {h : Coequal F B N} {φ : PowerSeries HField}
    (S : StopData h φ m Q Q c (b - 1)) (b0 : 0 < b) (bQ : b ≤ Q) (cb : c < b)
    (headF : IsCut F (Q + c)) (headB : IsCut B (Q + c))
    (five : 5 * Q ≤ m)
    (rows : ∀ w, 0 < w → w < b → ∀ j ≤ N, ent h.xM (Q + w) j = 0) :
    ReducedHeadOverlap F B N Q c b ∧ ReducedHeadUnion h Q c b := by
  have sp := S.span
  have Q0 := S.Q0
  have layer : LeadingLayer h φ m Q := ⟨S.lead, S.period⟩
  have beforeB := (cut_transfer layer S.zero S.one S.span S.HP dvd_rfl le_rfl
    (Or.inl rfl) (by have := S.room; omega) (Or.inl S.headLo)).2
  obtain ⟨e, eb, ce, eQ, cutF, cutB, literal, maskF, maskB, compared, W, hW, Wspan, input, post⟩ :=
    stopped_union_within_word_below_cutoff_with_word S b0 bQ cb headF headB five rows
  constructor
  swap
  · refine ⟨e, W, hW, eb, eQ, S.headLo, beforeB, headF, headB, cutF, cutB,
      maskF, maskB, Wspan, input, ?_, post⟩
    intro k kb
    exact (input k kb).trans (S.lag k (by omega))
  obtain ⟨cutEq, alternative⟩ := tied_initial_cut_or_shared_item S
  have alt : (IsCut F c ∧ IsCut B c) ∨
      ∃ a z, 1 ≤ a ∧ a ≤ c ∧ c < z ∧ z ≤ Q - 1 ∧
        IsPositiveItem (wordX F) (wordY F) a z ∧
        IsPositiveItem (wordX B) (wordY B) a z := by
    rcases alternative with both | ⟨a, z, _, a0, ac, cz, zQ, _, iF, iB, _, _⟩
    · exact Or.inl both
    · exact Or.inr ⟨a, z, a0, ac, cz, zQ, iF, iB⟩
  refine ⟨e, eb, ce, eQ, cutF, cutB, literal, maskF, maskB, compared, cutEq, alt, ?_⟩
  intro A which init ee
  have QN : Q + b ≤ N := by have := S.room; omega
  rcases which with rfl | rfl
  · have closure := reduced_paid_stop_closes h.span_left b0 cb (by omega) init headF
      (by simpa only [ee] using cutF) (fun k ck kb => (compared k ck kb).1)
    exact ⟨S.headLo.2, headF.2, init.2, maskF, b, cb, le_rfl, QN, closure.1,
      (fun k ck kb => (compared k ck kb).1), closure.2⟩
  · have closure := reduced_paid_stop_closes h.span_right b0 cb (by omega) init headB
      (by simpa only [ee] using cutB) (fun k ck kb => (compared k ck kb).2)
    exact ⟨beforeB.2, headB.2, init.2, maskB, b, cb, le_rfl, QN, closure.1,
      (fun k ck kb => (compared k ck kb).2), closure.2⟩

/-- The original overlap contract, projected from the same stopped-word proof. -/
theorem reduced_head_overlap {F B : Diagram} {N m Q c b : ℕ}
    {h : Coequal F B N} {φ : PowerSeries HField}
    (S : StopData h φ m Q Q c (b - 1)) (b0 : 0 < b) (bQ : b ≤ Q) (cb : c < b)
    (headF : IsCut F (Q + c)) (headB : IsCut B (Q + c))
    (five : 5 * Q ≤ m)
    (rows : ∀ w, 0 < w → w < b → ∀ j ≤ N, ent h.xM (Q + w) j = 0) :
    ReducedHeadOverlap F B N Q c b :=
  (reduced_head_overlap_with_word S b0 bQ cb headF headB five rows).1

/-- A real cut translates under the actual reversal of the word. -/
private theorem reduced_turn_cut {A : Diagram} {N k : ℕ} (hA : IsConnectedSkew A)
    (spanA : span A = N) (kN : k < N) (cut : IsCut A (N - k - 1)) :
    IsCut (rotate A) k := by
  refine ⟨by rw [span_rotate, spanA]; exact kN, ?_⟩
  rw [Caps.height_rotate hA (by rw [spanA]; exact kN), spanA]
  exact cut.2

/-- The selected reduced profile and both real orientations use the same box selection.
The two stopped overlaps are conditional only on its actual `b<Q`. -/
theorem selected_reduced_direct_and_turned_with_fields {F B : Diagram} {m c n Q t q₀ : ℕ}
    {h : Coequal F B (m + c)} (FM : FirstMarkBelow (m + c)) (OB : OrientedBelow (m + c))
    (pair : IsNonrotationPair F B) (c0 : 0 < c) (nm : n ≤ m) (lose : TwoReadingsLose F B)
    (data : Entry h m n Q t Q q₀)
    (interior : ∃ a, Q < a ∧ a < m - Q ∧ diagList (ent h.xM) m a ≠ 0)
    (gcd : AddSubgroup.closure (Function.support (intList (diagList (ent h.xM) m))) =
      AddSubgroup.zmultiples (Q : ℤ)) :
    ∃ (X' Y' : ℕ → ℕ → HField) (φ : PowerSeries HField) (d : ℕ) (G : ℤ → HField)
      (b : ℕ) (Fu : ℕ → ZMod b → HField),
      Changed (ent h.xM) (ent h.turn.xM) X' Y' ∧
      (∀ i ≤ m + c, ∀ j ≤ m + c, m < i + j → i + j ≤ m + c → X' i j = 0) ∧
      PowerSeries.constantCoeff φ = 0 ∧ coeff 1 φ = 1 ∧
      (∀ u, 0 < u → u < Q → substXY φ X' (m - Q) (Q + u) = 0) ∧
      TopLists (m : ℤ) Q d ((m - n : ℕ) : ℤ) Q G
        (boxX X' m φ) (boxY Y' m φ (m - n)) ∧
      (∃ C : Carrier HField d, C.m = m ∧ C.H = m - n ∧ C.c = c ∧
        C.X = X' ∧ C.Y = Y' ∧ ∀ i : ℤ, G i = C.g i) ∧
      b ∣ Q ∧ StablePeriodChain (fun v t => if v = 0 then -G t else
        boxY Y' m φ (m - n) v (t % Q)) (m - n : ℕ) d b ∧
      (∀ E : ℕ, AddSubgroup.closure
        (insert (Q : ℤ) (projectedExponents (substXY φ X') m Q)) =
          AddSubgroup.zmultiples (E : ℤ) → b ∣ E) ∧
      (b < Q → ShorterLists h (m - n) b c d Fu ∧ OffsetGrowth Fu (m - n) d b ∧
        2 * b ≤ Q ∧
        ∃ Ψ : PowerSeries HField, StopData h Ψ m Q Q c (b - 1) ∧
          IsCut F (Q + c) ∧ IsCut B (Q + c) ∧
          ReducedHeadOverlap F B (m + c) Q c b ∧
          ReducedHeadOverlap (rotate B) (rotate F) (m + c) Q c b ∧
          ReducedHeadUnion h Q c b ∧ ReducedHeadUnion h.rot.swap Q c b) ∧
      (CaseA (boxX X' m φ) (m : ℤ) Q Q →
        ShorterLists h (m - n) b c d Fu ∧ OffsetGrowth Fu (m - n) d b) := by
  obtain ⟨X', Y', φ, d, G, b, Fu, ch, low, h0, h1, norm, TL, carrier, bQ, chain, projected,
    reduced, full⟩ :=
    selected_reduced_raw_shorter_with_inputs_and_carrier FM OB pair c0 nm lose data interior gcd
  refine ⟨X', Y', φ, d, G, b, Fu, ch, low, h0, h1, norm, TL, carrier, bQ, chain,
    projected, ?_, full⟩
  intro small
  obtain ⟨Ψraw, Ψraw0, Ψraw1, compX, compY, triv, undo, SL, growth⟩ := reduced small
  have Q0 := data.lag_pos
  have b0 : 0 < b := Nat.pos_of_dvd_of_pos bQ Q0
  have b_le : b ≤ Q := Nat.le_of_dvd Q0 bQ
  have d_le : d ≤ b := Nat.le_of_dvd b0 SL.dvd
  have step := SL.step
  have cb : c < b := by omega
  have five : 5 * Q ≤ m := by have f := TL.five; exact_mod_cast f
  obtain ⟨E, g, Ψ, E0, g0, dg, gE, EQ, gen, first, S, headF, headB, full⟩ :=
    no_drop_measured_stopped_cutoff (by omega) nm data ch low h0 h1 gcd norm TL
  simp only [Nat.add_sub_cancel_left] at S headF headB
  have bE : b ∣ E := projected E gen
  have b_leE : b ≤ E := Nat.le_of_dvd E0 bE
  clear first full g0 dg gE
  have S' : StopData h Ψ m Q Q c (b - 1) :=
    { S with
      tP := by have := S.tP; omega
      vanish := fun i j iQ jQ high top => S.vanish i j iQ jQ high (by omega) }
  obtain ⟨E₂, g₂, g₂0, dg₂, g₂E, E₂Q, gen₂, caps, per, gper, van⟩ :=
    noDrop_projected_firstSite TL
  have E₂0 : 0 < E₂ := Nat.pos_of_dvd_of_pos E₂Q Q0
  have bE₂ : b ∣ E₂ := projected E₂ gen₂
  have b_leE₂ : b ≤ E₂ := Nat.le_of_dvd E₂0 bE₂
  have square : ∀ (u : ℕ) (i : ℤ), 0 < u → u ≤ b - 1 → (Q : ℤ) ≤ i →
      i + u ≤ (m : ℤ) - Q → boxX X' m φ u i = 0 := by
    intro u i u0 ub Qi bound
    by_contra ne
    rcases caps u u0 (by omega) i ne with first | last <;> omega
  have rowsCut := naturalDrive (m + c) FM OB F B pair h m n Q t q₀ (by omega) nm lose data
    interior X' Y' φ ch low h0 h1 gcd norm (b - 1) (by omega) square
  have rows : ∀ w, 0 < w → w < b → ∀ j ≤ m + c, ent h.xM (Q + w) j = 0 :=
    fun w w0 wb j jN => rowsCut w w0 (by omega) j jN
  clear caps per gper van g₂0 dg₂ g₂E
  obtain ⟨direct, directUnion⟩ :=
    reduced_head_overlap_with_word S' b0 b_le cb headF headB five rows
  have Sw := swapped_tied_stop_data S'
  have rotBeforeB : IsCut (rotate B) (Q - 1) := by
    apply reduced_turn_cut h.right h.span_right (by have := S'.room; omega)
    simpa only [show m + c - (Q - 1) - 1 = m - Q + c by have := S'.room; omega] using Sw.farHi
  have rotHeadB : IsCut (rotate B) (Q + c) := by
    apply reduced_turn_cut h.right h.span_right (by have := S'.room; omega)
    simpa only [show m + c - (Q + c) - 1 = m - Q - 1 by have := S'.room; omega] using Sw.farLo
  have rotHeadF : IsCut (rotate F) (Q + c) := by
    apply reduced_turn_cut h.left h.span_left (by have := S'.room; omega)
    simpa only [show m + c - (Q + c) - 1 = m - Q - 1 by have := S'.room; omega] using S'.farLo
  obtain ⟨Srot, same⟩ := rotated_swapped_stop_data S' Sw.headLo headB rotBeforeB
  have rowsRot : ∀ w, 0 < w → w < b → ∀ j ≤ m + c,
      ent h.rot.swap.xM (Q + w) j = 0 := by
    intro w w0 wb j jN
    rw [same]
    exact rows w w0 wb j jN
  obtain ⟨turned, turnedUnion⟩ :=
    reduced_head_overlap_with_word Srot b0 b_le cb rotHeadB rotHeadF five rowsRot
  exact ⟨SL, growth, reduced_pitch_two_periods b0 bQ small, Ψ, S', headF, headB, direct, turned,
    directUnion, turnedUnion⟩

/-- The original selected unions are projected from the same enriched witness. -/
theorem selected_reduced_direct_and_turned_with_unions {F B : Diagram} {m c n Q t q₀ : ℕ}
    {h : Coequal F B (m + c)} (FM : FirstMarkBelow (m + c)) (OB : OrientedBelow (m + c))
    (pair : IsNonrotationPair F B) (c0 : 0 < c) (nm : n ≤ m) (lose : TwoReadingsLose F B)
    (data : Entry h m n Q t Q q₀)
    (interior : ∃ a, Q < a ∧ a < m - Q ∧ diagList (ent h.xM) m a ≠ 0)
    (gcd : AddSubgroup.closure (Function.support (intList (diagList (ent h.xM) m))) =
      AddSubgroup.zmultiples (Q : ℤ)) :
    ∃ (X' Y' : ℕ → ℕ → HField) (φ : PowerSeries HField) (d : ℕ) (G : ℤ → HField)
      (b : ℕ) (Fu : ℕ → ZMod b → HField),
      Changed (ent h.xM) (ent h.turn.xM) X' Y' ∧
      TopLists (m : ℤ) Q d ((m - n : ℕ) : ℤ) Q G
        (boxX X' m φ) (boxY Y' m φ (m - n)) ∧
      b ∣ Q ∧ StablePeriodChain (fun v t => if v = 0 then -G t else
        boxY Y' m φ (m - n) v (t % Q)) (m - n : ℕ) d b ∧
      (∀ E : ℕ, AddSubgroup.closure
        (insert (Q : ℤ) (projectedExponents (substXY φ X') m Q)) =
          AddSubgroup.zmultiples (E : ℤ) → b ∣ E) ∧
      (b < Q → ShorterLists h (m - n) b c d Fu ∧ OffsetGrowth Fu (m - n) d b ∧
        2 * b ≤ Q ∧
        ∃ Ψ : PowerSeries HField, StopData h Ψ m Q Q c (b - 1) ∧
          IsCut F (Q + c) ∧ IsCut B (Q + c) ∧
          ReducedHeadOverlap F B (m + c) Q c b ∧
          ReducedHeadOverlap (rotate B) (rotate F) (m + c) Q c b ∧
          ReducedHeadUnion h Q c b ∧ ReducedHeadUnion h.rot.swap Q c b) := by
  obtain ⟨X', Y', φ, d, G, b, Fu, ch, _, _, _, _, TL, _, bQ, chain, projected, reduced, _⟩ :=
    selected_reduced_direct_and_turned_with_fields FM OB pair c0 nm lose data interior gcd
  exact ⟨X', Y', φ, d, G, b, Fu, ch, TL, bQ, chain, projected, reduced⟩

/-- The original selected overlap output, projected from the same two union witnesses. -/
theorem selected_reduced_direct_and_turned_overlap {F B : Diagram} {m c n Q t q₀ : ℕ}
    {h : Coequal F B (m + c)} (FM : FirstMarkBelow (m + c)) (OB : OrientedBelow (m + c))
    (pair : IsNonrotationPair F B) (c0 : 0 < c) (nm : n ≤ m) (lose : TwoReadingsLose F B)
    (data : Entry h m n Q t Q q₀)
    (interior : ∃ a, Q < a ∧ a < m - Q ∧ diagList (ent h.xM) m a ≠ 0)
    (gcd : AddSubgroup.closure (Function.support (intList (diagList (ent h.xM) m))) =
      AddSubgroup.zmultiples (Q : ℤ)) :
    ∃ (X' Y' : ℕ → ℕ → HField) (φ : PowerSeries HField) (d : ℕ) (G : ℤ → HField)
      (b : ℕ) (Fu : ℕ → ZMod b → HField),
      Changed (ent h.xM) (ent h.turn.xM) X' Y' ∧
      TopLists (m : ℤ) Q d ((m - n : ℕ) : ℤ) Q G
        (boxX X' m φ) (boxY Y' m φ (m - n)) ∧
      b ∣ Q ∧ StablePeriodChain (fun v t => if v = 0 then -G t else
        boxY Y' m φ (m - n) v (t % Q)) (m - n : ℕ) d b ∧
      (∀ E : ℕ, AddSubgroup.closure
        (insert (Q : ℤ) (projectedExponents (substXY φ X') m Q)) =
          AddSubgroup.zmultiples (E : ℤ) → b ∣ E) ∧
      (b < Q → ShorterLists h (m - n) b c d Fu ∧ OffsetGrowth Fu (m - n) d b ∧
        2 * b ≤ Q ∧
        ∃ Ψ : PowerSeries HField, StopData h Ψ m Q Q c (b - 1) ∧
          IsCut F (Q + c) ∧ IsCut B (Q + c) ∧
          ReducedHeadOverlap F B (m + c) Q c b ∧
          ReducedHeadOverlap (rotate B) (rotate F) (m + c) Q c b) := by
  obtain ⟨X', Y', φ, d, G, b, Fu, ch, TL, bQ, chain, projected, reduced⟩ :=
    selected_reduced_direct_and_turned_with_unions FM OB pair c0 nm lose data interior gcd
  refine ⟨X', Y', φ, d, G, b, Fu, ch, TL, bQ, chain, projected, ?_⟩
  intro small
  obtain ⟨SL, growth, half, Ψ, S, headF, headB, direct, turned, _, _⟩ := reduced small
  exact ⟨SL, growth, half, Ψ, S, headF, headB, direct, turned⟩

end SkewExistenceAyb.OneShort
