/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Placements.TwoCapsTranslatedContact

/-! # The translated contact on a genuine stopped continuation

The translated row and input are placed in the actual ambient word after the
head's true after-cut; they are never forced into the shorter cap span.
-/

namespace SkewExistenceAyb.Placements.TwoCapsContinuationFit

open SkewExistenceAyb SkewGluing SkewRestorationClock.Words

-- TODO-COPIED: skew-existence-ayb/lean/SkewExistenceAyb/Placements/Relocation.lean (transporting the real continuation cut)

/-- The first physical coordinate inequalities of the alternate exterior
placement. The upper bound is the actual chosen stop, not the cap terminal. -/
theorem translated_coordinates {t c b x s T L N : ℕ}
    (before : x+s < t) (inHead : t ≤ x+T)
    (afterCut : t+c < x+b+s) (atStop : x+b+T < t+L)
    (stopFit : t+L ≤ N) :
    t+c < x+b+s ∧ x+b+s < x+b+T ∧
      x+b+T < t+L ∧ x+b+s < N ∧ x+b+T < N := by omega

/-- The additional fit needed for the translated input is exactly that the
natural stopped continuation extends past offset `b+(J-t)`. -/
theorem translated_stop_budget {t b x T L : ℕ} (inHead : t ≤ x+T) :
    x+b+T < t+L ↔ b+(x+T-t) < L := by omega

/-- The actual after-cut and its translated stop. The word correspondence is
used only below the stop, never at or beyond its true closing. -/
theorem actual_stopped_cuts {F : Diagram} {N t c b L : ℕ}
    (hN : span F = N) (H : NaturalHead F N t c b)
    (cL : c < L) (LN : t+L ≤ N) (stop : IsCut F (L-1))
    (words : ∀ k, c < k → k < L →
      wordX F (t+k) = wordX F k ∧ wordY F (t+k) = wordY F k) :
    IsCut F (t+c) ∧ IsCut F (t+(L-1)) := by
  have height : ∀ k, c ≤ k → k < L → heightB F (t+k) = heightB F k := by
    intro k ck
    induction k, ck using Nat.le_induction with
    | base => intro _; rw [H.cut_after, H.initial_cut]
    | succ k ck ih =>
      intro kL
      have step := wordHeight_succ (wordX F) (wordY F)
      have w := words (k+1) (by omega) kL
      change wordHeight (wordX F) (wordY F) (t+k+1) = wordHeight (wordX F) (wordY F) (k+1)
      rw [step, step k, show t+k+1 = t+(k+1) by omega, w.1, w.2]
      have ih' := ih (by omega)
      change wordHeight (wordX F) (wordY F) (t+k) = wordHeight (wordX F) (wordY F) k at ih'
      rw [ih']
  refine ⟨⟨by rw [hN]; omega, H.cut_after⟩, ⟨by rw [hN]; omega, ?_⟩⟩
  rw [height (L-1) (by omega) (by omega)]
  exact stop.2

/-- The common initial cut is an actual cut of both the ambient word and its
cap, by strict prefix agreement. -/
theorem initial_cut_pair {F G P Zs : Diagram} {N t c b : ℕ}
    (E : Layers.CapData F G P Zs N t c) (H : NaturalHead F N t c b)
    (ct : c < t) : IsCut P c ∧ IsCut F c := by
  have tpos := E.capF.pos
  have hspan := E.capF.span_P
  have spanF := E.pair.span_left
  have room := E.room
  have height : heightB P c = heightB F c := by
    unfold heightB wordHeight
    apply Finset.sum_congr rfl
    intro i hi
    have hi' := Finset.mem_range.mp hi
    rw [(E.capF.agree i (by omega)).1, (E.capF.agree i (by omega)).2]
  refine ⟨⟨by rw [hspan]; omega, ?_⟩, ⟨by rw [spanF]; omega, H.initial_cut⟩⟩
  rw [height, H.initial_cut]

/-- The opening fixed entry compares on the actual cap and ambient boards
when it strictly crosses the real shared initial cut. The entry is zero on
each board; this uses neither a terminal-column copy nor a global word
identity. -/
theorem initial_fixed_opening {F G P Zs : Diagram} {N t c b e q T v : ℕ}
    (E : Layers.CapData F G P Zs N t c) (H : NaturalHead F N t c b)
    (ct : c < t)
    (capHr : ∀ i j, i+j+e < t+c → ent (Layers.cap_input E).1.turn.xM i j = 0)
    (ambientHr : ∀ i j, i+j+e < N → ent E.pair.turn.xM i j = 0)
    (start : (q : ℤ)-T-v ≤ c) (cross : c < q) :
    ((Layers.cap_input E).1.turn.board e capHr).ent ((q : ℤ)-T-v) q =
      (E.pair.turn.board e ambientHr).ent ((q : ℤ)-T-v) q := by
  have cuts := initial_cut_pair E H ct
  have cap := TwoCapsEndTests.clipped_crossing (h := (Layers.cap_input E).1.turn)
    capHr (q := c+1) (by omega) (by simpa using cuts.1)
      (i := (q : ℤ)-T-v) (j := q) (by omega) (by omega)
  have ambient := TwoCapsEndTests.clipped_crossing (h := E.pair.turn)
    ambientHr (q := c+1) (by omega) (by simpa using cuts.2)
      (i := (q : ℤ)-T-v) (j := q) (by omega) (by omega)
  exact cap.trans ambient.symm

/-- At an actual terminal contact, the opening fixed entry is always paid:
negative grades clip, and every nonnegative grade crosses the real common
initial cut. -/
theorem terminal_contact_opening {F G P Zs : Diagram} {N t c b a : ℕ}
    (E : Layers.CapData F G P Zs N t c) (H : NaturalHead F N t c b)
    (ct : c < t)
    (capHr : ∀ i j, i+j+(c-a) < t+c → ent (Layers.cap_input E).1.turn.xM i j = 0)
    (ambientHr : ∀ i j, i+j+(c-a) < N → ent E.pair.turn.xM i j = 0)
    {x s T v : ℕ} (before : x+s < t) (inHead : t ≤ x+T)
    (landing : x+T+s+v = t+c) :
    ((Layers.cap_input E).1.turn.board (c-a) capHr).ent
        (((((c-a)+s : ℕ) : ℤ))-T-v) ((c-a)+s : ℕ) =
      (E.pair.turn.board (c-a) ambientHr).ent
        (((((c-a)+s : ℕ) : ℤ))-T-v) ((c-a)+s : ℕ) := by
  by_cases negative : (c-a)+s < T+v
  · have first := TwoCapsContact.contact_negative_grade_clips
      ((Layers.cap_input E).1.turn.board (c-a) capHr) negative
    have second := TwoCapsContact.contact_negative_grade_clips
      (E.pair.turn.board (c-a) ambientHr) negative
    exact first.1.trans second.1.symm
  · have cross : c < (c-a)+s := by omega
    apply initial_fixed_opening E H ct capHr ambientHr (q := (c-a)+s) (T := T) (v := v)
    · omega
    · exact cross

/-- The remaining far fixed entry is a separate, explicitly named physical
condition. The real initial cut discharges the opening half. -/
theorem fixed_entries_from_initial_cut {F G P Zs : Diagram} {N t c b e q T v : ℕ}
    (E : Layers.CapData F G P Zs N t c) (H : NaturalHead F N t c b)
    (ct : c < t)
    (capHr : ∀ i j, i+j+e < t+c → ent (Layers.cap_input E).1.turn.xM i j = 0)
    (ambientHr : ∀ i j, i+j+e < N → ent E.pair.turn.xM i j = 0)
    (start : (q : ℤ)-T-v ≤ c) (cross : c < q)
    (closing :
      ((Layers.cap_input E).1.turn.board e capHr).ent
        (((t+c : ℕ) : ℤ)-q) (((t+c : ℕ) : ℤ)-q+T+v) =
      (E.pair.turn.board e ambientHr).ent ((N : ℤ)-q) ((N : ℤ)-q+T+v)) :
    TwoCapsTranslatedContact.FixedEntries
      ((Layers.cap_input E).1.turn.board e capHr) (E.pair.turn.board e ambientHr) q T v := by
  exact ⟨initial_fixed_opening E H ct capHr ambientHr start cross, closing⟩

/-- The two-entry contact relation, with the sole far-entry condition named
explicitly. The opening relation follows from the actual terminal geometry. -/
theorem terminal_contact_fixed_relation {F G P Zs : Diagram} {N t c b a : ℕ}
    (E : Layers.CapData F G P Zs N t c) (H : NaturalHead F N t c b) (ct : c < t)
    (capHr : ∀ i j, i+j+(c-a) < t+c → ent (Layers.cap_input E).1.turn.xM i j = 0)
    (ambientHr : ∀ i j, i+j+(c-a) < N → ent E.pair.turn.xM i j = 0)
    {x s T v : ℕ} (before : x+s < t) (inHead : t ≤ x+T)
    (landing : x+T+s+v = t+c)
    (closing :
      ((Layers.cap_input E).1.turn.board (c-a) capHr).ent
        (((t+c : ℕ) : ℤ)-(((c-a)+s : ℕ) : ℤ))
        (((t+c : ℕ) : ℤ)-(((c-a)+s : ℕ) : ℤ)+T+v) =
      (E.pair.turn.board (c-a) ambientHr).ent
        ((N : ℤ)-(((c-a)+s : ℕ) : ℤ))
        ((N : ℤ)-(((c-a)+s : ℕ) : ℤ)+T+v)) :
    TwoCapsTranslatedContact.FixedEntries
      ((Layers.cap_input E).1.turn.board (c-a) capHr)
      (E.pair.turn.board (c-a) ambientHr) ((c-a)+s) T v := by
  exact ⟨terminal_contact_opening E H ct capHr ambientHr before inHead landing, closing⟩

/-- The actual stopped continuation carried by a `NaturalHead`. -/
structure StopAt (F : Diagram) (N t c b L : ℕ) : Prop where
  c_lt : c < L
  b_le : b ≤ L
  fit : t+L ≤ N
  original_stop : IsCut F (L-1)
  words : ∀ k, c < k → k < L →
    wordX F (t+k) = wordX F k ∧ wordY F (t+k) = wordY F k
  closings : ∀ a z, IsPositiveItem (wordX F) (wordY F) a z → a < b → z < L

theorem exists_actual_stop {F : Diagram} {N t c b : ℕ}
    (H : NaturalHead F N t c b) : ∃ L, StopAt F N t c b L := by
  obtain ⟨L, cL, bL, fit, stop, words, closings⟩ := H.continuation
  exact ⟨L, cL, bL, fit, stop, words, closings⟩

/-- The second ordered derivative is read on the genuine ambient board after
the head's actual after-cut. Both coordinates fit strictly before the chosen
actual continuation stop. Its full ordered equation and true quadratic term
are retained. -/
theorem fitted_continuation_equation
    {F G : Diagram} {N t c b e L : ℕ} (h : Coequal F G N)
    (H : NaturalHead F N t c b) (S : StopAt F N t c b L)
    (hr : ∀ i j, i+j+e < N → ent h.xM i j = 0)
    {x s T : ℕ} (before : x+s < t) (inHead : t ≤ x+T)
    (afterCut : t+c < x+b+s) (atStop : x+b+T < t+L)
    (eta : e ≤ c) (dirpos : 0 < e+s) :
    IsCut F (t+c) ∧ IsCut F (t+(L-1)) ∧
    t+c < x+b+s ∧ x+b+s < x+b+T ∧ x+b+T < t+L ∧
    x+b+s < N ∧ x+b+T < N ∧
    (wordX F (x+b+s) = wordX F (x+b+s-t) ∧
      wordY F (x+b+s) = wordY F (x+b+s-t)) ∧
    (wordX F (x+b+T) = wordX F (x+b+T-t) ∧
      wordY F (x+b+T) = wordY F (x+b+T-t)) ∧
    (h.board e hr).deriv (x+b+s) (N-(x+b+T)) (N-(e+s)) =
      (∑ v ∈ Finset.range (N+e+1),
        (h.board e hr).arms (x+b) T (e+s) (x+b+s) (x+b+T) v) +
        quadPart (h.board e hr).X (x+b+s) (N-(x+b+T)) (N-(e+s)) := by
  have coords := translated_coordinates before inHead afterCut atStop S.fit
  have cuts := actual_stopped_cuts h.span_left H S.c_lt S.fit S.original_stop S.words
  have firstWords := S.words (x+b+s-t) (by omega) (by omega)
  have secondWords := S.words (x+b+T-t) (by omega) (by omega)
  have dirfit : e+s ≤ N := by omega
  have ordered := (h.board e hr).ordered_arms (x := (x+b : ℕ)) (T := T)
    (t := e+s) (I := x+b+s) (J := x+b+T) (U := N+e+1)
    (by change ((x+b+s : ℕ) : ℤ) = ((x+b : ℕ) : ℤ)+((e+s : ℕ) : ℤ)-(e : ℤ)
        push_cast
        ring)
    (by push_cast; ring)
    (by change x+b+s ≤ N; omega) (by change x+b+T ≤ N; omega)
    dirpos (by change e+s ≤ N; exact dirfit) (by change e+N < N+e+1; omega)
  refine ⟨cuts.1, cuts.2, coords.1, coords.2.1, coords.2.2.1,
    coords.2.2.2.1, coords.2.2.2.2, ?_, ?_, ?_⟩
  · simpa only [show t+(x+b+s-t) = x+b+s by omega] using firstWords
  · simpa only [show t+(x+b+T-t) = x+b+T by omega] using secondWords
  · simpa only [Coequal.board, Nat.cast_add] using ordered

/-- A fitted second derivative on the real continuation, together with the
opening half of the two fixed-entry relation. The far fixed-entry relation is
not inferred. -/
theorem actual_contact_continuation
    {F G P Zs : Diagram} {N t c b a L : ℕ}
    (E : Layers.CapData F G P Zs N t c)
    (H : NaturalHead F N t c b) (S : StopAt F N t c b L)
    (capReach : (Layers.cap_input E).1.turn.ReachLE (c-a))
    (ambientHr : ∀ i j, i+j+(c-a) < N → ent E.pair.turn.xM i j = 0)
    {x s T v : ℕ} (ct : c < t) (before : x+s < t)
    (inHead : t ≤ x+T) (_beforeClose : x+T < t+c)
    (landing : x+T+s+v = t+c)
    (afterCut : t+c < x+b+s) (atStop : x+b+T < t+L)
    (dirpos : 0 < (c-a)+s) :
    let capHr := TwoCapsContact.board_reach_of_actual capReach (by omega)
    let capBoard := (Layers.cap_input E).1.turn.board (c-a) capHr
    let ambientBoard := E.pair.turn.board (c-a) ambientHr
    IsCut F (t+c) ∧ IsCut F (t+(L-1)) ∧
    t+c < x+b+s ∧ x+b+s < x+b+T ∧ x+b+T < t+L ∧
    x+b+s < N ∧ x+b+T < N ∧
    capBoard.ent (((((c-a)+s : ℕ) : ℤ))-T-v) ((c-a)+s : ℕ) =
      ambientBoard.ent (((((c-a)+s : ℕ) : ℤ))-T-v) ((c-a)+s : ℕ) ∧
    ambientBoard.deriv (x+b+s) (N-(x+b+T)) (N-((c-a)+s)) =
      (∑ u ∈ Finset.range (N+(c-a)+1),
        ambientBoard.arms (x+b : ℕ) T ((c-a)+s) (x+b+s) (x+b+T) u) +
        quadPart ambientBoard.X (x+b+s) (N-(x+b+T)) (N-((c-a)+s)) := by
  have fit := fitted_continuation_equation E.pair.turn H S ambientHr before inHead afterCut atStop
    (Nat.sub_le _ _) dirpos
  have openEq := terminal_contact_opening E H ct
    (TwoCapsContact.board_reach_of_actual capReach (by omega)) ambientHr before inHead landing
  rcases fit with ⟨cut₁, cut₂, iAfter, iBeforeJ, jBeforeStop, iN, jN, _, _, equation⟩
  exact ⟨cut₁, cut₂, iAfter, iBeforeJ, jBeforeStop, iN, jN, openEq, equation⟩

end SkewExistenceAyb.Placements.TwoCapsContinuationFit
