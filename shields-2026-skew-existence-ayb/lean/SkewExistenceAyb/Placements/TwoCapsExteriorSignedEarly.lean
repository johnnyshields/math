/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Placements.TwoCapsExteriorSigned

/-! # Signed exterior comparison through actual early stops

Each heading chooses its own maximal early-item closing; neither its cut nor
its individual kernel is identified with that of the other heading.
-/

namespace SkewExistenceAyb.Placements.TwoCapsExteriorSignedEarly

open SkewExistenceAyb SkewGluing SkewRestorationClock.Words
open SkewExistenceAyb.Induction.CapRead
open SkewExistenceAyb.Placements.TwoCapsExteriorSigned

/-- Two independently selected genuine heads and their last early items give
separate real stops. Every early closing is retained on its own heading. -/
theorem two_actual_early_stops
    {F G P Zs : Diagram} {N t b c d a : ℕ}
    {f : ℕ → ZMod b → HField} (_S : CapSetting F G P Zs N t c b d a f)
    (headF : NaturalHead F N t c b) (headG : NaturalHead (rotate G) N t c b)
    (earlyF : ∃ A Z, IsPositiveItem (wordX F) (wordY F) A Z ∧ A < b ∧
      c < Z+1 ∧ b ≤ Z+1)
    (earlyG : ∃ A Z, IsPositiveItem (wordX (rotate G)) (wordY (rotate G)) A Z ∧ A < b ∧
      c < Z+1 ∧ b ≤ Z+1) :
    ∃ AF ZF AG ZG,
      IsPositiveItem (wordX F) (wordY F) AF ZF ∧ AF < b ∧
      IsPositiveItem (wordX (rotate G)) (wordY (rotate G)) AG ZG ∧ AG < b ∧
      TwoCapsContinuationFit.StopAt F N t c b (ZF+1) ∧
      TwoCapsContinuationFit.StopAt (rotate G) N t c b (ZG+1) ∧
      IsCut F ZF ∧ IsCut (rotate G) ZG ∧
      (∀ A Z, IsPositiveItem (wordX F) (wordY F) A Z → A < b → Z ≤ ZF) ∧
      (∀ A Z, IsPositiveItem (wordX (rotate G)) (wordY (rotate G)) A Z → A < b → Z ≤ ZG) := by
  obtain ⟨LF, stopF⟩ := TwoCapsContinuationFit.exists_actual_stop headF
  obtain ⟨LG, stopG⟩ := TwoCapsContinuationFit.exists_actual_stop headG
  obtain ⟨AF, ZF, itemF, firstF, _, SF, maxF⟩ :=
    TwoCapsExteriorStops.exists_last_early_stop stopF earlyF
  obtain ⟨AG, ZG, itemG, firstG, _, SG, maxG⟩ :=
    TwoCapsExteriorStops.exists_last_early_stop stopG earlyG
  have cutF : IsCut F ZF := by simpa using SF.original_stop
  have cutG : IsCut (rotate G) ZG := by simpa using SG.original_stop
  exact ⟨AF, ZF, AG, ZG, itemF, firstF, itemG, firstG, SF, SG, cutF, cutG, maxF, maxG⟩

/-- A nonzero physical early coefficient produces its own actual item on
each heading; the two cuts and closings remain independent. -/
theorem two_real_items_from_nonzero
    {F G P Zs : Diagram} {N t b c d a : ℕ}
    {f : ℕ → ZMod b → HField} (S : CapSetting F G P Zs N t c b d a f)
    {i₁ j₁ i₂ j₂ : ℕ}
    (i₁pos : 0 < i₁) (i₁early : i₁ < b) (strict₁ : i₁ < j₁) (fit₁ : j₁ < N)
    (i₂pos : 0 < i₂) (i₂early : i₂ < b) (strict₂ : i₂ < j₂) (fit₂ : j₂ < N)
    (nonzero₁ : ent (cM S.cap.pair.left S.cap.pair.span_left) i₁ (N-j₁) ≠ 0)
    (nonzero₂ : ent (cM (TwoCapsExteriorSecondSeed.opposite_seed S).cap.pair.left
      (TwoCapsExteriorSecondSeed.opposite_seed S).cap.pair.span_left) i₂ (N-j₂) ≠ 0) :
    ∃ A₁ Z₁ A₂ Z₂,
      IsPositiveItem (wordX F) (wordY F) A₁ Z₁ ∧ A₁ < b ∧ A₁ ≤ i₁ ∧ j₁ ≤ Z₁ ∧
      IsPositiveItem (wordX (rotate G)) (wordY (rotate G)) A₂ Z₂ ∧
        A₂ < b ∧ A₂ ≤ i₂ ∧ j₂ ≤ Z₂ := by
  obtain ⟨A₁, Z₁, low₁, high₁, item₁, _⟩ :=
    exists_item_of_cM_ne_zero S.cap.pair.left S.cap.pair.span_left
      (u := i₁) (v := j₁) (by omega) strict₁ fit₁ nonzero₁
  obtain ⟨A₂, Z₂, low₂, high₂, item₂, _⟩ :=
    exists_item_of_cM_ne_zero (TwoCapsExteriorSecondSeed.opposite_seed S).cap.pair.left
      (TwoCapsExteriorSecondSeed.opposite_seed S).cap.pair.span_left
      (u := i₂) (v := j₂) (by omega) strict₂ fit₂ nonzero₂
  exact ⟨A₁, Z₁, A₂, Z₂, item₁, by omega, low₁, high₁, item₂, by omega, low₂, high₂⟩

/-- If a true early item extends to the tested offset, then the real stop
must lie strictly beyond it. This bound is established separately on each
heading. -/
theorem tested_offset_before_stop {D : Diagram} {N t c b L A Z k : ℕ}
    (stop : TwoCapsContinuationFit.StopAt D N t c b L)
    (item : IsPositiveItem (wordX D) (wordY D) A Z) (early : A < b)
    (inside : A ≤ k) (covered : k ≤ Z) :
    A ≤ k ∧ k < L ∧ t+k < N ∧
      (c < k → wordX D (t+k) = wordX D k ∧ wordY D (t+k) = wordY D k) := by
  have zfit := stop.closings A Z item early
  have spanFit := stop.fit
  exact ⟨inside, by omega, by omega, fun ck => stop.words k ck (by omega)⟩

/-- The actual chosen after-cut and the genuinely translated next stop on a
heading, together with its true item closing and bounded continuation. -/
theorem true_item_through_stop {D : Diagram} {N t c b L A Z : ℕ}
    (hN : span D = N) (head : NaturalHead D N t c b)
    (stop : TwoCapsContinuationFit.StopAt D N t c b L)
    (item : IsPositiveItem (wordX D) (wordY D) A Z) (early : A < b) :
    IsCut D (t+c) ∧ IsCut D (t+(L-1)) ∧ IsCut D Z ∧
      Z < L ∧ ∀ k, c < k → k ≤ Z →
        wordX D (t+k) = wordX D k ∧ wordY D (t+k) = wordY D k := by
  have zfit := stop.closings A Z item early
  have cuts := TwoCapsContinuationFit.actual_stopped_cuts hN head stop.c_lt stop.fit
    stop.original_stop stop.words
  refine ⟨cuts.1, cuts.2, ⟨by rw [hN]; have := stop.fit; omega, item.ret⟩, zfit, ?_⟩
  intro k ck kz
  exact stop.words k ck (by omega)

/-- If the actual tested interval is covered by an early item and that item's
true closing fits the short bound, then both the strict stop fit and the
paper's short-stop bound are paid by that same physical closing. -/
theorem short_stop_from_touched_item {D : Diagram} {N t c b L A Z i j bound : ℕ}
    (hN : span D = N) (head : NaturalHead D N t c b)
    (stop : TwoCapsContinuationFit.StopAt D N t c b L)
    (item : IsPositiveItem (wordX D) (wordY D) A Z) (early : A < b)
    (start : A ≤ i) (finish : j ≤ Z) (order : i < j) (short : Z+1 ≤ bound) :
    i < L ∧ j < L ∧ t+i < N ∧ t+j < N ∧
      IsCut D Z ∧ IsCut D (t+c) ∧ IsCut D (t+(L-1)) ∧ Z+1 ≤ bound ∧
      (∀ k, c < k → k ≤ Z →
        wordX D (t+k) = wordX D k ∧ wordY D (t+k) = wordY D k) := by
  have touch := tested_offset_before_stop stop item early start (by omega)
  have closure := true_item_through_stop hN head stop item early
  have ZL := closure.2.2.2.1
  have fit := stop.fit
  refine ⟨touch.2.1, by omega, touch.2.2.1, by omega, closure.2.2.1,
    closure.1, closure.2.1, short, closure.2.2.2.2⟩

/-- Matching here means each real maximal early item retains the same span on
its own true stopped continuation. It does not equate the two item spans. -/
theorem two_true_item_spans {F G P Zs : Diagram} {N t b c d a LF LG AF ZF AG ZG : ℕ}
    {f : ℕ → ZMod b → HField} (S : CapSetting F G P Zs N t c b d a f)
    (headF : NaturalHead F N t c b) (headG : NaturalHead (rotate G) N t c b)
    (stopF : TwoCapsContinuationFit.StopAt F N t c b LF)
    (stopG : TwoCapsContinuationFit.StopAt (rotate G) N t c b LG)
    (itemF : IsPositiveItem (wordX F) (wordY F) AF ZF) (earlyF : AF < b)
    (itemG : IsPositiveItem (wordX (rotate G)) (wordY (rotate G)) AG ZG) (earlyG : AG < b)
    (startF : c < AF) (startG : c < AG) :
    (∀ k ≤ ZF-AF,
      wordX F ((t+AF)+k) = wordX F (AF+k) ∧
        wordY F ((t+AF)+k) = wordY F (AF+k)) ∧
    (∀ k ≤ ZG-AG,
      wordX (rotate G) ((t+AG)+k) = wordX (rotate G) (AG+k) ∧
        wordY (rotate G) ((t+AG)+k) = wordY (rotate G) (AG+k)) ∧
    IsCut F (t+c) ∧ IsCut F (t+(LF-1)) ∧
    IsCut (rotate G) (t+c) ∧ IsCut (rotate G) (t+(LG-1)) := by
  have throughF := true_item_through_stop S.cap.pair.span_left headF stopF itemF earlyF
  have throughG := true_item_through_stop S.cap.pair.span_rightT headG stopG itemG earlyG
  refine ⟨?_, ?_, throughF.1, throughF.2.1, throughG.1, throughG.2.1⟩
  · intro k hk
    have H := throughF.2.2.2.2 (AF+k) (by omega) (by have := itemF.lt; omega)
    simpa only [Nat.add_assoc] using H
  · intro k hk
    have H := throughG.2.2.2.2 (AG+k) (by omega) (by have := itemG.lt; omega)
    simpa only [Nat.add_assoc] using H

/-- At the real cut row on the opposite heading, the actual measured profile
is `−f` and the actual far fixed entry is the opening entry on its own turn. -/
theorem opposite_cut_actual
    {F G P Zs : Diagram} {N t b c d a : ℕ} [NeZero b]
    {f : ℕ → ZMod b → HField} (S : CapSetting F G P Zs N t c b d a f)
    (r : ∀ i j, i+j+(c-a) < N → ent S.cap.pair.turn.xM i j = 0)
    (ambientRoom : 2*t+c ≤ N) {v q T : ℕ} (vb : v < b) :
    let C := (TwoCapsExteriorSecondSeed.opposite_seed S).cap.pair.turn.board (c-a)
      (TwoCapsExteriorSecondSeed.opposite_seed_reach S r)
    C.arm v (t+c) = -f v (t+c : ℕ) ∧
    C.ent ((N : ℤ)-q) ((N : ℤ)-q+T+v) =
      ((TwoCapsExteriorSecondSeed.opposite_seed S).cap.pair.turn.rot.board (c-a)
        (reach_rot (TwoCapsExteriorSecondSeed.opposite_seed_reach S r))).ent
          ((q : ℤ)-T-v) q := by
  have actual := TwoCapsOppositeExterior.exact_cut_profile
    (TwoCapsExteriorSecondSeed.opposite_seed S) (TwoCapsExteriorSecondSeed.opposite_seed_reach S r)
    ambientRoom vb
  constructor
  · simpa only [Pi.neg_apply] using actual
  · exact TwoCapsOppositeExterior.real_turned_fixed_close
      (h := (TwoCapsExteriorSecondSeed.opposite_seed S).cap.pair.turn)
      (TwoCapsExteriorSecondSeed.opposite_seed_reach S r) q T v

/-- A matched-span early-item branch on the two genuine headings. The item
closings may differ; each second-board weighted arm carries the negative
original multiplier, its derivative is negative, and its quadratic is even. -/
theorem signed_two_early_matched_span
    {F G P Zs : Diagram} {N t b c d a LF LG AF ZF AG ZG : ℕ}
    {f : ℕ → ZMod b → HField} (S : CapSetting F G P Zs N t c b d a f)
    (r : ∀ i j, i+j+(c-a) < N → ent S.cap.pair.turn.xM i j = 0)
    (headF : NaturalHead F N t c b) (headG : NaturalHead (rotate G) N t c b)
    (stopF : TwoCapsContinuationFit.StopAt F N t c b LF)
    (stopG : TwoCapsContinuationFit.StopAt (rotate G) N t c b LG)
    (itemF : IsPositiveItem (wordX F) (wordY F) AF ZF) (earlyF : AF < b)
    (itemG : IsPositiveItem (wordX (rotate G)) (wordY (rotate G)) AG ZG) (earlyG : AG < b)
    (lastF : ∀ A Z, IsPositiveItem (wordX F) (wordY F) A Z → A < b → Z ≤ ZF)
    (lastG : ∀ A Z, IsPositiveItem (wordX (rotate G)) (wordY (rotate G)) A Z → A < b → Z ≤ ZG)
    (headFfit : c < ZF+1) (wideF : b ≤ ZF+1) (shortF : ZF+1 ≤ b+c)
    (headGfit : c < ZG+1) (wideG : b ≤ ZG+1) (shortG : ZG+1 ≤ b+c)
    {x : ℤ} {I J s T v : ℕ} (dirpos : 0 < (c-a)+s) (dirfit : (c-a)+s ≤ N)
    (row : (I : ℤ) = x+s) (col : (J : ℤ) = x+T)
    (Ifit : I ≤ N) (Jfit : J ≤ N)
    (grade : v < b) (ipos : 0 < I) (window : I < t+b)
    (low : v ≤ c-a+I) (output : I+(c-a) ≤ N+v)
    (safe : ¬ (v = b-a ∧ b ∣ I)) :
    let B := S.cap.pair.turn.board (c-a) r
    let C := (TwoCapsExteriorSecondSeed.opposite_seed S).cap.pair.turn.board (c-a)
      (TwoCapsExteriorSecondSeed.opposite_seed_reach S r)
    TwoCapsContinuationFit.StopAt F N t c b (ZF+1) ∧
    TwoCapsContinuationFit.StopAt (rotate G) N t c b (ZG+1) ∧
    IsCut F ZF ∧ IsCut (rotate G) ZG ∧ ZF+1 ≤ b+c ∧ ZG+1 ≤ b+c ∧
    (∀ k, c < k → k ≤ ZF → wordX F (t+k) = wordX F k ∧ wordY F (t+k) = wordY F k) ∧
    (∀ k, c < k → k ≤ ZG →
      wordX (rotate G) (t+k) = wordX (rotate G) k ∧
        wordY (rotate G) (t+k) = wordY (rotate G) k) ∧
    B.arm v I = f v I ∧ C.arm v I = -f v I ∧
    (∀ u : ℕ,
      C.arms x T ((c-a)+s) I J u =
        -((B.arm u I+B.arm u (N-((c-a)+s)))*C.ent (x-u) J
          - (B.arm u (N-J)+B.arm u (N-((c-a)+s)))*C.ent I
            ((J : ℤ)+(((c-a)+s : ℕ) : ℤ)-(((c-a) : ℕ) : ℤ)+u)
          + B.arm u (N-J)*C.ent (((((c-a)+s : ℕ) : ℤ))-T-u) (((c-a)+s : ℕ) : ℤ)
          - B.arm u I*C.ent ((N : ℤ)-(((c-a)+s : ℕ) : ℤ))
            ((N : ℤ)-(((c-a)+s : ℕ) : ℤ)+T+u))) ∧
    C.deriv I (N-J) (N-((c-a)+s)) = -B.deriv I (N-J) (N-((c-a)+s)) ∧
    quadPart C.X I (N-J) (N-((c-a)+s)) = quadPart B.X I (N-J) (N-((c-a)+s)) ∧
    (∑ u ∈ Finset.range (N+(c-a)+1), B.arms x T ((c-a)+s) I J u) +
      (∑ u ∈ Finset.range (N+(c-a)+1), C.arms x T ((c-a)+s) I J u) =
        -2 * quadPart B.X I (N-J) (N-((c-a)+s)) := by
  let SF := TwoCapsExteriorStops.shorten_to_last_actual_item stopF itemF earlyF headFfit wideF lastF
  let SG := TwoCapsExteriorStops.shorten_to_last_actual_item stopG itemG earlyG headGfit wideG lastG
  have cutsF := true_item_through_stop S.cap.pair.span_left headF SF itemF earlyF
  have cutsG := true_item_through_stop S.cap.pair.span_rightT headG SG itemG earlyG
  have Bval := TwoCapsTranslatedContact.measured_arm f S.lists r grade ipos window
    (by omega) output safe Ifit
  have Cval := opposite_arm S r v I
  have sign := opposite_derivative S r I (N-J) (N-((c-a)+s))
  have even := opposite_quadratic S r I (N-J) (N-((c-a)+s))
  have balance := signed_ordered_balance S r (x := x) (T := T) (q := (c-a)+s)
    (I := I) (J := J) (U := N+(c-a)+1)
    (by push_cast; omega) col Ifit Jfit dirpos dirfit (by omega)
  dsimp only at balance
  refine ⟨SF, SG, cutsF.2.2.1, cutsG.2.2.1, shortF, shortG,
    cutsF.2.2.2.2, cutsG.2.2.2.2, Bval, ?_, ?_, sign, even, balance⟩
  · rw [Cval, Bval]
  · intro u
    exact opposite_linear_arms S r x T ((c-a)+s) I J u

/-- On the true opposite heading, a nonzero initial entry supplies an early
item and a strict fit inside its own stopped continuation. -/
theorem opposite_nonzero_fits_own_stop
    {F G P Zs : Diagram} {N t b c d a L i j : ℕ}
    {f : ℕ → ZMod b → HField} (S : CapSetting F G P Zs N t c b d a f)
    (head : NaturalHead (rotate G) N t c b)
    (stop : TwoCapsContinuationFit.StopAt (rotate G) N t c b L)
    (ipos : 0 < i) (early : i < b) (strict : i < j) (fit : j < N)
    (nonzero : ent (cM (TwoCapsExteriorSecondSeed.opposite_seed S).cap.pair.left
      (TwoCapsExteriorSecondSeed.opposite_seed S).cap.pair.span_left) i (N-j) ≠ 0) :
    ∃ A Z, IsPositiveItem (wordX (rotate G)) (wordY (rotate G)) A Z ∧ A < b ∧
      A ≤ i ∧ j ≤ Z ∧ i < L ∧ j < L ∧ t+i < N ∧ t+j < N ∧
      IsCut (rotate G) Z ∧ IsCut (rotate G) (t+c) ∧ IsCut (rotate G) (t+(L-1)) ∧
      (∀ k, c < k → k ≤ Z →
        wordX (rotate G) (t+k) = wordX (rotate G) k ∧
        wordY (rotate G) (t+k) = wordY (rotate G) k) := by
  obtain ⟨A, Z, a_i, j_z, item, _⟩ :=
    exists_item_of_cM_ne_zero (TwoCapsExteriorSecondSeed.opposite_seed S).cap.pair.left
      (TwoCapsExteriorSecondSeed.opposite_seed S).cap.pair.span_left
      (u := i) (v := j) (by omega) strict fit nonzero
  have earlyA : A < b := by omega
  have zL := stop.closings A Z item earlyA
  have through := true_item_through_stop S.cap.pair.span_rightT head stop item earlyA
  have stopFit := stop.fit
  exact ⟨A, Z, item, earlyA, a_i, j_z, by omega, by omega, by omega, by omega,
    through.2.2.1, through.1, through.2.1, through.2.2.2.2⟩

/-- The opening of a matched item and its true closing remain actual cuts on
both words. No inference is made between the cuts of independent items. -/
theorem matched_item_true_cuts {F G D D' : Diagram} {N A L : ℕ}
    {h : Coequal F G N} (M : Matched (D := D) (D' := D') h A L) :
    IsCut F (A-1) ∧ IsCut G (A-1) ∧ IsCut F (A+L) ∧ IsCut G (A+L) :=
  ⟨M.left.cut_left, M.right.cut_left, M.left.cut_right, M.right.cut_right⟩

/-- Each actually used weighted entry retains the individual kernel on its own
heading, and its profile multiplier is read with the true `−f` sign. -/
theorem opposite_used_weighted_entry
    {F G P Zs : Diagram} {N t b c d a u i : ℕ} {z j : ℤ} [NeZero b]
    {f : ℕ → ZMod b → HField} (S : CapSetting F G P Zs N t c b d a f)
    (r : ∀ p q, p+q+(c-a) < N → ent S.cap.pair.turn.xM p q = 0)
    (ub : u < b) (ipos : 0 < i) (window : i < t+b)
    (low : u ≤ c-a+i) (fit : i+(c-a) ≤ N+u)
    (safe : ¬ (u = b-a ∧ b ∣ i)) (row : i ≤ N) :
    let C := (TwoCapsExteriorSecondSeed.opposite_seed S).cap.pair.turn.board (c-a)
      (TwoCapsExteriorSecondSeed.opposite_seed_reach S r)
    C.arm u i * C.ent z j =
      (-f u i) * cint
        (ent (cM (isConnectedSkew_rotate S.cap.pair.right) S.cap.pair.span_rightT))
        z ((N : ℤ)-j) := by
  have signed : ((TwoCapsExteriorSecondSeed.opposite_seed S).cap.pair.turn.board (c-a)
      (TwoCapsExteriorSecondSeed.opposite_seed_reach S r)).arm u i = -f u i := by
    rw [opposite_arm S r u i]
    have original := TwoCapsTranslatedContact.measured_arm f S.lists r ub ipos window (by omega) fit safe row
    rw [original]
  dsimp only
  rw [signed, opposite_individual_kernel S r z j]

/-- Without an additional shortness witness, the exact uncovered case is a
real early item whose closing exceeds the proposed short budget. -/
theorem short_budget_or_real_obstruction {D : Diagram} {N t c b L bound : ℕ}
    (S : TwoCapsContinuationFit.StopAt D N t c b L)
    (witness : ∃ A Z, IsPositiveItem (wordX D) (wordY D) A Z ∧ A < b ∧
      c < Z+1 ∧ b ≤ Z+1) :
    (∃ A Z, IsPositiveItem (wordX D) (wordY D) A Z ∧ A < b ∧
      TwoCapsContinuationFit.StopAt D N t c b (Z+1) ∧ Z+1 ≤ bound) ∨
    ∃ A Z, IsPositiveItem (wordX D) (wordY D) A Z ∧ A < b ∧ bound < Z+1 := by
  classical
  by_cases allShort : ∀ A Z, IsPositiveItem (wordX D) (wordY D) A Z →
      A < b → Z+1 ≤ bound
  · obtain ⟨A, Z, item, early, _, selected, _⟩ :=
      TwoCapsExteriorStops.exists_last_early_stop S witness
    exact Or.inl ⟨A, Z, item, early, selected, allShort A Z item early⟩
  · push Not at allShort
    obtain ⟨A, Z, item, early, long⟩ := allShort
    exact Or.inr ⟨A, Z, item, early, by omega⟩

end SkewExistenceAyb.Placements.TwoCapsExteriorSignedEarly
