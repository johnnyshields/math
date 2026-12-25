/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Placements.TwoCapsExteriorStops

/-! # Actual opposite end seed

The second heading is the true rotation of the original physical pair, not a
swap and not an identification of their interiors. Its cap is the actual
opposite end piece `Zs`.
-/

namespace SkewExistenceAyb.Placements.TwoCapsExteriorSecondSeed

open SkewExistenceAyb SkewGluing SkewRestorationClock.Words
open SkewExistenceAyb.Induction.CapRead
open PowerSeries (coeff)

/-- The actual opposite heading has the same lag; its cap pieces are the
original `Zs` and the double turn of `P`. -/
theorem rotated_cap_data {F G P Zs : Diagram} {N t c : ℕ}
    (E : Layers.CapData F G P Zs N t c) :
    Layers.CapData (rotate F) (rotate G) Zs (rotate (rotate P)) N t c := by
  have lag : Induction.IsLag E.pair.left E.pair.right t := by
    refine ⟨by rw [E.pair.span_left]; have := E.room; omega, ?_, Ne.symm E.lag⟩
    intro i hi
    rw [Caps.uA_agree E.pair.right E.left E.capG hi,
      Caps.uA_agree E.pair.left E.left E.capF hi]
  have rotatedLag := lag.rotate E.pair.left E.pair.right E.pair.schur
  refine {
    pair := E.pair.rot
    left := E.right
    right := isConnectedSkew_rotate (isConnectedSkew_rotate E.left)
    room := E.room
    lag := Ne.symm rotatedLag.differ
    capF := E.capFs
    capG := E.capGs
    capFs := ?_
    capGs := ?_ }
  · simpa only [rotate_rotate] using E.capF
  · simpa only [rotate_rotate] using E.capG

/-- The opposite physical seed is the actual rotated ambient pair. Its
profile is the true signed turn of the seed, with all grid exclusions and
real cap pieces retained. -/
theorem rotated_seed {F G P Zs : Diagram} {N t b c d a : ℕ}
    {f : ℕ → ZMod b → HField} (S : CapSetting F G P Zs N t c b d a f) :
    CapSetting (rotate F) (rotate G) Zs (rotate (rotate P)) N t c b d a (-f) where
  cap := rotated_cap_data S.cap
  cb := S.cb
  bt := S.bt
  dvd_t := S.dvd_t
  grades := by
    intro i j hi hj low high
    change ent S.cap.pair.rot.xM i j = 0
    rw [S.cap.pair.ent_rot, S.grades i j hi hj low high, neg_zero]
  below := by
    intro i j low
    change ent S.cap.pair.rot.xM i j = 0
    rw [S.cap.pair.ent_rot, S.below i j low, neg_zero]
  lists := by
    change CapLists S.cap.pair.rot t b c d a (-f)
    exact TwoCapsTurnedGauge.capLists_rot f S.lists

/-- The two cap fragments use their own real initial strips on the two
headings; the statement stops strictly before `t`. -/
theorem separate_end_strips {F G P Zs : Diagram} {N t c : ℕ}
    (E : Layers.CapData F G P Zs N t c) :
    (∀ i < t, wordX P i = wordX F i ∧ wordY P i = wordY F i) ∧
    (∀ i < t, wordX Zs i = wordX (rotate F) i ∧ wordY Zs i = wordY (rotate F) i) := by
  constructor
  · intro i hi
    exact E.capF.agree i hi
  · intro i hi
    exact E.capFs.agree i hi

/-- The two end fragments are coequal in the actual paired orientation and
thus have common paired input through their true span. -/
theorem opposite_cap_paired_inputs {F G P Zs : Diagram} {N t c : ℕ}
    (E : Layers.CapData F G P Zs N t c) :
    ∀ k ≤ t+c, coeff k (wS E.left) =
      coeff k (wS (isConnectedSkew_rotate E.right)) := by
  intro k hk
  rw [coeff_wS, coeff_wS]
  exact paired_input E.left (isConnectedSkew_rotate E.right) (Layers.cap_input E).1.schur
    (by rw [E.capF.span_P]; exact hk)

/-- Reversing the actual rotated arrow keeps the true signed opposite profile.
It does not turn the other reading back into the original profile. -/
theorem opposite_seed {F G P Zs : Diagram} {N t b c d a : ℕ}
    {f : ℕ → ZMod b → HField} (S : CapSetting F G P Zs N t c b d a f) :
    CapSetting (rotate G) (rotate F) Zs (rotate (rotate P)) N t c b d a (-f) :=
  TwoCapsExteriorStops.swapped_seed (rotated_seed S)

/-- The opposite seed's real first-word natural head is exactly the natural
head of the original turned `G` heading. -/
theorem opposite_seed_natural_head {F G P Zs : Diagram} {N t b c d a : ℕ}
    {f : ℕ → ZMod b → HField} (S : CapSetting F G P Zs N t c b d a f)
    (head : NaturalHead (rotate G) N t c b) :
    NaturalHead (rotate G) N t c b ∧
      CapSetting (rotate G) (rotate F) Zs (rotate (rotate P)) N t c b d a (-f) :=
  ⟨head, opposite_seed S⟩

/-- The actual positive fitted other-reading outputs on the opposite seed
are the negatives of the original readings, with the real exceptional guard. -/
theorem opposite_seed_profile_overlap {F G P Zs : Diagram} {N t b c d a : ℕ}
    {f : ℕ → ZMod b → HField} (S : CapSetting F G P Zs N t c b d a f)
    {v i : ℕ} (vb : v < b) (ipos : 0 < i) (window : i < t+b)
    (low : v ≤ c-a+i) (fit : i+(c-a) ≤ N+v)
    (safe : ¬ (v = b-a ∧ b ∣ i)) (row : i ≤ N) :
    ent (opposite_seed S).cap.pair.turn.xM i (N-(i+(c-a)-v)) = -f v i ∧
      ent S.cap.pair.turn.xM i (N-(i+(c-a)-v)) = f v i := by
  have original := S.lists.lists v vb i ipos window low fit safe row
  have rotated : ent (opposite_seed S).cap.pair.turn.xM i (N-(i+(c-a)-v)) =
      -ent S.cap.pair.turn.xM i (N-(i+(c-a)-v)) := by
    change ent S.cap.pair.rot.swap.turn.xM i (N-(i+(c-a)-v)) =
      -ent S.cap.pair.turn.xM i (N-(i+(c-a)-v))
    rw [TwoCapsExteriorStops.swapped_turn_matrix S.cap.pair.rot,
      show S.cap.pair.rot.turn = S.cap.pair.turn.rot from Subsingleton.elim _ _,
      S.cap.pair.turn.ent_rot]
  exact ⟨rotated.trans (congrArg Neg.neg original), original⟩

/-- The independently rotated heading inherits the actual global reach by
skewness, rather than by equality of windows. -/
theorem opposite_seed_reach {F G P Zs : Diagram} {N t b c d a : ℕ}
    {f : ℕ → ZMod b → HField} (S : CapSetting F G P Zs N t c b d a f)
    (reach : ∀ i j, i+j+(c-a) < N → ent S.cap.pair.turn.xM i j = 0) :
    ∀ i j, i+j+(c-a) < N → ent (opposite_seed S).cap.pair.turn.xM i j = 0 := by
  intro i j low
  change ent S.cap.pair.rot.swap.turn.xM i j = 0
  rw [TwoCapsExteriorStops.swapped_turn_matrix S.cap.pair.rot,
    show S.cap.pair.rot.turn = S.cap.pair.turn.rot from Subsingleton.elim _ _,
    S.cap.pair.turn.ent_rot, reach i j low, neg_zero]

/-- The opposite seed is based on the independently rotated physical heading,
not on the short cap: its natural continuation remains on the actual span. -/
theorem opposite_seed_continuation {F G P Zs : Diagram} {N t b c d a : ℕ}
    {f : ℕ → ZMod b → HField} (S : CapSetting F G P Zs N t c b d a f)
    (head : NaturalHead (rotate G) N t c b) :
    ∃ L, TwoCapsContinuationFit.StopAt (rotate G) N t c b L ∧
      IsCut (rotate G) (t+c) ∧ IsCut (rotate G) (t+(L-1)) ∧
      ∀ A Z, IsPositiveItem (wordX (rotate G)) (wordY (rotate G)) A Z → A < b →
        Z < L ∧ ∀ k, c < k → k ≤ Z →
          wordX (rotate G) (t+k) = wordX (rotate G) k ∧
          wordY (rotate G) (t+k) = wordY (rotate G) k := by
  obtain ⟨L, stop⟩ := TwoCapsContinuationFit.exists_actual_stop head
  have hN : span (rotate G) = N := S.cap.pair.span_rightT
  have cuts := TwoCapsContinuationFit.actual_stopped_cuts hN head stop.c_lt stop.fit
    stop.original_stop stop.words
  refine ⟨L, stop, cuts.1, cuts.2, ?_⟩
  intro A Z item early
  have zfit := stop.closings A Z item early
  exact ⟨zfit, fun k ck kz => stop.words k ck (by omega)⟩

/-- If no early item exists then an actual strict entry starting in the early
strip and ending before the global terminal vanishes; no fictitious item or
terminal value is created. -/
theorem no_early_item_zero_arm {D : Diagram} {M b i j : ℕ}
    (hD : IsConnectedSkew D) (spanD : span D = M)
    (none : ∀ A Z, IsPositiveItem (wordX D) (wordY D) A Z → A < b → False)
    (ipos : 0 < i) (early : i < b) (strict : i < j) (fit : j < M) :
    ent (cM hD spanD) i (M-j) = 0 := by
  by_contra nz
  obtain ⟨A, Z, first, _, item, _⟩ :=
    exists_item_of_cM_ne_zero hD spanD (u := i) (v := j) (by omega) strict fit nz
  exact none A Z item (by omega)

/-- Both actual opposite-heading arms vanish in the no-early-item branch,
provided each is a strict, fitted physical interval on that heading. -/
theorem opposite_no_early_two_arms {F G P Zs : Diagram} {N t b c d a : ℕ}
    {f : ℕ → ZMod b → HField} (S : CapSetting F G P Zs N t c b d a f)
    (none : ∀ A Z, IsPositiveItem (wordX (rotate G)) (wordY (rotate G)) A Z →
      A < b → False)
    {i₁ j₁ i₂ j₂ : ℕ}
    (i₁pos : 0 < i₁) (i₁early : i₁ < b) (one : i₁ < j₁) (oneFit : j₁ < N)
    (i₂pos : 0 < i₂) (i₂early : i₂ < b) (two : i₂ < j₂) (twoFit : j₂ < N) :
    ent (cM (opposite_seed S).cap.pair.left (opposite_seed S).cap.pair.span_left)
        i₁ (N-j₁) = 0 ∧
    ent (cM (opposite_seed S).cap.pair.left (opposite_seed S).cap.pair.span_left)
        i₂ (N-j₂) = 0 := by
  exact ⟨no_early_item_zero_arm _ _ none i₁pos i₁early one oneFit,
    no_early_item_zero_arm _ _ none i₂pos i₂early two twoFit⟩

/-- If neither actual word on a comparison has an early positive item, its
strict early-strip difference entry is zero as well. -/
theorem no_early_difference_zero {D E : Diagram} {M b i j : ℕ}
    (h : Coequal D E M)
    (noneD : ∀ A Z, IsPositiveItem (wordX D) (wordY D) A Z → A < b → False)
    (noneE : ∀ A Z, IsPositiveItem (wordX E) (wordY E) A Z → A < b → False)
    (ipos : 0 < i) (early : i < b) (strict : i < j) (fit : j < M) :
    ent h.xM i (M-j) = 0 := by
  rw [h.ent_xM, no_early_item_zero_arm h.right h.span_right noneE ipos early strict fit,
    no_early_item_zero_arm h.left h.span_left noneD ipos early strict fit, sub_self]

/-- One genuine interior opposite-heading placement: its own natural head
supplies the real stopped continuation, its negative profile and reach are
derived from the original seed, and both strict early-strip moving entries
vanish if the actual opposite heading has no early item. -/
theorem opposite_interior_no_early
    {F G P Zs : Diagram} {N t b c d a : ℕ} [NeZero b]
    {f : ℕ → ZMod b → HField} (S : CapSetting F G P Zs N t c b d a f)
    (head : NaturalHead (rotate G) N t c b)
    (reach : ∀ i j, i+j+(c-a) < N → ent S.cap.pair.turn.xM i j = 0)
    (ambientRoom : 2*t+c ≤ N)
    (none : ∀ A Z, IsPositiveItem (wordX (rotate G)) (wordY (rotate G)) A Z →
      A < b → False)
    {x i J s T v : ℕ} (xpos : 0 < x) (firstpos : v < x)
    (earlyFirst : x < b) (earlySecond : x+s < b)
    (row : i = x+s) (input : J = x+T)
    (strictFirst : x-v < J) (strictSecond : i < J+s+v)
    (fitFirst : J < N) (fitSecond : J+s+v < N)
    (dirpos : 0 < (c-a)+s) (dir : (c-a)+s ≤ b) :
    let B := (opposite_seed S).cap.pair.turn.board (c-a) (opposite_seed_reach S reach)
    ∃ L, TwoCapsContinuationFit.StopAt (rotate G) N t c b L ∧
      IsCut (rotate G) (t+c) ∧ IsCut (rotate G) (t+(L-1)) ∧
      (∀ A Z, IsPositiveItem (wordX (rotate G)) (wordY (rotate G)) A Z → A < b →
        Z < L ∧ ∀ k, c < k → k ≤ Z →
          wordX (rotate G) (t+k) = wordX (rotate G) k ∧
          wordY (rotate G) (t+k) = wordY (rotate G) k) ∧
      B.ent (((x : ℤ)-v)) J = 0 ∧ B.ent i ((J : ℤ)+s+v) = 0 ∧
      B.deriv i (N-J) (N-((c-a)+s)) =
        (∑ u ∈ Finset.range (N+(c-a)+1), B.arms x T ((c-a)+s) i J u) +
          quadPart B.X i (N-J) (N-((c-a)+s)) := by
  obtain ⟨L, stop, cutAfter, cutStop, through⟩ := opposite_seed_continuation S head
  have zeros := opposite_no_early_two_arms S none (i₁ := x-v) (j₁ := J) (i₂ := i) (j₂ := J+s+v)
    (by omega) (by omega) strictFirst fitFirst (by omega) (by omega) strictSecond fitSecond
  let B := (opposite_seed S).cap.pair.turn.board (c-a) (opposite_seed_reach S reach)
  have one := TwoCapsTranslatedContact.board_entry_actual (opposite_seed S).cap.pair.turn
    (opposite_seed_reach S reach) (i := x-v) (j := J) (by omega)
  have two := TwoCapsTranslatedContact.board_entry_actual (opposite_seed S).cap.pair.turn
    (opposite_seed_reach S reach) (i := i) (j := J+s+v) (by omega)
  have one' : B.ent ((x : ℤ)-v) J = 0 := by
    have cast : (x : ℤ)-v = ((x-v : ℕ) : ℤ) := by omega
    change B.ent (((x : ℤ)-v)) J = 0
    rw [cast]
    exact one.trans zeros.1
  have two' : B.ent i ((J : ℤ)+s+v) = 0 := by
    have cast : (J : ℤ)+s+v = ((J+s+v : ℕ) : ℤ) := by push_cast; ring
    rw [cast]
    exact two.trans zeros.2
  have bpos : 0 < b := Nat.pos_of_ne_zero (NeZero.ne b)
  have room := S.lists.room
  have ordered := B.ordered_arms (x := x) (T := T) (t := (c-a)+s) (I := i) (J := J)
    (U := N+(c-a)+1)
    (by change (i : ℤ) = (x : ℤ)+(((c-a)+s : ℕ) : ℤ)-(((c-a) : ℕ) : ℤ)
        push_cast
        omega)
    (by omega)
    (by change i ≤ N; omega) (by change J ≤ N; omega)
    dirpos (by change (c-a)+s ≤ N; omega)
    (by change (c-a)+N < N+(c-a)+1; omega)
  refine ⟨L, stop, cutAfter, cutStop, through, one', two', ?_⟩
  change B.deriv i (N-J) (N-((c-a)+s)) =
    (∑ u ∈ Finset.range (N+(c-a)+1), B.arms x T ((c-a)+s) i J u) +
      quadPart B.X i (N-J) (N-((c-a)+s))
  change B.deriv i (N-J) (N-((c-a)+s)) =
    (∑ u ∈ Finset.range (N+(c-a)+1), B.arms x T ((c-a)+s) i J u) +
      quadPart B.X i (N-J) (N-((c-a)+s)) at ordered
  exact ordered

/-- A complete negative-grade opposite-heading ordered test in the genuine
no-early-item branch. Both strict moving entries vanish on the actual turned
word, the differentiated entry and quadratic block vanish by reach, and both
fixed arms clip. -/
theorem opposite_no_early_high_test
    {F G P Zs : Diagram} {N t b c d a : ℕ} [NeZero b]
    {f : ℕ → ZMod b → HField} (S : CapSetting F G P Zs N t c b d a f)
    (head : NaturalHead (rotate G) N t c b)
    (reach : ∀ i j, i+j+(c-a) < N → ent S.cap.pair.turn.xM i j = 0)
    (ambientRoom : 2*t+c ≤ N)
    (none : ∀ A Z, IsPositiveItem (wordX (rotate G)) (wordY (rotate G)) A Z →
      A < b → False)
    {x i J s T v : ℕ} (xpos : 0 < x) (firstpos : v < x)
    (earlyFirst : x < b) (earlySecond : x+s < b)
    (row : i = x+s) (input : J = x+T)
    (strictFirst : x-v < J) (strictSecond : i < J+s+v)
    (fitFirst : J < N) (fitSecond : J+s+v < N)
    (dirpos : 0 < (c-a)+s) (dir : (c-a)+s ≤ b) (negative : (c-a)+s < T) :
    let B := (opposite_seed S).cap.pair.turn.board (c-a) (opposite_seed_reach S reach)
    ∃ L, TwoCapsContinuationFit.StopAt (rotate G) N t c b L ∧
      IsCut (rotate G) (t+c) ∧ IsCut (rotate G) (t+(L-1)) ∧
      B.ent (((x : ℤ)-v)) J = 0 ∧ B.ent i ((J : ℤ)+s+v) = 0 ∧
      B.deriv i (N-J) (N-((c-a)+s)) = 0 ∧
      quadPart B.X i (N-J) (N-((c-a)+s)) = 0 ∧
      (∀ u : ℕ, B.ent ((((c-a)+s : ℕ) : ℤ)-T-u) ((c-a)+s : ℕ) = 0 ∧
        B.ent ((N : ℤ)-(((c-a)+s : ℕ) : ℤ))
          ((N : ℤ)-(((c-a)+s : ℕ) : ℤ)+T+u) = 0) ∧
      (∑ u ∈ Finset.range (N+(c-a)+1), B.arms x T ((c-a)+s) i J u) = 0 := by
  obtain ⟨L, stop, cutAfter, cutStop, _, one, two, equation⟩ :=
    opposite_interior_no_early S head reach ambientRoom none xpos firstpos earlyFirst earlySecond
      row input strictFirst strictSecond fitFirst fitSecond dirpos dir
  let B := (opposite_seed S).cap.pair.turn.board (c-a) (opposite_seed_reach S reach)
  have room := S.lists.room
  have entry : ent (opposite_seed S).cap.pair.turn.xM i (N-J) = 0 :=
    opposite_seed_reach S reach i (N-J) (by omega)
  have deriv : B.deriv i (N-J) (N-((c-a)+s)) = 0 :=
    Coequal.board_deriv_zero _ _ entry
  have quad : quadPart B.X i (N-J) (N-((c-a)+s)) = 0 := by
    apply B.quadPart_eq_zero
    change i+(N-J)+(N-((c-a)+s))+2*(c-a) < 2*N
    omega
  have sumZero :
      (∑ u ∈ Finset.range (N+(c-a)+1), B.arms x T ((c-a)+s) i J u) = 0 := by
    change B.deriv i (N-J) (N-((c-a)+s)) =
      (∑ u ∈ Finset.range (N+(c-a)+1), B.arms x T ((c-a)+s) i J u) +
        quadPart B.X i (N-J) (N-((c-a)+s)) at equation
    rw [deriv, quad, add_zero] at equation
    exact equation.symm
  have fixed : ∀ u : ℕ, B.ent ((((c-a)+s : ℕ) : ℤ)-T-u) ((c-a)+s : ℕ) = 0 ∧
      B.ent ((N : ℤ)-(((c-a)+s : ℕ) : ℤ))
        ((N : ℤ)-(((c-a)+s : ℕ) : ℤ)+T+u) = 0 := by
    intro u
    have H := TwoCapsFixedArms.fixed_arms_clip B negative u
    exact H
  exact ⟨L, stop, cutAfter, cutStop, one, two, deriv, quad, fixed, sumZero⟩

/-- A concrete fitted negative-grade interior test, with a genuine second
opposite-heading seed and its real stopped cuts. Both moving intervals have
positive starts and the retained row is strictly below `b`. -/
theorem named_opposite_interior_no_early
    {F G P Zs : Diagram} {N t b c d a : ℕ} [NeZero b]
    {f : ℕ → ZMod b → HField} (S : CapSetting F G P Zs N t c b d a f)
    (head : NaturalHead (rotate G) N t c b)
    (reach : ∀ i j, i+j+(c-a) < N → ent S.cap.pair.turn.xM i j = 0)
    (ambientRoom : 2*t+c ≤ N)
    (none : ∀ A Z, IsPositiveItem (wordX (rotate G)) (wordY (rotate G)) A Z →
      A < b → False)
    (room : 2*((c-a)+2) < b) :
    let B := (opposite_seed S).cap.pair.turn.board (c-a) (opposite_seed_reach S reach)
    let q := (c-a)+1
    let J := q+3
    ∃ L, TwoCapsContinuationFit.StopAt (rotate G) N t c b L ∧
      IsCut (rotate G) (t+c) ∧ IsCut (rotate G) (t+(L-1)) ∧
      B.ent 1 J = 0 ∧ B.ent 3 (J+2 : ℕ) = 0 ∧
      B.deriv 3 (N-J) (N-q) = 0 ∧ quadPart B.X 3 (N-J) (N-q) = 0 ∧
      (∀ u : ℕ, B.ent ((q : ℤ)-(q+1)-u) q = 0 ∧
        B.ent ((N : ℤ)-q) ((N : ℤ)-q+(q+1)+u) = 0) ∧
      (∑ u ∈ Finset.range (N+(c-a)+1), B.arms 2 (q+1) q 3 J u) = 0 := by
  let q := (c-a)+1
  let J := q+3
  have qpos : 0 < q := by dsimp [q]; omega
  have qle : q ≤ b := by dsimp [q]; omega
  have nRoom := S.lists.room
  have fit : J+2 < N := by
    dsimp [J, q]
    omega
  have result := opposite_no_early_high_test S head reach ambientRoom none
    (x := 2) (i := 3) (J := J) (s := 1) (T := q+1) (v := 1)
    (by omega) (by omega) (by omega) (by omega) (by omega)
    (by dsimp [J]; omega) (by dsimp [J]; omega) (by dsimp [J, q]; omega)
    (by dsimp [J, q]; omega) fit qpos qle (by dsimp [q]; omega)
  dsimp only [q, J] at result ⊢
  norm_num [Nat.cast_add, add_assoc] at result ⊢
  exact result

end SkewExistenceAyb.Placements.TwoCapsExteriorSecondSeed
