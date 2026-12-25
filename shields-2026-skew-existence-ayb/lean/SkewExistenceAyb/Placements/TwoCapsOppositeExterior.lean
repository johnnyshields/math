/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Placements.TwoCapsContactProfiles

/-! # The opposite exterior placement

This is the paper's actual ambient placement `I ≥ t+c, J ≤ t`. Integer `x`
is retained: negative starts are not coerced to an apparent positive row.
-/

namespace SkewExistenceAyb.Placements.TwoCapsOppositeExterior

open SkewExistenceAyb SkewGluing SkewRestorationClock.Words
open SkewExistenceAyb.Induction.CapRead
open PowerSeries (coeff)

/-- The precise last-strip and shifted-output inequalities of the paper.
The limiting direction `s=b` is used only at positive reach. -/
theorem exterior_geometry {t b c η s T I J v : ℕ} {x : ℤ}
    (room : 2*b ≤ t) (dir : η+s ≤ b) (edge : s = b → 0 < T)
    (row : (I : ℤ) = x+s) (col : (J : ℤ) = x+T)
    (after : t+c ≤ I) (before : J ≤ t) (grade : v < b) :
    I < t+b ∧ t-b+c < J ∧ 0 < J ∧
      J-(η)+v < t+b ∧ s+v < 2*b ∧ s+v < t+1 := by
  by_cases sb : s = b
  · have Tp := edge sb
    omega
  · omega

/-- At the exact after-cut row the grade-v multiplier is read on the true
ambient row, including the exceptional grade: `t+c` is not on the b-grid.
No closing-column value is transported. -/
theorem exact_cut_profile {F G P Zs : Diagram} {N t b c d a : ℕ} [NeZero b]
    {f : ℕ → ZMod b → HField} (S : CapSetting F G P Zs N t c b d a f)
    (ambientHr : ∀ i j, i+j+(c-a) < N → ent S.cap.pair.turn.xM i j = 0)
    (ambientRoom : 2*t+c ≤ N) {v : ℕ} (vb : v < b) :
    (S.cap.pair.turn.board (c-a) ambientHr).arm v (t+c) = f v (t+c : ℕ) := by
  have cpos : 0 < c := by have := S.lists.pos; have := S.lists.le; omega
  have cnot : ¬ b ∣ c := by
    intro div
    have := Nat.le_of_dvd cpos div
    have := S.cb
    omega
  have safe : ¬ (v = b-a ∧ b ∣ t+c) := by
    rintro ⟨_, div⟩
    exact cnot ((Nat.dvd_add_right S.dvd_t).mp div)
  have room := S.lists.room
  have short := S.cb
  exact TwoCapsTranslatedContact.measured_arm f S.lists ambientHr (i := t+c)
    vb (by omega) (by have := S.cb; omega) (by omega) (by omega) safe (by omega)

/-- At `J=t`, the old first moving interval really crosses the before-cut
unless its total displacement `T+v` is zero. Negative starts are clipped. -/
theorem old_first_arm_at_cut {F G : Diagram} {N t b c η : ℕ}
    {h : Coequal F G N} (H : NaturalHead F N t c b)
    (hr : ∀ i j, i+j+η < N → ent h.xM i j = 0)
    {x : ℤ} {T v : ℕ} (tpos : 0 < t) (atCut : (t : ℤ) = x+T)
    (strict : 0 < T+v) :
    (h.board η hr).ent (x-v) t = 0 := by
  obtain ⟨L, _, _, fit, _, _, _⟩ := H.continuation
  have cut : IsCut F (t-1) := ⟨by rw [h.span_left]; omega, H.cut_before⟩
  exact TwoCapsEndTests.clipped_crossing hr tpos cut (by omega) (by omega)

/-- Only shifted outputs with genuinely negative grade are removed from an
older board; no unproved blanket absence of older terms is assumed. -/
theorem older_negative_shifted_outputs (Old : Board HField)
    {I J η s v u : ℕ} (oldReach : Old.e = η) :
    (I+η < u → Old.arm u I = 0) ∧
    (J-η+v+η < u → Old.arm u (J-η+v) = 0) ∧
    (s+v+η < u → Old.arm u (s+v) = 0) := by
  subst η
  exact ⟨fun h => Old.arm_eq_zero (by omega), fun h => Old.arm_eq_zero (by omega),
    fun h => Old.arm_eq_zero (by omega)⟩

/-- The older board is inspected only at the three physically bounded shifted
outputs. Its arm is removed at each output only if its own grade is negative. -/
theorem exterior_older_localized (Old : Board HField)
    {t b c η s T I J v u : ℕ} {x : ℤ}
    (oldReach : Old.e = η) (room : 2*b ≤ t) (dir : η+s ≤ b)
    (edge : s = b → 0 < T)
    (row : (I : ℤ) = x+s) (col : (J : ℤ) = x+T)
    (after : t+c ≤ I) (before : J ≤ t) (grade : v < b) :
    I < t+b ∧ J-η+v < t+b ∧ s+v ≤ t ∧
    (I+η < u → Old.arm u I = 0) ∧
    (J-η+v+η < u → Old.arm u (J-η+v) = 0) ∧
    (s+v+η < u → Old.arm u (s+v) = 0) := by
  have geo := exterior_geometry room dir edge row col after before grade
  have zeros := older_negative_shifted_outputs Old (I := I) (J := J) (s := s) (v := v) (u := u) oldReach
  exact ⟨geo.1, geo.2.2.2.1, by omega, zeros.1, zeros.2.1, zeros.2.2⟩

/-- The three used exterior multipliers are read only at their actual
positive fitted rows. At the shared-zero case `s+v=0` no profile is assigned;
that contact remains a coupled calculation. -/
theorem exterior_used_profiles
    {F G P Zs : Diagram} {N t b c d a : ℕ} [NeZero b]
    {f : ℕ → ZMod b → HField} (S : CapSetting F G P Zs N t c b d a f)
    (ambientHr : ∀ i j, i+j+(c-a) < N → ent S.cap.pair.turn.xM i j = 0)
    (ambientRoom : 2*t+c ≤ N) {x : ℤ} {I J s T v : ℕ}
    (dir : (c-a)+s ≤ b) (edge : s = b → 0 < T)
    (row : (I : ℤ) = x+s) (col : (J : ℤ) = x+T)
    (after : t+c ≤ I) (before : J ≤ t) (vb : v < b)
    (safeI : ¬ (v = b-a ∧ b ∣ I))
    (safeJ : ¬ (v = b-a ∧ b ∣ J-(c-a)+v))
    (safeQ : 0 < s+v → ¬ (v = b-a ∧ b ∣ s+v)) :
    let B := S.cap.pair.turn.board (c-a) ambientHr
    B.arm v I = f v I ∧
    B.arm v (N-J) = -f v (J-(c-a)+v : ℕ) ∧
    (0 < s+v → B.arm v (N-((c-a)+s)) = -f v (s+v : ℕ)) := by
  have room := S.lists.room
  have short := S.cb
  have geo := exterior_geometry room dir edge row col after before vb
  have jgt : c-a < J := by omega
  have qfit : (c-a)+s ≤ N := by omega
  have jfit : J ≤ N := by omega
  have valI := TwoCapsTranslatedContact.measured_arm f S.lists ambientHr (i := I)
    vb (by omega) (by omega) (by omega) (by omega) safeI (by omega)
  have valJ := TwoCapsTranslatedContact.measured_arm f S.lists ambientHr
    (i := J-(c-a)+v) vb (by omega) (by omega) (by omega) (by omega) safeJ (by omega)
  have skewJ := (S.cap.pair.turn.board (c-a) ambientHr).arm_skew
    (u := v) (i := N-J) (j := J-(c-a)+v)
    (by change (N-J)+(J-(c-a)+v)+(c-a)=N+v; omega)
  refine ⟨valI, ?_, ?_⟩
  · rw [skewJ, valJ]
  · intro qpos
    have valQ := TwoCapsTranslatedContact.measured_arm f S.lists ambientHr
      (i := s+v) vb qpos (by omega) (by omega) (by omega) (safeQ qpos) (by omega)
    have skewQ := (S.cap.pair.turn.board (c-a) ambientHr).arm_skew
      (u := v) (i := N-((c-a)+s)) (j := s+v)
      (by change (N-((c-a)+s))+(s+v)+(c-a)=N+v; omega)
    rw [skewQ, valQ]

/-- The far fixed arm is the opening arm on the real turned board, with
integer clipping preserved. This is a transpose identity, not a periodicity
assertion or an identification of different closing columns. -/
theorem real_turned_fixed_close {F G : Diagram} {N η : ℕ}
    {h : Coequal F G N}
    (hr : ∀ i j, i+j+η < N → ent h.xM i j = 0) (q T v : ℕ) :
    (h.board η hr).ent ((N : ℤ)-q) ((N : ℤ)-q+T+v) =
      (h.rot.board η (reach_rot hr)).ent ((q : ℤ)-T-v) q := by
  rw [ent_board_rot (h := h) (hreach := hr)]
  congr 1
  ring

/-- At the shared zero `s=v=0`, retain the real board values and complete the
two moving entries together. The potentially unmeasured direction multiplier
cancels algebraically; no profile is assigned at a zero output. -/
theorem shared_zero_linear (B : Board HField) {x : ℤ} {I J T : ℕ}
    (row : (I : ℤ) = x) :
    B.arms x T B.e I J 0 =
      (B.arm 0 I - B.arm 0 (B.l-J)) * B.ent I J +
      B.arm 0 (B.l-J) * B.ent ((B.e : ℤ)-T) B.e -
      B.arm 0 I * B.ent ((B.l : ℤ)-B.e) ((B.l : ℤ)-B.e+T) := by
  rw [← row]
  unfold Board.arms
  simp only [Nat.cast_zero, sub_zero, add_zero]
  ring_nf

/-- The actual opposite-exterior ambient equation, with the true before-cut,
after-cut and next stop. At `I=t+c` the multiplier is read at that actual
row; only strictly later rows use the continuation word correspondence. -/
theorem actual_opposite_exterior
    {F G P Zs : Diagram} {N t b c d a : ℕ} [NeZero b]
    {f : ℕ → ZMod b → HField} (S : CapSetting F G P Zs N t c b d a f)
    (head : NaturalHead F N t c b)
    (ambientHr : ∀ i j, i+j+(c-a) < N → ent S.cap.pair.turn.xM i j = 0)
    (ambientRoom : 2*t+c ≤ N) {x : ℤ} {I J s T : ℕ}
    (dirpos : 0 < (c-a)+s) (dir : (c-a)+s ≤ b)
    (edge : s = b → 0 < T)
    (row : (I : ℤ) = x+s) (col : (J : ℤ) = x+T)
    (after : t+c ≤ I) (before : J ≤ t) :
    ∃ L, c < L ∧ b ≤ L ∧ t+L ≤ N ∧
      IsCut F (t-1) ∧ IsCut F (t+c) ∧ IsCut F (t+(L-1)) ∧
      I < t+b ∧ t-b+c < J ∧ 0 < J ∧ c-a < J ∧ I ≤ N ∧ J ≤ N ∧
      (∀ v < b, J-(c-a)+v < t+b ∧ s+v < 2*b ∧ s+v ≤ t) ∧
      (t+c < I → wordX F I = wordX F (I-t) ∧ wordY F I = wordY F (I-t)) ∧
      (I = t+c → ∀ v < b,
        (S.cap.pair.turn.board (c-a) ambientHr).arm v I = f v (t+c : ℕ)) ∧
      (∀ A Z, IsPositiveItem (wordX F) (wordY F) A Z → A < b →
        Z < L ∧ ∀ k, c < k → k ≤ Z →
          wordX F (t+k) = wordX F k ∧ wordY F (t+k) = wordY F k) ∧
      (∀ k < b, coeff k (wS S.cap.left) = coeff k (wS S.cap.pair.left) ∧
        coeff k (wS S.cap.left)⁻¹ = coeff k (wS S.cap.pair.left)⁻¹) ∧
      (∀ v, J = t → 0 < T+v → (S.cap.pair.turn.board (c-a) ambientHr).ent (x-v) J = 0) ∧
      (∀ v : ℕ, (S.cap.pair.turn.board (c-a) ambientHr).ent
          ((N : ℤ)-(((c-a)+s : ℕ) : ℤ)) ((N : ℤ)-(((c-a)+s : ℕ) : ℤ)+T+v) =
        (S.cap.pair.turn.rot.board (c-a) (reach_rot ambientHr)).ent
          (((((c-a)+s : ℕ) : ℤ))-T-v) ((c-a)+s : ℕ)) ∧
      (S.cap.pair.turn.board (c-a) ambientHr).deriv I (N-J) (N-((c-a)+s)) =
        (∑ v ∈ Finset.range (N+(c-a)+1),
          (S.cap.pair.turn.board (c-a) ambientHr).arms x T ((c-a)+s) I J v) +
        quadPart (S.cap.pair.turn.board (c-a) ambientHr).X I (N-J) (N-((c-a)+s)) := by
  have bpos : 0 < b := Nat.pos_of_ne_zero (NeZero.ne b)
  have room := S.lists.room
  obtain ⟨L, cL, bL, LN, stop, words, closings⟩ := head.continuation
  have geo := exterior_geometry (η := c-a) (v := 0) room dir edge row col after before (by omega)
  have cuts := TwoCapsContinuationFit.actual_stopped_cuts S.cap.pair.span_left head cL LN stop words
  have beforeCut : IsCut F (t-1) := ⟨by rw [S.cap.pair.span_left]; omega, head.cut_before⟩
  have Ifit : I ≤ N := by omega
  have Jfit : J ≤ N := by omega
  have qfit : (c-a)+s ≤ N := by omega
  have ordered := (S.cap.pair.turn.board (c-a) ambientHr).ordered_arms
    (x := x) (T := T) (t := (c-a)+s) (I := I) (J := J) (U := N+(c-a)+1)
    (by change (I : ℤ) = x+(((c-a)+s : ℕ) : ℤ)-(((c-a) : ℕ) : ℤ)
        push_cast
        omega)
    col (by change I ≤ N; exact Ifit) (by change J ≤ N; exact Jfit)
    dirpos (by change (c-a)+s ≤ N; exact qfit)
    (by change (c-a)+N < N+(c-a)+1; omega)
  refine ⟨L, cL, bL, LN, beforeCut, cuts.1, cuts.2, geo.1, geo.2.1, geo.2.2.1,
    by omega, Ifit, Jfit, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro v vb
    have g := exterior_geometry (η := c-a) (v := v) room dir edge row col after before vb
    exact ⟨g.2.2.2.1, g.2.2.2.2.1, by omega⟩
  · intro strict
    have W := words (I-t) (by omega) (by omega)
    simpa only [show t+(I-t) = I by omega] using W
  · intro atCut v vb
    subst I
    exact exact_cut_profile S ambientHr ambientRoom vb
  · intro A Z item early
    have ZL := closings A Z item early
    exact ⟨ZL, fun k ck kz => words k ck (by omega)⟩
  · intro k kb
    exact ⟨TwoCapsContactProfiles.inherited_low_weights S k kb,
      TwoCapsContactProfiles.inherited_inverse_low_weights S k kb⟩
  · intro v atCut strict
    subst J
    exact old_first_arm_at_cut head ambientHr (by omega) col strict
  · intro v
    exact real_turned_fixed_close (h := S.cap.pair.turn) ambientHr ((c-a)+s) T v
  · simpa only [Coequal.board] using ordered

end SkewExistenceAyb.Placements.TwoCapsOppositeExterior
