/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Placements.TwoCapsExteriorQuadratic

/-! # Low units and the true exterior cut

The common unit is obtained from coequal actual cap pieces and each seed's
compensator. At `J=t` the used profile is a real skew fixed point; it vanishes
without borrowing a last column or assuming a letter cutoff.
-/

namespace SkewExistenceAyb.Placements.TwoCapsExteriorLowUnits

open SkewExistenceAyb SkewGluing SkewRestorationClock.Words
open SkewExistenceAyb.Induction.CapRead
open PowerSeries (coeff)

/-- The original end data produce two actual named cap pieces with the paired
orientation and the real end masks. This does not by itself produce a second
ambient `CapSetting`. -/
theorem actual_opposite_end_caps {F G : Diagram} {N t c b : ℕ}
    (E : Caps.EndData F G N t c) (cb : c < b) (bt : b ≤ t)
    (transverse : ∀ j, 0 < j → j < b →
      ent E.pair.xM t (N-(t+c)+j) = 0) :
    ∃ (P Zs : Diagram) (D : Layers.CapData F G P Zs N t c),
      Coequal P (rotate Zs) (t+c) ∧
      (∀ j < b, uA (isConnectedSkew_rotate D.right) j = uA D.left j) ∧
      Caps.labels P t c = Caps.labels F (N-c) c ∧
      Caps.labels (rotate Zs) 0 c = Caps.labels F 0 c := by
  obtain ⟨P, Zs, D, units, finalMask, initialMask, _, _⟩ :=
    Caps.end_pieces E cb bt transverse
  exact ⟨P, Zs, D, (Layers.cap_input D).1, units, finalMask, initialMask⟩

/-- Coequal real cap pieces have identical paired low inputs. -/
theorem cap_units_from_coequal
    {F₁ G₁ P₁ Z₁ F₂ G₂ P₂ Z₂ : Diagram}
    {N₁ N₂ t b c d a : ℕ} [NeZero b] {f : ℕ → ZMod b → HField}
    (S₁ : CapSetting F₁ G₁ P₁ Z₁ N₁ t c b d a f)
    (S₂ : CapSetting F₂ G₂ P₂ Z₂ N₂ t c b d a f)
    (matchedCaps : Coequal P₁ P₂ (t+c)) :
    ∀ k < b, coeff k (wS S₁.cap.left) = coeff k (wS S₂.cap.left) := by
  intro k hk
  rw [coeff_wS, coeff_wS]
  exact paired_input S₁.cap.left S₂.cap.left matchedCaps.schur (by
    rw [S₁.cap.capF.span_P]
    have := S₁.lists.room
    omega)

/-- The matched-cap identity passes through both actual compensators to the
ambient inverse paired inputs. -/
theorem ambient_inverse_units_from_matched_caps
    {F₁ G₁ P₁ Z₁ F₂ G₂ P₂ Z₂ : Diagram}
    {N₁ N₂ t b c d a : ℕ} [NeZero b] {f : ℕ → ZMod b → HField}
    (S₁ : CapSetting F₁ G₁ P₁ Z₁ N₁ t c b d a f)
    (S₂ : CapSetting F₂ G₂ P₂ Z₂ N₂ t c b d a f)
    (matchedCaps : Coequal P₁ P₂ (t+c)) :
    ∀ k < b, coeff k (wS S₁.cap.pair.turn.left)⁻¹ =
      coeff k (wS S₂.cap.pair.turn.left)⁻¹ :=
  TwoCapsExteriorQuadratic.two_seed_inverse_units_of_cap_units S₁ S₂
    (cap_units_from_coequal S₁ S₂ matchedCaps)

/-- When the second physical seed's cap is the actual opposite end piece,
`lem:cap-input` supplies the coequal cap relation; no independent unit
matching hypothesis is required. -/
theorem opposite_end_ambient_units
    {F₁ G₁ P Zs F₂ G₂ Z₂ : Diagram}
    {N₁ N₂ t b c d a : ℕ} [NeZero b] {f : ℕ → ZMod b → HField}
    (S₁ : CapSetting F₁ G₁ P Zs N₁ t c b d a f)
    (S₂ : CapSetting F₂ G₂ (rotate Zs) Z₂ N₂ t c b d a f) :
    ∀ k < b, coeff k (wS S₁.cap.pair.turn.left)⁻¹ =
      coeff k (wS S₂.cap.pair.turn.left)⁻¹ :=
  ambient_inverse_units_from_matched_caps S₁ S₂ (Layers.cap_input S₁.cap).1

/-- In the other reading, the actual opposite cap `Zs` is coequal with `P`
by the turned cap-pair identity. -/
theorem opposite_other_reading_units
    {F₁ G₁ P Zs F₂ G₂ Z₂ : Diagram}
    {N₁ N₂ t b c d a : ℕ} [NeZero b] {f : ℕ → ZMod b → HField}
    (S₁ : CapSetting F₁ G₁ P Zs N₁ t c b d a f)
    (S₂ : CapSetting F₂ G₂ Zs Z₂ N₂ t c b d a f) :
    ∀ k < b, coeff k (wS S₁.cap.pair.turn.left)⁻¹ =
      coeff k (wS S₂.cap.pair.turn.left)⁻¹ :=
  ambient_inverse_units_from_matched_caps S₁ S₂ (capPair S₁.cap)

/-- At grade `η+c`, the profile at the true head phase `c` is a skew fixed
point and therefore zero. -/
theorem cut_phase_fixed_zero {F G P Zs : Diagram} {N t b c d a : ℕ} [NeZero b]
    {f : ℕ → ZMod b → HField} (S : CapSetting F G P Zs N t c b d a f)
    {w : ℕ} (wb : w < b) (grade : w = (c-a)+c) : f w (c : ZMod b) = 0 := by
  have ac := S.lists.le
  have H := S.lists.reflect w wb (c : ZMod b)
  have phase : ((a : ZMod b)+(w : ZMod b)-(c : ZMod b)) = c := by
    rw [grade, Nat.cast_add, Nat.cast_sub ac]
    ring
  rw [phase] at H
  have twice : (2 : HField) * f w (c : ZMod b) = 0 := by linear_combination H
  exact (mul_eq_zero.mp twice).resolve_left two_ne_zero

/-- At the actual exterior input `J=t`, the differentiated entry and its
ordered derivative are both zero. This pays every letter cutoff at once. -/
theorem cut_input_derivative_zero
    {F G P Zs : Diagram} {N t b c d a : ℕ} [NeZero b]
    {f : ℕ → ZMod b → HField} (S : CapSetting F G P Zs N t c b d a f)
    (r : ∀ i j, i+j+(c-a) < N → ent S.cap.pair.turn.xM i j = 0)
    (ambientRoom : 2*t+c ≤ N) {x : ℤ} {s T : ℕ}
    (dir : (c-a)+s ≤ b) (fullDirection : (c-a)+s = b → 0 < T)
    (row : ((t+c : ℕ) : ℤ) = x+s) (col : (t : ℤ) = x+T) :
    let w := ((c-a)+s)-T
    ent S.cap.pair.turn.xM (t+c) (N-t) = 0 ∧
      (∀ n : ℕ, dh n.toPNat' (f w (t+c : ℕ)) = 0) ∧
    (S.cap.pair.turn.board (c-a) r).deriv (t+c) (N-t) (N-((c-a)+s)) = 0 := by
  have ac := S.lists.le
  have apos := S.lists.pos
  have room := S.lists.room
  have Tq : T < (c-a)+s := by omega
  have wb : ((c-a)+s)-T < b := by
    by_cases full : (c-a)+s = b
    · have := fullDirection full
      omega
    · omega
  have grade : ((c-a)+s)-T = (c-a)+c := by omega
  have blank := cut_phase_fixed_zero S wb grade
  have tzero : (t : ZMod b) = 0 := (ZMod.natCast_eq_zero_iff t b).mpr S.dvd_t
  have fzero : f (((c-a)+s)-T) (t+c : ℕ) = 0 := by
    rw [Nat.cast_add, tzero, zero_add]
    exact blank
  have measured := TwoCapsOppositeExterior.exact_cut_profile S r ambientRoom wb
  rw [fzero] at measured
  have val : (S.cap.pair.turn.board (c-a) r).arm (((c-a)+s)-T) (t+c) =
      ent S.cap.pair.turn.xM (t+c) (N-t) := by
    change armF (ent S.cap.pair.turn.xM) N (c-a) (((c-a)+s)-T) (t+c) = _
    rw [armF, ite_eq_left (by omega)]
    congr 1
    omega
  rw [val] at measured
  refine ⟨measured, ?_, Coequal.board_deriv_zero _ _ measured⟩
  intro n
  rw [fzero, dh_zero]

/-- For `J≤t`, the derivative profile is the negative of the real
zero-input entry at the first fitted positive row `t+c-J`. This is an actual
heat-axis entry, not a prescribed value of zero. -/
theorem cut_profile_actual_zero_input
    {F G P Zs : Diagram} {N t b c d a : ℕ} [NeZero b]
    {f : ℕ → ZMod b → HField} (S : CapSetting F G P Zs N t c b d a f)
    {x : ℤ} {J s T : ℕ} (dir : (c-a)+s ≤ b)
    (fullDirection : (c-a)+s = b → 0 < T)
    (row : ((t+c : ℕ) : ℤ) = x+s) (col : (J : ℤ) = x+T) (before : J ≤ t) :
    let w := ((c-a)+s)-T
    let i := t+c-J
    0 < i ∧ i < b ∧
      f w (t+c : ℕ) = -ent S.cap.pair.turn.xM i N := by
  have apos := S.lists.pos
  have ac := S.lists.le
  have short := S.cb
  have room := S.lists.room
  have spanRoom := S.cap.room
  have Tq : T < (c-a)+s := by omega
  have wb : ((c-a)+s)-T < b := by
    by_cases full : (c-a)+s = b
    · have := fullDirection full
      omega
    · omega
  have wEq : ((c-a)+s)-T = (c-a)+(t+c-J) := by omega
  have ipos : 0 < t+c-J := by omega
  have ib : t+c-J < b := by omega
  have safe : ¬ ((((c-a)+s)-T) = b-a ∧ b ∣ t+c-J) := by
    rintro ⟨_, div⟩
    have := Nat.le_of_dvd ipos div
    omega
  have measured := S.lists.lists (((c-a)+s)-T) wb (t+c-J) ipos
    (by omega) (by omega) (by omega) safe (by omega)
  have input0 : (t+c-J)+(c-a)-(((c-a)+s)-T) = 0 := by omega
  rw [input0, Nat.sub_zero] at measured
  have reflect := S.lists.reflect (((c-a)+s)-T) wb (c : ZMod b)
  have phase : ((a : ZMod b)+((((c-a)+s)-T : ℕ) : ZMod b)-(c : ZMod b)) =
      ((t+c-J : ℕ) : ZMod b) := by
    rw [wEq, Nat.cast_add, Nat.cast_sub ac]
    ring
  rw [phase] at reflect
  have tzero : (t : ZMod b) = 0 := (ZMod.natCast_eq_zero_iff t b).mpr S.dvd_t
  dsimp only
  refine ⟨ipos, ib, ?_⟩
  rw [Nat.cast_add, tzero, zero_add, measured]
  linear_combination reflect

/-- Away from the exact `J=t` fixed point, the remaining letter cutoff is
precisely the cutoff for the actual positive-row, zero-input entry. -/
theorem cutoff_iff_actual_zero_input
    {F G P Zs : Diagram} {N t b c d a : ℕ} [NeZero b]
    {f : ℕ → ZMod b → HField} (S : CapSetting F G P Zs N t c b d a f)
    {x : ℤ} {J s T : ℕ} (dir : (c-a)+s ≤ b)
    (fullDirection : (c-a)+s = b → 0 < T)
    (row : ((t+c : ℕ) : ℤ) = x+s) (col : (J : ℤ) = x+T) (before : J ≤ t) :
    (∀ n : ℕ, b+(((c-a)+s)-T) ≤ n →
      dh n.toPNat' (f (((c-a)+s)-T) (t+c : ℕ)) = 0) ↔
    (∀ n : ℕ, b+(((c-a)+s)-T) ≤ n →
      dh n.toPNat' (ent S.cap.pair.turn.xM (t+c-J) N) = 0) := by
  have actual := cut_profile_actual_zero_input S dir fullDirection row col before
  dsimp only at actual
  constructor
  · intro H n hn
    have q := H n hn
    rw [actual.2.2, dh_neg, neg_eq_zero] at q
    exact q
  · intro H n hn
    rw [actual.2.2, dh_neg, H n hn, neg_zero]

/-- For a general pre-cut input, coequal actual caps discharge the unit
comparison. The only letter premise is now on the named real heat-axis entry. -/
theorem paired_derivatives_from_real_heat
    {F₁ G₁ P₁ Z₁ F₂ G₂ P₂ Z₂ : Diagram}
    {N₁ N₂ t b c d a : ℕ} [NeZero b] {f : ℕ → ZMod b → HField}
    (S₁ : CapSetting F₁ G₁ P₁ Z₁ N₁ t c b d a f)
    (S₂ : CapSetting F₂ G₂ P₂ Z₂ N₂ t c b d a f)
    (matchedCaps : Coequal P₁ P₂ (t+c))
    (r₁ : ∀ i j, i+j+(c-a) < N₁ → ent S₁.cap.pair.turn.xM i j = 0)
    (r₂ : ∀ i j, i+j+(c-a) < N₂ → ent S₂.cap.pair.turn.xM i j = 0)
    (room₁ : 2*t+c ≤ N₁) (room₂ : 2*t+c ≤ N₂)
    {x : ℤ} {J s T : ℕ} (dir : (c-a)+s ≤ b)
    (fullDirection : (c-a)+s = b → 0 < T)
    (row : ((t+c : ℕ) : ℤ) = x+s) (col : (J : ℤ) = x+T) (before : J ≤ t)
    (heatCutoff : ∀ n : ℕ, b+(((c-a)+s)-T) ≤ n →
      dh n.toPNat' (ent S₁.cap.pair.turn.xM (t+c-J) N₁) = 0) :
    (S₁.cap.pair.turn.board (c-a) r₁).deriv (t+c) (N₁-J) (N₁-((c-a)+s)) =
      (S₂.cap.pair.turn.board (c-a) r₂).deriv (t+c) (N₂-J) (N₂-((c-a)+s)) := by
  have letters := (cutoff_iff_actual_zero_input S₁ dir fullDirection row col before).2 heatCutoff
  exact TwoCapsExteriorQuadratic.two_seed_cut_derivatives S₁ S₂ r₁ r₂ room₁ room₂ dir
    fullDirection row col before (ambient_inverse_units_from_matched_caps S₁ S₂ matchedCaps) letters

/-- Complete two-seed ordered comparison at the true `I=t+c,J=t` cut:
the derivatives and every profile letter derivative vanish by the measured
skew fixed point, and the quadratic blocks compare on the fitted profiles. -/
theorem paired_exact_cut_ordered
    {F₁ G₁ P₁ Z₁ F₂ G₂ P₂ Z₂ : Diagram}
    {N₁ N₂ t b c d a : ℕ} [NeZero b] {f : ℕ → ZMod b → HField}
    (S₁ : CapSetting F₁ G₁ P₁ Z₁ N₁ t c b d a f)
    (S₂ : CapSetting F₂ G₂ P₂ Z₂ N₂ t c b d a f)
    (r₁ : ∀ i j, i+j+(c-a) < N₁ → ent S₁.cap.pair.turn.xM i j = 0)
    (r₂ : ∀ i j, i+j+(c-a) < N₂ → ent S₂.cap.pair.turn.xM i j = 0)
    (room₁ : 2*t+c ≤ N₁) (room₂ : 2*t+c ≤ N₂)
    {x : ℤ} {s T : ℕ} (dir : (c-a)+s ≤ b)
    (fullDirection : (c-a)+s = b → 0 < T)
    (row : ((t+c : ℕ) : ℤ) = x+s) (col : (t : ℤ) = x+T) :
    let B₁ := S₁.cap.pair.turn.board (c-a) r₁
    let B₂ := S₂.cap.pair.turn.board (c-a) r₂
    B₁.deriv (t+c) (N₁-t) (N₁-((c-a)+s)) = 0 ∧
    B₂.deriv (t+c) (N₂-t) (N₂-((c-a)+s)) = 0 ∧
    quadPart B₁.X (t+c) (N₁-t) (N₁-((c-a)+s)) =
      quadPart B₂.X (t+c) (N₂-t) (N₂-((c-a)+s)) ∧
    (∑ u ∈ Finset.range (N₁+N₂+(c-a)+1), B₁.arms x T ((c-a)+s) (t+c) t u) =
      ∑ u ∈ Finset.range (N₁+N₂+(c-a)+1), B₂.arms x T ((c-a)+s) (t+c) t u := by
  have h₁ := cut_input_derivative_zero S₁ r₁ room₁ dir fullDirection row col
  have h₂ := cut_input_derivative_zero S₂ r₂ room₂ dir fullDirection row col
  have edge : s = b → 0 < T := by
    intro eq
    apply fullDirection
    omega
  have quad := TwoCapsExteriorQuadratic.two_seed_cut_quadratics S₁ S₂ r₁ r₂ room₁ room₂
    dir edge row col (by omega)
  let B₁ := S₁.cap.pair.turn.board (c-a) r₁
  let B₂ := S₂.cap.pair.turn.board (c-a) r₂
  have qpos : 0 < (c-a)+s := by
    have := S₁.lists.pos
    have := S₁.lists.le
    omega
  have e₁ := B₁.ordered_arms (x := x) (T := T) (t := (c-a)+s) (I := t+c) (J := t)
    (U := N₁+N₂+(c-a)+1)
    (by change (((t+c : ℕ) : ℤ)) = x+(((c-a)+s : ℕ) : ℤ)-(((c-a) : ℕ) : ℤ)
        push_cast
        omega)
    col (by change t+c ≤ N₁; omega) (by change t ≤ N₁; omega)
    qpos (by change (c-a)+s ≤ N₁; have := S₁.lists.room; omega)
    (by change (c-a)+N₁ < N₁+N₂+(c-a)+1; omega)
  have e₂ := B₂.ordered_arms (x := x) (T := T) (t := (c-a)+s) (I := t+c) (J := t)
    (U := N₁+N₂+(c-a)+1)
    (by change (((t+c : ℕ) : ℤ)) = x+(((c-a)+s : ℕ) : ℤ)-(((c-a) : ℕ) : ℤ)
        push_cast
        omega)
    col (by change t+c ≤ N₂; omega) (by change t ≤ N₂; omega)
    qpos (by change (c-a)+s ≤ N₂; have := S₂.lists.room; omega)
    (by change (c-a)+N₂ < N₁+N₂+(c-a)+1; omega)
  change B₁.deriv (t+c) (N₁-t) (N₁-((c-a)+s)) =
    (∑ u ∈ Finset.range (N₁+N₂+(c-a)+1), B₁.arms x T ((c-a)+s) (t+c) t u) +
      quadPart B₁.X (t+c) (N₁-t) (N₁-((c-a)+s)) at e₁
  change B₂.deriv (t+c) (N₂-t) (N₂-((c-a)+s)) =
    (∑ u ∈ Finset.range (N₁+N₂+(c-a)+1), B₂.arms x T ((c-a)+s) (t+c) t u) +
      quadPart B₂.X (t+c) (N₂-t) (N₂-((c-a)+s)) at e₂
  have sums :
      (∑ u ∈ Finset.range (N₁+N₂+(c-a)+1), B₁.arms x T ((c-a)+s) (t+c) t u) =
      ∑ u ∈ Finset.range (N₁+N₂+(c-a)+1), B₂.arms x T ((c-a)+s) (t+c) t u := by
    linear_combination -e₁ + h₁.2.2 - h₂.2.2 - quad + e₂
  exact ⟨h₁.2.2, h₂.2.2, quad, sums⟩

/-- Each real natural head continues through the actual closing of every
entered early item. Only the word correspondence through that closing is
asserted; no value is copied from an internal closing column. -/
theorem real_head_through_closings {F : Diagram} {N t c b : ℕ}
    (hN : span F = N) (H : NaturalHead F N t c b) :
    ∃ L, IsCut F (t+c) ∧ IsCut F (t+(L-1)) ∧ t+L ≤ N ∧
      ∀ A Z, IsPositiveItem (wordX F) (wordY F) A Z → A < b →
        Z < L ∧ ∀ k, c < k → k ≤ Z →
          wordX F (t+k) = wordX F k ∧ wordY F (t+k) = wordY F k := by
  obtain ⟨L, cL, _, fit, stop, words, closings⟩ := H.continuation
  have cuts := TwoCapsContinuationFit.actual_stopped_cuts hN H cL fit stop words
  refine ⟨L, cuts.1, cuts.2, fit, ?_⟩
  intro A Z item early
  have ZL := closings A Z item early
  exact ⟨ZL, fun k ck kz => words k ck (by omega)⟩

/-- A genuine named double-cut placement: `x=t`, `T=0`, `s=c`.
It fits the proper direction whenever `η+c<b`; its input and row are the
actual before- and after-cut, not a copied closing column. -/
theorem named_double_cut_ordered
    {F₁ G₁ P₁ Z₁ F₂ G₂ P₂ Z₂ : Diagram}
    {N₁ N₂ t b c d a : ℕ} [NeZero b] {f : ℕ → ZMod b → HField}
    (S₁ : CapSetting F₁ G₁ P₁ Z₁ N₁ t c b d a f)
    (S₂ : CapSetting F₂ G₂ P₂ Z₂ N₂ t c b d a f)
    (r₁ : ∀ i j, i+j+(c-a) < N₁ → ent S₁.cap.pair.turn.xM i j = 0)
    (r₂ : ∀ i j, i+j+(c-a) < N₂ → ent S₂.cap.pair.turn.xM i j = 0)
    (room₁ : 2*t+c ≤ N₁) (room₂ : 2*t+c ≤ N₂)
    (proper : (c-a)+c < b) :
    let B₁ := S₁.cap.pair.turn.board (c-a) r₁
    let B₂ := S₂.cap.pair.turn.board (c-a) r₂
    B₁.deriv (t+c) (N₁-t) (N₁-((c-a)+c)) = 0 ∧
    B₂.deriv (t+c) (N₂-t) (N₂-((c-a)+c)) = 0 ∧
    quadPart B₁.X (t+c) (N₁-t) (N₁-((c-a)+c)) =
      quadPart B₂.X (t+c) (N₂-t) (N₂-((c-a)+c)) ∧
    (∑ u ∈ Finset.range (N₁+N₂+(c-a)+1), B₁.arms (t : ℤ) 0 ((c-a)+c) (t+c) t u) =
      ∑ u ∈ Finset.range (N₁+N₂+(c-a)+1), B₂.arms (t : ℤ) 0 ((c-a)+c) (t+c) t u := by
  exact paired_exact_cut_ordered S₁ S₂ r₁ r₂ room₁ room₂ (x := t) (s := c) (T := 0)
    (by omega) (by omega) (by push_cast; ring) (by simp)

/-- Two actual natural strips with coequal cap pieces realize the named
double-cut ordered comparison, with their real stopped continuations and
common low inverse units. -/
theorem named_double_cut_with_real_heads
    {F₁ G₁ P₁ Z₁ F₂ G₂ P₂ Z₂ : Diagram}
    {N₁ N₂ t b c d a : ℕ} [NeZero b] {f : ℕ → ZMod b → HField}
    (S₁ : CapSetting F₁ G₁ P₁ Z₁ N₁ t c b d a f)
    (S₂ : CapSetting F₂ G₂ P₂ Z₂ N₂ t c b d a f)
    (head₁ : NaturalHead F₁ N₁ t c b) (head₂ : NaturalHead F₂ N₂ t c b)
    (matchedCaps : Coequal P₁ P₂ (t+c))
    (r₁ : ∀ i j, i+j+(c-a) < N₁ → ent S₁.cap.pair.turn.xM i j = 0)
    (r₂ : ∀ i j, i+j+(c-a) < N₂ → ent S₂.cap.pair.turn.xM i j = 0)
    (room₁ : 2*t+c ≤ N₁) (room₂ : 2*t+c ≤ N₂)
    (proper : (c-a)+c < b) :
    ∃ L₁ L₂,
      TwoCapsContinuationFit.StopAt F₁ N₁ t c b L₁ ∧
      TwoCapsContinuationFit.StopAt F₂ N₂ t c b L₂ ∧
      IsCut F₁ (t+c) ∧ IsCut F₁ (t+(L₁-1)) ∧
      IsCut F₂ (t+c) ∧ IsCut F₂ (t+(L₂-1)) ∧
      (∀ k < b, coeff k (wS S₁.cap.pair.turn.left)⁻¹ =
        coeff k (wS S₂.cap.pair.turn.left)⁻¹) ∧
      let B₁ := S₁.cap.pair.turn.board (c-a) r₁
      let B₂ := S₂.cap.pair.turn.board (c-a) r₂
      B₁.deriv (t+c) (N₁-t) (N₁-((c-a)+c)) = 0 ∧
      B₂.deriv (t+c) (N₂-t) (N₂-((c-a)+c)) = 0 ∧
      quadPart B₁.X (t+c) (N₁-t) (N₁-((c-a)+c)) =
        quadPart B₂.X (t+c) (N₂-t) (N₂-((c-a)+c)) ∧
      (∑ u ∈ Finset.range (N₁+N₂+(c-a)+1), B₁.arms (t : ℤ) 0 ((c-a)+c) (t+c) t u) =
        ∑ u ∈ Finset.range (N₁+N₂+(c-a)+1), B₂.arms (t : ℤ) 0 ((c-a)+c) (t+c) t u := by
  obtain ⟨L₁, stop₁⟩ := TwoCapsContinuationFit.exists_actual_stop head₁
  obtain ⟨L₂, stop₂⟩ := TwoCapsContinuationFit.exists_actual_stop head₂
  have cuts₁ := TwoCapsContinuationFit.actual_stopped_cuts S₁.cap.pair.span_left head₁
    stop₁.c_lt stop₁.fit stop₁.original_stop stop₁.words
  have cuts₂ := TwoCapsContinuationFit.actual_stopped_cuts S₂.cap.pair.span_left head₂
    stop₂.c_lt stop₂.fit stop₂.original_stop stop₂.words
  exact ⟨L₁, L₂, stop₁, stop₂, cuts₁.1, cuts₁.2, cuts₂.1, cuts₂.2,
    ambient_inverse_units_from_matched_caps S₁ S₂ matchedCaps,
    named_double_cut_ordered S₁ S₂ r₁ r₂ room₁ room₂ proper⟩

end SkewExistenceAyb.Placements.TwoCapsExteriorLowUnits
