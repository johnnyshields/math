/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Placements.TwoCapsTurnedGauge
import SkewExistenceAyb.Placements.Relocation

/-! # Physical end tests for two caps

For the paper's placement `I=x+s < t < J=x+T`, the two moving intervals
`[x-v,J]` and `[I,J+s+v]` cross the actual before-cut. Both also vanish when
clipped outside the parent. The natural continuation is used only at its
actual fitting positions.
-/

namespace SkewExistenceAyb.Placements.TwoCapsEndTests

open SkewExistenceAyb SkewGluing SkewRestorationClock.Words
open PowerSeries (coeff)

variable {F G : Diagram} {N e : ℕ} {h : Coequal F G N}

/-- An individual upper entry across an actual cut, including negative starts
and endpoints beyond the true terminal, is zero under the board's clipping. -/
theorem clipped_crossing (hr : ∀ i j, i+j+e < N → ent h.xM i j = 0)
    {q : ℕ} (qpos : 0 < q) (cut : IsCut F (q-1)) {i j : ℤ}
    (left : i < q) (right : (q : ℤ) ≤ j) :
    (h.board e hr).ent i j = 0 := by
  change cint (ent (cM h.left h.span_left)) i ((N : ℤ)-j) = 0
  unfold cint
  split_ifs with inside
  · have hi : (i.toNat : ℤ) = i := Int.toNat_of_nonneg inside.1
    have hj : (j.toNat : ℤ) = j := Int.toNat_of_nonneg (by omega)
    have col : ((N : ℤ)-j).toNat = N-j.toNat := by omega
    rw [col]
    exact cM_eq_zero_of_cut h.left h.span_left cut (by omega) (by omega) (by omega)
  · rfl

/-- The two intervals of `eq:cap-arms` vanish at a genuine before-cut when
`x+s < q ≤ J`. This includes both off-board clipping alternatives. -/
theorem crossed_moving_arms {q c b : ℕ} (H : NaturalHead F N q c b)
    (hr : ∀ i j, i+j+e < N → ent h.xM i j = 0)
    {x s J : ℕ} (qpos : 0 < q) (before : x+s < q) (across : q ≤ J) :
    ∀ v : ℕ, (h.board e hr).ent ((x : ℤ)-v) J = 0 ∧
      (h.board e hr).ent (x+s) ((J : ℤ)+s+v) = 0 := by
  obtain ⟨L, -, -, LN, -, -, -⟩ := H.continuation
  have cut : IsCut F (q-1) := ⟨by rw [h.span_left]; omega, H.cut_before⟩
  intro v
  constructor
  · exact clipped_crossing hr qpos cut (by omega) (by omega)
  · exact clipped_crossing hr qpos cut (by omega) (by omega)

/-- The same two clipped crossings on the actual turned board. Endpoints are
reflected about the true terminal `N`, including off-board coordinates. -/
theorem crossed_moving_arms_turned {q c b : ℕ} (H : NaturalHead F N q c b)
    (hr : ∀ i j, i+j+e < N → ent h.xM i j = 0)
    {x s J : ℕ} (qpos : 0 < q) (before : x+s < q) (across : q ≤ J) :
    ∀ v : ℕ,
      (h.rot.board e (reach_rot hr)).ent ((N : ℤ)-J) ((N : ℤ)-((x : ℤ)-v)) = 0 ∧
      (h.rot.board e (reach_rot hr)).ent ((N : ℤ)-((J : ℤ)+s+v)) ((N : ℤ)-(x+s)) = 0 := by
  intro v
  have Hcross := crossed_moving_arms H hr qpos before across v
  constructor
  · rw [ent_board_rot]
    simpa only [sub_sub_cancel] using Hcross.1
  · rw [ent_board_rot]
    simpa only [sub_sub_cancel] using Hcross.2

/-- The actual ordered equation at a crossing placement with `T > e`.
Both moving arms vanish by the real cut (or clipping), and the quadratic part
vanishes by reach. The two fixed arms remain actual board entries. -/
theorem crossing_ordered_test {q c b : ℕ} (H : NaturalHead F N q c b)
    (hr : ∀ i j, i+j+e < N → ent h.xM i j = 0)
    {x s T : ℕ} (qpos : 0 < q) (before : x+s < q)
    (across : q ≤ x+T) (Jfit : x+T ≤ N)
    (dirpos : 0 < e+s) (dirfit : e+s ≤ N) (high : e < T) :
    (h.board e hr).deriv (x+s) (N-(x+T)) (N-(e+s)) =
      ∑ v ∈ Finset.range (N+e+1),
        ((h.board e hr).arm v (N-(x+T)) *
          (h.board e hr).ent ((e+s : ℤ)-T-v) (e+s) -
        (h.board e hr).arm v (x+s) *
          (h.board e hr).ent ((N : ℤ)-(e+s)) ((N : ℤ)-(e+s)+T+v)) := by
  let B := h.board e hr
  have Bl : B.l = N := rfl
  have Be : B.e = e := rfl
  have ix : x+s ≤ N := by omega
  have moving := crossed_moving_arms H hr qpos before across
  have ordered := B.ordered_arms (x := x) (T := T) (t := e+s) (I := x+s) (J := x+T)
    (U := N+e+1) (by rw [Be]; omega) (by omega) (by rw [Bl]; exact ix)
    (by rw [Bl]; exact Jfit) dirpos (by rw [Bl]; exact dirfit) (by rw [Bl, Be]; omega)
  rw [Bl] at ordered
  have quad : quadPart B.X (x+s) (N-(x+T)) (N-(e+s)) = 0 := by
    apply B.quadPart_eq_zero
    change x+s+(N-(x+T))+(N-(e+s))+2*e < 2*N
    omega
  rw [quad, add_zero] at ordered
  convert ordered using 1
  apply Finset.sum_congr rfl
  intro v _
  have Mv := moving v
  change _ = B.arms x T (e+s) (x+s) (x+T) v
  unfold Board.arms
  change _ = (B.arm v (x+s) + B.arm v (N-(e+s))) * B.ent ((x : ℤ)-v) (x+T)
    - (B.arm v (N-(x+T)) + B.arm v (N-(e+s))) *
      B.ent (x+s) (((x+T : ℕ) : ℤ)+(e+s)-e+v)
    + B.arm v (N-(x+T)) * B.ent ((e+s : ℤ)-T-v) (e+s)
    - B.arm v (x+s) * B.ent ((N : ℤ)-(e+s)) ((N : ℤ)-(e+s)+T+v)
  have first : B.ent ((x : ℤ)-v) (x+T) = 0 := Mv.1
  have second : B.ent (x+s) (((x+T : ℕ) : ℤ)+(e+s)-e+v) = 0 := by
    convert Mv.2 using 1; congr 1; push_cast; ring
  rw [first, second, mul_zero, mul_zero]
  simp [B]

/-- A genuine natural continuation supplies the translated kernel at a
strictly preterminal entry and carries every early item's actual closing. -/
theorem continuation_placement {q c b X T : ℕ} (H : NaturalHead F N q c b)
    (Xb : X < b) (cT : c < T) (fit : q+X+T < N) :
    (∃ L, c < L ∧ b ≤ L ∧ q+L ≤ N ∧ IsCut F (L-1) ∧
      (∀ k, c < k → k < L →
        wordX F (q+k) = wordX F k ∧ wordY F (q+k) = wordY F k) ∧
      ∀ a z, IsPositiveItem (wordX F) (wordY F) a z → a < b → z < L) ∧
    ent (cM h.left h.span_left) X (N-(X+T)) =
      ent (cM h.left h.span_left) (q+X) (N-(q+X+T)) := by
  exact ⟨H.continuation, relocate_open h.left h.span_left H Xb cT (by omega)⟩

/-- One real `lem:two-caps` boundary placement, together with its calibrated
leaf and a strictly preterminal entry on the actual natural continuation.
The cap and ambient comparison are linked by `Layers.CapData`; no equality at
the cap's last column is assumed or inferred. -/
theorem actual_cap_boundary_test
    {P Zs D D' : Diagram} {t b c d a A : ℕ} [NeZero b]
    (E : Layers.CapData F G P Zs N t c)
    (f : ℕ → ZMod b → HField)
    (C : CapLists (Layers.cap_input E).1 t b c d a f)
    (M : Matched (D := D) (D' := D') (Layers.cap_input E).1.turn A (b+c))
    (capReach : (Layers.cap_input E).1.turn.ReachLE (c-a))
    (aligned : d ∣ A) (pitch : b ∣ t)
    (head : NaturalHead F N t c b)
    (ambientReach : ∀ i j, i+j+(c-a) < N → ent E.pair.turn.xM i j = 0)
    {x s T X U : ℕ} (before : x+s < t) (across : t ≤ x+T)
    (Jfit : x+T ≤ N) (dirpos : 0 < (c-a)+s) (dirfit : (c-a)+s ≤ N)
    (high : c-a < T) (Xb : X < b) (cU : c < U) (Ufit : t+X+U < N) :
    (coeff 0 (M.left.nu (Layers.cap_input E).1.turn.left) = 1 ∧
      ∀ w, 0 < w → w ≤ c → coeff w (M.left.nu (Layers.cap_input E).1.turn.left) = 0) ∧
    (coeff 0 (M.left.mu (Layers.cap_input E).1.turn.left) = 1 ∧
      ∀ w, 0 < w → w ≤ c → coeff w (M.left.mu (Layers.cap_input E).1.turn.left) = 0) ∧
    (∀ v : ℕ, (E.pair.turn.board (c-a) ambientReach).ent ((x : ℤ)-v) (x+T) = 0 ∧
      (E.pair.turn.board (c-a) ambientReach).ent (x+s) ((x+T : ℕ)+s+v) = 0) ∧
    (∀ v : ℕ,
      (E.pair.turn.rot.board (c-a) (reach_rot ambientReach)).ent
        ((N : ℤ)-(x+T : ℕ)) ((N : ℤ)-((x : ℤ)-v)) = 0 ∧
      (E.pair.turn.rot.board (c-a) (reach_rot ambientReach)).ent
        ((N : ℤ)-((x+T : ℕ)+s+v)) ((N : ℤ)-(x+s)) = 0) ∧
    (E.pair.turn.board (c-a) ambientReach).deriv (x+s) (N-(x+T)) (N-((c-a)+s)) =
      ∑ v ∈ Finset.range (N+(c-a)+1),
        ((E.pair.turn.board (c-a) ambientReach).arm v (N-(x+T)) *
          (E.pair.turn.board (c-a) ambientReach).ent ((((c-a)+s : ℕ) : ℤ)-T-v)
            (((c-a)+s : ℕ) : ℤ) -
        (E.pair.turn.board (c-a) ambientReach).arm v (x+s) *
          (E.pair.turn.board (c-a) ambientReach).ent
            ((N : ℤ)-(((c-a)+s : ℕ) : ℤ)) ((N : ℤ)-(((c-a)+s : ℕ) : ℤ)+T+v)) ∧
    ent (cM E.pair.left E.pair.span_left) X (N-(X+U)) =
      ent (cM E.pair.left E.pair.span_left) (t+X) (N-(t+X+U)) := by
  have gauges := TwoCapsTurnedGauge.both_end_parent_gauges f C M capReach aligned rfl pitch
  have arms := crossed_moving_arms (h := E.pair.turn) head ambientReach E.capF.pos before across
  have turned := crossed_moving_arms_turned (h := E.pair.turn) head ambientReach E.capF.pos before across
  have ordered := crossing_ordered_test (h := E.pair.turn) head ambientReach E.capF.pos
    before across Jfit dirpos dirfit high
  have copy := continuation_placement (h := E.pair) head Xb cU Ufit
  refine ⟨gauges.1, gauges.2, arms, turned, ?_, copy.2⟩
  simpa only [Nat.cast_add] using ordered

end SkewExistenceAyb.Placements.TwoCapsEndTests
