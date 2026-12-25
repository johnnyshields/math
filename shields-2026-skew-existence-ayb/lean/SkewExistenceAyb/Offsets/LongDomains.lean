/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Offsets.LongEndStrips
import SkewExistenceAyb.Offsets.LeafCalibration
import SkewExistenceAyb.Slab.ZeroLine

/-!
# Inherited lists of a long domain

The raw log rows in `lem:two-offsets` agree below the item's reach cutoff. The common low
paired weights give equality of the normalized rows at grades below `b`. For the input-zero
column use the actual heat null vector. Skewness then handles the fitted exponent at the far end.
-/

namespace SkewExistenceAyb.Offsets

open SkewExistenceAyb.Columns SkewExistenceAyb.FullDiagonal SkewExistenceAyb.Placements
  SkewGluing SkewRestorationClock.Words Matrix Finset
open PowerSeries (coeff)

variable {F G D D' : Diagram} {N b c d a l : ℕ}

private theorem paired_weights_zero (h : Coequal F G N) : coeff 0 (wS h.left) = 1 := by
  rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, wS, map_mul, uS, uS,
    PowerSeries.constantCoeff_mk, PowerSeries.constantCoeff_mk, uA_zero, uA_zero, mul_one]

/-- The normalized row applied to the heat vector after restoring the common paired weights.
Only inputs through its true reach bound are needed. -/
private theorem rx_heat_sum (h : Coequal F G N) {e i : ℕ} (r : h.ReachLE e) (fit : i + e < N) :
    ∑ j ∈ range (i + e + 1), h.rx i j * coeff j (wS h.left * hS) = 0 := by
  let w := wS h.left
  have q0 : h.dQ *ᵥ vec N hS = 0 := by
    rw [Coequal.dQ, sub_mulVec, qM_mulVec_hS, qM_mulVec_hS, sub_self]
  have h0 : h.xM *ᵥ (hankelW N w *ᵥ vec N hS) = 0 := by
    rw [mulVec_mulVec, h.xM_mul_hankelW]
    exact q0
  have hv : ∀ j : Fin (N + 1), (hankelW N w *ᵥ vec N hS) j = coeff j.rev.val (w * hS) := by
    intro j
    change (toep N w *ᵥ vec N hS) j.rev = _
    rw [toep_mulVec_vec]
    rfl
  have zero := congrFun h0 (⟨i, by omega⟩ : Fin (N + 1))
  change ∑ j, h.xM ⟨i, by omega⟩ j * (hankelW N w *ᵥ vec N hS) j = 0 at zero
  simp only [hv] at zero
  have idx : ∀ j : Fin (N + 1), h.rx i j = h.xM ⟨i, by omega⟩ (Fin.revPerm j) := by
    intro j
    unfold Coequal.rx
    rw [ent_of_lt _ (by omega) (by omega)]
    congr 1
    exact Fin.ext (by simp only [Fin.revPerm_apply, Fin.val_rev]; omega)
  have sum : ∑ j ∈ range (N + 1), h.rx i j * coeff j (w * hS) = 0 := by
    rw [← Fin.sum_univ_eq_sum_range]
    have eq := Equiv.sum_comp (Fin.revPerm (n := N + 1))
      (fun j : Fin (N + 1) => h.xM ⟨i, by omega⟩ j * coeff j.rev.val (w * hS))
    simp only [Fin.revPerm_apply, Fin.rev_rev] at eq
    rw [← zero, ← eq]
    exact sum_congr rfl fun j _ => by rw [idx, Fin.revPerm_apply]
  rw [← sum]
  exact sum_subset (range_mono (by omega)) fun j _ hj => by
    rw [mem_range] at hj
    rw [Coequal.rx_of_reach r (by omega), zero_mul]

/-- Below the reach cutoff, every positive normalized input of grade below `b` is inherited
from the initial rows of the real ambient pair. The proof works down from the leading input. -/
private theorem inherit_rx_pos {h : Coequal F G N} (M : Matched (D := D) (D' := D') h a l)
    (r : h.ReachLE c) {i : ℕ} (i0 : 0 < i) (ic : i + c < l)
    (weights : ∀ t < b, coeff t (wS M.coequal.left) = coeff t (wS h.left)) :
    ∀ u < b, u < i + c → M.coequal.rx i (i + c - u) = h.rx i (i + c - u) := by
  have al := M.lt_top
  have rm := M.reach_interior r
  intro u
  induction u using Nat.strong_induction_on with
  | _ u ih =>
    intro ub ui
    let k : ℕ+ := ⟨i + c - u, by omega⟩
    have kc : (k : ℕ) = i + c - u := rfl
    have ambient := h.qdiff_eq_sum r (i := i) (by omega) k (by omega) (n := u + 1) (by omega)
    have intrinsic := M.coequal.qdiff_eq_sum rm (i := i) (by omega) k (by omega)
      (n := u + 1) (by omega)
    have eq := intrinsic.symm.trans ((M.reach_raw r i0 ic k).trans ambient)
    have tail : ∑ t ∈ range u, M.coequal.rx i (k + (t + 1)) * coeff (t + 1) (wS M.coequal.left) =
        ∑ t ∈ range u, h.rx i (k + (t + 1)) * coeff (t + 1) (wS h.left) := by
      refine sum_congr rfl fun t ht => ?_
      have tu := mem_range.mp ht
      rw [weights _ (by omega), kc, show i + c - u + (t + 1) = i + c - (u - (t + 1)) by omega,
        ih _ (by omega) (by omega) (by omega)]
    rw [sum_range_succ', sum_range_succ', tail, add_left_cancel_iff] at eq
    rw [paired_weights_zero M.coequal, paired_weights_zero h, mul_one, mul_one] at eq
    simpa only [add_zero, kc] using eq

/-- The input-zero column is inherited too, at its fitted grade `i+c<b`. It is not obtained
by substituting zero for a positive derivative direction. -/
private theorem inherit_rx_zero {h : Coequal F G N} (M : Matched (D := D) (D' := D') h a l)
    (r : h.ReachLE c) {i : ℕ} (i0 : 0 < i) (ic : i + c < l) (ib : i + c < b)
    (weights : ∀ t < b, coeff t (wS M.coequal.left) = coeff t (wS h.left)) :
    M.coequal.rx i 0 = h.rx i 0 := by
  have al := M.lt_top
  have eq := (rx_heat_sum M.coequal (M.reach_interior r) ic).trans
    (rx_heat_sum h r (by omega : i + c < N)).symm
  have coefficient : ∀ t < b, coeff t (wS M.coequal.left * hS) = coeff t (wS h.left * hS) := by
    intro t tb
    rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
    refine sum_congr rfl fun p hp => ?_
    have := Finset.HasAntidiagonal.mem_antidiagonal.1 hp
    rw [weights _ (by omega)]
  have zerom := Slab.constantCoeff_heatW M.coequal
  have zeroh := Slab.constantCoeff_heatW h
  change coeff 0 (wS M.coequal.left * hS) = 1 at zerom
  change coeff 0 (wS h.left * hS) = 1 at zeroh
  have tail : ∑ t ∈ range (i + c), M.coequal.rx i (t + 1) *
      coeff (t + 1) (wS M.coequal.left * hS) =
      ∑ t ∈ range (i + c), h.rx i (t + 1) * coeff (t + 1) (wS h.left * hS) := by
    refine sum_congr rfl fun t ht => ?_
    have ti := mem_range.mp ht
    have equal := inherit_rx_pos M r i0 ic weights (i + c - (t + 1)) (by omega) (by omega)
    rw [show i + c - (i + c - (t + 1)) = t + 1 by omega] at equal
    rw [coefficient _ (by omega), equal]
  rwa [sum_range_succ', sum_range_succ', tail, zerom, zeroh, mul_one, mul_one,
    add_left_cancel_iff] at eq

variable [NeZero b] [NeZero d] {Fu : ℕ → ZMod b → HField}

omit [NeZero d] in
/-- A matched long domain inherits the physical shorter lists. The last output classes use
skewness and a small reflected row, including the actual input-zero entry. -/
theorem long_domain_lists (h : Coequal F G N) (S : ShorterLists h 0 b c d Fu)
    (M : Matched (D := D) (D' := D') h.turn a l) (bl : 2 * b + c ≤ l) (lc : (l : ZMod b) = c)
    (ν : ∀ t, 0 < t → t < b → coeff t (M.left.nu h.left) = 0)
    (μ : ∀ t, 0 < t → t < b → coeff t (M.left.mu h.left) = 0) :
    ShorterLists M.coequal.turn 0 b c d Fu := by
  have b0 := Nat.pos_of_ne_zero (NeZero.ne b)
  have db := Nat.le_of_dvd b0 S.dvd
  have step := S.step
  have al := M.lt_top
  have reach : h.turn.ReachLE c := fun i j _ _ z => S.reach i j (by omega)
  have child := M.reach_interior reach
  have turnback : M.coequal.turn.turn.xM = M.coequal.xM := by
    have s := cM_rotate M.coequal.right M.coequal.span_right M.coequal.span_rightT
    have t := cM_rotate M.coequal.turn.right M.coequal.turn.span_right
      M.coequal.turn.span_rightT
    unfold Coequal.xM
    rw [t, s, Matrix.transpose_transpose]
  have denom := commonUnits_item (g := b) (n := b) M.left h.left ν μ le_rfl
  have weights : ∀ t < b, coeff t (wS M.coequal.left) = coeff t (wS h.left) := by
    intro t tb
    rw [wS, wS, PowerSeries.coeff_mul, PowerSeries.coeff_mul]
    refine sum_congr rfl fun p hp => ?_
    have pp := Finset.HasAntidiagonal.mem_antidiagonal.1 hp
    simp only [uS, PowerSeries.coeff_mk]
    rw [denom.left _ (by omega), denom.right _ (by omega)]
  refine {
    width := S.width
    step := S.step
    dvd := S.dvd
    span := ⟨by omega, ?_⟩
    reach := fun i j z => by rw [turnback]; exact child i j (by omega) (by omega) (by omega)
    lists := ?_
    reflect := S.reflect
    lead_period := S.lead_period
    lead_least := S.lead_least
    lead_blank := S.lead_blank
    lower_blank := S.lower_blank }
  · rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub (by omega), lc, sub_self]
  intro u ub i i0 ui iN off il
  rw [turnback, show l + u - (0 + c) - i = l + u - c - i by omega]
  let y := l + u - c - i
  have sum : i + y + c = l + u := by dsimp [y]; omega
  have y0 : 0 < y := by dsimp [y]; omega
  change ent M.coequal.xM i y = Fu u i
  by_cases near : i + c < l
  · have eq : M.coequal.rx i (i + c - u) = h.turn.rx i (i + c - u) := by
      by_cases s0 : u < i + c
      · exact inherit_rx_pos M reach i0 near weights u ub s0
      · rw [Nat.sub_eq_zero_of_le (by omega)]
        exact inherit_rx_zero M reach i0 near (by omega) weights
    have fit : l - (i + c - u) = y := by omega
    unfold Coequal.rx at eq
    rw [fit] at eq
    exact eq.trans (by
      have le : i + c ≤ N := by omega
      have ue : u ≤ i + c := by omega
      rw [show N - (i + c - u) = N + u - (0 + c) - i by omega]
      exact S.lists u ub i i0 (by omega) (by omega) off (by omega))
  have yb : y ≤ u := by omega
  have yc : y + c < l := by omega
  have yphase : (y : ZMod b) = (u : ZMod b) - i := by
    have eq := congrArg (Nat.cast : ℕ → ZMod b) sum
    simp only [Nat.cast_add, lc] at eq
    linear_combination eq
  have yoff : u = 0 → ¬b ∣ y := by
    intro u0 div
    have q := (ZMod.natCast_eq_zero_iff _ _).2 div
    rw [yphase, u0, Nat.cast_zero, zero_sub, neg_eq_zero] at q
    exact off u0 ((ZMod.natCast_eq_zero_iff _ _).1 q)
  have reflected : ent M.coequal.xM y i = Fu u y := by
    have value : M.coequal.rx y (y + c - u) = h.turn.rx y (y + c - u) := by
      by_cases pos' : u < y + c
      · exact inherit_rx_pos M reach y0 yc weights u ub pos'
      · rw [Nat.sub_eq_zero_of_le (by omega)]
        exact inherit_rx_zero M reach y0 yc (by omega) weights
    unfold Coequal.rx at value
    rw [show l - (y + c - u) = i by omega] at value
    exact value.trans (by
      rw [show N - (y + c - u) = N + u - (0 + c) - y by omega]
      exact S.lists u ub y y0 (by omega) (by omega) yoff (by omega))
  rw [M.coequal.ent_skew, reflected, yphase]
  simpa only [Nat.cast_zero, sub_zero, neg_neg] using congrArg Neg.neg (S.reflect u ub i)

/-- The chosen long item has a matched reading and its intrinsic pair carries the same
shorter lists. In particular the same growth is usable within that domain. -/
theorem long_item_domain {D : Diagram} (h : Coequal F G N) (S : ShorterLists h 0 b c d Fu)
    (growth : OffsetGrowth Fu 0 d b) (I : ItemOf F a l D)
    (pos : IsPositiveItem (wordX F) (wordY F) a (a + l)) (long : b + c < l) :
    ∃ (E : Diagram) (M : Matched (D := D) (D' := E) h.turn a l),
      ShorterLists M.coequal.turn 0 b c d Fu := by
  obtain ⟨_, lc, bl, ν, μ⟩ := long_item_alignment h S growth I pos long
  have r : h.turn.ReachLE c := fun i j _ _ z => S.reach i j (by omega)
  obtain ⟨E, M, -⟩ := h.turn.reach_match_item r I pos (by omega)
  exact ⟨E, M, long_domain_lists h S M bl lc ν μ⟩

/-- At the least period, a leaf in the intrinsic word of a long placement is aligned and
calibrated through `c`, as an actual item of that domain. No head placement in the child
is required to inherit the measurements or to calibrate the leaf. -/
theorem long_domain_leaf_calibration {E : Diagram} {p : ℕ}
    (h : Coequal F G N) (S : ShorterLists h 0 b c b Fu)
    (I : ItemOf F a l D) (pos : IsPositiveItem (wordX F) (wordY F) a (a + l)) (long : b + c < l)
    (J : ItemOf D p (b + c) E)
    (leaf : IsPositiveItem (wordX D) (wordY D) p (p + (b + c))) :
    b ∣ p ∧ (∀ t, 0 < t → t ≤ c → coeff t (J.nu I.connected) = 0) ∧
      ∀ t, 0 < t → t ≤ c → coeff t (J.mu I.connected) = 0 := by
  have r : h.turn.ReachLE c := fun i j _ _ z => S.reach i j (by omega)
  obtain ⟨-, lc, bl, ν, μ⟩ := long_item_alignment h S OffsetGrowth.base I pos long
  obtain ⟨D', M, -⟩ := h.turn.reach_match_item r I pos (by omega)
  exact leaf_calibration M.coequal.turn (long_domain_lists h S M bl lc ν μ) J leaf

/-- The same alignment test applies to a wide child of the intrinsic domain, with the
original growth and no extra conditions on the two physical lists. -/
theorem long_domain_child_alignment {E : Diagram} {p w : ℕ}
    (h : Coequal F G N) (S : ShorterLists h 0 b c d Fu)
    (growth : OffsetGrowth Fu 0 d b) (I : ItemOf F a l D)
    (pos : IsPositiveItem (wordX F) (wordY F) a (a + l)) (long : b + c < l)
    (J : ItemOf D p w E) (subitem : IsPositiveItem (wordX D) (wordY D) p (p + w))
    (wide : b + c < w) :
    b ∣ p ∧ (w : ZMod b) = c ∧ 2 * b + c ≤ w ∧
      (∀ t, 0 < t → t < b → coeff t (J.nu I.connected) = 0) ∧
      ∀ t, 0 < t → t < b → coeff t (J.mu I.connected) = 0 := by
  have r : h.turn.ReachLE c := fun i j _ _ z => S.reach i j (by omega)
  obtain ⟨-, lc, bl, ν, μ⟩ := long_item_alignment h S growth I pos long
  obtain ⟨D', M, -⟩ := h.turn.reach_match_item r I pos (by omega)
  exact long_item_alignment M.coequal.turn (long_domain_lists h S M bl lc ν μ) growth J subitem wide

end SkewExistenceAyb.Offsets
