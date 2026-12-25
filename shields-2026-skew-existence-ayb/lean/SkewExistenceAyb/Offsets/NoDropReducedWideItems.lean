/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: full-list and leading-cycle construction adapts the private
-- `measure_leaf` and `lead_leaf` in Offsets.LeafCalibration to actual wide items.
-- TODO-COPIED: the strict-prefix raw recurrence adapts
-- Offsets.LongDomains.inherit_rx_pos to the positive reach H+c.
-- TODO-COPIED: the genuine zero-contact heat sum adapts Offsets.LongDomains.rx_heat_sum.
import SkewExistenceAyb.OneShort.NoDropReducedClosing
import SkewExistenceAyb.Offsets.LeafCalibration
import SkewExistenceAyb.Slab.ZeroLine

/-! Physical wide items at the reduced least step, without a short-item premise. -/

namespace SkewExistenceAyb.Offsets

open SkewExistenceAyb SkewExistenceAyb.Induction SkewExistenceAyb.Layers
  SkewExistenceAyb.Top SkewExistenceAyb.Placements SkewExistenceAyb.FullDiagonal
  SkewExistenceAyb.OneShort SkewGluing SkewRestorationClock.Words Finset Matrix
open PowerSeries (coeff)

/-- All shorter-list samples, in the exact format needed by proper alignment. -/
theorem reduced_least_full_lists {F B : Diagram} {N H b c : ℕ} [NeZero b]
    (h : Coequal F B N) {Fu : ℕ → ZMod b → HField}
    (S : ShorterLists h H b c b Fu) : FullLists h.turn (H + c) b c Fu := by
  intro u ub i i0 ui iN ile off
  unfold Coequal.rx
  rw [show N - (i + (H + c) - u) = N + u - (H + c) - i by omega]
  refine S.lists u ub i i0 (by omega) iN (fun uH bid => off ⟨?_, ?_⟩) ile
  · rw [uH, Nat.cast_add]
    ring
  · exact (ZMod.natCast_eq_zero_iff _ _).2 bid

/-- The actual positive-reach leading cycle at the selected least step. -/
theorem reduced_least_leading_cycle {F B : Diagram} {N H b c : ℕ} [NeZero b]
    (h : Coequal F B N) {Fu : ℕ → ZMod b → HField}
    (S : ShorterLists h H b c b Fu) : LeadingCycle h.turn (H + c) b c b (Fu 0) := by
  have hb := Nat.pos_of_ne_zero (NeZero.ne b)
  have step := S.step
  have phase : (N : ZMod b) = c := by
    have e : ((N - c : ℕ) : ZMod b) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 S.span.2
    rwa [Nat.cast_sub S.span.1, sub_eq_zero] at e
  refine ⟨fun i j _ _ e => S.reach i j (by omega), by omega, dvd_rfl, hb, phase,
    ?_, ?_, ?_, ?_⟩
  · intro i i0 ile ex
    have v := reduced_least_full_lists h S 0 hb i i0 (by omega) (by omega) (by omega) ?_
    · simpa only [Nat.sub_zero] using v
    · intro bad
      have u := bad.1
      rw [Nat.cast_zero, add_zero, Nat.cast_add] at u
      have hH : (H : ZMod b) = 0 := by linear_combination -u
      have H0 : H = 0 := by
        by_contra! e
        have := Nat.le_of_dvd (Nat.pos_of_ne_zero e) ((ZMod.natCast_eq_zero_iff _ _).1 hH)
        omega
      exact ex ⟨by omega, (ZMod.natCast_eq_zero_iff _ _).1 bad.2⟩
  · intro k _ ke
    simpa only [Int.cast_neg, Int.cast_natCast] using S.lead_blank (-(k : ℤ))
      (by push_cast; omega) (by omega)
  · intro z
    have e := S.reflect 0 hb z
    simpa only [Nat.cast_zero, zero_sub, Nat.cast_add, sub_add_eq_sub_sub, sub_sub_cancel_left]
      using e
  · intro t per
    have hd := S.lead_least t (fun x => per x)
    rw [← ZMod.natCast_zmod_val t, ZMod.natCast_eq_zero_iff]
    exact hd

private theorem reduced_weight_zero {A : Diagram} (hA : IsConnectedSkew A) : coeff 0 (wS hA) = 1 := by
  rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, wS, map_mul, uS, uS,
    PowerSeries.constantCoeff_mk, PowerSeries.constantCoeff_mk, uA_zero, uA_zero, mul_one]

/-- The calibrated genuine matched child inherits every fitted positive-column
raw sample in the strict leading row range, for general displacement H. -/
theorem reduced_wide_child_fitted_prefix {F B E E' : Diagram}
    {N H b c d a l i : ℕ} [NeZero b] {h : Coequal F B N} {Fu : ℕ → ZMod b → HField}
    (S : ShorterLists h H b c d Fu) (M : Matched (D := E) (D' := E') h.turn a l)
    (nu : ∀ s, 0 < s → s < b → coeff s (M.left.nu h.left) = 0)
    (mu : ∀ s, 0 < s → s < b → coeff s (M.left.mu h.left) = 0)
    (i0 : 0 < i) (iFit : i + (H + c) < l) :
    ∀ u < b, u < i + (H + c) →
      (u = H → ¬b ∣ i) →
      ent M.coequal.xM i (l - (i + (H + c) - u)) = Fu u i := by
  let e := H + c
  have reach : h.turn.ReachLE e := fun x y _ _ below => S.reach x y (by dsimp [e] at *; omega)
  have childReach := M.reach_interior reach
  have units := commonUnits_item (g := b) (n := b) M.left h.left nu mu le_rfl
  have weights : ∀ t < b, coeff t (wS M.coequal.left) = coeff t (wS h.turn.left) := by
    intro t tb
    rw [wS, wS, PowerSeries.coeff_mul, PowerSeries.coeff_mul]
    refine sum_congr rfl fun p hp => ?_
    have pp := Finset.HasAntidiagonal.mem_antidiagonal.1 hp
    simp only [uS, PowerSeries.coeff_mk]
    rw [units.left _ (by omega), units.right _ (by omega)]
  have fitN : i + e < N := by
    have childFit := h.turn.span_left ▸ M.left.lt_span
    omega
  have raw : ∀ u < b, u < i + e → M.coequal.rx i (i + e - u) =
      h.turn.rx i (i + e - u) := by
    intro u
    induction u using Nat.strong_induction_on with
    | _ u ih =>
      intro ub ui
      let k : ℕ+ := ⟨i + e - u, by omega⟩
      have kc : (k : ℕ) = i + e - u := rfl
      have ambient := h.turn.qdiff_eq_sum reach (i := i) (by omega) k (by omega)
        (n := u + 1) (by omega)
      have intrinsic := M.coequal.qdiff_eq_sum childReach (i := i) (by omega) k (by omega)
        (n := u + 1) (by omega)
      have eq := intrinsic.symm.trans ((M.reach_raw reach i0 iFit k).trans ambient)
      have tail : ∑ t ∈ range u, M.coequal.rx i (k + (t + 1)) *
          coeff (t + 1) (wS M.coequal.left) =
          ∑ t ∈ range u, h.turn.rx i (k + (t + 1)) *
            coeff (t + 1) (wS h.turn.left) := by
        refine sum_congr rfl fun t ht => ?_
        have tu := mem_range.mp ht
        rw [weights _ (by omega), kc,
          show i + e - u + (t + 1) = i + e - (u - (t + 1)) by omega,
          ih _ (by omega) (by omega) (by omega)]
      rw [sum_range_succ', sum_range_succ', tail, add_left_cancel_iff] at eq
      rw [reduced_weight_zero M.coequal.left, reduced_weight_zero h.turn.left, mul_one, mul_one] at eq
      simpa only [add_zero, kc] using eq
  intro u ub ui off
  have sample := S.lists u ub i i0 (by dsimp [e] at *; omega)
    (by dsimp [e] at *; omega) off (by omega)
  have rhs := raw u ub ui
  unfold Coequal.rx at rhs
  rw [rhs]
  change ent h.turn.xM i (N - (i + (H + c) - u)) = Fu u i
  rw [show N - (i + (H + c) - u) = N + u - (H + c) - i by dsimp [e] at *; omega]
  exact sample

/-- The actual heat relation at a fitted raw row, with all higher columns
removed only by the proved reach. -/
private theorem reduced_rx_heat_sum {A C : Diagram} {N e i : ℕ}
    (h : Coequal A C N) (r : h.ReachLE e) (fit : i + e < N) :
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

/-- The first actual zero-column contact is inherited by the calibrated child
when its row is off the b-grid; no missing input is filled. -/
theorem reduced_wide_child_zero_contact {F B E E' : Diagram}
    {N H b c d a l i : ℕ} [NeZero b] {h : Coequal F B N} {Fu : ℕ → ZMod b → HField}
    (S : ShorterLists h H b c d Fu) (M : Matched (D := E) (D' := E') h.turn a l)
    (nu : ∀ s, 0 < s → s < b → coeff s (M.left.nu h.left) = 0)
    (mu : ∀ s, 0 < s → s < b → coeff s (M.left.mu h.left) = 0)
    (i0 : 0 < i) (iFit : i + (H + c) < l) (ib : i + (H + c) < b) :
    ent M.coequal.xM i l = Fu (i + (H + c)) i := by
  have off : ¬b ∣ i := Nat.not_dvd_of_pos_of_lt i0 (by omega)
  let e := H + c
  have reach : h.turn.ReachLE e := fun x y _ _ below => S.reach x y (by dsimp [e] at *; omega)
  have childReach := M.reach_interior reach
  have fitN : i + e < N := by
    have childFit := h.turn.span_left ▸ M.left.lt_span
    omega
  have units := commonUnits_item (g := b) (n := b) M.left h.left nu mu le_rfl
  have weights : ∀ t < b, coeff t (wS M.coequal.left) = coeff t (wS h.turn.left) := by
    intro t tb
    rw [wS, wS, PowerSeries.coeff_mul, PowerSeries.coeff_mul]
    refine sum_congr rfl fun p hp => ?_
    have pp := Finset.HasAntidiagonal.mem_antidiagonal.1 hp
    simp only [uS, PowerSeries.coeff_mk]
    rw [units.left _ (by omega), units.right _ (by omega)]
  have coefficient : ∀ t < b, coeff t (wS M.coequal.left * hS) =
      coeff t (wS h.turn.left * hS) := by
    intro t tb
    rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
    refine sum_congr rfl fun p hp => ?_
    have pp := Finset.HasAntidiagonal.mem_antidiagonal.1 hp
    rw [weights _ (by omega)]
  have base := (reduced_rx_heat_sum M.coequal childReach iFit).trans
    (reduced_rx_heat_sum h.turn reach fitN).symm
  have zerom := Slab.constantCoeff_heatW M.coequal
  have zeroh := Slab.constantCoeff_heatW h.turn
  change coeff 0 (wS M.coequal.left * hS) = 1 at zerom
  change coeff 0 (wS h.turn.left * hS) = 1 at zeroh
  have tail : ∑ k ∈ range (i + e), M.coequal.rx i (k + 1) *
      coeff (k + 1) (wS M.coequal.left * hS) =
      ∑ k ∈ range (i + e), h.turn.rx i (k + 1) *
        coeff (k + 1) (wS h.turn.left * hS) := by
    refine sum_congr rfl fun k hk => ?_
    have ki := mem_range.mp hk
    let u := i + e - (k + 1)
    have uFit : u < b := by dsimp [u]; omega
    have uLow : u < i + e := by dsimp [u]; omega
    have comparison := reduced_wide_child_fitted_prefix S M nu mu i0 iFit u uFit uLow (fun _ => off)
    have sample := S.lists u uFit i i0 (by dsimp [u, e]; omega)
      (by dsimp [u, e]; omega) (fun _ => off) (by omega)
    have both : M.coequal.rx i (k + 1) = h.turn.rx i (k + 1) := by
      unfold Coequal.rx
      have column : i + (H + c) - u = k + 1 := by dsimp [u, e]; omega
      rw [column] at comparison
      rw [comparison]
      have equal : N - (k + 1) = N + u - (H + c) - i := by dsimp [u, e]; omega
      rw [equal]
      exact sample.symm
    rw [coefficient _ (by omega), both]
  rw [sum_range_succ', sum_range_succ', tail, zerom, zeroh, mul_one, mul_one,
    add_left_cancel_iff] at base
  have sample := S.lists (i + e) (by dsimp [e] at *; omega) i i0 (by dsimp [e]; omega)
    (by dsimp [e] at *; omega) (fun _ => off) (by omega)
  unfold Coequal.rx at base
  have sample' : ent h.turn.xM i N = Fu (i + (H + c)) i := by
    simpa only [show N + (i + e) - (H + c) - i = N by dsimp [e]; omega] using sample
  simpa only [Nat.sub_zero, ← sample'] using base

/-- The remaining unproved child reads are the actual right-edge rows, where
the leading column is no longer strictly inside the child. -/
def ReducedWideRightEdgeInputs {F B E E' : Diagram} {N H b c a l : ℕ}
    (h : Coequal F B N) (Fu : ℕ → ZMod b → HField)
    (M : Matched (D := E) (D' := E') h.turn a l) : Prop :=
  ∀ u < b, ∀ i, 0 < i → i + (H + c) ≥ l →
    u ≤ H + c + i → i + (H + c) < l + u →
    (u = H → ¬b ∣ i) → i ≤ l →
    ent M.coequal.xM i (l + u - (H + c) - i) = Fu u i

/-- Every real right-edge sample is the skew mate of a strictly fitted
positive-row sample in the same calibrated child. -/
theorem reduced_wide_child_right_edge {F B E E' : Diagram}
    {N H b c d a l : ℕ} [NeZero b] {h : Coequal F B N} {Fu : ℕ → ZMod b → HField}
    (S : ShorterLists h H b c d Fu) (M : Matched (D := E) (D' := E') h.turn a l)
    (phase : (l : ZMod b) = c) (length : 2 * b + c ≤ l)
    (nu : ∀ s, 0 < s → s < b → coeff s (M.left.nu h.left) = 0)
    (mu : ∀ s, 0 < s → s < b → coeff s (M.left.mu h.left) = 0) :
    ReducedWideRightEdgeInputs (H := H) (c := c) h Fu M := by
  have b0 := Nat.pos_of_ne_zero (NeZero.ne b)
  have db := Nat.le_of_dvd b0 S.dvd
  have Hb : H < b := by have := S.step; omega
  intro u ub i i0 edge lo hi off il
  let j := l + u - (H + c) - i
  have sum : i + j + (H + c) = l + u := by dsimp [j]; omega
  have j0 : 0 < j := by dsimp [j]; omega
  have jb : j < b := by omega
  have jFit : j + (H + c) < l := by omega
  have joff : ¬b ∣ j := Nat.not_dvd_of_pos_of_lt j0 jb
  have jClass : (j : ZMod b) = (u : ZMod b) - H - i := by
    have cast := congrArg (Nat.cast : ℕ → ZMod b) sum
    push_cast [phase] at cast
    linear_combination cast
  have childRead : ent M.coequal.xM j i = Fu u j := by
    by_cases strict : i < l
    · have read := reduced_wide_child_fitted_prefix S M nu mu j0 jFit u ub
        (by omega) (fun _ => joff)
      have col : l - (j + (H + c) - u) = i := by omega
      rwa [col] at read
    · have ieq : i = l := by omega
      have contact := reduced_wide_child_zero_contact S M nu mu j0 jFit (by omega)
      have ueq : u = j + (H + c) := by omega
      simpa only [ieq, ueq] using contact
  have reflected := S.reflect u ub (i : ZMod b)
  rw [← jClass] at reflected
  change ent M.coequal.xM i j = Fu u i
  rw [M.coequal.ent_skew, childRead, reflected, neg_neg]

/-- The exact right-edge input, together with the checked prefix and genuine
zero contacts, is sufficient for every raw child list read. -/
theorem reduced_wide_child_all_lists_of_right_edge {F B E E' : Diagram}
    {N H b c d a l : ℕ} [NeZero b] {h : Coequal F B N} {Fu : ℕ → ZMod b → HField}
    (S : ShorterLists h H b c d Fu) (M : Matched (D := E) (D' := E') h.turn a l)
    (nu : ∀ s, 0 < s → s < b → coeff s (M.left.nu h.left) = 0)
    (mu : ∀ s, 0 < s → s < b → coeff s (M.left.mu h.left) = 0)
    (boundary : ReducedWideRightEdgeInputs (H := H) (c := c) h Fu M) :
    ∀ u < b, ∀ i, 0 < i → u ≤ H + c + i → i + (H + c) < l + u →
      (u = H → ¬b ∣ i) → i ≤ l →
      ent M.coequal.xM i (l + u - (H + c) - i) = Fu u i := by
  intro u ub i i0 lo hi off il
  by_cases edge : i + (H + c) ≥ l
  · exact boundary u ub i i0 edge lo hi off il
  have iFit : i + (H + c) < l := by omega
  by_cases ui : u < i + (H + c)
  · have read := reduced_wide_child_fitted_prefix S M nu mu i0 iFit u ub ui off
    have e : l - (i + (H + c) - u) = l + u - (H + c) - i := by omega
    rwa [e] at read
  · have eq : u = i + (H + c) := by omega
    have read := reduced_wide_child_zero_contact S M nu mu i0 iFit (by omega)
    simpa only [eq, show l + (i + (H + c)) - (H + c) - i = l by omega] using read

/-- The actual calibrated child inherits the complete same-profile shorter lists,
including the zero-column contact and the genuine right-edge reflection. -/
theorem reduced_wide_child_shorter_lists {F B E E' : Diagram}
    {N H b c d a l : ℕ} [NeZero b] {h : Coequal F B N} {Fu : ℕ → ZMod b → HField}
    (S : ShorterLists h H b c d Fu) (M : Matched (D := E) (D' := E') h.turn a l)
    (phase : (l : ZMod b) = c) (length : 2 * b + c ≤ l)
    (nu : ∀ s, 0 < s → s < b → coeff s (M.left.nu h.left) = 0)
    (mu : ∀ s, 0 < s → s < b → coeff s (M.left.mu h.left) = 0) :
    ShorterLists M.coequal.turn H b c d Fu := by
  have reach : h.turn.ReachLE (H + c) := fun i j _ _ below => S.reach i j (by omega)
  have childReach := M.reach_interior reach
  have turnback : M.coequal.turn.turn.xM = M.coequal.xM := by
    have s := cM_rotate M.coequal.right M.coequal.span_right M.coequal.span_rightT
    have t := cM_rotate M.coequal.turn.right M.coequal.turn.span_right
      M.coequal.turn.span_rightT
    unfold Coequal.xM
    rw [t, s, Matrix.transpose_transpose]
  have edge := reduced_wide_child_right_edge S M phase length nu mu
  have all := reduced_wide_child_all_lists_of_right_edge S M nu mu edge
  refine {
    width := S.width
    step := S.step
    dvd := S.dvd
    span := ⟨by omega, ?_⟩
    reach := ?_
    lists := ?_
    reflect := S.reflect
    lead_period := S.lead_period
    lead_least := S.lead_least
    lead_blank := S.lead_blank
    lower_blank := S.lower_blank }
  · rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub (by omega), phase, sub_self]
  · intro i j below
    rw [turnback]
    exact childReach i j (by omega) (by omega) (by omega)
  · intro u ub i i0 lo hi off il
    rw [turnback]
    exact all u ub i i0 lo hi off il

/-- A real wide item at the least step has an actual matched child on the turned
comparison, calibrated units and cuts, and a genuine smaller-span induction alternative.
No short-item premise and no ambient chart conclusion is used. -/
theorem reduced_least_wide_actual_child {F B : Diagram} {N H Q b c a l : ℕ}
    [NeZero b] {h : Coequal F B N} {Fu : ℕ → ZMod b → HField}
    (FM : FirstMarkBelow N) (S : ShorterLists h H b c b Fu)
    (headF : NaturalHead F N Q c b)
    (pos : IsPositiveItem (wordX F) (wordY F) a (a + l))
    (fit : a + l < N) (wide : b + c < l) :
    ∃ (E E' : Diagram) (M : Matched (D := E) (D' := E') h.turn a l),
      IsPositiveItem (wordX (rotate B)) (wordY (rotate B)) a (a + l) ∧
      b ∣ a ∧ (l : ZMod b) = c ∧ 2 * b + c ≤ l ∧
      (∀ s, 0 < s → s < b → coeff s (M.left.nu h.left) = 0) ∧
      (∀ s, 0 < s → s < b → coeff s (M.left.mu h.left) = 0) ∧
      Slab.CommonUnits h.left M.left.connected b ∧ IsCut E c ∧
      ShorterLists M.coequal.turn H b c b Fu ∧ OffsetGrowth Fu H b b ∧
      M.coequal.ReachLE (H + c) ∧
      IsCut F (a - 1) ∧ IsCut F (a + l) ∧
      IsCut (rotate B) (a - 1) ∧ IsCut (rotate B) (a + l) ∧
      (a + l ≤ Q - 1 ∨ Q + c < a) ∧
      (Q - a = 0 ∨ l < Q - a) ∧
      (IsTranslate E E' ∨ IsTranslate (rotate E) E' ∨
        ∃ χ : Chart, χ.IsProperLegal ∧ χ.IsChartOf E) := by
  have b0 := Nat.pos_of_ne_zero (NeZero.ne b)
  have step := S.step
  have c0 := S.width
  have e_le : H + c < l := by omega
  obtain ⟨E, I⟩ := exists_itemOf h.left pos (by rw [h.span_left]; exact fit)
  rw [Nat.add_sub_cancel_left] at I
  have lead := reduced_least_leading_cycle h S
  have lists := reduced_least_full_lists h S
  obtain ⟨ab, phase, length, nu, mu⟩ := lead.proper_alignment_full lists I pos wide
  have reach : h.turn.ReachLE (H + c) := fun i j _ _ below => S.reach i j (by omega)
  obtain ⟨E', M, matchPos⟩ := h.turn.reach_match_item reach I pos e_le
  have eqI : M.left = I := Subsingleton.elim _ _
  have nuM : ∀ s, 0 < s → s < b → coeff s (M.left.nu h.left) = 0 := by
    simpa only [eqI] using nu
  have muM : ∀ s, 0 < s → s < b → coeff s (M.left.mu h.left) = 0 := by
    simpa only [eqI] using mu
  have units := commonUnits_item M.left h.left nuM muM le_rfl
  have childLists := reduced_wide_child_shorter_lists S M phase length nuM muM
  obtain ⟨K, Kb, _, _, initialWords⟩ :=
    exists_common_prefix (g := b) h.left M.left.connected h.span_left M.left.span_eq
      (by omega) (by omega) (fun k hk => (units.left k hk).symm)
  have childInitial : IsCut E c := by
    refine ⟨by rw [M.left.span_eq]; omega, ?_⟩
    have height : heightB E c = heightB F c := by
      unfold heightB wordHeight
      refine Finset.sum_congr rfl fun k hk => ?_
      have w := initialWords k (by have := Finset.mem_range.mp hk; omega)
      rw [w.1, w.2]
    exact height.trans headF.initial_cut
  have hQ : a + l ≤ Q - 1 ∨ Q + c < a := by
    by_cases before : a + l ≤ Q - 1
    · exact Or.inl before
    · right
      have beforeHead : Q - 1 < a := by
        by_contra bad
        have above := pos.above (Q - 1) (by omega) (by omega)
        have cut := headF.cut_before
        change wordHeight (wordX F) (wordY F) (Q - 1) = 1 at cut
        omega
      by_contra bad
      have above := pos.above (Q + c) (by omega) (by omega)
      have cut := headF.cut_after
      change wordHeight (wordX F) (wordY F) (Q + c) = 1 at cut
      omega
  refine ⟨E, E', M, matchPos, ab, phase, length, nuM, muM, units, childInitial,
    childLists, OffsetGrowth.base, M.reach_interior reach, M.left.cut_left, M.left.cut_right,
    M.right.cut_left, M.right.cut_right, hQ, by rcases hQ with h | h <;> omega, ?_⟩
  by_cases same : IsTranslate E E'
  · exact Or.inl same
  by_cases turned : IsTranslate (rotate E) E'
  · exact Or.inr (Or.inl turned)
  · right
    right
    have nonrot : IsNonrotationPair E E' :=
      ⟨M.coequal.left, M.coequal.right, M.coequal.schur, same, turned⟩
    exact FM l (by have := pos.one_le; omega) E E' nonrot M.left.span_eq

/-- A genuine wide child shorter than five periods cannot meet the room clause
of the existing natural-head two-offset consumer at any admissible pitch. -/
theorem reduced_wide_child_head_room_obstruction {l b c : ℕ} (short : l < 5 * b + c) :
    ¬∃ q : ℕ, b ≤ q ∧ 2 * q + 3 * b + c ≤ l := by
  rintro ⟨q, bq, room⟩
  omega

/-- On the same selected `b<Q` witness, the least-step wide branch yields
an actual calibrated child and the honest smaller-span induction alternative. -/
theorem selected_reduced_least_wide_child {F B : Diagram} {m c n Q t q₀ : ℕ}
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
        (boxX X' m φ) (boxY Y' m φ (m - n)) ∧ b ∣ Q ∧
      (b < Q → d = b →
        ∀ a l, IsPositiveItem (wordX F) (wordY F) a (a + l) → a + l < m + c →
          b + c < l →
          ∃ (E E' : Diagram) (M : Matched (D := E) (D' := E') h.turn a l),
            IsPositiveItem (wordX (rotate B)) (wordY (rotate B)) a (a + l) ∧
            b ∣ a ∧ (l : ZMod b) = c ∧ 2 * b + c ≤ l ∧
            (∀ s, 0 < s → s < b → coeff s (M.left.nu h.left) = 0) ∧
            (∀ s, 0 < s → s < b → coeff s (M.left.mu h.left) = 0) ∧
            Slab.CommonUnits h.left M.left.connected b ∧ IsCut E c ∧
            ShorterLists M.coequal.turn (m - n) b c b Fu ∧
            OffsetGrowth Fu (m - n) b b ∧ M.coequal.ReachLE (m - n + c) ∧
            IsCut F (a - 1) ∧ IsCut F (a + l) ∧
            IsCut (rotate B) (a - 1) ∧ IsCut (rotate B) (a + l) ∧
            (a + l ≤ Q - 1 ∨ Q + c < a) ∧
            (Q - a = 0 ∨ l < Q - a) ∧
            (IsTranslate E E' ∨ IsTranslate (rotate E) E' ∨
              ∃ χ : Chart, χ.IsProperLegal ∧ χ.IsChartOf E)) := by
  obtain ⟨X', Y', φ, d, G, b, Fu, ch, TL, bQ, projected, selected⟩ :=
    selected_reduced_four_natural_heads FM OB pair c0 nm lose data interior gcd
  refine ⟨X', Y', φ, d, G, b, Fu, ch, TL, bQ, ?_⟩
  intro small least a l pos fit wide
  obtain ⟨S, growth, half, headF, headB, headRF, headRB⟩ := selected small
  have b0 : 0 < b := Nat.pos_of_dvd_of_pos bQ data.lag_pos
  let : NeZero b := ⟨Nat.ne_of_gt b0⟩
  have Sb : ShorterLists h (m - n) b c b Fu := by simpa only [least] using S
  exact reduced_least_wide_actual_child FM Sb headF pos fit wide

end SkewExistenceAyb.Offsets
