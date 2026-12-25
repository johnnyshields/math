/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-coframe-rigidity/lean/SkewCoframeRigidity/RowCap/Step.lean (the cited common cut window of the coframe paper)
import SkewCoframeRigidity.RowCap.Exchange

/-!
# Adjacent-prefix increments

Formalizes the first unresolved pair in «Cap rigidity and coframe comparison»
(`sec:fixed-caps`, `sc:row-cap-prefix`).
-/

namespace SkewCoframeRigidity.RowCap.Flags

open SkewCofactorIndependence

variable {m : ℕ} (J : Flags (m + 1))

private theorem exchangeB_feasible (i : Fin (m + 1)) : J.y i.succ ≤ J.x i.castSucc :=
  J.adjacent i

private theorem exchangeW_mono {c : ℤ} (hc : 0 < c) :
    StrictMono (Fin.cons (J.y 0 - c) (J.y ∘ Fin.castSucc) : Fin (m + 2) → ℤ) := by
  apply Fin.strictMono_iff_lt_succ.mpr
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp only [Fin.castSucc_zero, Fin.cons_zero, Fin.cons_succ, Function.comp_apply]
    have h := J.y_zero
    linarith
  · simp only [Fin.castSucc_succ, Fin.cons_succ, Function.comp_apply]
    exact J.y_strictMono (show j.castSucc.castSucc < j.castSucc.succ from Nat.lt_succ_self j.val)

private theorem exchangeW_feasible {c : ℤ} (hc : 0 < c) (i : Fin (m + 2)) :
    Fin.cons (α := fun _ => ℤ) (J.y 0 - c) (J.y ∘ Fin.castSucc) i ≤ J.x i := by
  refine Fin.cases ?_ (fun j => ?_) i
  · simp only [Fin.cons_zero]
    linarith [J.diag_pos 0]
  · simp only [Fin.cons_succ, Function.comp_apply]
    exact (J.y_strictMono (show j.castSucc < j.succ from Nat.lt_succ_self j.val)).le.trans
      (J.diag_pos j.succ).le

private theorem castSucc_lt {r : ℕ} {i j : Fin r} (h : i < j) :
    i.castSucc < j.castSucc := h

private theorem succ_lt_succ {r : ℕ} {i j : Fin r} (h : i < j) : i.succ < j.succ :=
  Nat.succ_lt_succ h

private theorem exchangeB_initial :
    Base.initialForm sqWeight J.exchangeB.det =
      ∏ i : Fin (m + 1), complete (J.x i.castSucc - J.y i.succ) :=
  board_initial (fun _ _ h => J.x_strictMono (castSucc_lt h))
    (fun _ _ h => J.y_strictMono (succ_lt_succ h)) J.exchangeB_feasible

private theorem exchangeW_initial {c : ℤ} (hc : 0 < c) :
    Base.initialForm sqWeight (J.exchangeW c).det = complete (J.x 0 + c) *
      ∏ i : Fin (m + 1), complete (J.x i.succ - J.y i.castSucc) := by
  rw [exchangeW, board_initial J.x_strictMono (J.exchangeW_mono hc) (J.exchangeW_feasible hc),
    Fin.prod_univ_succ]
  simp [J.y_zero]

private theorem exchangeB_cost : Base.leastWeight sqWeight J.exchangeB.det =
    ∑ i : Fin (m + 1), ((J.x i.castSucc : ℝ) - (J.y i.succ : ℝ)) ^ 2 :=
  board_cost (fun _ _ h => J.x_strictMono (castSucc_lt h))
    (fun _ _ h => J.y_strictMono (succ_lt_succ h)) J.exchangeB_feasible

private theorem exchangeW_cost {c : ℤ} (hc : 0 < c) :
    Base.leastWeight sqWeight (J.exchangeW c).det = ((J.x 0 : ℝ) + c) ^ 2 +
      ∑ i : Fin (m + 1), ((J.x i.succ : ℝ) - (J.y i.castSucc : ℝ)) ^ 2 := by
  rw [exchangeW, board_cost J.x_strictMono (J.exchangeW_mono hc) (J.exchangeW_feasible hc),
    Fin.sum_univ_succ]
  simp [J.y_zero]

private theorem exchangeB_det_ne_zero : J.exchangeB.det ≠ 0 :=
  board_det_ne_zero (fun _ _ h => J.x_strictMono (castSucc_lt h))
    (fun _ _ h => J.y_strictMono (succ_lt_succ h)) J.exchangeB_feasible

private theorem exchangeW_det_ne_zero {c : ℤ} (hc : 0 < c) : (J.exchangeW c).det ≠ 0 :=
  board_det_ne_zero J.x_strictMono (J.exchangeW_mono hc) (J.exchangeW_feasible hc)

private theorem ratio_sub_prefix (c : ℤ) :
    J.ratio c - (J.prefix m (Nat.le_succ m)).ratio c =
      toFrac (J.exchangeB.det * (J.exchangeW c).det) /
        toFrac (J.whole * (J.prefix m (Nat.le_succ m)).whole) := by
  rw [← J.cap_prefix_exchange c]
  have hJ := toFrac_ne_zero.mpr J.whole_ne_zero
  have hP := toFrac_ne_zero.mpr (J.prefix m (Nat.le_succ m)).whole_ne_zero
  simp only [ratio, map_mul, map_sub]
  field_simp

/-- Positive row-cap cost of adding the final pair of flags to its predecessor. -/
noncomputable def stepCost (c : ℤ) : ℝ :=
  ((J.x 0 : ℝ) + c) ^ 2 +
    (∑ i : Fin (m + 1), (((J.x i.castSucc : ℝ) - (J.y i.succ : ℝ)) ^ 2 +
      ((J.x i.succ : ℝ) - (J.y i.castSucc : ℝ)) ^ 2 -
      2 * ((J.x i.castSucc : ℝ) - (J.y i.castSucc : ℝ)) ^ 2)) -
    ((J.x (Fin.last (m + 1)) : ℝ) - (J.y (Fin.last (m + 1)) : ℝ)) ^ 2

lemma fracVal_step {c : ℤ} (hc : 0 < c) :
    fracVal (J.ratio c - (J.prefix m (Nat.le_succ m)).ratio c) = (J.stepCost c : WithTop ℝ) := by
  rw [J.ratio_sub_prefix, fracVal_div _ _ (mul_ne_zero J.whole_ne_zero
    (J.prefix m (Nat.le_succ m)).whole_ne_zero),
    Base.monomialValuation_eq_coe
      (mul_ne_zero J.exchangeB_det_ne_zero (J.exchangeW_det_ne_zero hc)),
    ← WithTop.coe_add, Base.leastWeight_mul J.exchangeB_det_ne_zero (J.exchangeW_det_ne_zero hc),
    Base.leastWeight_mul J.whole_ne_zero (J.prefix m (Nat.le_succ m)).whole_ne_zero,
    J.exchangeB_cost, J.exchangeW_cost hc, J.whole_cost, (J.prefix m (Nat.le_succ m)).whole_cost,
    Fin.sum_univ_castSucc (f := fun i : Fin (m + 2) => ((J.x i : ℝ) - (J.y i : ℝ)) ^ 2)]
  apply congrArg (fun v : ℝ => (v : WithTop ℝ))
  have hp : (∑ i : Fin (m + 1),
      (((J.prefix m (Nat.le_succ m)).x i : ℝ) - ((J.prefix m (Nat.le_succ m)).y i : ℝ)) ^ 2) =
      ∑ i : Fin (m + 1), ((J.x i.castSucc : ℝ) - (J.y i.castSucc : ℝ)) ^ 2 := rfl
  rw [hp, stepCost, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

lemma fracInitial_step {c : ℤ} (hc : 0 < c) :
    fracInitial (J.ratio c - (J.prefix m (Nat.le_succ m)).ratio c) =
      J.prefixFactor c m (Nat.le_succ m) *
        (toFrac (complete (J.x (Fin.last m).castSucc - J.y (Fin.last m).succ)) *
          toFrac (complete (J.x (Fin.last m).succ - J.y (Fin.last m).castSucc)) /
          toFrac (complete (J.x (Fin.last m).succ - J.y (Fin.last m).succ))) := by
  rw [J.ratio_sub_prefix, fracInitial_div _ _ (mul_ne_zero J.whole_ne_zero
    (J.prefix m (Nat.le_succ m)).whole_ne_zero),
    Base.initialForm_mul J.exchangeB_det_ne_zero (J.exchangeW_det_ne_zero hc),
    Base.initialForm_mul J.whole_ne_zero (J.prefix m (Nat.le_succ m)).whole_ne_zero,
    J.exchangeB_initial, J.exchangeW_initial hc, J.whole_initial,
    (J.prefix m (Nat.le_succ m)).whole_initial, Fin.prod_univ_castSucc (n := m + 1),
    Fin.prod_univ_castSucc (n := m), Fin.prod_univ_castSucc (n := m), prefixFactor, factor,
    Finset.prod_mul_distrib]
  simp only [map_mul, map_prod]
  let d := ∏ i : Fin (m + 1), toFrac (complete (J.x i.castSucc - J.y i.castSucc))
  let e := ∏ i : Fin m, toFrac (complete (J.x i.castSucc.castSucc - J.y i.castSucc.succ))
  let l := ∏ i : Fin m, toFrac (complete (J.x i.castSucc.succ - J.y i.castSucc.castSucc))
  let k := Fin.last m
  let a := toFrac (complete (J.x k.succ - J.y k.succ))
  let e₀ := toFrac (complete (J.x k.castSucc - J.y k.succ))
  let l₀ := toFrac (complete (J.x k.succ - J.y k.castSucc))
  let f := toFrac (complete (J.x 0 + c))
  change ((e * e₀) * (f * (l * l₀))) / ((d * a) * d) =
    (f * (e * l)) / d ^ 2 * (e₀ * l₀ / a)
  simp only [div_eq_mul_inv, mul_inv_rev, pow_two]
  ring

/-- Consecutive differences have strictly increasing cost by the strict squared Monge gap. -/
lemma stepCost_lt_append (L : Flags (m + 2)) (c : ℤ) :
    (L.prefix (m + 1) (Nat.le_succ _)).stepCost c < L.stepCost c := by
  rw [stepCost, stepCost, Fin.sum_univ_castSucc (n := m + 1)]
  simp only [«prefix»]
  let i : Fin (m + 2) := Fin.last (m + 1)
  have hx : (L.x i.castSucc : ℝ) < L.x i.succ := by
    exact_mod_cast L.x_strictMono (show i.castSucc < i.succ from Nat.lt_succ_self i.val)
  have hy : (L.y i.castSucc : ℝ) < L.y i.succ := by
    exact_mod_cast L.y_strictMono (show i.castSucc < i.succ from Nat.lt_succ_self i.val)
  have h := mul_pos (sub_pos.mpr hx) (sub_pos.mpr hy)
  let x : ℝ := L.x i.castSucc
  let y : ℝ := L.y i.castSucc
  let x' : ℝ := L.x i.succ
  let y' : ℝ := L.y i.succ
  let t : ℝ := ((L.x 0 : ℝ) + c) ^ 2
  let S := ∑ j : Fin (m + 1),
    (((L.x j.castSucc.castSucc : ℝ) - (L.y j.castSucc.succ : ℝ)) ^ 2 +
      ((L.x j.castSucc.succ : ℝ) - (L.y j.castSucc.castSucc : ℝ)) ^ 2 -
      2 * ((L.x j.castSucc.castSucc : ℝ) - (L.y j.castSucc.castSucc : ℝ)) ^ 2)
  change t + S - (x - y) ^ 2 <
    t + (S + ((x - y') ^ 2 + (x' - y) ^ 2 - 2 * (x - y) ^ 2)) - (x' - y') ^ 2
  change 0 < (x' - x) * (y' - y) at h
  nlinarith only [h]

end SkewCoframeRigidity.RowCap.Flags
