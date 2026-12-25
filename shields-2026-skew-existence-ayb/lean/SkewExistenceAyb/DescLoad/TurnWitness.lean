/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.DescLoad.TurnItem
import SkewExistenceAyb.Coefficient.LagCorner

/-!
# Witnesses for the covering sum of `eq:last-cutoff`

Two separate witnesses.  A ribbon which is not its own turn has a nonzero matrix `Y` against its
turn.  The rectangle of two rows of three cells has a positive covering which contributes to the
covering sum: all hypotheses of `turns_of_shift` and `covering_sum_of_shift` hold on it, with
`Y = 0`.  No instance with both `Y ≠ 0` and a contributing covering is given.
-/

namespace SkewExistenceAyb.DescLoad

open Finset Matrix SkewGluing SkewRestorationClock.Words SkewExistenceAyb
  SkewExistenceAyb.LastColumn SkewExistenceAyb.ForceInputs
open PowerSeries (coeff)

/-- On a diagram with a cut at every position, the diagonal of the kernel is `-1` on the tests. -/
theorem kernelEntry_diag_of_cuts {A : Diagram} (hA : IsConnectedSkew A) {N i : ℕ}
    (hN : span A = N) (cuts : ∀ c < N, IsCut A c) (iN : i ≤ N) (test : i ∈ boundaryY A)
    (i0 : i ≠ 0) : kernelEntry hA hN i i = -1 := by
  have i1 : i < N + 1 := by omega
  set y : Fin (N + 1) := ⟨i, i1⟩ with hy
  have yv : y.val = i := rfl
  have zero : ∀ p q : Fin (N + 1), p.val < q.val → lM hA hN p q = 0 := fun p q pq => by
    have := q.isLt
    exact lM_eq_zero_of_cut hA hN (cuts p.val (by omega)) le_rfl pq
  have unit : lM hA hN y y = 1 := by
    have h := (isProperInv_lM hA hN).left y y test i0 test i0
    rw [Matrix.one_apply_eq, mul_apply, sum_eq_single y] at h
    · simpa [toep, hS, hK, hPos] using h
    · intro q _ qy
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne qy) with c | c
      · have : toep N hS q y = 0 := by
          simp only [toep, of_apply, Fin.le_def]
          rw [ite_eq_right (by omega)]
        rw [this, mul_zero]
      · rw [zero y q c, zero_mul]
    · simp
  have c1 : PowerSeries.constantCoeff (uS hA)⁻¹ = 1 := by
    rw [PowerSeries.constantCoeff_inv, Coefficient.constantCoeff_uS_one hA, inv_one]
  have c2 : PowerSeries.constantCoeff (rightUnit hA)⁻¹ = 1 := by
    rw [PowerSeries.constantCoeff_inv, rightUnit,
      Coefficient.constantCoeff_uS_one (isConnectedSkew_rotate hA), inv_one]
  have h := congrFun (congrFun (kernelM_eq hA hN) y) y
  change kernelEntry hA hN i i = _ at h
  rw [h, Matrix.neg_apply, mul_apply, sum_eq_single y, mul_apply, sum_eq_single y, unit]
  · simp [toep, c1, c2]
  · intro p _ py
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne py) with c | c
    · rw [zero p y c, mul_zero]
    · have : toep N (uS hA)⁻¹ y p = 0 := by
        simp only [toep, of_apply, Fin.le_def]
        rw [ite_eq_right (by omega)]
      rw [this, zero_mul]
  · simp
  · intro q _ qy
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne qy) with c | c
    · have : toep N (rightUnit hA)⁻¹ q y = 0 := by
        simp only [toep, of_apply, Fin.le_def]
        rw [ite_eq_right (by omega)]
      rw [this, mul_zero]
    · rw [mul_apply, sum_eq_zero, zero_mul]
      intro p _
      by_cases pi : p.val ≤ i
      · rw [zero p q (by omega), mul_zero]
      · have : toep N (uS hA)⁻¹ y p = 0 := by
          simp only [toep, of_apply, Fin.le_def]
          rw [ite_eq_right pi]
        rw [this, zero_mul]
  · simp

/-! ## A nonzero `Y` -/

/-- The ribbon of composition `(2, 1)`. -/
def hook : Diagram := {(1, 0), (1, 1), (0, 1)}

private theorem hook_connected : IsConnectedSkew hook := by
  set f : Fin 3 → ℤ × ℤ := ![(1, 0), (1, 1), (0, 1)] with hf
  have hE : hook = univ.image f := by rw [hf]; unfold hook; decide
  have adj : ∀ i : Fin 2,
      CellAdj (f i.castSucc) (f i.succ) ∧ CellAdj (f i.succ) (f i.castSucc) := by
    rw [hf]
    unfold CellAdj
    decide
  refine ⟨by unfold hook; decide,
    ⟨⟨f 0, hE ▸ mem_image_of_mem _ (mem_univ _)⟩, ?_⟩⟩
  set R := fun a b => a ∈ hook ∧ b ∈ hook ∧ CellAdj a b with hR
  have mem : ∀ i, f i ∈ hook := fun i => hE ▸ mem_image_of_mem _ (mem_univ _)
  have both : ∀ i : Fin 3,
      Relation.ReflTransGen R (f 0) (f i) ∧ Relation.ReflTransGen R (f i) (f 0) := by
    intro i
    induction i using Fin.induction with
    | zero => exact ⟨.refl, .refl⟩
    | succ i ih =>
      exact ⟨ih.1.tail ⟨mem _, mem _, (adj i).1⟩, .head ⟨mem _, mem _, (adj i).2⟩ ih.2⟩
  intro x hx y hy
  rw [hE] at hx hy
  obtain ⟨i, -, rfl⟩ := mem_image.1 hx
  obtain ⟨j, -, rfl⟩ := mem_image.1 hy
  exact (both i).2.trans (both j).1

private theorem span_hook : span hook = 3 := by unfold hook; decide

private theorem hook_coequal : Coequal hook (rotate hook) 3 :=
  ⟨hook_connected, isConnectedSkew_rotate hook_connected, (cellSchur_rotate hook).symm, span_hook⟩

private theorem hook_cuts (c : ℕ) (hc : c < 3) : IsCut hook c := by
  refine ⟨by rw [span_hook]; omega, ?_⟩
  interval_cases c <;> (unfold hook heightB wordHeight; decide)

private theorem hook_cuts' (c : ℕ) (hc : c < 3) : IsCut (rotate hook) c := by
  refine ⟨by rw [span_rotate, span_hook]; omega, ?_⟩
  interval_cases c <;> (unfold hook heightB wordHeight; decide)

/-- **A nonzero `Y`**: the ribbon `(2, 1)` against its turn has `Y₂₂ = -1`. -/
theorem exists_pairY_ne_zero : ∃ (F B : Diagram) (N : ℕ) (h : Coequal F B N),
    wS h.left = wS h.right ∧
      pairY h.left h.right h.span_left h.span_right 2 2 = -1 := by
  refine ⟨hook, rotate hook, 3, hook_coequal, (wS_rotate hook_connected).symm, ?_⟩
  have test : 2 ∈ boundaryY hook := by
    unfold boundaryY
    rw [mem_filter, mem_range, span_hook]
    unfold hook
    decide
  have off : 2 ∉ boundaryY (rotate hook) := by
    unfold boundaryY
    rw [mem_filter, mem_range, span_rotate, span_hook]
    unfold hook
    decide
  have left : kernelEntry hook_coequal.left hook_coequal.span_left 2 2 = -1 :=
    kernelEntry_diag_of_cuts _ _ hook_cuts (by omega) test (by omega)
  have right : kernelEntry hook_coequal.right hook_coequal.span_right 2 2 = 0 := by
    have i1 : 2 < 3 + 1 := by omega
    have h := congrFun (congrFun (kernelM_eq hook_coequal.right hook_coequal.span_right)
      ⟨2, i1⟩) ⟨2, i1⟩
    change kernelEntry hook_coequal.right hook_coequal.span_right 2 2 = _ at h
    rw [h, Matrix.neg_apply, neg_eq_zero, mul_apply]
    refine sum_eq_zero fun q _ => ?_
    by_cases iq : 2 ≤ q.val
    swap
    · have : toep 3 (rightUnit hook_coequal.right)⁻¹ q ⟨2, i1⟩ = 0 := by
        simp only [toep, of_apply, Fin.le_def]
        rw [ite_eq_right iq]
      rw [this, mul_zero]
    rw [mul_apply, sum_eq_zero, zero_mul]
    intro p _
    by_cases pi : p.val ≤ 2
    swap
    · have : toep 3 (uS hook_coequal.right)⁻¹ ⟨2, i1⟩ p = 0 := by
        simp only [toep, of_apply, Fin.le_def]
        rw [ite_eq_right pi]
      rw [this, zero_mul]
    by_cases pq : p.val < q.val
    · have := q.isLt
      rw [lM_eq_zero_of_cut hook_coequal.right hook_coequal.span_right
        (hook_cuts' p.val (by omega)) le_rfl pq, mul_zero]
    have e : p.val = 2 := by omega
    rw [(isProperInv_lM hook_coequal.right hook_coequal.span_right).row_eq_zero
      (fun h => off (e ▸ h.1)) q, mul_zero]
  have i1 : 2 < 3 + 1 := by omega
  have e : pairY hook_coequal.left hook_coequal.right hook_coequal.span_left
      hook_coequal.span_right 2 2
      = kernelEntry hook_coequal.left hook_coequal.span_left 2 2
        - kernelEntry hook_coequal.right hook_coequal.span_right 2 2 := by
    rw [pairY, ent_of_lt _ i1 i1]
    rfl
  rw [e, left, right, sub_zero]

/-! ## A contributing covering -/

/-- The rectangle of two rows of three cells. -/
def block : Diagram := {(0, 0), (0, 1), (0, 2), (1, 0), (1, 1), (1, 2)}

private theorem block_connected : IsConnectedSkew block := by
  set f : Fin 6 → ℤ × ℤ := ![(0, 0), (0, 1), (0, 2), (1, 2), (1, 1), (1, 0)] with hf
  have hE : block = univ.image f := by rw [hf]; unfold block; decide
  have adj : ∀ i : Fin 5,
      CellAdj (f i.castSucc) (f i.succ) ∧ CellAdj (f i.succ) (f i.castSucc) := by
    rw [hf]
    unfold CellAdj
    decide
  refine ⟨by unfold block; decide,
    ⟨⟨f 0, hE ▸ mem_image_of_mem _ (mem_univ _)⟩, ?_⟩⟩
  set R := fun a b => a ∈ block ∧ b ∈ block ∧ CellAdj a b with hR
  have mem : ∀ i, f i ∈ block := fun i => hE ▸ mem_image_of_mem _ (mem_univ _)
  have both : ∀ i : Fin 6,
      Relation.ReflTransGen R (f 0) (f i) ∧ Relation.ReflTransGen R (f i) (f 0) := by
    intro i
    induction i using Fin.induction with
    | zero => exact ⟨.refl, .refl⟩
    | succ i ih =>
      exact ⟨ih.1.tail ⟨mem _, mem _, (adj i).1⟩, .head ⟨mem _, mem _, (adj i).2⟩ ih.2⟩
  intro x hx y hy
  rw [hE] at hx hy
  obtain ⟨i, -, rfl⟩ := mem_image.1 hx
  obtain ⟨j, -, rfl⟩ := mem_image.1 hy
  exact (both i).2.trans (both j).1

private theorem span_block : span block = 4 := by unfold block; decide

private theorem block_coequal : Coequal block block 4 :=
  ⟨block_connected, block_connected, rfl, span_block⟩

private theorem block_Y (i k : ℕ) :
    pairY block_coequal.left block_coequal.right block_coequal.span_left
      block_coequal.span_right i k = 0 := by
  unfold pairY ent
  split_ifs
  · exact sub_eq_zero.2 rfl
  · rfl

private theorem block_cut : IsCut block 3 := by
  refine ⟨by rw [span_block]; omega, ?_⟩
  unfold block heightB wordHeight
  decide

private theorem block_item : IsPositiveItem (wordX block) (wordY block) 1 3 := by
  refine ⟨le_rfl, by omega, ?_, ?_, fun k k1 k3 => ?_⟩
  · unfold block wordHeight
    decide
  · unfold block wordHeight
    decide
  · interval_cases k <;> (unfold block wordHeight; decide)

/-- **A contributing covering**: on the rectangle, `R = 1`, `n = 3`, `(u₀, l, e, t) = (0, 2, 0, 1)`,
the item `[1, 3]` meets every condition of `turns_of_shift`. -/
theorem exists_turns : ∃ D : Diagram, ∃ c : Cover block 1 3 D,
    Turns block_coequal 1 3 0 1 2 1 3 D c.connected := by
  have lt : 3 < span block := by rw [span_block]; omega
  obtain ⟨D, word⟩ := exists_itemOf block_connected block_item lt
  have c : Cover block 1 3 D := Cover.item block_item lt word
  exact ⟨D, c, turns_of_shift block_coequal rfl c (u₀ := 0) (by omega) (by omega) (by omega)
    (fun i k _ => block_Y i k) block_cut (by omega) (by omega)
    (fun k _ _ => by rw [block_Y, block_Y])⟩

/-- The hypotheses of `covering_sum_of_shift` on the rectangle. -/
example : phi (kernelEntry block_coequal.left block_coequal.span_left)
    (pairY block_coequal.left block_coequal.right block_coequal.span_left
      block_coequal.span_right) 1 3 0 1 2 0 = 0 :=
  covering_sum_of_shift block_coequal rfl (by omega) (by omega)
    (show 1 + 3 ≤ 4 by omega) (fun i k _ => block_Y i k) block_cut
    (fun m _ _ _ => by rw [block_Y, block_Y]) (fun k _ _ => by rw [block_Y, block_Y])

end SkewExistenceAyb.DescLoad
