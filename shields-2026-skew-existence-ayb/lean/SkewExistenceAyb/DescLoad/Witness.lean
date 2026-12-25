/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.DescLoad.Sum

/-!
# The hypotheses of `edge_interior` and `last_cutoff_of_turns` hold together

Both readings are the staircase ribbon of four rows of two cells, `z = 2`, `x = 1`, `s = 4`.  Its
individual kernel is nonzero; the difference `Y` of this witness is zero.
-/

namespace SkewExistenceAyb.DescLoad

open Finset Matrix SkewGluing SkewRestorationClock.Words SkewExistenceAyb
  SkewExistenceAyb.LastColumn SkewExistenceAyb.ForceInputs
open PowerSeries (coeff)

/-- Four rows of two cells, each meeting the next in one column. -/
def stairs : Diagram := {(3, 0), (3, 1), (2, 1), (2, 2), (1, 2), (1, 3), (0, 3), (0, 4)}

private theorem stairs_connected : IsConnectedSkew stairs := by
  set f : Fin 8 → ℤ × ℤ := ![(3, 0), (3, 1), (2, 1), (2, 2), (1, 2), (1, 3), (0, 3), (0, 4)]
    with hf
  have hE : stairs = univ.image f := by rw [hf]; unfold stairs; decide
  have adj : ∀ i : Fin 7,
      CellAdj (f i.castSucc) (f i.succ) ∧ CellAdj (f i.succ) (f i.castSucc) := by
    rw [hf]
    unfold CellAdj
    decide
  refine ⟨by unfold stairs; decide,
    ⟨⟨f 0, hE ▸ mem_image_of_mem _ (mem_univ _)⟩, ?_⟩⟩
  set R := fun a b => a ∈ stairs ∧ b ∈ stairs ∧ CellAdj a b with hR
  have mem : ∀ i, f i ∈ stairs := fun i => hE ▸ mem_image_of_mem _ (mem_univ _)
  have both : ∀ i : Fin 8,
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

private theorem span_stairs : span stairs = 8 := by unfold stairs; decide

private theorem span_stairs' : span (rotate stairs) = 8 := span_rotate.trans span_stairs

private theorem stairs_cut (c : ℕ) (hc : c < 8) : IsCut stairs c := by
  refine ⟨by rw [span_stairs]; omega, ?_⟩
  interval_cases c <;> (unfold stairs heightB wordHeight; decide)

private theorem stairs_cut' : IsCut (rotate stairs) 1 := by
  refine ⟨by rw [span_stairs']; omega, ?_⟩
  unfold stairs heightB wordHeight
  decide

/-- With a cut at every position, a diagonal entry off the tests vanishes. -/
private theorem diagonal_zero {A : Diagram} (hA : IsConnectedSkew A) {N i : ℕ} (hN : span A = N)
    (cuts : ∀ c < N, IsCut A c) (iN : i ≤ N) (off : i ∉ boundaryY A) :
    kernelEntry hA hN i i = 0 := by
  have i1 : i < N + 1 := by omega
  have h := congrFun (congrFun (kernelM_eq hA hN) ⟨i, i1⟩) ⟨i, i1⟩
  change kernelEntry hA hN i i = _ at h
  rw [h, Matrix.neg_apply, neg_eq_zero, mul_apply]
  refine sum_eq_zero fun q _ => ?_
  by_cases iq : i ≤ q.val
  swap
  · have : toep N (rightUnit hA)⁻¹ q ⟨i, i1⟩ = 0 := by
      simp only [toep, of_apply, Fin.le_def]
      rw [ite_eq_right iq]
    rw [this, mul_zero]
  rw [mul_apply, sum_eq_zero, zero_mul]
  intro p _
  by_cases pi : p.val ≤ i
  swap
  · have : toep N (uS hA)⁻¹ ⟨i, i1⟩ p = 0 := by
      simp only [toep, of_apply, Fin.le_def]
      rw [ite_eq_right pi]
    rw [this, zero_mul]
  by_cases pq : p.val < q.val
  · have := q.isLt
    rw [lM_eq_zero_of_cut hA hN (cuts p.val (by omega)) le_rfl pq, mul_zero]
  have e : p.val = i := by omega
  rw [(isProperInv_lM hA hN).row_eq_zero (fun h => off (e ▸ h.1)) q, mul_zero]

/-- The individual kernel is nonzero as soon as there is a proper test. -/
private theorem kernelM_ne_zero {A : Diagram} (hA : IsConnectedSkew A) {N : ℕ} (hN : span A = N)
    (y : Fin (N + 1)) (hy : y.val ∈ boundaryY A) (y0 : y.val ≠ 0) : kernelM hA hN ≠ 0 := by
  intro zero
  have unit : ∀ f : PowerSeries HField, PowerSeries.constantCoeff f ≠ 0 →
      toep N f * toep N f⁻¹ = 1 ∧ toep N f⁻¹ * toep N f = 1 := fun f f0 => by
    rw [toep_mul, toep_mul, PowerSeries.mul_inv_cancel _ f0, PowerSeries.inv_mul_cancel _ f0,
      toep_one]
    exact ⟨rfl, rfl⟩
  have L : lM hA hN = 0 := by
    have h := kernelM_eq hA hN
    rw [zero, eq_comm, neg_eq_zero] at h
    have h' := congrArg (fun M => toep N (uS hA) * M * toep N (rightUnit hA)) h
    simp only [Matrix.mul_zero, Matrix.zero_mul] at h'
    rwa [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc,
      (unit _ (constantCoeff_rightUnit hA)).2, Matrix.mul_one, ← Matrix.mul_assoc,
      (unit _ (constantCoeff_uS hA)).1, Matrix.one_mul] at h'
  have h := (isProperInv_lM hA hN).left y y hy y0 hy y0
  rw [L, Matrix.zero_mul, Matrix.zero_apply, Matrix.one_apply_eq] at h
  exact zero_ne_one h

private theorem stairs_coequal : Coequal stairs stairs 8 :=
  ⟨stairs_connected, stairs_connected, rfl, span_stairs⟩

private theorem stairs_Y (i k : ℕ) :
    pairY stairs_coequal.left stairs_coequal.right stairs_coequal.span_left
      stairs_coequal.span_right i k = 0 := by
  unfold pairY ent
  split_ifs
  · exact sub_eq_zero.2 rfl
  · rfl

private theorem stairs_heading :
    Heading stairs_connected span_stairs span_stairs' 4 0 2 0 1 := by
  have zero : ∀ {i j : ℕ} (c : ℕ), c < 8 → i ≤ c → c < j → j ≤ 8 →
      kernelEntry stairs_connected span_stairs i j = 0 := fun c hc a b d =>
    kernelEntry_eq_zero_of_cut _ _ (stairs_cut c hc) a b d
  have off : ∀ i, i = 1 ∨ i = 3 → i ∉ boundaryY stairs ∧ i ∉ boundaryY (rotate stairs) := by
    intro i hi
    unfold boundaryY
    simp only [mem_filter, mem_range, span_stairs, span_stairs']
    rcases hi with rfl | rfl <;> (unfold stairs; decide)
  refine ⟨stairs_cut 1 (by omega), stairs_cut 2 (by omega), stairs_cut 5 (by omega), stairs_cut',
    fun u hu => ?_, fun w hw => ?_⟩
  · have : u = 1 := by
      rw [mem_Icc] at hu
      omega
    subst this
    rw [zero 4 (by omega) (by omega) (by omega) (by omega),
      zero 0 (by omega) (by omega) (by omega) (by omega)]
  · have : w = 1 := by
      rw [mem_Icc] at hw
      omega
    subst this
    have cuts' : ∀ c < 8, IsCut (rotate stairs) c := by
      intro c hc
      refine ⟨by rw [span_stairs']; omega, ?_⟩
      interval_cases c <;> (unfold stairs heightB wordHeight; decide)
    rw [diagonal_zero stairs_connected span_stairs stairs_cut (by omega) (off 3 (Or.inr rfl)).1,
      diagonal_zero _ span_stairs' cuts' (by omega) (off 1 (Or.inl rfl)).2]

/-- The kernel of the witness is nonzero. -/
example : kernelM stairs_connected span_stairs ≠ 0 := by
  refine kernelM_ne_zero _ _ 2 ?_ (by decide)
  unfold boundaryY
  rw [mem_filter, mem_range, span_stairs]
  unfold stairs
  decide

private theorem stairs_turn : ∀ w ∈ Icc 1 (2 - 1),
    kernelEntry (isConnectedSkew_rotate stairs_coequal.right) stairs_coequal.span_rightT
        (0 + 1) (0 + w)
      = kernelEntry stairs_coequal.left stairs_coequal.span_left (0 + 1) (0 + w) := by
  intro w hw
  have : w = 1 := by
    rw [mem_Icc] at hw
    omega
  subst this
  have cuts' : ∀ c < 8, IsCut (rotate stairs) c := by
    intro c hc
    refine ⟨by rw [span_stairs']; omega, ?_⟩
    interval_cases c <;> (unfold stairs heightB wordHeight; decide)
  have off : 1 ∉ boundaryY stairs ∧ 1 ∉ boundaryY (rotate stairs) := by
    unfold boundaryY
    simp only [mem_filter, mem_range, span_stairs, span_stairs']
    unfold stairs
    decide
  rw [diagonal_zero _ _ cuts' (by omega) off.2, diagonal_zero _ _ stairs_cut (by omega) off.1]

/-- The hypotheses of `edge_interior`, with `n = 2`, `(u₀, l, e, t) = (0, 1, 0, 0)`. -/
example : ∃ y : ℕ+, nab stairs_coequal.left 8 y
    (pairY stairs_coequal.left stairs_coequal.right stairs_coequal.span_left
      stairs_coequal.span_right (4 + 0 + 0) (4 - 1)) = 0 := by
  have h := edge_interior stairs_coequal.left stairs_coequal.right stairs_coequal.span_left
    stairs_coequal.span_right stairs_coequal.span_leftT stairs_coequal.span_rightT rfl
    (e := 0) (s := 4) (R := 0) (n := 2) (u₀ := 0) (l := 1) (t := 0) (by omega) (by omega)
    (by omega) (by omega) 2 rfl (fun i k _ => stairs_Y i k) stairs_heading stairs_heading
    stairs_turn
  refine ⟨2, h.trans ?_⟩
  simp only [phi, stairs_Y, sub_zero, mul_zero, sum_const_zero]

/-- The hypotheses of `last_cutoff_of_turns`, with `δ = 1`, `α = 0`, `Γ = 1`. -/
example : (0 : HField) ∈ lettersBefore (0 + 2 + 1) := by
  refine last_cutoff_of_turns stairs_coequal rfl (e := 0) (s := 4) (R := 0) (n := 2) (u₀ := 0)
    (l := 1) (δ := 1) (c := 1) (α := 0) (Γ := 1) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (fun i k _ => stairs_Y i k) stairs_heading stairs_heading stairs_turn
    (fun i _ _ => by rw [stairs_Y, stairs_Y]) (fun t _ m _ => by rw [stairs_Y, stairs_Y])
    (fun t _ a b D cov _ _ => ?_) one_ne_zero one_ne_zero (one_mem _)
    (by simp only [stairs_Y, neg_zero, sub_zero, mul_zero, zero_mul])
  -- a ribbon has no positive covering
  have bnd := cov.bounds
  have := span_stairs
  exact absurd (stairs_cut a (by omega)) (cov.no_cut a le_rfl bnd.2.1)

end SkewExistenceAyb.DescLoad
