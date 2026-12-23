/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Compensation/Comp2InclDiff.lean (full module, restored from the slim version for the cell admission closure)
import SkewRestorationClock.Compensation.Comp2WindowAddHead
import SkewRestorationClock.Compensation.Comp2EnterLowerSingle

/-!
# The window inclusion gives a rank-one window difference

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`lem:include`): "If its support pair is contained in the full initial support pair, then
\(B-A=ef\)", at the level of the boards.

* `padded_diff_of_incl`: for padded inverses `L₀`, `Lb` of one matrix with `I₀ ⊆ Ib`,
  `Cb ⊆ insert z C₀` and `z ∉ C₀`, `Lb = L₀ + creationCol ⊗ (row z of Lb)`.  The statement needs
  neither a count of seats nor a pattern of the added seats.
* `headDev_zero_of_incl`: for a board with the cuts of a window, `Incl w (j p)` gives
  `headDev L p w j = 0`.
* `enterDeviationLower_of_incl`: hence `EnterDeviationLower` at `s = j p`.

With `Ribbon.incl_of_enter_lower` (the converse direction), `EnterDeviationLower` and `Incl` at a
head are equivalent given the cuts.

Sorry-free.
-/

namespace SkewRestorationClock.Compensation

open SkewAreaInduction SkewRestorationClock.Operators SkewRestorationClock.Cell
  SkewRestorationClock.Domino SkewRestorationClock.Ribbon PowerSeries
open scoped Matrix

section General

variable {K : Type*} [Field K] {n : Type*} [Fintype n] [DecidableEq n]

/-- **`lem:include` for padded inverses.** -/
theorem padded_diff_of_incl {T L₀ Lb : Matrix n n K} {C₀ I₀ Cb Ib : Finset n}
    (h₀ : IsPaddedInverse T L₀ C₀ I₀) (hb : IsPaddedInverse T Lb Cb Ib) (z : n) (hz : z ∉ C₀)
    (hI : I₀ ⊆ Ib) (hC : Cb ⊆ insert z C₀) :
    Lb = L₀ + Matrix.vecMulVec (creationCol T L₀ z) (Lb z) := by
  classical
  have hsum0 : ∑ i', L₀ z i' * T i' z = 0 :=
    Finset.sum_eq_zero fun i' _ => by rw [h₀.row_eq_zero z hz i', zero_mul]
  have huz : creationCol T L₀ z z = 1 := by simp [creationCol, hsum0]
  have hu0 : ∀ c, c ∉ insert z C₀ → creationCol T L₀ z c = 0 := by
    intro c hc
    have hcz : c ≠ z := fun h => hc (h ▸ Finset.mem_insert_self _ _)
    have hcC : c ∉ C₀ := fun h => hc (Finset.mem_insert_of_mem h)
    simp only [creationCol, hcz, ↓reduceIte]
    rw [Finset.sum_eq_zero fun i _ => by rw [h₀.row_eq_zero c hcC i, zero_mul]]; simp
  -- the product `T Lb` on the rows of `I₀`
  have hTL : ∀ i' ∈ I₀, ∀ i, (T * Lb) i' i = if i' = i then 1 else 0 := by
    intro i' hi' i
    by_cases hi : i ∈ Ib
    · rw [hb.mul_apply_right]; exact hb.right i' (hI hi') i hi
    · rw [Matrix.mul_apply,
        Finset.sum_eq_zero fun c' _ => by rw [hb.col_eq_zero c' i hi, mul_zero]]
      have : i' ≠ i := fun h => hi (h ▸ hI hi')
      simp [this]
  ext c i
  simp only [Matrix.add_apply, Matrix.vecMulVec_apply]
  by_cases hcz : c = z
  · subst hcz
    rw [h₀.row_eq_zero c hz i, huz]; ring
  by_cases hcC : c ∈ C₀
  · -- `L₀ (T Lb) = L₀`
    have ha : (L₀ * (T * Lb)) c i = L₀ c i := by
      rw [Matrix.mul_apply]
      have hv : ∀ i' ∈ (Finset.univ : Finset n), i' ∉ I₀ →
          L₀ c i' * (T * Lb) i' i = 0 :=
        fun i' _ hi' => by rw [h₀.col_eq_zero c i' hi', zero_mul]
      rw [← Finset.sum_subset (Finset.subset_univ I₀) hv]
      rw [Finset.sum_congr rfl fun i' hi' => by rw [hTL i' hi' i]]
      simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq']
      by_cases hiI : i ∈ I₀
      · simp [hiI]
      · simp [hiI, h₀.col_eq_zero c i hiI]
    -- `(L₀ T) Lb` through the columns of `insert z C₀`
    have hLT : ∀ c' ∈ C₀, (L₀ * T) c c' = if c = c' then 1 else 0 := fun c' hc' => by
      rw [h₀.mul_apply_left]; exact h₀.left c hcC c' hc'
    have hLTz : (L₀ * T) c z = -creationCol T L₀ z c := by
      simp only [creationCol, hcz, ↓reduceIte, Matrix.mul_apply]; ring
    have hsupp : ∀ c' ∈ (Finset.univ : Finset n), c' ∉ insert z C₀ →
        (L₀ * T) c c' * Lb c' i = 0 := fun c' _ hc' => by
        rw [hb.row_eq_zero c' (fun h => hc' (hC h)) i, mul_zero]
    have hb' : ((L₀ * T) * Lb) c i = ∑ c' ∈ insert z C₀, (L₀ * T) c c' * Lb c' i := by
      rw [Matrix.mul_apply]
      exact (Finset.sum_subset (Finset.subset_univ _) hsupp).symm
    rw [Finset.sum_insert hz, hLTz,
      Finset.sum_congr rfl fun c' hc' => by rw [hLT c' hc']] at hb'
    simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, hcC, ↓reduceIte] at hb'
    have hassoc : ((L₀ * T) * Lb) c i = (L₀ * (T * Lb)) c i := by rw [Matrix.mul_assoc]
    rw [hassoc, ha] at hb'
    linear_combination (-1 : K) * hb'
  · -- `c` is neither `z` nor in `C₀`
    have hcb : c ∉ Cb := fun h => by
      rcases Finset.mem_insert.mp (hC h) with h' | h'
      · exact hcz h'
      · exact hcC h'
    rw [hb.row_eq_zero c hcb i, h₀.row_eq_zero c hcC i,
      hu0 c (fun h => by rcases Finset.mem_insert.mp h with h' | h'; exacts [hcz h', hcC h'])]
    ring

end General

section Block

variable {M : ℕ} {L : Matrix (Fin (M + 1)) (Fin (M + 1)) LambdaField}

/-- **`Incl` at a head gives zero deviation** (`lem:include`, board level). -/
theorem headDev_zero_of_incl {C I : Finset (Fin (M + 1))} {w p j : ℕ}
    (hL : IsPaddedInverse (mulMat M jtSeries) L C I) (h0 : (0 : Fin (M + 1)) ∉ C)
    (hw0 : 0 + (w + 1) ≤ M + 1) (hwin : j * p + (w + 1) ≤ M + 1) (hc1 : IsCut L (w + 1))
    (hca : IsCut L (j * p)) (hcb : IsCut L (j * p + (w + 1)))
    (hinc : Incl w (j * p) hw0 hwin C I) : headDev L p w j = 0 := by
  have hb0 := isPaddedInverse_blk hL hw0 (Operators.isCut_zero L) (by rwa [zero_add])
  have hbj := isPaddedInverse_blk hL hwin hca hcb
  change IsPaddedInverse (mulMat w jtSeries) (blk L 0 0 (w + 1)) (winSel 0 w hw0 C)
    (winSel 0 w hw0 I) at hb0
  change IsPaddedInverse (mulMat w jtSeries) (blk L (j * p) (j * p) (w + 1))
    (winSel (j * p) w hwin C) (winSel (j * p) w hwin I) at hbj
  have hz : (0 : Fin (w + 1)) ∉ winSel 0 w hw0 C := by
    unfold winSel
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    intro h
    apply h0
    have : winEmb 0 w hw0 0 = (0 : Fin (M + 1)) := Fin.ext (by simp [winEmb])
    rwa [this] at h
  have hdiff := padded_diff_of_incl hb0 hbj 0 hz hinc.1 hinc.2
  refine headDev_zero_of_window_diff hL h0 hwin hw0 hc1 hca hcb
    (blk L (j * p) (j * p) (w + 1) 0) ?_
  rw [coeffVec_unitU_first_window hw0 hc1]
  conv_lhs => rw [hdiff]
  abel

/-- **`Incl` at a head gives `EnterDeviationLower`.** -/
theorem enterDeviationLower_of_incl {C I : Finset (Fin (M + 1))} {w p j : ℕ}
    (hL : IsPaddedInverse (mulMat M jtSeries) L C I) (h0 : (0 : Fin (M + 1)) ∉ C)
    (hw0 : 0 + (w + 1) ≤ M + 1) (hwin : j * p + (w + 1) ≤ M + 1) (hc1 : IsCut L (w + 1))
    (hca : IsCut L (j * p)) (hcb : IsCut L (j * p + (w + 1)))
    (hinc : Incl w (j * p) hw0 hwin C I) :
    EnterDeviationLower (m := M) (w := w) (s := j * p) L :=
  enterDeviationLower_of_headDev_zero hL h0 hw0 hc1
    (headDev_zero_of_incl hL h0 hw0 hwin hc1 hca hcb hinc)

end Block

end SkewRestorationClock.Compensation
