/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Cell/CopyHeadAction.lean (spanning ribbon head inclusions (prop:spanning chain))
import SkewRestorationClock.Cell.CopyPrefix
import SkewRestorationClock.Operators.Motion

/-!
# The action of a head block on a driver, from the projection series

Formalizes `shields-2026-skew-restoration-clock.tex`, «Admitting a mark on a single copy»
(`sec:cell`, `lem:cell-blocks`): the coefficients of `P φ` on the first internal head for the driver
`φ = z^p u`, `u ∈ R`, are the action `B_1 u` of the principal head block.

* `uSer_eq_unitU`, `bigP_eq_projOp`: `uSer`, `bigP` of a board of span `m` are `unitU`, `projOp`;
* `coeff_projSeries_head`: `[z^{p+i}] (P φ) = (B u)_i` for `φ = z^p u` (`u` as a polynomial of
  degree `≤ w`) and `B = blk P p`;
* `forward_head_action`: for a board with a cut at `t`, the projection series of the prefix board
  has on the head `p + [0, w] ⊆ [0, t]` the action of the head block of the mate.

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewRestorationClock.Operators SkewRestorationClock.Domino Matrix Finset PowerSeries

variable {K : Type*} [Field K] {m : ℕ}

theorem toep_eq_mulMat_gen (H : K⟦X⟧) : toep (m + 1) H = mulMat m H := by
  ext i c
  rw [toep_apply, mulMat_apply]

theorem uSer_eq_unitU (H : K⟦X⟧) (L : Matrix (Fin (m + 1)) (Fin (m + 1)) K) :
    uSer H L = unitU m L H := by
  ext k
  rw [uSer, coeff_mk]
  by_cases hk : k < m + 1
  · rw [dif_pos hk, toep_eq_mulMat_gen, borderU_eq_unitU]
    rfl
  · rw [dif_neg hk, unitU, map_sub, coeff_ofVec_of_not_lt _ hk, coeff_one, if_neg (by omega)]
    simp

theorem bigP_eq_projOp (H : K⟦X⟧) (L : Matrix (Fin (m + 1)) (Fin (m + 1)) K) :
    bigP H L = projOp m L H := by
  unfold bigP
  rw [uSer_eq_unitU, toep_eq_mulMat_gen, toep_eq_mulMat_gen, projOp_eq, valueV]

/-- **`[z^{p+i}] (P φ) = (B u)_i` for `φ = z^p u`.** -/
theorem coeff_projSeries_head (L : Matrix (Fin (m + 1)) (Fin (m + 1)) K) (H : K⟦X⟧) {p w : ℕ}
    (hpw : p + w ≤ m) (u : Fin (w + 1) → K) (i : Fin (w + 1)) :
    coeff (p + i) (projSeries m L H (X ^ p * ofVec w u)) =
      (blk (projOp m L H) p (by omega) *ᵥ u) i := by
  have hi := i.2
  rw [projSeries, coeff_ofVec_of_lt _ (by omega)]
  simp only [Matrix.mulVec, dotProduct, blk, Matrix.of_apply, coeffVec]
  set e : Fin (w + 1) → Fin (m + 1) := fun j => ⟨p + j, by have := j.2; omega⟩ with he
  have hinj : Function.Injective e := fun a b h => Fin.ext (by
    have := congrArg Fin.val h; simp only [he] at this; omega)
  have hF : ∀ z : Fin (m + 1), z ∉ Finset.univ.image e →
      projOp m L H ⟨p + i, by omega⟩ z * coeff (z : ℕ) (X ^ p * ofVec w u) = 0 := by
    intro z hz
    rw [PowerSeries.coeff_X_pow_mul']
    by_cases hp : p ≤ (z : ℕ)
    · rw [if_pos hp]
      by_cases hzw : (z : ℕ) - p < w + 1
      · exfalso; apply hz
        exact Finset.mem_image.mpr ⟨⟨(z : ℕ) - p, hzw⟩, Finset.mem_univ _, Fin.ext (by
          simp only [he]; omega)⟩
      · rw [coeff_ofVec_of_not_lt _ hzw, mul_zero]
    · rw [if_neg hp, mul_zero]
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image e)) (fun z _ hz => hF z hz),
    Finset.sum_image (fun a _ b _ h => hinj h)]
  refine Finset.sum_congr rfl fun j _ => ?_
  have : coeff ((e j : Fin (m + 1)) : ℕ) (X ^ p * ofVec w u) = u j := by
    simp only [he]
    rw [PowerSeries.coeff_X_pow_mul', if_pos (by omega), Nat.add_sub_cancel_left,
      coeff_ofVec_of_lt _ j.2]
  rw [this]

/-- **The forward half of the head action of a border board.**  If the mate has a cut at `t`, the
projection series of the prefix board has on the head `p + [0, w] ⊆ [0, t]` the action of the head
block of the mate: `[z^{p+i}] (P_Z φ) = (B_1 u)_i` for `φ = z^p u`. -/
theorem forward_head_action {n : ℕ} [NeZero n] {H : K⟦X⟧} {L : Matrix (Fin n) (Fin n) K}
    {C I : Finset (Fin n)} (hL : IsPaddedInverse (toep n H) L C I) (h0 : (0 : Fin n) ∉ C)
    {t : ℕ} (ht : t < n) (hcut : ∀ x z : Fin n, (x : ℕ) ≤ t → t < (z : ℕ) → L x z = 0)
    {p w : ℕ} (hpw : p + w ≤ t) (u : Fin (w + 1) → K) (i : Fin (w + 1)) :
    coeff (p + i) (projSeries t (prefL L ht) H (X ^ p * ofVec w u)) =
      (blk (w := w) (bigP H L) p (by omega) *ᵥ u) i := by
  have hb : blk (w := w) (projOp t (prefL L ht) H) p (by omega) =
      blk (w := w) (bigP H L) p (by omega) := by
    ext a b
    simp only [blk, Matrix.of_apply]
    rw [← bigP_eq_projOp]
    have ha : (a : ℕ) < w + 1 := a.2
    have hb' : (b : ℕ) < w + 1 := b.2
    exact (bigP_prefix hL h0 ht hcut (⟨p + a, by omega⟩ : Fin (t + 1))
      (⟨p + b, by omega⟩ : Fin (t + 1))).symm
  rw [coeff_projSeries_head _ H hpw u i, hb]

end SkewRestorationClock.Cell
