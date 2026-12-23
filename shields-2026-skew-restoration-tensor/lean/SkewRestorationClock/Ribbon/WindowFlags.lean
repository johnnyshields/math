/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Ribbon/WindowFlags.lean (private-count and pole-threshold route for the ribbon private words)
import SkewRestorationClock.Operators.HeadsInclude
import SkewRestorationClock.Operators.WindowProfile

/-!
# Principal blocks of a projection and the flags of the window

Formalizes `shields-2026-skew-restoration-clock.tex`, «Ribbon outers and stationary private
intervals» (`lem:stationary`): "Therefore all upper entries agree and the common gauges within each
reading give identical flags by the upper witnesses."

For a padded inverse `L` of `M_H` with cuts at the ends of two windows of the same length:

* `blk_projOpOf_congr_flags`: windows with equal selected rows and columns have equal principal
  blocks of `P = M_{1/U} L M_{HU}`;
* `winSel_eq_of_upper_blk`: conversely, if the principal blocks of `P` agree on the upper
  triangle (diagonal included), the two windows have equal selected rows and columns.  The local
  `L` is `M_U P M_{(HU)^{-1}}` with both multipliers lower triangular, so its upper entries are those
  of `P`; the flags are `[j in C] = (L M_H)_{jj}` and `[j in I] = (M_H L)_{jj}`.

Sorry-free.
-/

namespace SkewRestorationClock.Ribbon

open SkewRestorationClock.Operators PowerSeries Matrix

variable {K : Type*} [Field K]

section Local

variable {w : ℕ} {M Lm : Matrix (Fin w) (Fin w) K} {Cl Il : Finset (Fin w)}

theorem diag_left (h : IsPaddedInverse M Lm Cl Il) (j : Fin w) :
    (Lm * M) j j = if j ∈ Cl then 1 else 0 := by
  rw [h.mul_apply_left]
  by_cases hj : j ∈ Cl
  · rw [if_pos hj]; simpa using h.left j hj j hj
  · rw [if_neg hj]
    exact Finset.sum_eq_zero fun i _ => by rw [h.row_eq_zero j hj i, zero_mul]

theorem diag_right (h : IsPaddedInverse M Lm Cl Il) (j : Fin w) :
    (M * Lm) j j = if j ∈ Il then 1 else 0 := by
  rw [h.mul_apply_right]
  by_cases hj : j ∈ Il
  · rw [if_pos hj]; simpa using h.right j hj j hj
  · rw [if_neg hj]
    exact Finset.sum_eq_zero fun c _ => by rw [h.col_eq_zero c j hj, mul_zero]

end Local

section Square

variable {w : ℕ} {H : K⟦X⟧} {Lm Lm' : Matrix (Fin (w + 1)) (Fin (w + 1)) K}
  {Cl Il Cl' Il' : Finset (Fin (w + 1))}

/-- Padded inverses of `M_H` that agree on the upper triangle have the same flags. -/
theorem flags_eq_of_upper (h : IsPaddedInverse (mulMat w H) Lm Cl Il)
    (h' : IsPaddedInverse (mulMat w H) Lm' Cl' Il') (hup : ∀ x y, x ≤ y → Lm x y = Lm' x y) :
    Cl = Cl' ∧ Il = Il' := by
  constructor
  · ext j
    have h1 := diag_left h j
    have h2 := diag_left h' j
    have : (Lm * mulMat w H) j j = (Lm' * mulMat w H) j j := by
      rw [Matrix.mul_apply, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun y _ => ?_
      by_cases hy : j ≤ y
      · rw [hup j y hy]
      · rw [mulMat_lower' H (not_le.mp hy), mul_zero, mul_zero]
    rw [this, h2] at h1
    by_contra hne
    by_cases hj : j ∈ Cl
    · have hj' : j ∉ Cl' := fun hh => hne ⟨fun _ => hh, fun _ => hj⟩
      rw [if_pos hj, if_neg hj'] at h1
      exact one_ne_zero h1.symm
    · have hj' : j ∈ Cl' := by
        by_contra hh; exact hne ⟨fun a => absurd a hj, fun a => absurd a hh⟩
      rw [if_neg hj, if_pos hj'] at h1
      exact one_ne_zero h1
  · ext j
    have h1 := diag_right h j
    have h2 := diag_right h' j
    have : (mulMat w H * Lm) j j = (mulMat w H * Lm') j j := by
      rw [Matrix.mul_apply, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun x _ => ?_
      by_cases hx : x ≤ j
      · rw [hup x j hx]
      · rw [mulMat_lower' H (not_le.mp hx), zero_mul, zero_mul]
    rw [this, h2] at h1
    by_contra hne
    by_cases hj : j ∈ Il
    · have hj' : j ∉ Il' := fun hh => hne ⟨fun _ => hh, fun _ => hj⟩
      rw [if_pos hj, if_neg hj'] at h1
      exact one_ne_zero h1.symm
    · have hj' : j ∈ Il' := by
        by_contra hh; exact hne ⟨fun a => absurd a hj, fun a => absurd a hh⟩
      rw [if_neg hj, if_pos hj'] at h1
      exact one_ne_zero h1

end Square

section Window

variable {m : ℕ} {H : K⟦X⟧} {L : Matrix (Fin (m + 1)) (Fin (m + 1)) K} {C I : Finset (Fin (m + 1))}

/-- **Equal flags give equal principal blocks of the projection.** -/
theorem blk_projOpOf_congr_flags (hL : IsPaddedInverse (mulMat m H) L C I) {a a' w : ℕ}
    (hw : a + (w + 1) ≤ m + 1) (hw' : a' + (w + 1) ≤ m + 1)
    (hc1 : IsCut L a) (hc2 : IsCut L (a + (w + 1))) (hc1' : IsCut L a')
    (hc2' : IsCut L (a' + (w + 1)))
    (hC : winSel a w hw C = winSel a' w hw' C) (hI : winSel a w hw I = winSel a' w hw' I)
    (U : K⟦X⟧) :
    blk (projOpOf L H U) a a (w + 1) = blk (projOpOf L H U) a' a' (w + 1) := by
  have h1 := isPaddedInverse_blk hL hw hc1 hc2
  have h2 := isPaddedInverse_blk hL hw' hc1' hc2'
  have hC' : (Finset.univ.filter fun j => winEmb a' w hw' j ∈ C) =
      Finset.univ.filter fun j => winEmb a w hw j ∈ C := hC.symm
  have hI' : (Finset.univ.filter fun j => winEmb a' w hw' j ∈ I) =
      Finset.univ.filter fun j => winEmb a w hw j ∈ I := hI.symm
  rw [hC', hI'] at h2
  rw [blk_projOpOf L H U hw hc1 hc2, blk_projOpOf L H U hw' hc1' hc2', h1.unique h2]

/-- **Equal upper triangles of the principal blocks of the projection give equal flags.** -/
theorem winSel_eq_of_upper_blk (hL : IsPaddedInverse (mulMat m H) L C I) {a a' w : ℕ}
    (hw : a + (w + 1) ≤ m + 1) (hw' : a' + (w + 1) ≤ m + 1)
    (hc1 : IsCut L a) (hc2 : IsCut L (a + (w + 1))) (hc1' : IsCut L a')
    (hc2' : IsCut L (a' + (w + 1))) (U : K⟦X⟧) (hU : constantCoeff U ≠ 0)
    (hH : constantCoeff H ≠ 0)
    (hup : ∀ x y : Fin (w + 1), x ≤ y →
      blk (projOpOf L H U) a a (w + 1) x y = blk (projOpOf L H U) a' a' (w + 1) x y) :
    winSel a w hw C = winSel a' w hw' C ∧ winSel a w hw I = winSel a' w hw' I := by
  have h1 := isPaddedInverse_blk hL hw hc1 hc2
  have h2 := isPaddedInverse_blk hL hw' hc1' hc2'
  have hHU : constantCoeff (H * U) ≠ 0 := by
    rw [map_mul]; exact mul_ne_zero hH hU
  have hS : mulMat w U * mulMat w U⁻¹ = 1 := mulMat_mul_inv hU
  have hT : mulMat w (H * U) * mulMat w (H * U)⁻¹ = 1 := mulMat_mul_inv hHU
  have hrec : ∀ a₀ (hw₀ : a₀ + (w + 1) ≤ m + 1) (c1 : IsCut L a₀) (c2 : IsCut L (a₀ + (w + 1))),
      blk L a₀ a₀ (w + 1) = mulMat w U * blk (projOpOf L H U) a₀ a₀ (w + 1) *
        mulMat w (H * U)⁻¹ := by
    intro a₀ hw₀ c1 c2
    rw [blk_projOpOf L H U hw₀ c1 c2]
    calc blk L a₀ a₀ (w + 1) = (mulMat w U * mulMat w U⁻¹) * blk L a₀ a₀ (w + 1) *
          (mulMat w (H * U) * mulMat w (H * U)⁻¹) := by rw [hS, hT]; simp
      _ = _ := by simp only [Matrix.mul_assoc]
  have hup' : ∀ x y : Fin (w + 1), x ≤ y →
      blk L a a (w + 1) x y = blk L a' a' (w + 1) x y := by
    intro x y hxy
    have hd : ∀ x y : Fin (w + 1), x ≤ y →
        (blk (projOpOf L H U) a a (w + 1) - blk (projOpOf L H U) a' a' (w + 1)) x y = 0 :=
      fun x y hxy => by rw [Matrix.sub_apply, hup x y hxy, sub_self]
    have h3 := strictLower_mul_left (mulMat w U) _ (fun x y hxy => mulMat_lower' U hxy) hd x y hxy
    have h4 := strictLower_mul_right (mulMat w U * (blk (projOpOf L H U) a a (w + 1) -
      blk (projOpOf L H U) a' a' (w + 1))) (mulMat w (H * U)⁻¹)
      (fun x y hxy => mulMat_lower' _ hxy)
      (fun x y hxy => strictLower_mul_left (mulMat w U) _
        (fun x y hxy => mulMat_lower' U hxy) hd x y hxy) x y hxy
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_apply, ← hrec a hw hc1 hc2,
      ← hrec a' hw' hc1' hc2'] at h4
    exact sub_eq_zero.mp h4
  exact flags_eq_of_upper h1 h2 hup'

/-- **The trace of the principal block of the projection is the rank of the window.** -/
theorem trace_blk_projOpOf (hL : IsPaddedInverse (mulMat m H) L C I) {a w : ℕ}
    (hw : a + (w + 1) ≤ m + 1) (hc1 : IsCut L a) (hc2 : IsCut L (a + (w + 1))) (U : K⟦X⟧)
    (hU : constantCoeff U ≠ 0) :
    Matrix.trace (blk (projOpOf L H U) a a (w + 1)) = ((winSel a w hw C).card : K) := by
  have h1 := isPaddedInverse_blk hL hw hc1 hc2
  rw [blk_projOpOf L H U hw hc1 hc2, Matrix.trace_mul_cycle, mulMat_mul_inv_mul H U hU,
    Matrix.trace_mul_comm]
  have h2 : ∀ j : Fin (w + 1), (blk L a a (w + 1) * mulMat w H) j j =
      if j ∈ winSel a w hw C then (1 : K) else 0 := fun j => diag_left h1 j
  simp only [Matrix.trace, Matrix.diag, h2, Finset.sum_boole]
  congr 2
  ext j
  simp

end Window

end SkewRestorationClock.Ribbon
