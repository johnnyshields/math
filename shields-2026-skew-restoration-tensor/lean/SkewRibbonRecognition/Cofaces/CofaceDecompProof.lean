-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/CofaceDecompProof.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/CofaceDecompProof.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/CofaceDecompProof.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.NeutralInterfaces

/-!
# The uniqueness half of the neutral column equation

Formalizes `shields-2026-skew-ribbon-recognition.tex`, section "Finite comparisons on actual
composition charts" (`sec:comparison`, `ph:zero-matrix`, "uniqueness of the complete left
coframe").

* `coface_bridge`: the left numerator coefficient `Q_{N-d}` of a profile (the numerator coefficient
  of the rotated profile) is `h_{N-d} - b T⁻¹ a`, with `b = (h_{N-ζ_j})`, `a = (h_{ξ_i-d})` and
  `T` the proper matrix: rotation transposes the proper matrix and reverses both index lists.
* `cofaceDecomp`: `CofaceDecomp`.  The `n` proper columns determine the proper part of `λ` through
  the invertible matrix `T`, which gives the coframe plus the residual at `t` times the correction
  row.

Sorry-free.
-/

namespace SkewRibbonRecognition

open Matrix SkewGluing Comparison SkewCoframeRigidity SkewCoframeRigidity.Coframe
open scoped Matrix

theorem proper_det_ne_zero {n : ℕ} (P : Profile n) :
    (jtG cohH (properRows P) (properCols P)).det ≠ 0 :=
  det_jtG_cohH_ne_zero (properRows_strictAnti P) (properCols_strictAnti P)
    (properCols_le_rows P)

/-- **Left numerator coefficient through the proper matrix.**  Rotation transposes the proper
matrix and reverses both index lists. -/
theorem coface_bridge {n : ℕ} (P : Profile n) (d : ℤ) :
    cofaceQcoh P (P.xi 0 - d) = cohH (P.xi 0 - d) -
      (fun j => cohH (P.xi 0 - properCols P j)) ⬝ᵥ
        ((jtG cohH (properRows P) (properCols P))⁻¹ *ᵥ
          (fun i => cohH (properRows P i - d))) := by
  classical
  set T := jtG cohH (properRows P) (properCols P) with hT
  set b : Fin n → CohField := fun j => cohH (P.xi 0 - properCols P j) with hb
  set a : Fin n → CohField := fun i => cohH (properRows P i - d) with ha
  have hTu : IsUnit T.det := isUnit_iff_ne_zero.mpr (proper_det_ne_zero P)
  have hrows : ∀ i, properRows P.rotate i = P.xi 0 - properCols P i.rev := by
    intro i; simp only [properRows, properCols, Profile.xi_rotate, Fin.rev_succ]
  have hcols : ∀ j, properCols P.rotate j = P.xi 0 - properRows P j.rev := by
    intro j; simp only [properRows, properCols, Profile.zeta_rotate, Fin.rev_castSucc]
  set Tr := jtG cohH (properRows P.rotate) (properCols P.rotate) with hTr
  have hTrT : ∀ i j, Tr i j = T j.rev i.rev := by
    intro i j
    simp only [hTr, hT, jtG, Matrix.of_apply, hrows, hcols]
    congr 1; ring
  have hTru : IsUnit Tr.det := isUnit_iff_ne_zero.mpr (proper_det_ne_zero P.rotate)
  set z : Fin n → CohField := b ᵥ* T⁻¹ with hz
  have hzT : z ᵥ* T = b := by
    rw [hz, Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul _ hTu, Matrix.vecMul_one]
  set x : Fin n → CohField := fun j => z j.rev with hx
  have hxeq : Tr *ᵥ x = zeroColG cohH (properRows P.rotate) := by
    funext i
    have h1 : ∑ j : Fin n, T (Fin.rev j) (Fin.rev i) * z (Fin.rev j) =
        ∑ k : Fin n, T k (Fin.rev i) * z k :=
      Equiv.sum_comp Fin.revPerm (fun k => T k i.rev * z k)
    have h2 : (z ᵥ* T) (Fin.rev i) = ∑ k : Fin n, z k * T k (Fin.rev i) := rfl
    simp only [Matrix.mulVec, dotProduct, hTrT, hx, zeroColG, hrows]
    rw [h1]
    have h3 := congrFun hzT i.rev
    rw [h2] at h3
    simp only [hb] at h3
    rw [← h3]
    exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  have hinv : Tr⁻¹ *ᵥ zeroColG cohH (properRows P.rotate) = x := by
    rw [← hxeq, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hTru, Matrix.one_mulVec]
  unfold cofaceQcoh cofacePcoh
  rw [hinv]
  have h4 : rowVecG cohH (properCols P.rotate) (P.xi 0 - d) ⬝ᵥ x = a ⬝ᵥ z := by
    unfold dotProduct
    rw [← Equiv.sum_comp Fin.revPerm (fun k => a k * z k)]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [rowVecG, hcols, hx, ha, Fin.revPerm_apply]
    congr 2; ring
  rw [h4, Matrix.dotProduct_mulVec, dotProduct_comm]

/-- **The uniqueness half of the column equation** (`ph:zero-matrix`). -/
theorem cofaceDecomp : CofaceDecomp := by
  classical
  intro E hE lam t _ _ ht hker d hd0 hdN
  set P := (cellProfile E).2 with hP
  have hspan : (span E : ℤ) = P.xi 0 := span_eq_xi_zero hE
  have hsumX : ∀ f : ℤ → CohField, ∑ x ∈ betaX E, f x = ∑ i, f (P.xi i) := by
    intro f
    exact Finset.sum_image fun i _ j _ h => P.xi_strictAnti.injective h
  have hsplit : ∀ f : ℤ → CohField, ∑ x ∈ betaX E, f x =
      f (P.xi 0) + ∑ i : Fin _, f (properRows P i) := by
    intro f
    rw [hsumX, Fin.sum_univ_succ]
    rfl
  set T := jtG cohH (properRows P) (properCols P) with hT
  have hTu : IsUnit T.det := isUnit_iff_ne_zero.mpr (proper_det_ne_zero P)
  set ℓ := lam (P.xi 0) with hℓ
  set v : Fin _ → CohField := fun i => lam (properRows P i) with hv
  set r := ∑ x ∈ betaX E, lam x * cohH (x - t) with hr
  set a : Fin _ → CohField := fun i => cohH (properRows P i - d) with ha
  set b : Fin _ → CohField := fun j => cohH (P.xi 0 - properCols P j) with hb
  have hcol : ∀ j, (v ᵥ* T) j =
      -ℓ * b j + (if properCols P j = t then r else 0) := by
    intro j
    have hy : ∑ x ∈ betaX E, lam x * cohH (x - properCols P j) =
        ℓ * b j + (v ᵥ* T) j := by
      rw [hsplit]
      rfl
    by_cases hj : properCols P j = t
    · rw [if_pos hj]
      have : r = ∑ x ∈ betaX E, lam x * cohH (x - properCols P j) := by rw [hr, hj]
      rw [this, hy]; ring
    · rw [if_neg hj]
      have hmem : properCols P j ∈ betaY E :=
        Finset.mem_image.mpr ⟨j.castSucc, Finset.mem_univ _, rfl⟩
      have := hker _ hmem hj
      rw [hy] at this
      linear_combination this
  have hvT : v = (v ᵥ* T) ᵥ* T⁻¹ := by
    rw [Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv _ hTu, Matrix.vecMul_one]
  set y := T⁻¹ *ᵥ a with hy
  have hva : v ⬝ᵥ a = -ℓ * (b ⬝ᵥ y) + ∑ j, (if properCols P j = t then r else 0) * y j := by
    have : v ⬝ᵥ a = (v ᵥ* T) ⬝ᵥ y := by
      conv_lhs => rw [hvT]
      rw [hy, Matrix.dotProduct_mulVec]
    rw [this]
    unfold dotProduct
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hcol j]; ring
  have hZ : ∑ j, (if properCols P j = t then r else 0) * y j = r * cofaceZ P t d := by
    unfold cofaceZ
    by_cases h : ∃ j : Fin _, properCols P j = t
    · rw [dif_pos h]
      have hc := h.choose_spec
      rw [Finset.sum_eq_single h.choose]
      · rw [if_pos hc, hy]
        simp only [Matrix.mulVec, dotProduct, ha, hT]
      · intro j _ hj
        have : properCols P j ≠ t := fun e =>
          hj ((properCols_strictAnti P).injective (e.trans hc.symm))
        rw [if_neg this]; ring
      · intro hn; exact absurd (Finset.mem_univ _) hn
    · rw [dif_neg h]
      have : ∀ j, properCols P j ≠ t := fun j e => h ⟨j, e⟩
      simp [this]
  have hQ := coface_bridge P d
  have hlhs : ∑ x ∈ betaX E, lam x * cohH (x - d) = ℓ * cohH (P.xi 0 - d) + v ⬝ᵥ a :=
    hsplit (fun x => lam x * cohH (x - d))
  rw [hspan, hlhs, hQ, hva, hZ]
  simp only [hb, hy, hT, ha]
  ring

end SkewRibbonRecognition
