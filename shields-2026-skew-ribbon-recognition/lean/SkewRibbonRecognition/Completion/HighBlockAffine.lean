/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.Nondegenerate
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Algebra.Field.Subfield.Defs
import Mathlib.Tactic.LinearCombination

/-!
# The high half of a block-triangular solve is affine in the moved letters

Formalizes the step of `shields-2026-skew-ribbon-recognition.tex`, `ph:gradient`, that the left
coframe is an affine function of the letters the returned shift moves.  A block system
`T g = b` with `T = [[T_low, 0], [B, T_high]]` has `g_low = T_low⁻¹ b_low` and
`T_high g_high = b_high - B g_low`.  When the data `T_low`, `T_high`, `b_low` are unchanged between
two alphabets and `B`, `b_high` are affine in finitely many moved quantities `c_n`, the high
solutions differ by `∑ b_n c_n`, and every coefficient `b_n` lies in any subfield containing
`T_high`, `g_low` and the affine coefficients of `B` and `b_high`.

* `solve_mem_subfield`: a solution of an invertible system over a subfield lies in the subfield.
* `highBlock_affine`: the decomposition `g'_high = g_high + ∑ b_n c_n` with `b_n` in the subfield.

Sorry-free.
-/

namespace SkewRibbonRecognition

open Matrix

section

variable {K : Type*} [Field K]

/-- The solution of an invertible system with entries in a subfield lies in the subfield. -/
theorem solve_mem_subfield (F : Subfield K) {k : Type*} [Fintype k] [DecidableEq k]
    (A : Matrix k k K) (hA : ∀ i j, A i j ∈ F) (hdet : A.det ≠ 0) (a x : k → K)
    (ha : ∀ i, a i ∈ F) (hx : A *ᵥ x = a) : ∀ i, x i ∈ F := by
  set A' : Matrix k k F := Matrix.of fun i j => ⟨A i j, hA i j⟩
  set a' : k → F := fun i => ⟨a i, ha i⟩
  have hmap : A'.map F.subtype = A := by ext i j; simp [A']
  have hdet' : A'.det ≠ 0 := by
    intro h0
    apply hdet
    rw [← hmap]
    have := RingHom.map_det F.subtype A'
    simpa [h0] using this.symm
  have h1 : A' *ᵥ (A'⁻¹ *ᵥ a') = a' := by
    simp only [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet'),
      Matrix.one_mulVec]
  set y : k → K := fun i => ((A'⁻¹ *ᵥ a') i : K)
  have hy : A *ᵥ y = a := by
    ext i
    have := congrArg F.subtype (congrFun h1 i)
    simpa [Matrix.mulVec, dotProduct, A', a', y] using this
  have hxy : x = y := by
    have h0 : A *ᵥ (x - y) = 0 := by rw [Matrix.mulVec_sub, hx, hy, sub_self]
    have := Matrix.eq_zero_of_mulVec_eq_zero hdet h0
    exact sub_eq_zero.mp this
  intro i
  rw [hxy]
  exact ((A'⁻¹ *ᵥ a') i).2

variable {ιL ιH ι : Type*} [Fintype ιL] [Fintype ιH] [DecidableEq ιH]

/-- **The high solution is affine in the moved quantities.**  Two solutions of block systems with
the same `T_high` and the same low solution `g_low`, whose `B` and `b_high` differ by
`∑ c_n Bn_n` and `∑ c_n βn_n`, have high parts differing by `∑ b_n c_n`, with every `b_n` in a
subfield containing `T_high`, `g_low`, `Bn_n` and `βn_n`. -/
theorem highBlock_affine (F : Subfield K) (S : Finset ι) (c : ι → K)
    (TH : Matrix ιH ιH K) (hTH : ∀ i j, TH i j ∈ F) (hdet : TH.det ≠ 0)
    (B B' : Matrix ιH ιL K) (Bn : ι → Matrix ιH ιL K) (bH bH' : ιH → K) (βn : ι → ιH → K)
    (gL : ιL → K) (hgL : ∀ i, gL i ∈ F) (hBn : ∀ n i j, Bn n i j ∈ F) (hβn : ∀ n i, βn n i ∈ F)
    (hB : B' = B + ∑ n ∈ S, c n • Bn n) (hb : bH' = bH + ∑ n ∈ S, c n • βn n)
    (gH gH' : ιH → K) (h1 : B *ᵥ gL + TH *ᵥ gH = bH) (h2 : B' *ᵥ gL + TH *ᵥ gH' = bH') :
    ∃ b : ι → ιH → K, (∀ n i, b n i ∈ F) ∧ ∀ i, gH' i = gH i + ∑ n ∈ S, b n i * c n := by
  classical
  have hdetU : IsUnit TH.det := isUnit_iff_ne_zero.mpr hdet
  have hw : ∀ n, ∃ x : ιH → K, (∀ i, x i ∈ F) ∧ TH *ᵥ x = βn n - Bn n *ᵥ gL := by
    intro n
    have hsol : TH *ᵥ (TH⁻¹ *ᵥ (βn n - Bn n *ᵥ gL)) = βn n - Bn n *ᵥ gL := by
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdetU, Matrix.one_mulVec]
    refine ⟨_, solve_mem_subfield F TH hTH hdet _ _ (fun i => ?_) hsol, hsol⟩
    simp only [Pi.sub_apply, Matrix.mulVec, dotProduct]
    exact F.sub_mem (hβn n i) (F.sum_mem fun j _ => F.mul_mem (hBn n i j) (hgL j))
  choose b hbF hbS using hw
  refine ⟨b, hbF, fun i => ?_⟩
  have hdiff : TH *ᵥ (gH' - gH - ∑ n ∈ S, c n • b n) = 0 := by
    have e1 : TH *ᵥ gH' - TH *ᵥ gH = (bH' - bH) - (B' - B) *ᵥ gL := by
      have a1 : TH *ᵥ gH = bH - B *ᵥ gL := eq_sub_of_add_eq' h1
      have a2 : TH *ᵥ gH' = bH' - B' *ᵥ gL := eq_sub_of_add_eq' h2
      rw [a1, a2, Matrix.sub_mulVec]; abel
    have e2 : TH *ᵥ ∑ n ∈ S, c n • b n = ∑ n ∈ S, c n • (βn n - Bn n *ᵥ gL) := by
      rw [Matrix.mulVec_sum]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [Matrix.mulVec_smul, hbS]
    have e3 : (bH' - bH) - (B' - B) *ᵥ gL = ∑ n ∈ S, c n • (βn n - Bn n *ᵥ gL) := by
      rw [hb, hB]
      simp only [add_sub_cancel_left, Matrix.sum_mulVec, Matrix.smul_mulVec, smul_sub,
        Finset.sum_sub_distrib]
    rw [Matrix.mulVec_sub, Matrix.mulVec_sub, e2, ← e3]
    rw [e1, sub_self]
  have hz := Matrix.eq_zero_of_mulVec_eq_zero hdet hdiff
  have := congrFun hz i
  simp only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this
  rw [Finset.sum_congr rfl fun n _ => mul_comm (c n) (b n i)] at this
  linear_combination this

end

end SkewRibbonRecognition
