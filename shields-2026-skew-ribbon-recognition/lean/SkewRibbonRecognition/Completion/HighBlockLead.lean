/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonRecognition.Completion.HighBlockShear

/-!
# The high solve when only leading rows carry the moved letters

Formalizes the refinement of `highBlock_affine` that the profile needs.  The high block
`T_high = [[T₁₁, T₁₂], [0, T₂₂]]` is split into leading rows `P` and the others `Q`; the moved
quantities `c_n` enter only through the `P` rows of `B` and `b_high`, and the block of `T_high` from
the `Q` rows against the `P` columns vanishes.  Then `g_Q` is unchanged and `g_P` changes by
`∑ b_n c_n`, where each `b_n` is the solution of the square system `T₁₁ b_n = β_n - B_n g_low` and
so lies in any subfield containing `T₁₁`, `g_low`, `B_n`, `β_n`.  The blocks `T₁₂` and `T₂₂`, which
may carry letters outside the subfield, never enter the coefficients.

* `highBlock_affine_lead`: the decomposition.
* `highBlock_shear_lead`: the same for a derivation, `D g'_P = D g_P`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open Matrix

section

variable {K : Type*} [Field K]
variable {ιL ιP ιQ ι : Type*} [Fintype ιL] [Fintype ιP] [Fintype ιQ] [DecidableEq ιP]
  [DecidableEq ιQ]

theorem highBlock_affine_lead (F : Subfield K) (S : Finset ι) (c : ι → K)
    (T11 : Matrix ιP ιP K) (T12 : Matrix ιP ιQ K) (T22 : Matrix ιQ ιQ K)
    (hT11 : ∀ i j, T11 i j ∈ F) (hd11 : T11.det ≠ 0) (hd22 : T22.det ≠ 0)
    (BP BP' : Matrix ιP ιL K) (BQ : Matrix ιQ ιL K) (Bn : ι → Matrix ιP ιL K)
    (bP bP' : ιP → K) (bQ : ιQ → K) (βn : ι → ιP → K) (gL : ιL → K) (hgL : ∀ i, gL i ∈ F)
    (hBn : ∀ n i j, Bn n i j ∈ F) (hβn : ∀ n i, βn n i ∈ F)
    (hB : BP' = BP + ∑ n ∈ S, c n • Bn n) (hb : bP' = bP + ∑ n ∈ S, c n • βn n)
    (gP gP' : ιP → K) (gQ gQ' : ιQ → K)
    (e1 : BP *ᵥ gL + T11 *ᵥ gP + T12 *ᵥ gQ = bP)
    (e1' : BP' *ᵥ gL + T11 *ᵥ gP' + T12 *ᵥ gQ' = bP')
    (e2 : BQ *ᵥ gL + T22 *ᵥ gQ = bQ) (e2' : BQ *ᵥ gL + T22 *ᵥ gQ' = bQ) :
    gQ' = gQ ∧ ∃ b : ι → ιP → K, (∀ n i, b n i ∈ F) ∧
      ∀ i, gP' i = gP i + ∑ n ∈ S, b n i * c n := by
  classical
  have hQ : gQ' = gQ := by
    have h0 : T22 *ᵥ (gQ' - gQ) = 0 := by
      rw [Matrix.mulVec_sub]
      have := e2'.trans e2.symm
      rw [add_right_inj] at this
      rw [this, sub_self]
    exact sub_eq_zero.mp (Matrix.eq_zero_of_mulVec_eq_zero hd22 h0)
  refine ⟨hQ, ?_⟩
  subst hQ
  have hdetU : IsUnit T11.det := isUnit_iff_ne_zero.mpr hd11
  have hw : ∀ n, ∃ x : ιP → K, (∀ i, x i ∈ F) ∧ T11 *ᵥ x = βn n - Bn n *ᵥ gL := by
    intro n
    have hsol : T11 *ᵥ (T11⁻¹ *ᵥ (βn n - Bn n *ᵥ gL)) = βn n - Bn n *ᵥ gL := by
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdetU, Matrix.one_mulVec]
    refine ⟨_, solve_mem_subfield F T11 hT11 hd11 _ _ (fun i => ?_) hsol, hsol⟩
    simp only [Pi.sub_apply, Matrix.mulVec, dotProduct]
    exact F.sub_mem (hβn n i) (F.sum_mem fun j _ => F.mul_mem (hBn n i j) (hgL j))
  choose b hbF hbS using hw
  refine ⟨b, hbF, fun i => ?_⟩
  have hdiff : T11 *ᵥ (gP' - gP - ∑ n ∈ S, c n • b n) = 0 := by
    have a1 : T11 *ᵥ gP = bP - BP *ᵥ gL - T12 *ᵥ gQ' := by
      rw [← e1]; abel
    have a2 : T11 *ᵥ gP' = bP' - BP' *ᵥ gL - T12 *ᵥ gQ' := by
      rw [← e1']; abel
    have e2s : T11 *ᵥ ∑ n ∈ S, c n • b n = ∑ n ∈ S, c n • (βn n - Bn n *ᵥ gL) := by
      rw [Matrix.mulVec_sum]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [Matrix.mulVec_smul, hbS]
    have e3 : (bP' - bP) - (BP' - BP) *ᵥ gL = ∑ n ∈ S, c n • (βn n - Bn n *ᵥ gL) := by
      rw [hb, hB]
      simp only [add_sub_cancel_left, Matrix.sum_mulVec, Matrix.smul_mulVec, smul_sub,
        Finset.sum_sub_distrib]
    rw [Matrix.mulVec_sub, Matrix.mulVec_sub, e2s, ← e3, a1, a2, Matrix.sub_mulVec]
    abel
  have hz := Matrix.eq_zero_of_mulVec_eq_zero hd11 hdiff
  have := congrFun hz i
  simp only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this
  rw [Finset.sum_congr rfl fun n _ => mul_comm (c n) (b n i)] at this
  linear_combination this

end

section

variable {K : Type*} [Field K] [Algebra ℚ K]
variable {ιL ιP ιQ ι : Type*} [Fintype ιL] [Fintype ιP] [Fintype ιQ] [DecidableEq ιP]
  [DecidableEq ιQ]

/-- **The leading high solution has the same outside derivative at both alphabets.** -/
theorem highBlock_shear_lead (D : Derivation ℚ K K) (S : Finset ι) (c : ι → K)
    (hc : ∀ n ∈ S, D (c n) = 0)
    (T11 : Matrix ιP ιP K) (T12 : Matrix ιP ιQ K) (T22 : Matrix ιQ ιQ K)
    (hT11 : ∀ i j, D (T11 i j) = 0) (hd11 : T11.det ≠ 0) (hd22 : T22.det ≠ 0)
    (BP BP' : Matrix ιP ιL K) (BQ : Matrix ιQ ιL K) (Bn : ι → Matrix ιP ιL K)
    (bP bP' : ιP → K) (bQ : ιQ → K) (βn : ι → ιP → K) (gL : ιL → K) (hgL : ∀ i, D (gL i) = 0)
    (hBn : ∀ n i j, D (Bn n i j) = 0) (hβn : ∀ n i, D (βn n i) = 0)
    (hB : BP' = BP + ∑ n ∈ S, c n • Bn n) (hb : bP' = bP + ∑ n ∈ S, c n • βn n)
    (gP gP' : ιP → K) (gQ gQ' : ιQ → K)
    (e1 : BP *ᵥ gL + T11 *ᵥ gP + T12 *ᵥ gQ = bP)
    (e1' : BP' *ᵥ gL + T11 *ᵥ gP' + T12 *ᵥ gQ' = bP')
    (e2 : BQ *ᵥ gL + T22 *ᵥ gQ = bQ) (e2' : BQ *ᵥ gL + T22 *ᵥ gQ' = bQ) (i : ιP) :
    D (gP' i) = D (gP i) := by
  obtain ⟨-, b, hbF, hbS⟩ := highBlock_affine_lead (derivConstants D) S c T11 T12 T22 hT11 hd11 hd22
    BP BP' BQ Bn bP bP' bQ βn gL hgL hBn hβn hB hb gP gP' gQ gQ' e1 e1' e2 e2'
  exact shear_invariance D S (gP i) (gP' i) (fun n => b n i) c (hbS i) (fun n _ => hbF n i) hc

end

end SkewRibbonRecognition
