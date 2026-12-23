/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.ResidueProbeMonic
import SkewCornerDescent.Matrix.OriginalResiduePolynomialChain

/-!
# Lawful protected spectator solve

The original modified row generators give the finite triangular pivot
Jacobian. The compensated residue derivation is obtained by solving this
actual system, with no independent differentiation in the selected slot.
-/

open scoped BigOperators Matrix

namespace SkewRestorationBash

open SkewCornerDescent.Matrix SkewCornerDescent.Matrix.SelectedCoordinate MvPolynomial

variable {Y : CornerGluing.Diagram} {hY : CornerGluing.IsConnectedSkew Y}
variable (c : SelectedCoordinate Y hY)

private theorem protected_raw_derivative_polynomial (j : ℕ+) (hj : c.top < j)
    (f : CornerGluing.Lambda) :
    residueGeneratorDeriv c.top ⟨j, ne_of_gt hj⟩ (c.residueMap f) =
      c.residueMap (pderiv j f) := by
  have h0 : pderiv j (CornerGluing.cellSchur Y hY.1) = 0 := by
    apply pderiv_eq_zero_of_notMem_vars
    intro hmem
    have h : (j : ℕ) ≤ polynomialSpan (CornerGluing.cellSchur Y hY.1) :=
      Finset.le_sup hmem
    rw [CornerGluing.polynomialSpan_cellSchur hY, ← c.span_eq] at h
    exact (not_le_of_gt hj) h
  rw [c.original_residue_polynomial_chain j (ne_of_gt hj), h0, map_zero, mul_zero, sub_zero]

private theorem residue_modified_generator_pivot_ne_zero {ω : CornerGluing.MarkedInner}
    (hω : ω.IsLegal) (hhigh : ω.period ≤ (c.top : ℤ))
    (m M : ℕ+) (hM : (M : ℤ) = (m : ℤ) * ω.period + ω.width) :
    c.residueMap (pderiv M (ω.modifiedGenerator hω m)) ≠ 0 := by
  obtain ⟨hA, _, _, _⟩ := hω.normal_factors_ne_zero
  have hw : (ω.width : ℤ) < ω.period := hω.2.2.1.2
  have hw₀ : (0 : ℤ) ≤ ω.width := by positivity
  have hp₀ : 0 ≤ ω.period := (hw₀.trans_lt hw).le
  have hm : (1 : ℤ) ≤ m := by exact_mod_cast m.pos
  have htop : ω.period ≤ (M : ℤ) := by
    have h := mul_le_mul_of_nonneg_right hm hp₀
    rw [one_mul] at h
    omega
  have hAspan : (polynomialSpan (ω.normalA hω) : ℤ) < ω.period :=
    hω.normal_mark_spans.1.trans_lt hw
  have hAder : pderiv M (ω.normalA hω) = 0 := by
    apply pderiv_eq_zero_of_notMem_vars
    intro hmem
    have hh : (M : ℕ) ≤ polynomialSpan (ω.normalA hω) := Finset.le_sup hmem
    have hh' : (M : ℤ) ≤ polynomialSpan (ω.normalA hω) := by exact_mod_cast hh
    exact (not_lt_of_ge (htop.trans hh')) hAspan
  have hA' : c.residueMap (ω.normalA hω) ≠ 0 := by
    apply (c.residueMap_ne_zero_iff _).mpr
    apply c.not_dvd_lower hA
    apply mem_supported.mpr
    intro j hj
    have h : (j : ℕ) ≤ polynomialSpan (ω.normalA hω) := Finset.le_sup hj
    have hz : (j : ℤ) ≤ polynomialSpan (ω.normalA hω) := by exact_mod_cast h
    have hn : (j : ℤ) < (c.top : ℤ) := (hz.trans_lt hAspan).trans_le hhigh
    exact_mod_cast hn
  rw [CornerGluing.MarkedInner.modifiedGenerator]
  simp only [pderiv_mul, pderiv_pow, hAder, mul_zero, zero_mul, zero_add, map_mul, map_pow]
  exact mul_ne_zero (pow_ne_zero _ hA')
    (residue_native_row_probe_cofactor_regular c hω hhigh m M hM)

/-- The original selected residue admits a compensated spectator above the
selected span. It fixes every coarse image in the finite list with one
compensation at each later actual physical pivot. -/
theorem protected_residue_spectator_exists {ω : CornerGluing.MarkedInner}
    (hω : ω.IsLegal) (hhigh : ω.period ≤ (c.top : ℤ))
    (d : ℕ+) (hd : c.top < d) {n : ℕ} (coarse pivot : Fin n → ℕ+)
    (hpivot : StrictMono pivot) (hlater : ∀ i, d < pivot i)
    (hphase : ∀ i, (pivot i : ℤ) = (coarse i : ℤ) * ω.period + ω.width) :
    let index : Option (Fin n) → ℕ+ := fun i => i.elim d pivot
    let hindex : ∀ i, c.top < index i := fun i => i.rec hd (fun j => hd.trans (hlater j))
    ∃ weight : Fin n → OtherField c.top, ∀ i : Fin n,
      protectedResidueSpectator c index hindex (fun j => j.elim 1 weight)
        (c.residueMap (ω.modifiedGenerator hω (coarse i))) = 0 := by
  classical
  let K := OtherField c.top
  let f : Fin n → CornerGluing.Lambda := fun i => ω.modifiedGenerator hω (coarse i)
  let A : Matrix (Fin n) (Fin n) K := fun i j => c.residueMap (pderiv (pivot j) (f i))
  let b : Fin n → K := fun i => -c.residueMap (pderiv d (f i))
  have htri : A.IsLowerTriangular := by
    intro i j hij
    change c.residueMap (pderiv (pivot j) (f i)) = 0
    have hz : pderiv (pivot j) (f i) = 0 := by
      apply pderiv_eq_zero_of_notMem_vars
      intro hmem
      have he := hω.modifiedGenerator_var_le (coarse i) (pivot j) hmem
      rw [← hphase i] at he
      have hlt : (pivot i : ℤ) < (pivot j : ℤ) := by exact_mod_cast hpivot hij
      omega
    rw [hz, map_zero]
  have hdg (i : Fin n) : A i i ≠ 0 :=
    residue_modified_generator_pivot_ne_zero c hω hhigh (coarse i) (pivot i) (hphase i)
  have hdet : IsUnit A.det := by
    apply isUnit_iff_ne_zero.mpr
    rw [Matrix.det_of_isLowerTriangular A htri]
    exact Finset.prod_ne_zero_iff.mpr (fun i _ => hdg i)
  let x := A⁻¹ *ᵥ b
  have hx : A *ᵥ x = b := by
    change A *ᵥ (A⁻¹ *ᵥ b) = _
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A hdet, Matrix.one_mulVec]
  refine ⟨x, fun i => ?_⟩
  change protectedResidueSpectator c (fun j : Option (Fin n) => j.elim d pivot) _
    (fun j => j.elim 1 x) (c.residueMap (f i)) = 0
  rw [protectedResidueSpectator_apply, Fintype.sum_option]
  simp only [Option.elim_none, Option.elim_some, one_mul]
  have hdi := protected_raw_derivative_polynomial c d hd (f i)
  rw [hdi]
  have hsum : (∑ j : Fin n, x j *
      residueGeneratorDeriv c.top ⟨pivot j, ne_of_gt (hd.trans (hlater j))⟩
        (c.residueMap (f i))) = b i := by
    calc
      _ = (A *ᵥ x) i := by
        change (∑ j : Fin n, x j *
          residueGeneratorDeriv c.top ⟨pivot j, ne_of_gt (hd.trans (hlater j))⟩
            (c.residueMap (f i))) = ∑ j : Fin n, A i j * x j
        apply Finset.sum_congr rfl
        intro j _
        rw [protected_raw_derivative_polynomial c (pivot j) (hd.trans (hlater j)) (f i)]
        exact mul_comm _ _
      _ = b i := congrFun hx i
  rw [hsum]
  exact add_neg_cancel _

/-- In a protected spectator solve the earlier coarse images are fixed
automatically by the actual upper support of their substituted generators. -/
theorem protected_residue_spectator_fixes_earlier_coarse {ω : CornerGluing.MarkedInner}
    (hω : ω.IsLegal) (m : ℕ+) {I : Type*} [Fintype I]
    (index : I → ℕ+) (hindex : ∀ i, c.top < index i) (weight : I → OtherField c.top)
    (hbefore : ∀ i, (m : ℤ) * ω.period + ω.width < (index i : ℤ)) :
    protectedResidueSpectator c index hindex weight
      (c.residueMap (ω.modifiedGenerator hω m)) = 0 := by
  rw [protectedResidueSpectator_apply]
  refine Finset.sum_eq_zero fun i _ => ?_
  have hmem : ω.modifiedGenerator hω m ∈ supported ℚ {j : ℕ+ | j < index i} := by
    apply mem_supported.mpr
    intro j hj
    have h := (hω.modifiedGenerator_var_le m j hj).trans_lt (hbefore i)
    exact_mod_cast h
  have hlow := c.residue_supported_below (index i) (hindex i) hmem
  rw [residueGeneratorDeriv_lower c.top ⟨index i, ne_of_gt (hindex i)⟩ hlow, mul_zero]

end SkewRestorationBash
