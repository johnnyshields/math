-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/CofaceBordered.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/CofaceBordered.lean
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/CofaceBordered.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.CofaceAlgebra

/-!
# The bordered determinant for the numerator coefficients

Formalizes `shields-2026-skew-ribbon-recognition.tex`, appendix "Cofaces, two-copy identities, and
native residues" (`app:cofaces`, `ph:coface-data`), the determinant step for `P_a`.

With `T = (h_{ξ_i - ζ_j})`, the zero column `b = (h_{ξ_i})` and the row `r = (h_{a - ζ_j})`, the
numerator coefficient `[HG]_a = h_a - r T⁻¹ b` is the bordered determinant over `det T`.  When the
rows `r` vanishes on the first `c` columns and the lists have a cut after `c`, the quotient only
involves the lower block.

Sorry-free.
-/

namespace SkewRibbonRecognition

open Matrix SkewGluing
open scoped Matrix

/-- The row `(h_{a - ζ_j})` over the fraction field of `Λ`. -/
noncomputable def rowVecF {k : ℕ} (ζ : Fin k → ℤ) (a : ℤ) : Fin k → FractionRing Lambda :=
  fun j => algebraMap Lambda (FractionRing Lambda) (hh (a - ζ j))

/-- The bordered lists: rows `ξ` then `a`, columns `ζ` then `0`. -/
def borderedRows {k : ℕ} (ξ : Fin k → ℤ) (a : ℤ) : Fin (k + 1) → ℤ := Fin.snoc ξ a

def borderedCols {k : ℕ} (ζ : Fin k → ℤ) : Fin (k + 1) → ℤ := Fin.snoc ζ 0

/-- **The numerator coefficient as a bordered determinant** on the lower block. -/
theorem numerator_coefficient {c m : ℕ} {ξ ζ : Fin (c + m) → ℤ} (hξ : StrictAnti ξ)
    (hζ : StrictAnti ζ) (hle : ∀ i, ζ i ≤ ξ i)
    (hcut : ∀ (i : Fin m) (j : Fin c), ξ (Fin.natAdd c i) < ζ (Fin.castAdd m j)) (a : ℤ)
    (hr : ∀ j : Fin c, a < ζ (Fin.castAdd m j)) :
    algebraMap Lambda (FractionRing Lambda) (hh a) -
        rowVecF ζ a ⬝ᵥ ((jtF ξ ζ)⁻¹ *ᵥ zeroCol ξ) =
      (jtF (borderedRows (fun i : Fin m => ξ (Fin.natAdd c i)) a)
          (borderedCols (fun j : Fin m => ζ (Fin.natAdd c j)))).det /
        (lowerBlock ξ ζ).det := by
  set e : Fin c ⊕ Fin m ≃ Fin (c + m) := finSumFinEquiv with he
  set A : Matrix (Fin c) (Fin c) (FractionRing Lambda) :=
    jtF (fun i => ξ (Fin.castAdd m i)) (fun j => ζ (Fin.castAdd m j)) with hA
  set B : Matrix (Fin c) (Fin m) (FractionRing Lambda) :=
    Matrix.of fun i j => algebraMap Lambda (FractionRing Lambda)
      (hh (ξ (Fin.castAdd m i) - ζ (Fin.natAdd c j))) with hB
  set C := lowerBlock ξ ζ with hC
  have hsub : (jtF ξ ζ).submatrix e e = fromBlocks A B 0 C := by
    ext (i | i) (j | j)
    · simp [hA, jtF, jtMatrix, e]
    · simp [hB, jtF, jtMatrix, e]
    · have := hcut i j
      have hneg : ξ (Fin.natAdd c i) - ζ (Fin.castAdd m j) < 0 := by omega
      simp [jtF, jtMatrix, e, hh_of_neg hneg]
    · simp [hC, lowerBlock, jtF, jtMatrix, e]
  have hAdet : A.det ≠ 0 := by
    refine det_jtF_ne_zero (fun i j hij => hξ ?_) (fun i j hij => hζ ?_) fun i => hle _
    · exact Fin.lt_def.mpr (Fin.lt_def.mp hij)
    · exact Fin.lt_def.mpr (Fin.lt_def.mp hij)
  have hCdet : C.det ≠ 0 := by
    refine det_jtF_ne_zero (fun i j hij => hξ ?_) (fun i j hij => hζ ?_) fun i => hle _
    · exact Fin.lt_def.mpr (by have := Fin.lt_def.mp hij; rw [Fin.val_natAdd, Fin.val_natAdd]; omega)
    · exact Fin.lt_def.mpr (by have := Fin.lt_def.mp hij; rw [Fin.val_natAdd, Fin.val_natAdd]; omega)
  have hAu : IsUnit A := (Matrix.isUnit_iff_isUnit_det A).mpr (isUnit_iff_ne_zero.mpr hAdet)
  have hCu : IsUnit C := (Matrix.isUnit_iff_isUnit_det C).mpr (isUnit_iff_ne_zero.mpr hCdet)
  have hinv := inv_fromBlocks_zero₂₁_of_isUnit_iff A B C ⟨fun _ => hCu, fun _ => hAu⟩
  -- the lower part of the solution
  set bA : Fin c → FractionRing Lambda := fun i => zeroCol ξ (Fin.castAdd m i) with hbA
  set bC : Fin m → FractionRing Lambda := fun i => zeroCol ξ (Fin.natAdd c i) with hbC
  have hb : zeroCol ξ ∘ e = Sum.elim bA bC := by
    funext s; rcases s with i | i <;> simp [e, hbA, hbC]
  have hx : ((jtF ξ ζ)⁻¹ *ᵥ zeroCol ξ) ∘ e = (fromBlocks A B 0 C)⁻¹ *ᵥ (zeroCol ξ ∘ e) := by
    rw [← hsub, Matrix.inv_submatrix_equiv, Matrix.submatrix_mulVec_equiv]
    simp [Function.comp_def]
  rw [hb, hinv, fromBlocks_mulVec] at hx
  have hxC : ∀ j : Fin m, ((jtF ξ ζ)⁻¹ *ᵥ zeroCol ξ) (Fin.natAdd c j) = (C⁻¹ *ᵥ bC) j := by
    intro j
    have := congrFun hx (Sum.inr j)
    simpa [e] using this
  have hdot : rowVecF ζ a ⬝ᵥ ((jtF ξ ζ)⁻¹ *ᵥ zeroCol ξ) =
      (fun j : Fin m => rowVecF ζ a (Fin.natAdd c j)) ⬝ᵥ (C⁻¹ *ᵥ bC) := by
    unfold dotProduct
    rw [← e.sum_comp, Fintype.sum_sum_type]
    have h0 : ∀ i : Fin c, rowVecF ζ a (e (Sum.inl i)) *
        ((jtF ξ ζ)⁻¹ *ᵥ zeroCol ξ) (e (Sum.inl i)) = 0 := by
      intro i
      have : rowVecF ζ a (e (Sum.inl i)) = 0 := by
        have hneg : a - ζ (Fin.castAdd m i) < 0 := by have := hr i; omega
        simp [rowVecF, e, hh_of_neg hneg]
      rw [this, zero_mul]
    rw [Finset.sum_eq_zero fun i _ => h0 i, zero_add]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [show e (Sum.inr j) = Fin.natAdd c j by simp [e], hxC]
  set rC : Fin m → FractionRing Lambda := fun j => rowVecF ζ a (Fin.natAdd c j) with hrC
  set e2 : Fin m ⊕ Fin 1 ≃ Fin (m + 1) := finSumFinEquiv with he2
  set K := jtF (borderedRows (fun i : Fin m => ξ (Fin.natAdd c i)) a)
    (borderedCols (fun j : Fin m => ζ (Fin.natAdd c j))) with hK
  have hsub2 : K.submatrix e2 e2 = fromBlocks C (Matrix.of fun i (_ : Fin 1) => bC i)
      (Matrix.of fun (_ : Fin 1) j => rC j)
      (Matrix.of fun (_ : Fin 1) (_ : Fin 1) => algebraMap Lambda (FractionRing Lambda) (hh a)) := by
    have h1 : ∀ i : Fin m, (Fin.castAdd 1 i) = i.castSucc := fun i => rfl
    have h2 : Fin.natAdd m (0 : Fin 1) = Fin.last m := Fin.ext (by simp)
    ext (i | i) (j | j)
    · simp [hK, hC, lowerBlock, jtF, jtMatrix, e2, borderedRows, borderedCols, h1]
    · have : j = 0 := Subsingleton.elim _ _
      subst this
      simp [hK, hbC, zeroCol, jtF, jtMatrix, e2, borderedRows, borderedCols, h1, h2]
    · have : i = 0 := Subsingleton.elim _ _
      subst this
      simp [hK, hrC, rowVecF, jtF, jtMatrix, e2, borderedRows, borderedCols, h1, h2]
    · have hi : i = 0 := Subsingleton.elim _ _
      have hj : j = 0 := Subsingleton.elim _ _
      subst hi hj
      simp [hK, jtF, jtMatrix, e2, borderedRows, borderedCols, h2]
  haveI : Invertible C := Matrix.invertibleOfIsUnitDet C (isUnit_iff_ne_zero.mpr hCdet)
  have hdetK : K.det = C.det * (algebraMap Lambda (FractionRing Lambda) (hh a) -
      rC ⬝ᵥ (C⁻¹ *ᵥ bC)) := by
    rw [← Matrix.det_submatrix_equiv_self e2 K, hsub2, det_fromBlocks₁₁]
    congr 1
    rw [Matrix.det_unique]
    simp only [Matrix.sub_apply, Matrix.mul_apply, dotProduct, Matrix.mulVec,
      Matrix.invOf_eq_nonsing_inv, Matrix.of_apply, Finset.mul_sum, Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm]
  rw [hdot, hdetK]
  field_simp

end SkewRibbonRecognition
