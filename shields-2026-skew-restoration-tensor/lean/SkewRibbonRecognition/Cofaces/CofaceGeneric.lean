-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/CofaceGeneric.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/CofaceGeneric.lean
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/CofaceGeneric.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.CofaceNumerator

/-!
# The coframe algebra for an arbitrary letter sequence

Formalizes `shields-2026-skew-ribbon-recognition.tex`, appendix "Cofaces, two-copy identities, and
native residues" (`app:cofaces`, `ph:coface-data`): the determinant identities of the coface data for
any letter sequence `h : ℤ → K` over a field with `h n = 0` for `n < 0`, in particular for the
coherent letters `H_0 = ϑ, H_1, H_2, …`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open Matrix SkewGluing
open scoped Matrix

variable {K : Type*} [Field K]

/-- The Jacobi-Trudi matrix of an arbitrary letter sequence. -/
def jtG (h : ℤ → K) {k : ℕ} (ξ ζ : Fin k → ℤ) : Matrix (Fin k) (Fin k) K :=
  Matrix.of fun i j => h (ξ i - ζ j)

/-- The zero column `(h_{ξ_i})`. -/
def zeroColG (h : ℤ → K) {k : ℕ} (ξ : Fin k → ℤ) : Fin k → K := fun i => h (ξ i)

/-- The row `(h_{a - ζ_j})`. -/
def rowVecG (h : ℤ → K) {k : ℕ} (ζ : Fin k → ℤ) (a : ℤ) : Fin k → K := fun j => h (a - ζ j)

/-- The lower right block after the first `c` indices. -/
def lowerBlockG (h : ℤ → K) {c m : ℕ} (ξ ζ : Fin (c + m) → ℤ) : Matrix (Fin m) (Fin m) K :=
  jtG h (fun i => ξ (Fin.natAdd c i)) (fun j => ζ (Fin.natAdd c j))

/-- Block upper triangular form of the Jacobi-Trudi matrix at a closed cut. -/
theorem jtG_blocks {c m : ℕ} (h : ℤ → K) (hneg0 : ∀ n < 0, h n = 0) {ξ ζ : Fin (c + m) → ℤ}
    (hcut : ∀ (i : Fin m) (j : Fin c), ξ (Fin.natAdd c i) < ζ (Fin.castAdd m j)) :
    (jtG h ξ ζ).submatrix finSumFinEquiv finSumFinEquiv =
      fromBlocks (jtG h (fun i => ξ (Fin.castAdd m i)) (fun j => ζ (Fin.castAdd m j)))
        (Matrix.of fun (i : Fin c) (j : Fin m) => h (ξ (Fin.castAdd m i) - ζ (Fin.natAdd c j)))
        0 (lowerBlockG h ξ ζ) := by
  ext (i | i) (j | j)
  · simp [jtG]
  · simp [jtG]
  · have := hcut i j
    have hneg : ξ (Fin.natAdd c i) - ζ (Fin.castAdd m j) < 0 := by omega
    simp [jtG, hneg0 _ hneg]
  · simp [lowerBlockG, jtG]

/-- **The coframe coordinate at a column of the lower block**, for arbitrary letters. -/
theorem coframe_coordinate_G {c m : ℕ} (h : ℤ → K) (hneg0 : ∀ n < 0, h n = 0)
    {ξ ζ : Fin (c + m) → ℤ}
    (hAdet : (jtG h (fun i => ξ (Fin.castAdd m i)) (fun j => ζ (Fin.castAdd m j))).det ≠ 0)
    (hCdet : (lowerBlockG h ξ ζ).det ≠ 0)
    (hcut : ∀ (i : Fin m) (j : Fin c), ξ (Fin.natAdd c i) < ζ (Fin.castAdd m j)) (k : Fin m) :
    ((jtG h ξ ζ)⁻¹ *ᵥ zeroColG h ξ) (Fin.natAdd c k) =
      ((lowerBlockG h ξ ζ).updateCol k fun i => zeroColG h ξ (Fin.natAdd c i)).det /
        (lowerBlockG h ξ ζ).det := by
  have hsub := jtG_blocks h hneg0 hcut
  have hbc := block_cramer (jtG h (fun i => ξ (Fin.castAdd m i)) (fun j => ζ (Fin.castAdd m j)))
    (Matrix.of fun (i : Fin c) (j : Fin m) => h (ξ (Fin.castAdd m i) - ζ (Fin.natAdd c j)))
    (lowerBlockG h ξ ζ) hAdet hCdet
    (zeroColG h ξ ∘ finSumFinEquiv) k
  rw [← hsub, Matrix.inv_submatrix_equiv, Matrix.submatrix_mulVec_equiv] at hbc
  have hz : zeroColG h ξ = fun x => h (ξ x) := rfl
  simp only [hz, zeroColG] at hbc ⊢
  simpa [Function.comp_def] using hbc

variable {m : ℕ}

/-- Replacing column `k` by the zero column and moving it last (arbitrary letters). -/
theorem det_updateCol_zeroCol_G (h : ℤ → K) (ξ' ζ' : Fin (m + 1) → ℤ) (k : Fin (m + 1)) :
    ((jtG h ξ' ζ').updateCol k (zeroColG h ξ')).det =
      (-1) ^ (m - k.val) * (jtG h ξ' (dropAppendZero ζ' k)).det := by
  have hM : ((jtG h ξ' (dropAppendZero ζ' k)).submatrix id (moveLast k)) =
      (jtG h ξ' ζ').updateCol k (zeroColG h ξ') := by
    ext i x
    simp only [submatrix_apply, id_eq, updateCol_apply, jtG, of_apply,
      dropAppendZero_moveLast]
    by_cases hxk : x = k
    · subst hxk; simp [zeroColG]
    · simp [hxk]
  rw [← hM, Matrix.det_permute']
  have := sign_moveLast k
  simp only [this]
  push_cast
  rfl

/-- Sorting the bordered rows (arbitrary letters). -/
theorem det_bordered_sorted_G (h : ℤ → K) (ξ ζ : Fin m → ℤ) (a : ℤ) (p : Fin (m + 1)) :
    (jtG h (borderedRows ξ a) (borderedCols ζ)).det =
      (-1) ^ (m - p.val) * (jtG h (sortedRows ξ a p) (borderedCols ζ)).det := by
  have hM : jtG h (sortedRows ξ a p) (borderedCols ζ) =
      (jtG h (borderedRows ξ a) (borderedCols ζ)).submatrix (moveLast p) id := by
    ext i j; simp [jtG, sortedRows]
  rw [hM, Matrix.det_permute]
  have := sign_moveLast p
  simp only [this]
  have h2 : ((-1 : K)) ^ (m - p.val) * (-1) ^ (m - p.val) = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]; simp
  rw [← mul_assoc]
  push_cast
  rw [h2, one_mul]

/-- **The numerator coefficient as a bordered determinant** on the lower block (arbitrary
letters). -/
theorem numerator_coefficient_G {c : ℕ} (h : ℤ → K) (hneg0 : ∀ n < 0, h n = 0)
    {ξ ζ : Fin (c + m) → ℤ}
    (hAdet : (jtG h (fun i => ξ (Fin.castAdd m i)) (fun j => ζ (Fin.castAdd m j))).det ≠ 0)
    (hCdet : (lowerBlockG h ξ ζ).det ≠ 0)
    (hcut : ∀ (i : Fin m) (j : Fin c), ξ (Fin.natAdd c i) < ζ (Fin.castAdd m j)) (a : ℤ)
    (hr : ∀ j : Fin c, a < ζ (Fin.castAdd m j)) :
    h a - rowVecG h ζ a ⬝ᵥ ((jtG h ξ ζ)⁻¹ *ᵥ zeroColG h ξ) =
      (jtG h (borderedRows (fun i : Fin m => ξ (Fin.natAdd c i)) a)
          (borderedCols (fun j : Fin m => ζ (Fin.natAdd c j)))).det /
        (lowerBlockG h ξ ζ).det := by
  set e : Fin c ⊕ Fin m ≃ Fin (c + m) := finSumFinEquiv with he
  set A := jtG h (fun i => ξ (Fin.castAdd m i)) (fun j => ζ (Fin.castAdd m j)) with hA
  set B : Matrix (Fin c) (Fin m) K :=
    Matrix.of fun i j => h (ξ (Fin.castAdd m i) - ζ (Fin.natAdd c j)) with hB
  set C := lowerBlockG h ξ ζ with hC
  have hsub : (jtG h ξ ζ).submatrix e e = fromBlocks A B 0 C := jtG_blocks h hneg0 hcut
  have hAu : IsUnit A := (Matrix.isUnit_iff_isUnit_det A).mpr (isUnit_iff_ne_zero.mpr hAdet)
  have hCu : IsUnit C := (Matrix.isUnit_iff_isUnit_det C).mpr (isUnit_iff_ne_zero.mpr hCdet)
  have hinv := inv_fromBlocks_zero₂₁_of_isUnit_iff A B C ⟨fun _ => hCu, fun _ => hAu⟩
  set bA : Fin c → K := fun i => zeroColG h ξ (Fin.castAdd m i) with hbA
  set bC : Fin m → K := fun i => zeroColG h ξ (Fin.natAdd c i) with hbC
  have hb : zeroColG h ξ ∘ e = Sum.elim bA bC := by
    funext s; rcases s with i | i <;> simp [e, hbA, hbC]
  have hx : ((jtG h ξ ζ)⁻¹ *ᵥ zeroColG h ξ) ∘ e = (fromBlocks A B 0 C)⁻¹ *ᵥ (zeroColG h ξ ∘ e) := by
    rw [← hsub, Matrix.inv_submatrix_equiv, Matrix.submatrix_mulVec_equiv]
    simp [Function.comp_def]
  rw [hb, hinv, fromBlocks_mulVec] at hx
  have hxC : ∀ j : Fin m, ((jtG h ξ ζ)⁻¹ *ᵥ zeroColG h ξ) (Fin.natAdd c j) = (C⁻¹ *ᵥ bC) j := by
    intro j
    have := congrFun hx (Sum.inr j)
    simpa [e] using this
  have hdot : rowVecG h ζ a ⬝ᵥ ((jtG h ξ ζ)⁻¹ *ᵥ zeroColG h ξ) =
      (fun j : Fin m => rowVecG h ζ a (Fin.natAdd c j)) ⬝ᵥ (C⁻¹ *ᵥ bC) := by
    unfold dotProduct
    rw [← e.sum_comp, Fintype.sum_sum_type]
    have h0 : ∀ i : Fin c, rowVecG h ζ a (e (Sum.inl i)) *
        ((jtG h ξ ζ)⁻¹ *ᵥ zeroColG h ξ) (e (Sum.inl i)) = 0 := by
      intro i
      have : rowVecG h ζ a (e (Sum.inl i)) = 0 := by
        have hneg : a - ζ (Fin.castAdd m i) < 0 := by have := hr i; omega
        simp [rowVecG, e, hneg0 _ hneg]
      rw [this, zero_mul]
    rw [Finset.sum_eq_zero fun i _ => h0 i, zero_add]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [show e (Sum.inr j) = Fin.natAdd c j by simp [e], hxC]
  set rC : Fin m → K := fun j => rowVecG h ζ a (Fin.natAdd c j) with hrC
  set e2 : Fin m ⊕ Fin 1 ≃ Fin (m + 1) := finSumFinEquiv with he2
  set K' := jtG h (borderedRows (fun i : Fin m => ξ (Fin.natAdd c i)) a)
    (borderedCols (fun j : Fin m => ζ (Fin.natAdd c j))) with hK
  have hsub2 : K'.submatrix e2 e2 = fromBlocks C (Matrix.of fun i (_ : Fin 1) => bC i)
      (Matrix.of fun (_ : Fin 1) j => rC j)
      (Matrix.of fun (_ : Fin 1) (_ : Fin 1) => h a) := by
    have h1 : ∀ i : Fin m, (Fin.castAdd 1 i) = i.castSucc := fun i => rfl
    have h2 : Fin.natAdd m (0 : Fin 1) = Fin.last m := Fin.ext (by simp)
    ext (i | i) (j | j)
    · simp [hK, hC, lowerBlockG, jtG, e2, borderedRows, borderedCols, h1]
    · have : j = 0 := Subsingleton.elim _ _
      subst this
      simp [hK, hbC, zeroColG, jtG, e2, borderedRows, borderedCols, h1, h2]
    · have : i = 0 := Subsingleton.elim _ _
      subst this
      simp [hK, hrC, rowVecG, jtG, e2, borderedRows, borderedCols, h1, h2]
    · have hi : i = 0 := Subsingleton.elim _ _
      have hj : j = 0 := Subsingleton.elim _ _
      subst hi hj
      simp [hK, jtG, e2, borderedRows, borderedCols, h2]
  haveI : Invertible C := Matrix.invertibleOfIsUnitDet C (isUnit_iff_ne_zero.mpr hCdet)
  have hdetK : K'.det = C.det * (h a - rC ⬝ᵥ (C⁻¹ *ᵥ bC)) := by
    rw [← Matrix.det_submatrix_equiv_self e2 K', hsub2, det_fromBlocks₁₁]
    congr 1
    rw [Matrix.det_unique]
    simp only [Matrix.sub_apply, Matrix.mul_apply, dotProduct, Matrix.mulVec,
      Matrix.invOf_eq_nonsing_inv, Matrix.of_apply, Finset.mul_sum, Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm]
  rw [hdot, hdetK]
  field_simp

end SkewRibbonRecognition
