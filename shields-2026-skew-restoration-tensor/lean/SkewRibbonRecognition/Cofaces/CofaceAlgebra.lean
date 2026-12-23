-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/CofaceAlgebra.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/CofaceAlgebra.lean
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/CofaceAlgebra.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.BlockCramer
import SkewGluing.Irreducibility

/-!
# The coframe coordinates of a Jacobi-Trudi matrix with a closed cut

Formalizes `shields-2026-skew-ribbon-recognition.tex`, appendix "Cofaces, two-copy identities, and
native residues" (`app:cofaces`, `ph:coface-data`), the determinant step of the proof.

`T = (h_{ξ_i - ζ_j})` is the proper matrix of a connected diagram and `b = (h_{ξ_i})` its zero
column.  When the lists have a closed cut after `c` indices, `T` is block upper triangular, and the
coordinate of `T⁻¹ b` at a column of the lower block is the quotient of two determinants of the
lower block only.

Sorry-free.
-/

namespace SkewRibbonRecognition

open Matrix SkewGluing

/-- The Jacobi-Trudi matrix over the fraction field of `Λ`. -/
noncomputable def jtF {k : ℕ} (ξ ζ : Fin k → ℤ) : Matrix (Fin k) (Fin k) (FractionRing Lambda) :=
  (jtMatrix ξ ζ).map (algebraMap Lambda (FractionRing Lambda))

/-- The zero column `(h_{ξ_i})`. -/
noncomputable def zeroCol {k : ℕ} (ξ : Fin k → ℤ) : Fin k → FractionRing Lambda :=
  fun i => algebraMap Lambda (FractionRing Lambda) (hh (ξ i))

/-- The lower right block of `jtF` after the first `c` indices. -/
noncomputable def lowerBlock {c m : ℕ} (ξ ζ : Fin (c + m) → ℤ) :
    Matrix (Fin m) (Fin m) (FractionRing Lambda) :=
  jtF (fun i => ξ (Fin.natAdd c i)) (fun j => ζ (Fin.natAdd c j))

theorem det_jtF {k : ℕ} (ξ ζ : Fin k → ℤ) :
    (jtF ξ ζ).det = algebraMap Lambda (FractionRing Lambda) (jtMatrix ξ ζ).det := by
  unfold jtF
  exact (RingHom.map_det _ _).symm

theorem det_jtF_ne_zero {k : ℕ} {ξ ζ : Fin k → ℤ} (hξ : StrictAnti ξ) (hζ : StrictAnti ζ)
    (hle : ∀ i, ζ i ≤ ξ i) : (jtF ξ ζ).det ≠ 0 := by
  rw [det_jtF]
  exact (map_ne_zero_iff _ (IsFractionRing.injective Lambda _)).mpr (det_jtMatrix_ne_zero hξ hζ hle)

/-- **The coframe coordinate at a column of the lower block.** -/
theorem coframe_coordinate {c m : ℕ} {ξ ζ : Fin (c + m) → ℤ} (hξ : StrictAnti ξ)
    (hζ : StrictAnti ζ) (hle : ∀ i, ζ i ≤ ξ i)
    (hcut : ∀ (i : Fin m) (j : Fin c), ξ (Fin.natAdd c i) < ζ (Fin.castAdd m j)) (k : Fin m) :
    ((jtF ξ ζ)⁻¹ *ᵥ zeroCol ξ) (Fin.natAdd c k) =
      ((lowerBlock ξ ζ).updateCol k fun i => zeroCol ξ (Fin.natAdd c i)).det /
        (lowerBlock ξ ζ).det := by
  set e : Fin c ⊕ Fin m ≃ Fin (c + m) := finSumFinEquiv with he
  set A : Matrix (Fin c) (Fin c) (FractionRing Lambda) :=
    jtF (fun i => ξ (Fin.castAdd m i)) (fun j => ζ (Fin.castAdd m j)) with hA
  set B : Matrix (Fin c) (Fin m) (FractionRing Lambda) :=
    Matrix.of fun i j => algebraMap Lambda (FractionRing Lambda)
      (hh (ξ (Fin.castAdd m i) - ζ (Fin.natAdd c j))) with hB
  have hsub : (jtF ξ ζ).submatrix e e = fromBlocks A B 0 (lowerBlock ξ ζ) := by
    ext (i | i) (j | j)
    · simp [hA, jtF, jtMatrix, e]
    · simp [hB, jtF, jtMatrix, e]
    · have := hcut i j
      have hneg : ξ (Fin.natAdd c i) - ζ (Fin.castAdd m j) < 0 := by omega
      simp [jtF, jtMatrix, e, hh_of_neg hneg]
    · simp [lowerBlock, jtF, jtMatrix, e]
  have hAdet : A.det ≠ 0 := by
    refine det_jtF_ne_zero (fun i j hij => hξ ?_) (fun i j hij => hζ ?_) fun i => hle _
    · exact Fin.lt_def.mpr (Fin.lt_def.mp hij)
    · exact Fin.lt_def.mpr (Fin.lt_def.mp hij)
  have hCdet : (lowerBlock ξ ζ).det ≠ 0 := by
    refine det_jtF_ne_zero (fun i j hij => hξ ?_) (fun i j hij => hζ ?_) fun i => hle _
    · exact Fin.lt_def.mpr (by have := Fin.lt_def.mp hij; rw [Fin.val_natAdd, Fin.val_natAdd]; omega)
    · exact Fin.lt_def.mpr (by have := Fin.lt_def.mp hij; rw [Fin.val_natAdd, Fin.val_natAdd]; omega)
  have hbc := block_cramer A B (lowerBlock ξ ζ) hAdet hCdet (zeroCol ξ ∘ e) k
  rw [← hsub, Matrix.inv_submatrix_equiv, Matrix.submatrix_mulVec_equiv] at hbc
  simpa [e, Function.comp_def] using hbc

end SkewRibbonRecognition
