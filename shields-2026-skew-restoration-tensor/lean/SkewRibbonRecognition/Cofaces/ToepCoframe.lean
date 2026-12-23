-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/ToepCoframe.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/ToepCoframe.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/ToepCoframe.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.ToepSystem

/-!
# The left null vector of the bordered two-copy matrix is the Toeplitz vector

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:ordinary-two-copy`: the vector
`W (q r + b) = -ℓ b (2 - q)` of the left record is the left null vector `w₀ = (-c D₂⁻¹, 1)` of the
bordered two-copy matrix of `Z`, read at the rows of the three periods.

* `tcRow_image`, `tcCol_mem`: the rows and columns of the first three periods, by value.
* `borderLeft_inl_eq`: `-(c D⁻¹)` is any solution of `w D = -c`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewRibbonRecognition.Comparison SkewCofactorIndependence
  SkewCoframeRigidity.Coframe SkewCoframeRigidity.FixedCap Matrix

variable {μ : MarkedInner} {s t : ℤ}

/-- A solution of `w D = -c` is the left null vector off the port. -/
theorem borderLeft_inl_eq {K : Type*} [Field K] {m : Type*} [Fintype m] [DecidableEq m]
    {D : Matrix m m K} (hu : IsUnit D.det) (c w : m → K) (hw : w ᵥ* D = -c) (x : m) :
    borderLeft D c (Sum.inl x) = w x := by
  have : w = -(c ᵥ* D⁻¹) := by
    calc w = w ᵥ* (D * D⁻¹) := by
          rw [Matrix.mul_nonsing_inv _ hu, Matrix.vecMul_one]
      _ = -(c ᵥ* D⁻¹) := by rw [← Matrix.vecMul_vecMul, hw, Matrix.neg_vecMul]
  simp [borderLeft, this]

section Values

variable (hμ : μ.IsLegal) (hW : μ.W.Nonempty) (hca : μ.case = .a) (hph : μ.IsPhases s t)
include hμ hW hca hph

theorem tcRow_image :
    Finset.univ.image (fun x => tcRow μ s (Sum.inl x)) =
      toeplitzRows μ.period (ordBp μ) (ordBp μ ∪ ordBm μ) := by
  classical
  ext v
  simp only [Finset.mem_image, Finset.mem_univ, true_and, toeplitzRows, Finset.mem_union]
  constructor
  · rintro ⟨x, rfl⟩
    rcases x with (((i | i) | (i | i)) | e)
    · exact Or.inl (Or.inl (Or.inl (decList_mem _ rfl i)))
    · exact Or.inl (Or.inl (Or.inr (decList_mem _ rfl i)))
    · exact Or.inl (Or.inr ⟨_, Or.inl (decList_mem _ rfl i), rfl⟩)
    · exact Or.inl (Or.inr ⟨_, Or.inr (decList_mem _ rfl i), rfl⟩)
    · exact Or.inr ⟨_, decList_mem _ rfl e, rfl⟩
  · rintro ((h | ⟨b, hb, rfl⟩) | ⟨b, hb, rfl⟩)
    · rcases h with h | h
      · obtain ⟨i, hi⟩ := exists_decList _ rfl h
        exact ⟨Sum.inl (Sum.inl (Sum.inl i)), hi⟩
      · obtain ⟨i, hi⟩ := exists_decList _ rfl h
        exact ⟨Sum.inl (Sum.inl (Sum.inr i)), hi⟩
    · rcases hb with h | h
      · obtain ⟨i, hi⟩ := exists_decList _ rfl h
        exact ⟨Sum.inl (Sum.inr (Sum.inl i)), by simp [tcRow, hi]⟩
      · obtain ⟨i, hi⟩ := exists_decList _ rfl h
        exact ⟨Sum.inl (Sum.inr (Sum.inr i)), by simp [tcRow, hi]⟩
    · obtain ⟨i, hi⟩ := exists_decList _ rfl hb
      exact ⟨Sum.inr i, by simp [tcRow, hi]⟩

theorem tcCol_mem (x : (((Fin (ordBp μ).card ⊕ Fin (ordBm μ).card) ⊕
    (Fin (ordBp μ).card ⊕ Fin (ordBm μ).card)) ⊕ Fin (ordBp μ).card)) :
    tcCol μ t (Sum.inl x) ∈ toeplitzCols μ.period (ordCp μ t ∪ ordCm μ) (ordCp μ t) := by
  classical
  have hCp := card_ordCp hμ hW hca hph
  have hCm := card_ordCm hμ hW hca hph
  simp only [toeplitzCols, Finset.mem_union, Finset.mem_image]
  rcases x with (((i | i) | (i | i)) | e)
  · exact Or.inl (Or.inl (Or.inl (decList_mem _ hCp i)))
  · exact Or.inl (Or.inl (Or.inr (decList_mem _ hCm i)))
  · exact Or.inl (Or.inr ⟨_, Or.inl (decList_mem _ hCp i), rfl⟩)
  · exact Or.inl (Or.inr ⟨_, Or.inr (decList_mem _ hCm i), rfl⟩)
  · exact Or.inr ⟨_, decList_mem _ hCp e, rfl⟩

end Values

end SkewRibbonRecognition
