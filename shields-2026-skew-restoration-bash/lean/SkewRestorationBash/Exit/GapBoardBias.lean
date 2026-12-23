/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.StraightHeadCentralDet
import SkewRestorationBash.OrdinarySeatGeometry
import SkewRestorationBash.UpperRecognition

/-!
# A physical gap board is a weak board of the bias calculus

An actual gap board over the physical raw matrix has sorted row and column flags that are strictly
increasing and feasible (its determinant is nonzero).  They define a `BiasBoard`, whose embedded
inverse under the physical evaluation of the tied raw is the physical inverse of the gap board.

Sorry-free.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewCoframeRigidity.Coframe (CohField)

section Bridge

variable {w : ℕ}

/-- The weak board of the bias calculus on the sorted flags of a physical gap board. -/
noncomputable def OrdinaryGapBoard.toBias (B : OrdinaryGapBoard (physicalRawMatrix (w + 1))) :
    BiasBoard w B.rank where
  rows := fun a => B.rowEmb a
  cols := fun a => B.colEmb a
  rows_strict := fun _ _ hab => Fin.lt_def.mpr (B.rowEmb_strictMono hab)
  cols_strict := fun _ _ hab => Fin.lt_def.mpr (B.colEmb_strictMono hab)
  feasible := fun i => Fin.le_def.mpr (B.feasible i)

-- TODO-COPIED: `one_tail_integral_raw_eval` of `OrdinaryOneTailCalibration.lean`, where it is
-- private.
theorem bias_integral_raw_eval (w : ℕ) :
    (biasIntegralRaw w).map ordinaryPhysicalBiasEval = physicalRawMatrix (w + 1) := by
  let h : 0 + (w + 1) ≤ w + 1 := by simp
  have hf : strideWindow h = id := funext fun i => Fin.ext (Nat.zero_add i.val)
  have he := ordinary_physical_raw_window h
  rw [hf] at he
  exact he.symm

theorem OrdinaryGapBoard.toBias_integralMatrix_map
    (B : OrdinaryGapBoard (physicalRawMatrix (w + 1))) :
    B.toBias.integralMatrix.map ordinaryPhysicalBiasEval = B.sortedSquare := by
  have h : B.toBias.integralMatrix.map ordinaryPhysicalBiasEval =
      ((biasIntegralRaw w).map ordinaryPhysicalBiasEval).submatrix B.rowEmb B.colEmb := by
    ext i j
    rfl
  rw [h, bias_integral_raw_eval]
  rfl

/-- **The embedded inverse of the bias board is the physical inverse of the gap board.** -/
theorem OrdinaryGapBoard.toBias_embeddedInverse
    (B : OrdinaryGapBoard (physicalRawMatrix (w + 1))) :
    B.toBias.embeddedInverse ordinaryPhysicalBiasEval = B.physicalInverse := by
  have hinv : (B.toBias.integralMatrix.map ordinaryPhysicalBiasEval)⁻¹ = B.sortedInverse := by
    rw [B.toBias_integralMatrix_map]
    exact Matrix.inv_eq_left_inv B.sortedInverse_mul_sortedSquare
  unfold BiasBoard.embeddedInverse
  rw [hinv]
  change embeddedNegativeInverse B.rowEmb B.colEmb B.sortedInverse =
    embeddedNegativeInverse (Function.Embedding.subtype (· ∈ B.rows))
      (Function.Embedding.subtype (· ∈ B.cols)) B.inverse
  refine embedded_inverse_eq_of_flag_ranges B.rowEmb B.colEmb
    (Function.Embedding.subtype (· ∈ B.rows)) (Function.Embedding.subtype (· ∈ B.cols))
    (physicalRawMatrix (w + 1)) B.sortedInverse B.inverse B.sortedInverse_mul_sortedSquare
    B.raw_mul_inverse ?_ ?_
  · ext x
    simp only [Set.mem_range, Function.Embedding.coe_subtype]
    constructor
    · rintro ⟨a, rfl⟩
      exact ⟨B.rowIso a, rfl⟩
    · rintro ⟨⟨y, hy⟩, rfl⟩
      exact ⟨B.rowIso.symm ⟨y, hy⟩, by simp [OrdinaryGapBoard.rowEmb]⟩
  · ext x
    simp only [Set.mem_range, Function.Embedding.coe_subtype]
    constructor
    · rintro ⟨a, rfl⟩
      exact ⟨B.colIso a, rfl⟩
    · rintro ⟨⟨y, hy⟩, rfl⟩
      exact ⟨B.colIso.symm ⟨y, hy⟩, by simp [OrdinaryGapBoard.colEmb]⟩

end Bridge

section Reading

variable {w : ℕ} {χ : CohField}

theorem OrdinaryGapBoard.toBias_cols_ne_zero (B : OrdinaryGapBoard (physicalRawMatrix (w + 1)))
    (h0 : (0 : Fin (w + 1)) ∉ B.cols) : ∀ i, B.toBias.cols i ≠ 0 := by
  intro i hi
  apply h0
  have : B.colEmb i ∈ B.cols := (B.colIso i).property
  have e : (B.colEmb i : Fin (w + 1)) = 0 := hi
  rw [e] at this
  exact this

/-- **The zero reference of a reading is the normalized head of a bias read.**  The true cap and the
zero board of a reading over the physical raw matrix, as weak boards of the bias calculus, have
the normalized head `R.normalized R.zero.physicalInverse` in the cap gauge. -/
theorem reading_zero_eq_normalizedHead (R : OrdinaryBalancedReading (physicalRawMatrix (w + 1)) χ)
    (h0 : (0 : Fin (w + 1)) ∉ R.cap.cols) :
    R.normalized R.zero.physicalInverse =
      (⟨R.cap.toBias, R.zero.toBias, R.cap.toBias_cols_ne_zero h0⟩ :
        BiasLocalRead w R.cap.rank R.zero.rank).normalizedHead ordinaryPhysicalBiasEval := by
  unfold BiasLocalRead.normalizedHead OrdinaryBalancedReading.normalized
  rw [R.zero.toBias_embeddedInverse]
  congr 1
  apply Units.ext
  change Shields.toeplitzLower (fun n => PowerSeries.coeff n (R.gauge : PowerSeries CohField))
      (w + 1) = Shields.toeplitzLower
      (columnCoefficients (R.cap.toBias.capCreation ordinaryPhysicalBiasEval)) (w + 1)
  have hcr : R.cap.toBias.capCreation ordinaryPhysicalBiasEval =
      creationColumn R.cap.physicalInverse (physicalRawMatrix (w + 1)) (Pi.single 0 1) := by
    unfold BiasBoard.capCreation
    rw [R.cap.toBias_embeddedInverse, bias_integral_raw_eval]
  rw [hcr]
  apply Matrix.ext
  intro i j
  rw [Shields.toeplitzLower_apply, Shields.toeplitzLower_apply]
  split_ifs with hji
  · have hk : i.val - j.val < w + 1 := (Nat.sub_le _ _).trans_lt i.isLt
    have h := congrFun R.creation ⟨i.val - j.val, hk⟩
    rw [Matrix.mulVec_single_one] at h
    change Shields.toeplitzLower (fun n => PowerSeries.coeff n (R.gauge : PowerSeries CohField))
        (w + 1) ⟨i.val - j.val, hk⟩ 0 = _ at h
    rw [Shields.toeplitzLower_apply] at h
    simp only [Fin.val_zero, Nat.zero_le, ite_true, Nat.sub_zero] at h
    rw [columnCoefficients]
    simp only [hk, ↓reduceDIte]
    exact h
  · rfl

end Reading


end SkewRestorationBash
