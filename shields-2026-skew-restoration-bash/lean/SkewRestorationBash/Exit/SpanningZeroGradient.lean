/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.ZeroHeadGradient

/-!
# The zero references of a turned pair of boards read the cap log-gradient, with no reading

`reading_pair_zero_gradient` is stated for balanced readings, which carry a nonspanning-zero field.
The same identity holds for any two pairs of a cap board and a zero board over the physical raw
matrix with the flag inclusions of the cap in the zero board, the creation column of the cap as the
gauge, and zero boards that are turns of one another.  A zero board that spans (its column zero is
a column of the zero board and not of the cap) is covered.

Sorry-free.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewCoframeRigidity.Coframe (CohField)

variable {w : ℕ}

/-- **The zero reference of a board pair is the normalized head of a bias read.**  The gauge is a
unit Toeplitz multiplier whose first column is the creation column of the cap. -/
theorem board_zero_eq_normalizedHead (cap zero : OrdinaryGapBoard (physicalRawMatrix (w + 1)))
    {a : ℕ → CohField} (ha : a 0 = 1) (h0 : (0 : Fin (w + 1)) ∉ cap.cols)
    (hcr : (toeplitzGaugeUnit (w + 1) ha : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField) *ᵥ
        Pi.single 0 1 =
      creationColumn cap.physicalInverse (physicalRawMatrix (w + 1)) (Pi.single 0 1)) :
    normalizedInverse (toeplitzGaugeUnit (w + 1) ha) zero.physicalInverse =
      (⟨cap.toBias, zero.toBias, cap.toBias_cols_ne_zero h0⟩ :
        BiasLocalRead w cap.rank zero.rank).normalizedHead ordinaryPhysicalBiasEval := by
  unfold BiasLocalRead.normalizedHead
  rw [zero.toBias_embeddedInverse]
  congr 1
  apply Units.ext
  change Shields.toeplitzLower a (w + 1) = Shields.toeplitzLower
    (columnCoefficients (cap.toBias.capCreation ordinaryPhysicalBiasEval)) (w + 1)
  have hcr' : cap.toBias.capCreation ordinaryPhysicalBiasEval =
      creationColumn cap.physicalInverse (physicalRawMatrix (w + 1)) (Pi.single 0 1) := by
    unfold BiasBoard.capCreation
    rw [cap.toBias_embeddedInverse, bias_integral_raw_eval]
  rw [hcr']
  apply Matrix.ext
  intro i j
  rw [Shields.toeplitzLower_apply, Shields.toeplitzLower_apply]
  split_ifs with hji
  · have hk : i.val - j.val < w + 1 := (Nat.sub_le _ _).trans_lt i.isLt
    have h := congrFun hcr ⟨i.val - j.val, hk⟩
    rw [Matrix.mulVec_single_one] at h
    change Shields.toeplitzLower a (w + 1) ⟨i.val - j.val, hk⟩ 0 = _ at h
    rw [Shields.toeplitzLower_apply] at h
    simp only [Fin.val_zero, Nat.zero_le, ite_true, Nat.sub_zero] at h
    rw [columnCoefficients]
    simp only [hk, ↓reduceDIte]
    exact h
  · rfl

/-- **The zero references of a turned pair of boards read the cap log-gradient.**  Two cap boards
and two zero boards over the physical raw matrix, each cap included in its zero board by the flag
inclusions of a literal cap, with the creation column of each cap as the gauge of its reference and
the two zero physical inverses turns of one another: the first rows of the two normalized zero
references differ by the logarithmic gradient of the ratio of the two cap determinants. -/
theorem board_pair_zero_gradient (Cf Cr Zf Zr : OrdinaryGapBoard (physicalRawMatrix (w + 1)))
    {af ar : ℕ → CohField} (haf : af 0 = 1) (har : ar 0 = 1)
    (h0f : (0 : Fin (w + 1)) ∉ Cf.cols) (h0r : (0 : Fin (w + 1)) ∉ Cr.cols)
    (hcrf : (toeplitzGaugeUnit (w + 1) haf : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField) *ᵥ
        Pi.single 0 1 =
      creationColumn Cf.physicalInverse (physicalRawMatrix (w + 1)) (Pi.single 0 1))
    (hcrr : (toeplitzGaugeUnit (w + 1) har : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField) *ᵥ
        Pi.single 0 1 =
      creationColumn Cr.physicalInverse (physicalRawMatrix (w + 1)) (Pi.single 0 1))
    (hrf : Cf.rows ⊆ Zf.rows) (hrr : Cr.rows ⊆ Zr.rows)
    (hcf : ∀ i ∈ Zf.cols, i ≠ 0 → i ∈ Cf.cols) (hcr : ∀ i ∈ Zr.cols, i ≠ 0 → i ∈ Cr.cols)
    (h : ordinaryCapTurn Zr.physicalInverse = Zf.physicalInverse) (q : Fin (w + 1)) :
    normalizedInverse (toeplitzGaugeUnit (w + 1) haf) Zf.physicalInverse 0 q -
        normalizedInverse (toeplitzGaugeUnit (w + 1) har) Zr.physicalInverse 0 q =
      biasLogGradient (ordinaryPhysicalBiasEval.comp (biasFixUnit w))
        Cf.toBias.coherentDet Cr.toBias.coherentDet q := by
  obtain ⟨hrow, hcol⟩ := gapBoard_reflect_of_turn Zf Zr h
  have hrk := gapBoard_rank_eq_of_reflect Zf Zr hrow
  rw [board_zero_eq_normalizedHead Cf Zf haf h0f hcrf,
    board_zero_eq_normalizedHead Cr Zr har h0r hcrr]
  have hincl₁ : Set.range Cf.toBias.rows ⊆ Set.range Zf.toBias.rows := by
    rw [Cf.range_toBias_rows, Zf.range_toBias_rows]
    exact Finset.coe_subset.mpr hrf
  have hincl₂ : Set.range Cr.toBias.rows ⊆ Set.range Zr.toBias.rows := by
    rw [Cr.range_toBias_rows, Zr.range_toBias_rows]
    exact Finset.coe_subset.mpr hrr
  have hcols₁ : ∀ i ∈ Set.range Zf.toBias.cols, i ≠ 0 → i ∈ Set.range Cf.toBias.cols := by
    intro i hi hne
    rw [Zf.range_toBias_cols, Finset.mem_coe] at hi
    rw [Cf.range_toBias_cols, Finset.mem_coe]
    exact hcf i hi hne
  have hcols₂ : ∀ i ∈ Set.range Zr.toBias.cols, i ≠ 0 → i ∈ Set.range Cr.toBias.cols := by
    intro i hi hne
    rw [Zr.range_toBias_cols, Finset.mem_coe] at hi
    rw [Cr.range_toBias_cols, Finset.mem_coe]
    exact hcr i hi hne
  rw [BiasLocalRead.normalizedHead_logGradient_of_inclusions _ ordinaryPhysicalBiasEval
      ordinary_physical_bias_eval_injective hincl₁ hcols₁ q,
    BiasLocalRead.normalizedHead_logGradient_of_inclusions _ ordinaryPhysicalBiasEval
      ordinary_physical_bias_eval_injective hincl₂ hcols₂ q]
  have hdet : Zr.toBias.coherentDet = Zf.toBias.coherentDet :=
    coherentDet_eq_of_reflected Zf.toBias Zr.toBias hrk
      (fun i => OrdinaryGapBoard.rowEmb_reflect Zf Zr hrk hrow i)
      (fun i => OrdinaryGapBoard.colEmb_reflect Zf Zr hrk hcol i)
  change biasLogGradient _ Cf.toBias.coherentDet Zf.toBias.coherentDet q -
      biasLogGradient _ Cr.toBias.coherentDet Zr.toBias.coherentDet q = _
  rw [hdet]
  unfold biasLogGradient
  ring

end SkewRestorationBash
