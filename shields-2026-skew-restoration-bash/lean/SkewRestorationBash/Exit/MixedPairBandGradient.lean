/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.ZeroHeadGradient

/-!
# The first-row difference of the bands of two reflected heads is a cap log-gradient

For two heads `Z₁`, `Z₂` of a mate with reflected flags, read in the cap gauges `g₁`, `g₂` of two
caps `C₁`, `C₂` that omit column zero, with each cap included in its head in the sense of a deleting
or a keeping cap (rows of the cap among the rows of the head, positive columns of the head among the
columns of the cap), the first rows of the two normalized inverses differ by the logarithmic
gradient of the ratio of the two cap determinants.  This is `reading_pair_zero_gradient` with the
omissions of an ordinary reading replaced by the two inclusions alone, so that it applies to a
deleting cap and a keeping cap of different ranks.

Sorry-free.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewCoframeRigidity.Coframe (CohField)

section Gradient

variable {w : ℕ}

/-- A head read in the gauge of a cap is the normalized head of the bias read of the pair. -/
theorem band_eq_normalizedHead (g : (PowerSeries CohField)ˣ)
    (C Zb : OrdinaryGapBoard (physicalRawMatrix (w + 1)))
    (hcr : (capSeriesGauge w g : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField) *ᵥ
        (Pi.single 0 1 : Fin (w + 1) → CohField) =
      creationColumn C.physicalInverse (physicalRawMatrix (w + 1)) (Pi.single 0 1))
    (h0 : (0 : Fin (w + 1)) ∉ C.cols) :
    normalizedInverse (capSeriesGauge w g) Zb.physicalInverse =
      (⟨C.toBias, Zb.toBias, C.toBias_cols_ne_zero h0⟩ :
        BiasLocalRead w C.rank Zb.rank).normalizedHead ordinaryPhysicalBiasEval := by
  unfold BiasLocalRead.normalizedHead
  rw [Zb.toBias_embeddedInverse]
  congr 1
  apply Units.ext
  change Shields.toeplitzLower (fun n => PowerSeries.coeff n (g : PowerSeries CohField))
      (w + 1) = Shields.toeplitzLower
      (columnCoefficients (C.toBias.capCreation ordinaryPhysicalBiasEval)) (w + 1)
  have hcr' : C.toBias.capCreation ordinaryPhysicalBiasEval =
      creationColumn C.physicalInverse (physicalRawMatrix (w + 1)) (Pi.single 0 1) := by
    unfold BiasBoard.capCreation
    rw [C.toBias_embeddedInverse, bias_integral_raw_eval]
  rw [hcr']
  apply Matrix.ext
  intro i j
  rw [Shields.toeplitzLower_apply, Shields.toeplitzLower_apply]
  split_ifs with hji
  · have hk : i.val - j.val < w + 1 := (Nat.sub_le _ _).trans_lt i.isLt
    have h := congrFun hcr ⟨i.val - j.val, hk⟩
    rw [Matrix.mulVec_single_one] at h
    change Shields.toeplitzLower (fun n => PowerSeries.coeff n (g : PowerSeries CohField))
        (w + 1) ⟨i.val - j.val, hk⟩ 0 = _ at h
    rw [Shields.toeplitzLower_apply] at h
    simp only [Fin.val_zero, Nat.zero_le, ite_true, Nat.sub_zero] at h
    rw [columnCoefficients]
    simp only [hk, ↓reduceDIte]
    exact h
  · rfl

/-- **The first rows of the bands of two reflected heads differ by the cap log-gradient.** -/
theorem mixed_pair_band_gradient (g₁ g₂ : (PowerSeries CohField)ˣ)
    (Z₁ Z₂ C₁ C₂ : OrdinaryGapBoard (physicalRawMatrix (w + 1)))
    (hcr₁ : (capSeriesGauge w g₁ : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField) *ᵥ
        (Pi.single 0 1 : Fin (w + 1) → CohField) =
      creationColumn C₁.physicalInverse (physicalRawMatrix (w + 1)) (Pi.single 0 1))
    (hcr₂ : (capSeriesGauge w g₂ : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField) *ᵥ
        (Pi.single 0 1 : Fin (w + 1) → CohField) =
      creationColumn C₂.physicalInverse (physicalRawMatrix (w + 1)) (Pi.single 0 1))
    (h0₁ : (0 : Fin (w + 1)) ∉ C₁.cols) (h0₂ : (0 : Fin (w + 1)) ∉ C₂.cols)
    (hrow : ∀ i, i ∈ Z₂.rows ↔ i.rev ∈ Z₁.cols) (hcol : ∀ i, i ∈ Z₂.cols ↔ i.rev ∈ Z₁.rows)
    (hr₁ : C₁.rows ⊆ Z₁.rows) (hc₁ : ∀ i ∈ Z₁.cols, i ≠ 0 → i ∈ C₁.cols)
    (hr₂ : C₂.rows ⊆ Z₂.rows) (hc₂ : ∀ i ∈ Z₂.cols, i ≠ 0 → i ∈ C₂.cols)
    (q : Fin (w + 1)) :
    normalizedInverse (capSeriesGauge w g₁) Z₁.physicalInverse 0 q -
        normalizedInverse (capSeriesGauge w g₂) Z₂.physicalInverse 0 q =
      biasLogGradient (ordinaryPhysicalBiasEval.comp (biasFixUnit w))
        C₁.toBias.coherentDet C₂.toBias.coherentDet q := by
  have hrk := gapBoard_rank_eq_of_reflect Z₁ Z₂ hrow
  rw [band_eq_normalizedHead g₁ C₁ Z₁ hcr₁ h0₁, band_eq_normalizedHead g₂ C₂ Z₂ hcr₂ h0₂]
  have hincl₁ : Set.range C₁.toBias.rows ⊆ Set.range Z₁.toBias.rows := by
    rw [C₁.range_toBias_rows, Z₁.range_toBias_rows]
    exact_mod_cast hr₁
  have hincl₂ : Set.range C₂.toBias.rows ⊆ Set.range Z₂.toBias.rows := by
    rw [C₂.range_toBias_rows, Z₂.range_toBias_rows]
    exact_mod_cast hr₂
  have hcols₁ : ∀ i ∈ Set.range Z₁.toBias.cols, i ≠ 0 → i ∈ Set.range C₁.toBias.cols := by
    intro i hi hne
    rw [Z₁.range_toBias_cols, Finset.mem_coe] at hi
    rw [C₁.range_toBias_cols, Finset.mem_coe]
    exact hc₁ i hi hne
  have hcols₂ : ∀ i ∈ Set.range Z₂.toBias.cols, i ≠ 0 → i ∈ Set.range C₂.toBias.cols := by
    intro i hi hne
    rw [Z₂.range_toBias_cols, Finset.mem_coe] at hi
    rw [C₂.range_toBias_cols, Finset.mem_coe]
    exact hc₂ i hi hne
  rw [BiasLocalRead.normalizedHead_logGradient_of_inclusions _ ordinaryPhysicalBiasEval
      ordinary_physical_bias_eval_injective hincl₁ hcols₁ q,
    BiasLocalRead.normalizedHead_logGradient_of_inclusions _ ordinaryPhysicalBiasEval
      ordinary_physical_bias_eval_injective hincl₂ hcols₂ q]
  have hdet : Z₂.toBias.coherentDet = Z₁.toBias.coherentDet :=
    coherentDet_eq_of_reflected Z₁.toBias Z₂.toBias hrk
      (fun i => OrdinaryGapBoard.rowEmb_reflect Z₁ Z₂ hrk hrow i)
      (fun i => OrdinaryGapBoard.colEmb_reflect Z₁ Z₂ hrk hcol i)
  change biasLogGradient _ C₁.toBias.coherentDet Z₁.toBias.coherentDet q -
      biasLogGradient _ C₂.toBias.coherentDet Z₂.toBias.coherentDet q = _
  rw [hdet]
  unfold biasLogGradient
  ring

/-- **Two heads read against the same cap differ by the log-gradient of their determinant ratio.**
The first rows of the normalized inverses of two heads `Za`, `Zb` in the gauge of one cap `C` that
omits column zero, each head containing the cap in the sense of a deleting or keeping cap, differ by
`biasLogGradient` of the determinants of `Zb` and `Za`: the cap determinant cancels. -/
theorem same_cap_band_gradient (g : (PowerSeries CohField)ˣ)
    (C Za Zb : OrdinaryGapBoard (physicalRawMatrix (w + 1)))
    (hcr : (capSeriesGauge w g : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField) *ᵥ
        (Pi.single 0 1 : Fin (w + 1) → CohField) =
      creationColumn C.physicalInverse (physicalRawMatrix (w + 1)) (Pi.single 0 1))
    (h0 : (0 : Fin (w + 1)) ∉ C.cols)
    (hra : C.rows ⊆ Za.rows) (hca : ∀ i ∈ Za.cols, i ≠ 0 → i ∈ C.cols)
    (hrb : C.rows ⊆ Zb.rows) (hcb : ∀ i ∈ Zb.cols, i ≠ 0 → i ∈ C.cols) (q : Fin (w + 1)) :
    normalizedInverse (capSeriesGauge w g) Za.physicalInverse 0 q -
        normalizedInverse (capSeriesGauge w g) Zb.physicalInverse 0 q =
      biasLogGradient (ordinaryPhysicalBiasEval.comp (biasFixUnit w))
        Zb.toBias.coherentDet Za.toBias.coherentDet q := by
  rw [band_eq_normalizedHead g C Za hcr h0, band_eq_normalizedHead g C Zb hcr h0]
  have hincl : ∀ Z : OrdinaryGapBoard (physicalRawMatrix (w + 1)), C.rows ⊆ Z.rows →
      (∀ i ∈ Z.cols, i ≠ 0 → i ∈ C.cols) → Set.range C.toBias.rows ⊆ Set.range Z.toBias.rows ∧
        ∀ i ∈ Set.range Z.toBias.cols, i ≠ 0 → i ∈ Set.range C.toBias.cols := by
    intro Z hr hc
    refine ⟨?_, ?_⟩
    · rw [C.range_toBias_rows, Z.range_toBias_rows]
      exact_mod_cast hr
    · intro i hi hne
      rw [Z.range_toBias_cols, Finset.mem_coe] at hi
      rw [C.range_toBias_cols, Finset.mem_coe]
      exact hc i hi hne
  obtain ⟨hia, hca'⟩ := hincl Za hra hca
  obtain ⟨hib, hcb'⟩ := hincl Zb hrb hcb
  rw [BiasLocalRead.normalizedHead_logGradient_of_inclusions _ ordinaryPhysicalBiasEval
      ordinary_physical_bias_eval_injective hia hca' q,
    BiasLocalRead.normalizedHead_logGradient_of_inclusions _ ordinaryPhysicalBiasEval
      ordinary_physical_bias_eval_injective hib hcb' q]
  change biasLogGradient _ C.toBias.coherentDet Za.toBias.coherentDet q -
      biasLogGradient _ C.toBias.coherentDet Zb.toBias.coherentDet q = _
  unfold biasLogGradient
  ring

end Gradient

end SkewRestorationBash
