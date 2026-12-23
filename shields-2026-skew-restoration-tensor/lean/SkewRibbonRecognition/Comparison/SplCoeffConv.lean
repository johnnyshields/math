-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Comparison/SplCoeffConv.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Comparison/SplCoeffConv.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Comparison/SplCoeffConv.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Comparison.SplLeftCoframeConv
import SkewRibbonRecognition.Comparison.SplLambdaOne

/-!
# The coframes of `J` as functions on the beta sets

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:endpoint-splice`:
* `gfullK_eq_zero_of_not_mem`: the right coframe vanishes off the columns of `J`;
* `cfK_eq_gfullK_rotate`: the left coframe at `x` is the right coframe of the rotation at the
  mirror position `N - x`;
* `coeff_HG_vanishes_at_rows`: the coefficient of \(H G_J\) vanishes at every row \(x \ne N\).

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewCofactorIndependence SkewCoframeRigidity SkewCoframeRigidity.Coframe
  SkewCoframeRigidity.FixedCap SkewRibbonRecognition.Comparison Endpoints Polynomial

variable {K : Type*} [Field K] (hk : ℤ → K)

/-- **The right coframe vanishes off the columns** of a profile. -/
theorem gfullK_eq_zero_of_not_col {n : ℕ} (P : Profile n) (y : ℤ)
    (hy : ∀ i, P.zeta i ≠ y) : gfullK hk P y = 0 := by
  classical
  have hy0 : y ≠ 0 := fun h => hy (Fin.last n) (by rw [Profile.zeta_last, h])
  unfold gfullK
  rw [if_neg hy0, dif_neg]
  rintro ⟨j, hj⟩
  exact hy _ hj

/-- **The left coframe is the right coframe of the rotation at the mirror position.** -/
theorem cfK_eq_gfullK_rotate {n : ℕ} (P : Profile n) (x : ℤ) :
    cfK hk P x = gfullK hk P.rotate (P.xi 0 - x) := by
  classical
  by_cases hx : x = P.xi 0
  · rw [hx, cfK_xi_zero, sub_self, gfullK_zero]
  · by_cases hex : ∃ j : Fin n, P.xi j.succ = x
    · obtain ⟨j, rfl⟩ := hex
      rw [cfK_xi_succ]
      have : P.xi 0 - P.xi j.succ = P.rotate.zeta (Fin.rev j).castSucc := by
        rw [Profile.zeta_rotate, Fin.rev_castSucc, Fin.rev_rev]
      rw [this, gfullK_castSucc]
    · have h1 : cfK hk P x = 0 := by
        apply cfK_eq_zero_of_not_mem
        intro i hi
        rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
        · exact hx hi.symm
        · exact hex ⟨j, hi⟩
      rw [h1]
      symm
      apply gfullK_eq_zero_of_not_col
      intro i hi
      rw [Profile.zeta_rotate] at hi
      have hr : P.xi i.rev = x := by omega
      rcases Fin.eq_zero_or_eq_succ i.rev with h0 | ⟨j, hj⟩
      · exact hx (by rw [← hr, h0])
      · exact hex ⟨j, by rw [← hj]; exact hr⟩

/-- **The coefficient of \(H G_J\) vanishes at the rows** other than the top one. -/
theorem coeff_HG_vanishes_at_rows {n : ℕ} (P : Profile n) (j : Fin n) :
    PowerSeries.coeff (P.xi j.succ).toNat (seriesOf fracLetters *
      ((coframeOf fracLetters (betaDiagramOf P) : (FractionRing Lambda)[X]) :
        PowerSeries (FractionRing Lambda))) = 0 := by
  have hT := isUnit_properMatrix_frac P
  have h := numeratorOf_coeff_rowPos fracLetters (betaDiagramOf P) (isUnit_iff_ne_zero.mp hT) j
  rw [numeratorOf_coeff, if_pos (rowPos_lt_span _ j)] at h
  have e : rowPos (betaDiagramOf P) j = (P.xi j.succ).toNat := by
    simp only [rowPos, betaDiagramOf, Profile.zeta_last, sub_zero]
  rwa [e] at h

/-- **The coefficient of \(H C_J\) vanishes at the mirror of every column** other than `0`. -/
theorem coeff_HC_vanishes_at_cols {n : ℕ} (P : Profile n) (j : Fin n) :
    PowerSeries.coeff (P.xi 0 - P.zeta j.castSucc).toNat (seriesOf fracLetters *
      ((leftCoframeOf fracLetters (betaDiagramOf P) : (FractionRing Lambda)[X]) :
        PowerSeries (FractionRing Lambda))) = 0 := by
  rw [leftCoframeOf_fracLetters_eq]
  have h := coeff_HG_vanishes_at_rows P.rotate (Fin.rev j)
  have e : P.rotate.xi (Fin.rev j).succ = P.xi 0 - P.zeta j.castSucc := by
    rw [Profile.xi_rotate, Fin.rev_succ, Fin.rev_rev]
  rwa [e] at h

end SkewRibbonRecognition
