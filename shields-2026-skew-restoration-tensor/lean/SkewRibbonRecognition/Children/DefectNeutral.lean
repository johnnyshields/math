-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Children/DefectNeutral.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Children/DefectNeutral.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Children/DefectNeutral.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Children.DefectOrder
import SkewRibbonRecognition.Cofaces.AdjDiffNeutral
import SkewRibbonRecognition.Children.SplGCEval

/-!
# The defect of a profile and its half-turn has order `M + 1` at neutral letters

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:stationary-packet` ("the coequal-data
lemma gives `ord_z D ≥ M + 1`"), at any field of letters `h` for which the full determinant of `P`
vanishes while its proper block is invertible: `s = κ · [HG]_M` makes both top quotients zero, so
they agree and `clippedOp M G G' H` has no coefficient through `z^M`; hence `J_1 = 0`.

* `topQuotient_neutral_zero`, `hD0_neutral`, `jPrefix_one_neutral`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewCofactorIndependence SkewCoframeRigidity SkewCoframeRigidity.Coframe
  SkewCoframeRigidity.FixedCap SkewRibbonRecognition.Comparison Endpoints Matrix Polynomial

variable {L : Type*} [Field L] [CharZero L] {n : ℕ}

theorem topQuotient_neutral_zero (P : Profile n) (h : ℕ → L)
    (hT : IsUnit (properMatrixOf h (betaDiagramOf P)).det)
    (hdet : (fullMatrixOf h (betaDiagramOf P)).det = 0) :
    PowerSeries.coeff (SkewCoframeRigidity.Coframe.span (betaDiagramOf P))
      (seriesOf h * (coframeOf h (betaDiagramOf P) : PowerSeries L)) = 0 := by
  have h1 := schurOf_eq_cornerOf_mul_topQuotientOf (h := h) (D := betaDiagramOf P) hT.ne_zero
  have hc : cornerOf h (betaDiagramOf P) ≠ 0 := by
    unfold cornerOf
    exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) hT.ne_zero
  unfold schurOf at h1
  rw [hdet] at h1
  have := (mul_eq_zero.mp h1.symm).resolve_left hc
  exact this

theorem coeff_zero_coframeOf' (P : Profile n) (h : ℕ → L) :
    (coframeOf h (betaDiagramOf P)).coeff 0 = 1 := by
  rw [coeff_coframeOf, if_pos rfl, Finset.sum_eq_zero, add_zero]
  intro j _
  rw [if_neg (by have := colPos_pos P j; omega)]

theorem span_betaDiagramOf (P : Profile n) : SkewCoframeRigidity.Coframe.span (betaDiagramOf P) = (P.xi 0).toNat := by
  unfold SkewCoframeRigidity.Coframe.span BetaDiagram.largestLabel
  simp [betaDiagramOf, P.zeta_last]

/-- **`ord 𝒯(H) ≥ M + 1` at neutral letters.** -/
theorem hD0_neutral (P : Profile n) (h : ℕ → L)
    (hT : IsUnit (properMatrixOf h (betaDiagramOf P)).det)
    (hdet : (fullMatrixOf h (betaDiagramOf P)).det = 0) (M : ℕ) (hM : P.xi 0 = M) :
    ∀ k ≤ M, (SkewCoframeRigidity.clippedOp M (coframeOf h (betaDiagramOf P))
      (coframeOf h (betaDiagramOf P.rotate)) (seriesOf h)).coeff k = 0 := by
  have hs : P.schur = P.rotate.schur := (Profile.schur_rotate P).symm
  have hcoh := cohSchur_eq_of_profile hs
  have hdet' : (fullMatrixOf h (betaDiagramOf P.rotate)).det = 0 := by
    rw [← det_full_eq_of_cohSchur_eq _ _ hcoh h]; exact hdet
  have hT' : IsUnit (properMatrixOf h (betaDiagramOf P.rotate)).det := by
    rw [properDet_rotate]; exact hT
  have hMr : P.rotate.xi 0 = M := by
    rw [Profile.xi_rotate, Fin.rev_zero, P.zeta_last]; omega
  have t1 := topQuotient_neutral_zero P h hT hdet
  have t2 := topQuotient_neutral_zero P.rotate h hT' hdet'
  rw [span_betaDiagramOf, hM, Int.toNat_natCast] at t1
  rw [span_betaDiagramOf, hMr, Int.toNat_natCast] at t2
  refine hD0_of_top M _ _ _ ?_ ?_ (t1.trans t2.symm)
  · exact coeff_zero_coframeOf' P h
  · exact coeff_zero_coframeOf' P.rotate h

theorem coframeOf_coeff_ge (P : Profile n) (h : ℕ → L) {k : ℕ} (hk : (P.xi 0).toNat ≤ k) :
    (coframeOf h (betaDiagramOf P)).coeff k = 0 := by
  have hxp : 0 < P.xi 0 := xi_pos' P 0
  have hk0 : 0 < k := by omega
  rw [coeff_coframeOf_pos _ h hk0]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [if_neg]
  intro heq
  rw [colPos_eq] at heq
  have h1 := P.xi_sub_zeta j.castSucc
  have h2 := P.r_pos j.castSucc
  have h3 := xi_le_top P j.castSucc
  have h4 := zeta_nonneg P j.castSucc
  omega

/-- **`J_1 = 0` at neutral letters.** -/
theorem jPrefix_one_neutral (P : Profile n) (h : ℕ → L)
    (hT : IsUnit (properMatrixOf h (betaDiagramOf P)).det)
    (hdet : (fullMatrixOf h (betaDiagramOf P)).det = 0) (M : ℕ) (hM : P.xi 0 = M) (hM1 : 1 ≤ M) :
    jPrefix (adjDiff (cornerOf h (betaDiagramOf P)) M
      (fun k => (coframeOf h (betaDiagramOf P)).coeff k)
      (fun k => (coframeOf h (betaDiagramOf P.rotate)).coeff k)) M
      (fun l => PowerSeries.coeff l (seriesOf h)) 1 = 0 := by
  have hMr : P.rotate.xi 0 = M := by
    rw [Profile.xi_rotate, Fin.rev_zero, P.zeta_last]; omega
  refine jPrefix_one_eq_zero _ M hM1 _ _ (fun k hk => ?_) (fun k hk => ?_) _
    (hD0_neutral P h hT hdet M hM)
  · exact coframeOf_coeff_ge P h (by omega)
  · exact coframeOf_coeff_ge P.rotate h (by omega)

end SkewRibbonRecognition
