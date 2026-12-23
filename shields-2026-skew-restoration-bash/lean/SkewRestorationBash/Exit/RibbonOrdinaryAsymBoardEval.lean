/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.ZeroBoardPoly

/-!
# The polynomial board data of a window board with no column at zero

TODO-COPIED from `normalized_board_poly_of_no_column_zero`.  The same hypotheses return the polynomial
window gauge, the polynomial inverse, and the polynomial inverse law over the affine raw matrix, so
that the board and its pole specialization can be read off.
-/

open scoped Matrix BigOperators

namespace SkewRestorationBash

open Polynomial SkewGluing SkewAreaInduction MarkedInner
open SkewCoframeRigidity.Coframe (CohField)
local notation "Kphys" => PhysicalCoframeField

set_option maxHeartbeats 1600000 in
/-- The polynomial gauge, inverse and inverse law of a board whose corner entry vanishes. -/
theorem board_poly_data_of_corner_zero {ω : MarkedInner} {N : ℕ} {H : Diagram}
    (hw : 0 < ω.width) (hlt : ω.width < N + 1)
    (hTop : (cellProfile H).2.xi 0 = ((N + 1 : ℕ) : ℤ))
    (hg : wholeCreationCoefficients (cellProfile H).2 hTop 0 = 1)
    (hcap : HasPhysicalSquareCutBefore H (ω.width + 1))
    {s : Type} [Fintype s] [DecidableEq s] (r c : s ↪ Fin (ω.width + 1))
    (V : Matrix s s CohField)
    (hAV : (physicalRawMatrix (ω.width + 1)).submatrix r c * V = 1)
    (hz : ∀ top bot, r top = Fin.last ω.width → c bot = 0 → V bot top = 0) :
    ∃ (Gh : (Matrix (Fin (ω.width + 1)) (Fin (ω.width + 1)) (markedCapLowerField ω.width)[X])ˣ)
      (Vp : Matrix s s (markedCapLowerField ω.width)[X]),
      toeplitzGaugeUnit (ω.width + 1) hg =
        Units.map (noTailTopEval ω.width).mapMatrix.toMonoidHom Gh ∧
      Vp.map (noTailTopEval ω.width) = V ∧
      (affineHeadRaw ω.width (livePhysicalLowerLetters ω.width)).submatrix r c * Vp = 1 := by
  have het : (noTailTopEval ω.width).comp (Polynomial.C :
      markedCapLowerField ω.width →+* (markedCapLowerField ω.width)[X]) =
      noTailLowerEmbedding ω.width := by
    ext x
    change positiveRawEmbedding (markedCapRawEval ω.width (Polynomial.C x)) =
      positiveRawEmbedding ((algebraMap (markedCapLowerField ω.width) PhysicalCoframeField) x)
    exact congrArg positiveRawEmbedding (Polynomial.aeval_C (physicalCoframeLetters ω.width) x)
  -- the regular cap gauge
  let Acap := OneTailActualCap.ofCut H ω.width hcap
  let gh : (PowerSeries (markedCapLowerField ω.width)[X])ˣ :=
    liveCapPolynomialGauge (livePhysicalLowerLetters ω.width) Acap.lowerInverse Acap.no_zero
  let Gh : (Matrix (Fin (ω.width + 1)) (Fin (ω.width + 1)) (markedCapLowerField ω.width)[X])ˣ :=
    Units.map (powerSeriesToeplitz ω.width).toMonoidHom gh
  have hgh0 : PowerSeries.constantCoeff (gh : PowerSeries (markedCapLowerField ω.width)[X]) = 1 := by
    have h := congrArg PowerSeries.constantCoeff gh.val_inv
    rw [map_mul] at h
    have h2 : PowerSeries.constantCoeff gh.inv = 1 := by
      change PowerSeries.constantCoeff (PowerSeries.invOfUnit _ 1) = 1
      simp [PowerSeries.constantCoeff_invOfUnit]
    rw [h2, mul_one] at h
    simpa using h
  -- the window gauge is the image of the regular gauge
  have hGg : toeplitzGaugeUnit (ω.width + 1) hg =
      Units.map (noTailTopEval ω.width).mapMatrix.toMonoidHom Gh := by
    have hT := congrArg (fun G : (Matrix (Fin (ω.width + 1)) (Fin (ω.width + 1)) Kphys)ˣ =>
      (G : Matrix (Fin (ω.width + 1)) (Fin (ω.width + 1)) Kphys))
      (ordinary_one_tail_original_gauge Acap hcap)
    apply Units.ext
    apply Matrix.ext
    intro i k
    change Shields.toeplitzLower (wholeCreationCoefficients (cellProfile H).2 hTop) (ω.width + 1) i k =
      noTailTopEval ω.width (Shields.toeplitzLower (fun n => PowerSeries.coeff n
        (gh : PowerSeries (markedCapLowerField ω.width)[X])) (ω.width + 1) i k)
    have hT' := congrFun (congrFun hT i) k
    change Shields.toeplitzLower (fun n => PowerSeries.coeff n
        (directedMarkedCap H ω.width : PowerSeries Kphys)) (ω.width + 1) i k =
      markedCapRawEval ω.width (Shields.toeplitzLower (fun n => PowerSeries.coeff n
        (gh : PowerSeries (markedCapLowerField ω.width)[X])) (ω.width + 1) i k) at hT'
    rw [Shields.toeplitzLower_apply, Shields.toeplitzLower_apply] at hT' ⊢
    by_cases hik : k.val ≤ i.val
    · rw [ite_eq_left hik] at hT' ⊢
      rw [Polynomial.coeff_coe] at hT'
      have hle : i.val - k.val ≤ ω.width := (Nat.sub_le _ _).trans (Nat.lt_succ_iff.mp i.isLt)
      have hlt : ω.width < N + 1 := by omega
      rw [ordinary_no_tail_gauge_coeff_cut (⟨H, hTop⟩ : NoTailRead N) hlt hcap _ hle]
      exact congrArg positiveRawEmbedding hT'
    · rw [ite_eq_right hik]
      rw [ite_eq_right hik, map_zero]
  obtain ⟨Vp, hVp⟩ := polyInverse_of_corner_zero r c V hAV hz
  refine ⟨Gh, Vp, hGg, hVp, ?_⟩
  have hA : ((affineHeadRaw ω.width (livePhysicalLowerLetters ω.width)).submatrix r c).map
      (noTailTopEval ω.width) = (physicalRawMatrix (ω.width + 1)).submatrix r c := by
    ext i j
    have h := congrFun (congrFun (no_tail_full_eval ω.width) (r i)) (c j)
    simpa [Matrix.map_apply] using h
  have hinj : Function.Injective (noTailTopEval ω.width) :=
    positiveRawEmbedding.injective.comp (marked_cap_raw_eval_injective hw)
  apply Matrix.map_injective hinj
  show (((affineHeadRaw ω.width (livePhysicalLowerLetters ω.width)).submatrix r c) * Vp).map
      (noTailTopEval ω.width) = (1 : Matrix s s (markedCapLowerField ω.width)[X]).map
        (noTailTopEval ω.width)
  rw [Matrix.map_mul, hA, hVp, hAV, Matrix.map_one _ (map_zero _) (map_one _)]

end SkewRestorationBash
