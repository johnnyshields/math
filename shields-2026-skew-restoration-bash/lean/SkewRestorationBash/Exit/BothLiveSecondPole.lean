/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.OrdinaryOneTailOriginal

/-!
# The occupied tensors of a pin with both corners at the selected pole

`one_tail_tensor_of_actual_windows` builds one occupied tensor at a pin with a single corner at the
pole.  At a pin where every corner is at the pole, no reading is regular, so each reading carries
its own occupied tensor with the same cleared form.
-/

-- TODO-COPIED: proof of `one_tail_regular_not_live_corner` in `OrdinaryOneTailOriginal.lean`,
-- where it is private.

open scoped Matrix Polynomial

namespace SkewRestorationBash

open Polynomial SkewGluing SkewGluing.MarkedInner SkewAreaInduction
open SkewCoframeRigidity.Coframe (CohField)

section BothLive

variable {w : ℕ}
local notation "Seat" => Fin (w + 1)
local notation "Low" => markedCapLowerField w
local notation "PS" => PowerSeries Low
local notation "CMat" => Matrix Seat Seat CohField
local notation "PMat" => Matrix Seat Seat PhysicalCoframeField
local notation "inc" => positiveRawEmbedding

theorem bl_top_eval_injective (hw : 0 < w) : Function.Injective (noTailTopEval w) := by
  change Function.Injective (positiveRawEmbedding.comp (markedCapRawEval w))
  exact positiveRawEmbedding.injective.comp (marked_cap_raw_eval_injective hw)

private theorem bl_regular_not_live_corner {α : Low} {Q : CMat} (hw : 0 < w)
    (h : HasClearedLiveMatrix (noTailTopEval w) α Q 0) :
    Q 0 (Fin.last w) ≠ -(noTailTopEval w (X - C α))⁻¹ := by
  intro hc
  let e := noTailTopEval w
  let δ : Low[X] := X - C α
  have he : Function.Injective e := bl_top_eval_injective hw
  have hδ : e δ ≠ 0 := (map_ne_zero_iff e he).mpr (Polynomial.X_sub_C_ne_zero α)
  obtain ⟨N, d, hd, hN, hρ⟩ := h
  have hP := congrArg (fun X : CMat => X 0 (Fin.last w)) hN
  change e (N 0 (Fin.last w)) = e d * (e δ * Q 0 (Fin.last w)) at hP
  change Q 0 (Fin.last w) = -(e δ)⁻¹ at hc
  have hn : N 0 (Fin.last w) = -d := by
    apply he
    rw [hP, hc, mul_neg, mul_inv_cancel₀ hδ, mul_neg, mul_one, map_neg]
  have hr := congrArg (fun X : Matrix Seat Seat Low => X 0 (Fin.last w)) hρ
  change (N 0 (Fin.last w)).eval α = d.eval α * 0 at hr
  rw [hn, eval_neg, mul_zero, neg_eq_zero] at hr
  exact hd hr

/-- **A pin with every corner at the selected pole carries an occupied tensor in each reading.** -/
theorem both_live_occupied_tensors {N M p : ℕ} (D : Bool → NoTailRead N)
    (hN : N + 1 = M * p + w) (hw : 0 < w) (hp : w < p)
    (cuts : ∀ τ, OrdinaryRibbonGridCuts (D τ).diagram M p w)
    {j : ℕ} (hj : 0 < j) (hjM : j < M) (hJ : j * p + (w + 1) ≤ N + 1)
    (A : ∀ τ, OneTailActualCap (D τ).diagram w) (α : Low)
    (hc : ∀ τ, oneTailBand (D τ) p w j 0 (Fin.last w) = -(noTailTopEval w (X - C α))⁻¹) (τ : Bool) :
    ∃ (P : PMat) (r l : PS), P.map inc = oneTailBand (D τ) p w j ∧
      HasClearedLiveMatrix (markedCapRawEval w) α P
        (-coframeTensor w
          ((↑(liveCapGaugeResidue α (A τ).lowerInverse (A τ).no_zero)⁻¹ : PS) * r)
          (l * (liveCapGaugeResidue α (A τ).lowerInverse (A τ).no_zero : PS))) ∧
      PowerSeries.constantCoeff
        ((↑(liveCapGaugeResidue α (A τ).lowerInverse (A τ).no_zero)⁻¹ : PS) * r) = 1 ∧
      PowerSeries.constantCoeff
        (l * (liveCapGaugeResidue α (A τ).lowerInverse (A τ).no_zero : PS)) = 1 := by
  obtain ⟨P, hP, obs, -⟩ := ordinary_second_pole_actual_window_with_incidence (D τ) hN hw hp
    (cuts τ) hj hjM (A τ) α hJ
  cases obs with
  | regular hReg _ => exact (bl_regular_not_live_corner hw hReg (hc τ)).elim
  | occupied r l _ hLive hCol hRow _ _ => exact ⟨P, r, l, hP, hLive, hCol, hRow⟩

theorem bl_live_corner_ne_zero (hw : 0 < w) (α : Low) :
    -(noTailTopEval w (X - C α))⁻¹ ≠ 0 :=
  neg_ne_zero.mpr (inv_ne_zero ((map_ne_zero_iff _ (bl_top_eval_injective hw)).mpr
    (Polynomial.X_sub_C_ne_zero α)))

theorem bl_cleared_tensor_ne_zero (u v : PS)
    (hu : PowerSeries.constantCoeff u = 1) (hv : PowerSeries.constantCoeff v = 1) :
    -coframeTensor w u v ≠ 0 := by
  intro h
  have h1 := congrFun (congrFun h 0) (Fin.last w)
  simp only [Matrix.neg_apply, coframeTensor, Matrix.vecMulVec_apply, coframeRow, coframeColumn,
    Fin.rev_last, Fin.val_zero, Matrix.zero_apply, neg_eq_zero,
    PowerSeries.coeff_zero_eq_constantCoeff_apply, hu, hv, mul_one] at h1
  exact one_ne_zero h1

end BothLive

end SkewRestorationBash
