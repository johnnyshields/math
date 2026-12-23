/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.OrdinaryOneTailOriginal

/-!
# The single-live comparison with a prescribed value at the other corner

TODO-COPIED from `OrdinaryOneTailOriginal` (section `SinglePole`).  In the nonspanning sector the
other corner is zero; when the native zero board spans it is the pole of that board, which differs
from the live pole.  `zc` carries that value, with `zc ≠` the live pole; the statements for
`zc = 0` are those of the original.
-/

open scoped Matrix Polynomial

namespace SkewRestorationBash

open Polynomial SkewGluing SkewGluing.MarkedInner SkewAreaInduction
open SkewCoframeRigidity.Coframe (CohField)

section SinglePole

variable {w : ℕ}
local notation "Seat" => Fin (w + 1)
local notation "Low" => markedCapLowerField w
local notation "PS" => PowerSeries Low
local notation "CMat" => Matrix Seat Seat CohField
local notation "PMat" => Matrix Seat Seat PhysicalCoframeField
local notation "inc" => positiveRawEmbedding

/-- Exactly one actual full-width corner is at the selected pole; the
other is the value `zc`: zero, or the pole of a spanning zero board. -/
def TTSingleCorner (α : Low) (zc : CohField) (Q : Bool → CMat) (σ : Bool) : Prop :=
  Q σ 0 (Fin.last w) = -(noTailTopEval w (X - C α))⁻¹ ∧ Q (!σ) 0 (Fin.last w) = zc

/-- Complete allocated observations in both fields, retaining both real
flag ranges of the occupied head and the full regular opposite head. -/
structure TTSingleTensor {N : ℕ} (α : Low) (zc : CohField) (g : Bool → PSˣ)
    (D : Bool → NoTailRead N) (p j : ℕ) (hJ : j * p + (w + 1) ≤ N + 1) (σ : Bool) where
  head : Bool → PMat
  maps_to_original : ∀ τ, (head τ).map inc = oneTailBand (D τ) p w j
  corners : TTSingleCorner α zc (fun τ => oneTailBand (D τ) p w j) σ
  right : PS
  left : PS
  border : SecondPoleBorderReceipt α (g σ) (head σ)
  incidence : ∀ x : Seat,
    (strideWindow hJ x ∈ Set.range (wholeProperRows (cellProfile (D σ).diagram).2 (D σ).top)
      ↔ x ∈ Set.range border.board.rows) ∧
    (strideWindow hJ x ∈ Set.range (wholeProperCols (cellProfile (D σ).diagram).2 (D σ).top)
      ↔ x ∈ Set.range border.board.cols)
  live : HasClearedLiveMatrix (markedCapRawEval w) α (head σ)
    (-coframeTensor w ((↑(g σ)⁻¹ : PS) * right) (left * (g σ : PS)))
  regular : HasClearedLiveMatrix (markedCapRawEval w) α (head (!σ)) 0
  input_one : PowerSeries.constantCoeff (left * (g σ : PS)) = 1

private theorem tt_top_eval_injective (hw : 0 < w) :
    Function.Injective (noTailTopEval w) := by
  change Function.Injective (positiveRawEmbedding.comp (markedCapRawEval w))
  exact positiveRawEmbedding.injective.comp (marked_cap_raw_eval_injective hw)

private theorem tt_corner_live_nonzero (hw : 0 < w) (α : Low) :
    -(noTailTopEval w (X - C α))⁻¹ ≠ 0 :=
  neg_ne_zero.mpr (inv_ne_zero ((map_ne_zero_iff _ (tt_top_eval_injective hw)).mpr
    (Polynomial.X_sub_C_ne_zero α)))

private theorem tt_regular_not_live_corner {α : Low} {Q : CMat} (hw : 0 < w)
    (h : HasClearedLiveMatrix (noTailTopEval w) α Q 0) :
    Q 0 (Fin.last w) ≠ -(noTailTopEval w (X - C α))⁻¹ := by
  intro hc
  let e := noTailTopEval w
  let δ : Low[X] := X - C α
  have he : Function.Injective e := tt_top_eval_injective hw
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

private theorem tt_tensor_of_actual_windows {N M p : ℕ}
    (D : Bool → NoTailRead N) (hN : N + 1 = M * p + w) (hw : 0 < w) (hp : w < p)
    (cuts : ∀ τ, OrdinaryRibbonGridCuts (D τ).diagram M p w)
    {j : ℕ} (hj : 0 < j) (hjM : j < M) (hJ : j * p + (w + 1) ≤ N + 1)
    (A : ∀ τ, OneTailActualCap (D τ).diagram w) (α : Low) (zc : CohField) (σ : Bool)
    (hzc : zc ≠ -(noTailTopEval w (X - C α))⁻¹)
    (hc : TTSingleCorner α zc (fun τ => oneTailBand (D τ) p w j) σ) :
    Nonempty (TTSingleTensor α zc
      (fun τ => liveCapGaugeResidue α (A τ).lowerInverse (A τ).no_zero)
      D p j hJ σ) := by
  let g (τ : Bool) := liveCapGaugeResidue α (A τ).lowerInverse (A τ).no_zero
  let Q (τ : Bool) := oneTailBand (D τ) p w j
  have obs (τ : Bool) : ∃ P : PMat, P.map inc = Q τ ∧
      ∃ o : SecondPoleHeadObservation α (g τ) (Q τ) P, o.HasFlagRanges
        {x : Seat | strideWindow hJ x ∈ Set.range
          (wholeProperRows (cellProfile (D τ).diagram).2 (D τ).top)}
        {x : Seat | strideWindow hJ x ∈ Set.range
          (wholeProperCols (cellProfile (D τ).diagram).2 (D τ).top)} :=
    ordinary_second_pole_actual_window_with_incidence (D τ) hN hw hp (cuts τ) hj hjM (A τ) α hJ
  choose P hP hObs using obs
  obtain ⟨o, hRange⟩ := hObs σ
  cases o with
  | regular hReg _ => exact (tt_regular_not_live_corner hw hReg hc.1).elim
  | occupied r l _ hLive _ hOne hCorner border =>
    obtain ⟨o', _⟩ := hObs (!σ)
    cases o' with
    | regular _ hReg =>
      refine ⟨⟨P, hP, ⟨hCorner, hc.2⟩, r, l, border, ?_, hLive, hReg, hOne⟩⟩
      intro x
      exact ⟨(Set.ext_iff.mp hRange.1 x).symm, (Set.ext_iff.mp hRange.2 x).symm⟩
    | occupied _ _ _ _ _ _ he _ =>
      exact (hzc (he.symm.trans hc.2).symm).elim

private theorem tt_single_corner_transfer {α : Low} {zc : CohField} {F H : Bool → CMat}
    {σ : Bool} (hF : TTSingleCorner α zc F σ)
    (h : (H false 0 (Fin.last w) = F false 0 (Fin.last w) ∧
      H true 0 (Fin.last w) = F true 0 (Fin.last w)) ∨
      (H false 0 (Fin.last w) = F true 0 (Fin.last w) ∧
        H true 0 (Fin.last w) = F false 0 (Fin.last w))) :
    ∃ τ : Bool, TTSingleCorner α zc H τ := by
  rcases h with ⟨h₀, h₁⟩ | ⟨h₀, h₁⟩
  · cases σ with
    | false => exact ⟨false, h₀.trans hF.1, h₁.trans hF.2⟩
    | true => exact ⟨true, h₁.trans hF.1, h₀.trans hF.2⟩
  · cases σ with
    | false => exact ⟨true, h₁.trans hF.1, h₀.trans hF.2⟩
    | true => exact ⟨false, h₀.trans hF.1, h₁.trans hF.2⟩

set_option maxHeartbeats 1200000 in
-- The two cap families are reindexed through the original directed reads.
/-- Allocate one live tensor from the original same-index comparison. A
regular window contributes no cleared full tensor, and the active mate
orientation is determined by the pair, not prescribed by the source. -/
theorem tt_original_single_tensor_pair {F H : Diagram} {N M p : ℕ}
    (hF : IsConnectedSkew F) (hH : IsConnectedSkew H) (hwhole : cellSchur F = cellSchur H)
    (hNF : span F = N + 1) (hNH : span H = N + 1)
    (hN : N + 1 = M * p + w) (hw : 0 < w) (hp : w < p)
    (cF : OrdinaryRibbonGridCuts F M p w) (cFr : OrdinaryRibbonGridCuts (rotate F) M p w)
    (cH : OrdinaryRibbonGridCuts H M p w) (cHr : OrdinaryRibbonGridCuts (rotate H) M p w)
    {j : ℕ} (hj : 0 < j) (hjM : j < M) (hJ : j * p + (w + 1) ≤ N + 1)
    (α : Low) (zc : CohField) (hzc : zc ≠ -(noTailTopEval w (X - C α))⁻¹) (σ : Bool)
    (src : ∀ τ : Bool, OneTailActualCap (if τ then rotate F else F) w)
    (mate : ∀ τ : Bool, OneTailActualCap (if τ then rotate H else H) w) :
    let f := oneTailOriginalRead F hF hNF
    let h := oneTailOriginalRead H hH hNH
    let QF (τ : Bool) := oneTailBand (f τ) p w j
    let QH (τ : Bool) := oneTailBand (h τ) p w j
    TTSingleCorner α zc QF σ →
    ∃ (τ : Bool)
      (S : TTSingleTensor α zc
        (fun a => liveCapGaugeResidue α (src a).lowerInverse (src a).no_zero) f p j hJ σ)
      (T : TTSingleTensor α zc
        (fun a => liveCapGaugeResidue α (mate a).lowerInverse (mate a).no_zero) h p j hJ τ),
      S.head false + S.head true = T.head false + T.head true := by
  intro f h QF QH hs
  have hi := ordinary_one_tail_original_top_inventory hF hH hwhole hNF hNH hN hw hp
    cF cFr cH cHr hj hjM
  change (QH false 0 (Fin.last w) = QF false 0 (Fin.last w) ∧
      QH true 0 (Fin.last w) = QF true 0 (Fin.last w)) ∨
    (QH false 0 (Fin.last w) = QF true 0 (Fin.last w) ∧
      QH true 0 (Fin.last w) = QF false 0 (Fin.last w)) at hi
  obtain ⟨τ, hτ⟩ := tt_single_corner_transfer (H := QH) hs hi
  have gf (a : Bool) : OrdinaryRibbonGridCuts (f a).diagram M p w := by
    cases a
    · exact cF
    · exact cFr
  have gh (a : Bool) : OrdinaryRibbonGridCuts (h a).diagram M p w := by
    cases a
    · exact cH
    · exact cHr
  have hfDiag (a : Bool) : (f a).diagram = (if a then rotate F else F) := by
    cases a <;> rfl
  have hhDiag (a : Bool) : (h a).diagram = (if a then rotate H else H) := by
    cases a <;> rfl
  let src' (a : Bool) : OneTailActualCap (f a).diagram w := (hfDiag a).symm ▸ src a
  let mate' (a : Bool) : OneTailActualCap (h a).diagram w := (hhDiag a).symm ▸ mate a
  have hsrc :
      (fun a => liveCapGaugeResidue α (src' a).lowerInverse (src' a).no_zero) =
        (fun a => liveCapGaugeResidue α (src a).lowerInverse (src a).no_zero) := by
    funext a
    cases a <;> rfl
  have hmate :
      (fun a => liveCapGaugeResidue α (mate' a).lowerInverse (mate' a).no_zero) =
        (fun a => liveCapGaugeResidue α (mate a).lowerInverse (mate a).no_zero) := by
    funext a
    cases a <;> rfl
  rw [← hsrc, ← hmate]
  obtain ⟨S⟩ := tt_tensor_of_actual_windows f hN hw hp gf hj hjM hJ src' α zc σ hzc hs
  obtain ⟨T⟩ := tt_tensor_of_actual_windows h hN hw hp gh hj hjM hJ mate' α zc τ hzc hτ
  have hpair := ordinary_one_tail_original_band_pair hF hH hwhole hNF hNH hN hp hjM
  have he : ((S.head false + S.head true).map inc) = ((T.head false + T.head true).map inc) := by
    simp only [Matrix.map_add positiveRawEmbedding (map_add positiveRawEmbedding),
      S.maps_to_original, T.maps_to_original]
    exact hpair.symm
  refine ⟨τ, S, T, ?_⟩
  apply Matrix.ext
  intro i k
  exact positiveRawEmbedding.injective (congrArg (fun P : CMat => P i k) he)


end SinglePole

end SkewRestorationBash
