/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.OrdinaryOneTailCalibration
import SkewRestorationBash.OrdinaryBalancedSecondPole
import SkewRestorationBash.OrdinaryAsymmetricOriginalPrivate
import SkewRestorationBash.OrdinaryNoTailsNativePole
import SkewRestorationBash.OrdinaryNoTailsPanelAffine
import SkewRestorationBash.TerminalNativeDictionary

/-!
# The original one-tail single-live comparison

At an asymmetric source stride there is one full-width monic and one
vacant corner. The actual original grids yield the four full matrices
before clearing, with their own true cap gauges. Allocate that one pole
before using the complete live tensor; the opposite matrix is a regular
whole matrix, not a discarded corner (`subsec:asymmetric-bit-allocations-e9`).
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
other is genuinely zero, not merely a different pole. -/
def OneTailSingleCorner (α : Low) (Q : Bool → CMat) (σ : Bool) : Prop :=
  Q σ 0 (Fin.last w) = -(noTailTopEval w (X - C α))⁻¹ ∧ Q (!σ) 0 (Fin.last w) = 0

/-- Complete allocated observations in both fields, retaining both real
flag ranges of the occupied head and the full regular opposite head. -/
structure OneTailSingleTensor {N : ℕ} (α : Low) (g : Bool → PSˣ)
    (D : Bool → NoTailRead N) (p j : ℕ) (hJ : j * p + (w + 1) ≤ N + 1) (σ : Bool) where
  head : Bool → PMat
  maps_to_original : ∀ τ, (head τ).map inc = oneTailBand (D τ) p w j
  corners : OneTailSingleCorner α (fun τ => oneTailBand (D τ) p w j) σ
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

private theorem one_tail_top_eval_injective (hw : 0 < w) :
    Function.Injective (noTailTopEval w) := by
  change Function.Injective (positiveRawEmbedding.comp (markedCapRawEval w))
  exact positiveRawEmbedding.injective.comp (marked_cap_raw_eval_injective hw)

private theorem one_tail_corner_live_nonzero (hw : 0 < w) (α : Low) :
    -(noTailTopEval w (X - C α))⁻¹ ≠ 0 :=
  neg_ne_zero.mpr (inv_ne_zero ((map_ne_zero_iff _ (one_tail_top_eval_injective hw)).mpr
    (Polynomial.X_sub_C_ne_zero α)))

private theorem one_tail_regular_not_live_corner {α : Low} {Q : CMat} (hw : 0 < w)
    (h : HasClearedLiveMatrix (noTailTopEval w) α Q 0) :
    Q 0 (Fin.last w) ≠ -(noTailTopEval w (X - C α))⁻¹ := by
  intro hc
  let e := noTailTopEval w
  let δ : Low[X] := X - C α
  have he : Function.Injective e := one_tail_top_eval_injective hw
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

private theorem one_tail_tensor_of_actual_windows {N M p : ℕ}
    (D : Bool → NoTailRead N) (hN : N + 1 = M * p + w) (hw : 0 < w) (hp : w < p)
    (cuts : ∀ τ, OrdinaryRibbonGridCuts (D τ).diagram M p w)
    {j : ℕ} (hj : 0 < j) (hjM : j < M) (hJ : j * p + (w + 1) ≤ N + 1)
    (A : ∀ τ, OneTailActualCap (D τ).diagram w) (α : Low) (σ : Bool)
    (hc : OneTailSingleCorner α (fun τ => oneTailBand (D τ) p w j) σ) :
    Nonempty (OneTailSingleTensor α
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
  | regular hReg _ => exact (one_tail_regular_not_live_corner hw hReg hc.1).elim
  | occupied r l _ hLive _ hOne hCorner border =>
    obtain ⟨o', _⟩ := hObs (!σ)
    cases o' with
    | regular _ hReg =>
      refine ⟨⟨P, hP, ⟨hCorner, hc.2⟩, r, l, border, ?_, hLive, hReg, hOne⟩⟩
      intro x
      exact ⟨(Set.ext_iff.mp hRange.1 x).symm, (Set.ext_iff.mp hRange.2 x).symm⟩
    | occupied _ _ _ _ _ _ he _ =>
      exact (one_tail_corner_live_nonzero hw α (he.symm.trans hc.2)).elim

private theorem one_tail_single_corner_transfer {α : Low} {F H : Bool → CMat}
    {σ : Bool} (hF : OneTailSingleCorner α F σ)
    (h : (H false 0 (Fin.last w) = F false 0 (Fin.last w) ∧
      H true 0 (Fin.last w) = F true 0 (Fin.last w)) ∨
      (H false 0 (Fin.last w) = F true 0 (Fin.last w) ∧
        H true 0 (Fin.last w) = F false 0 (Fin.last w))) :
    ∃ τ : Bool, OneTailSingleCorner α H τ := by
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
theorem ordinary_one_tail_original_single_tensor_pair {F H : Diagram} {N M p : ℕ}
    (hF : IsConnectedSkew F) (hH : IsConnectedSkew H) (hwhole : cellSchur F = cellSchur H)
    (hNF : span F = N + 1) (hNH : span H = N + 1)
    (hN : N + 1 = M * p + w) (hw : 0 < w) (hp : w < p)
    (cF : OrdinaryRibbonGridCuts F M p w) (cFr : OrdinaryRibbonGridCuts (rotate F) M p w)
    (cH : OrdinaryRibbonGridCuts H M p w) (cHr : OrdinaryRibbonGridCuts (rotate H) M p w)
    {j : ℕ} (hj : 0 < j) (hjM : j < M) (hJ : j * p + (w + 1) ≤ N + 1)
    (α : Low) (σ : Bool)
    (src : ∀ τ : Bool, OneTailActualCap (if τ then rotate F else F) w)
    (mate : ∀ τ : Bool, OneTailActualCap (if τ then rotate H else H) w) :
    let f := oneTailOriginalRead F hF hNF
    let h := oneTailOriginalRead H hH hNH
    let QF (τ : Bool) := oneTailBand (f τ) p w j
    let QH (τ : Bool) := oneTailBand (h τ) p w j
    OneTailSingleCorner α QF σ →
    ∃ (τ : Bool)
      (S : OneTailSingleTensor α
        (fun a => liveCapGaugeResidue α (src a).lowerInverse (src a).no_zero) f p j hJ σ)
      (T : OneTailSingleTensor α
        (fun a => liveCapGaugeResidue α (mate a).lowerInverse (mate a).no_zero) h p j hJ τ),
      S.head false + S.head true = T.head false + T.head true := by
  intro f h QF QH hs
  have hi := ordinary_one_tail_original_top_inventory hF hH hwhole hNF hNH hN hw hp
    cF cFr cH cHr hj hjM
  change (QH false 0 (Fin.last w) = QF false 0 (Fin.last w) ∧
      QH true 0 (Fin.last w) = QF true 0 (Fin.last w)) ∨
    (QH false 0 (Fin.last w) = QF true 0 (Fin.last w) ∧
      QH true 0 (Fin.last w) = QF false 0 (Fin.last w)) at hi
  obtain ⟨τ, hτ⟩ := one_tail_single_corner_transfer (H := QH) hs hi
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
  obtain ⟨S⟩ := one_tail_tensor_of_actual_windows f hN hw hp gf hj hjM hJ src' α σ hs
  obtain ⟨T⟩ := one_tail_tensor_of_actual_windows h hN hw hp gh hj hjM hJ mate' α τ hτ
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

section NativeSource

private theorem zero_top_of_vacant_end {N w a : ℕ}
    (D : NoTailRead N) (hD : IsConnectedSkew D.diagram)
    (ha : 0 < a) (hw : 0 < w) (h : a + (w + 1) ≤ N + 1)
    (cL : HasPhysicalSquareCutBefore D.diagram a)
    (cR : HasPhysicalSquareCutBefore D.diagram (a + (w + 1)))
    (vac : (Xw D.diagram (a : ℤ) = 0 ∧ Yw D.diagram (a : ℤ) = 0) ∨
      (Xw D.diagram ((a + w : ℕ) : ℤ) = 0 ∧ Yw D.diagram ((a + w : ℕ) : ℤ) = 0)) :
    D.Q (strideWindow h 0) (strideWindow h (Fin.last w)) = 0 := by
  have hSize : span D.diagram = N + 1 := by
    exact_mod_cast (SkewRibbonPeriod.span_eq_xi_zero hD).trans D.top
  have hEnd : a + w < span D.diagram := by omega
  rcases vac with ⟨hx, hy⟩ | ⟨hx, hy⟩
  · have hcut : HasPhysicalSquareCutBefore D.diagram (a - 1 + 1) := by
      rwa [Nat.sub_add_cancel ha]
    have hprev := (physical_square_cut_after_iff_word_height hD
      (show a - 1 < span D.diagram by omega)).mp hcut
    rw [Nat.cast_sub ha, Nat.cast_one] at hprev
    have hstep := hwd_succ D.diagram (k := (a : ℤ) - 1) (by omega)
    rw [sub_add_cancel, hprev, hx, hy, sub_self, add_zero] at hstep
    have hNew := (physical_square_cut_after_iff_word_height hD
      (show a < span D.diagram by omega)).mpr hstep
    exact no_tail_normalized_cut D.diagram D.top hNew _ _
      (by change a + 0 < a + 1; omega) (by change a + 1 ≤ a + w; omega)
  · let b := a + w
    have hb : 0 < b := by dsimp only [b]; omega
    have hcR : HasPhysicalSquareCutBefore D.diagram (b + 1) := by
      simpa only [b, Nat.add_assoc] using cR
    have hAt : hwd D.diagram (b : ℤ) = 1 :=
      (physical_square_cut_after_iff_word_height hD hEnd).mp hcR
    have hstep := hwd_succ D.diagram (k := (b : ℤ) - 1) (by omega)
    change Xw D.diagram (b : ℤ) = 0 at hx
    change Yw D.diagram (b : ℤ) = 0 at hy
    rw [sub_add_cancel, hAt, hx, hy, sub_self, add_zero] at hstep
    have prev : hwd D.diagram ((b - 1 : ℕ) : ℤ) = 1 := by
      rw [Nat.cast_sub hb, Nat.cast_one]
      exact hstep.symm
    have hNew := (physical_square_cut_after_iff_word_height hD
      (show b - 1 < span D.diagram by omega)).mpr prev
    rw [Nat.sub_add_cancel hb] at hNew
    exact no_tail_normalized_cut D.diagram D.top hNew _ _
      (by change a + 0 < a + w; omega) (by change a + w ≤ a + w; omega)

/-- The source top corner at either genuine one-sided end orientation.
The live case reads the whole intrinsic monic on the literal flags. In
the zero case an actual vacancy at one of the extrema earns a square cut
between the observed corner's two coordinates. -/
theorem ordinary_one_tail_source_marked_corner {ω : MarkedInner} {A : Diagram} {N j : ℕ}
    (hω : ω.IsLegalNonempty) (hHH : ω.case = .a) (hp : 2 ≤ ω.period)
    (hA : IsConnectedSkew A) (hI : SkewRibbonPeriod.interior A = ∅)
    {s t : ℤ} (hph : ω.IsPhases s t) (hext : s = ω.widthZ ∨ t = 0)
    (D : NoTailRead N) (hF : D.diagram = ω.compose A)
    (hj : 0 < j) (hjM : j < span A)
    (hN : N + 1 = span A * ω.period.toNat + ω.width)
    (grid : OrdinaryRibbonGridCuts D.diagram (span A) ω.period.toNat ω.width) :
    oneTailBand D ω.period.toNat ω.width j 0 (Fin.last ω.width) =
      if ordinarySourceLiveBit A j then -(noTailPanelMonic (cellProfile ω.W).2)⁻¹ else 0 := by
  let w := ω.width
  let p := ω.period.toNat
  let a := j * p
  have hw : 0 < w := by
    have h : (1 : ℤ) ≤ (w : ℤ) := hω.width_pos
    omega
  have hWp : w < p := by
    have he := hω.width_lt_period
    change (w : ℤ) < ω.period at he
    rw [← hω.1.period_toNat_cast] at he
    exact_mod_cast he
  have ha : 0 < a := Nat.mul_pos hj (by omega)
  have hB : a + (w + 1) ≤ N + 1 := by
    have h := Nat.mul_le_mul_right p (show j + 1 ≤ span A by omega)
    rw [Nat.add_mul, Nat.one_mul] at h
    change a + (w + 1) ≤ N + 1
    dsimp only [a]
    change N + 1 = span A * p + w at hN
    omega
  have hD : IsConnectedSkew D.diagram := hF.symm ▸ hω.1.isConnectedSkew_compose hA
  have hL : HasPhysicalSquareCutBefore D.diagram a := grid.1 j hj hjM.le
  have hR : HasPhysicalSquareCutBefore D.diagram (a + (w + 1)) := by
    simpa only [a, Nat.add_assoc] using grid.2 j hjM
  have hW := hω.nonemptyMark.2.1
  have wSpan : span ω.W = w := rfl
  have haZ : (a : ℤ) = (j : ℤ) * ω.period := by
    change ((j * ω.period.toNat : ℕ) : ℤ) = _
    rw [Nat.cast_mul, hω.1.period_toNat_cast]
  have hword (k : ℕ) (hk : k ≤ w) :
      Xw D.diagram ((a + k : ℕ) : ℤ) = (if (k : ℤ) = s then Xw A j else Xw ω.W k) ∧
      Yw D.diagram ((a + k : ℕ) : ℤ) = (if (k : ℤ) = t then Yw A j else Yw ω.W k) := by
    rw [hF, Nat.cast_add, haZ]
    exact terminal_ordinary_native_band_words hω hHH hph hp hA
      (by positivity) (by exact_mod_cast hjM.le) (by positivity)
      (by change (k : ℤ) ≤ (w : ℤ); exact_mod_cast hk)
  have hBit : Yw A j = Xw A j := by
    have hj₁ : (1 : ℤ) ≤ j := by exact_mod_cast hj
    have hj₂ : (j : ℤ) < span A := by exact_mod_cast hjM
    rw [Xw_of_mem hj₁ hj₂, Yw_of_mem hj₁ hj₂]
    exact SkewRibbonPeriod.words_eq_of_ribbon hA hI hj₁ hj₂
  have hCorner : oneTailBand D p w j 0 (Fin.last w) =
      D.Q (strideWindow hB 0) (strideWindow hB (Fin.last w)) := by
    have h := (dite_eq_left hB : oneTailBand D p w j =
      D.Q.submatrix (strideWindow hB) (strideWindow hB))
    exact congrArg (fun P : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField =>
      P 0 (Fin.last w)) h
  change oneTailBand D p w j 0 (Fin.last w) = _
  rw [hCorner]
  by_cases hh : Xw A (j : ℤ) = 1
  · simp only [ordinarySourceLiveBit, hh, decide_true, ite_true]
    have hContacts := ordinary_source_hh_live_contacts hω hA hHH hp hph
    apply ordinary_no_tail_actual_panel_monic D hD ha hB hL hR hW wSpan
    intro k hk
    obtain ⟨hx, hy⟩ := hword k hk
    rw [hx, hy, hBit, hh]
    constructor
    · by_cases hs : (k : ℤ) = s
      · rw [ite_eq_left hs, hs, hContacts.1]
      · rw [ite_eq_right hs]
    · by_cases ht : (k : ℤ) = t
      · rw [ite_eq_left ht, ht, hContacts.2]
      · rw [ite_eq_right ht]
  · simp only [ordinarySourceLiveBit, hh, decide_false, Bool.false_eq_true, ite_false]
    have hb : Xw A (j : ℤ) = 0 :=
      (Xw_bit hA (by positivity) (by exact_mod_cast hjM.le)).resolve_right hh
    apply zero_top_of_vacant_end D hD ha hw hB hL hR
    rcases hext with he | he
    · right
      have hz : (w : ℤ) = s := he.symm
      have ht : (w : ℤ) ≠ t := ne_of_gt hph.2.2.2.1
      have hEnd : Yw ω.W (w : ℤ) = 0 := by
        rw [← wSpan]
        exact Yw_span (span_pos hW)
      simpa only [ite_eq_left hz, ite_eq_right ht, hEnd, hb] using hword w le_rfl
    · left
      have hs : (0 : ℤ) ≠ s := by have := hph.1; omega
      simpa only [Nat.cast_zero, Nat.add_zero, ite_eq_right hs, he, ite_true, Xw_zero,
        hBit, hb] using hword 0 (Nat.zero_le _)

private theorem one_tail_turned_monic (ω : MarkedInner) (hω : ω.IsLegalNonempty) :
    noTailPanelMonic (cellProfile ω.rotate.W).2 = noTailPanelMonic (cellProfile ω.W).2 := by
  have hW := hω.nonemptyMark.2.1
  have hWr := hω.rotate.nonemptyMark.2.1
  have hspan : (cellProfile ω.rotate.W).2.xi 0 = (cellProfile ω.W).2.xi 0 := by
    rw [← SkewRibbonPeriod.span_eq_xi_zero hWr, ← SkewRibbonPeriod.span_eq_xi_zero hW]
    exact_mod_cast MarkedInner.width_rotate ω
  have hwhole : (cellProfile ω.rotate.W).2.schur = (cellProfile ω.W).2.schur := by
    rw [← cellSchur_of_isConnectedSkew hWr, ← cellSchur_of_isConnectedSkew hW]
    change cellSchur (SkewGluing.rotate (translate ω.v ω.W)) = cellSchur ω.W
    rw [cellSchur_rotate, cellSchur_translate]
  unfold noTailPanelMonic
  rw [SkewRibbonRecognition.Comparison.cornerIdx_eq hspan, hwhole]

/-- An asymmetric bit of the literal HH source supplies the same intrinsic
affine pole in either reading. The vacancy in the opposite reading is
proved on the intact physical matrix by its own missing end flags. -/
theorem ordinary_one_tail_source_single_corner {ω : MarkedInner} {A : Diagram} {N j : ℕ}
    (hω : ω.IsLegalNonempty) (hHH : ω.case = .a) (hp : 2 ≤ ω.period)
    (hA : IsConnectedSkew A) (hI : SkewRibbonPeriod.interior A = ∅)
    {s : ℤ} (hph : ω.IsPhases s 0)
    (hj : 0 < j) (hjM : j < span A) (hAs : ordinarySourceLiveBit A j ≠
      ordinarySourceLiveBit (rotate A) j)
    (hN : N + 1 = span A * ω.period.toNat + ω.width)
    (hspan : span (ω.compose A) = N + 1)
    (cF : OrdinaryRibbonGridCuts (ω.compose A) (span A) ω.period.toNat ω.width)
    (cFr : OrdinaryRibbonGridCuts (rotate (ω.compose A)) (span A) ω.period.toNat ω.width) :
    let f := oneTailOriginalRead (ω.compose A) (hω.1.isConnectedSkew_compose hA) hspan
    let Q (τ : Bool) := oneTailBand (f τ) ω.period.toNat ω.width j
    ∃ (α : markedCapLowerField ω.width) (σ : Bool),
      noTailTopEval ω.width (X - C α) = noTailPanelMonic (cellProfile ω.W).2 ∧
      OneTailSingleCorner α Q σ := by
  intro f Q
  have hW := hω.nonemptyMark.2.1
  have hw : 0 < ω.width := by
    have h : (1 : ℤ) ≤ (ω.width : ℤ) := hω.width_pos
    omega
  have ht : (cellProfile ω.W).2.xi 0 = (ω.width : ℤ) :=
    (SkewRibbonPeriod.span_eq_xi_zero hW).symm
  let P := (cellProfile ω.W).2
  let α := liveSchurRoot (livePhysicalLowerLetters ω.width)
    (noTailPanelRows P ht) (noTailPanelCols P ht) (noTailProperLower P ht)⁻¹
  have hα : noTailTopEval ω.width (X - C α) = noTailPanelMonic P :=
    (ordinary_no_tail_intrinsic_anchor P ht hw).2
  have h0 := ordinary_one_tail_source_marked_corner hω hHH hp hA hI hph (Or.inr rfl)
    (f false) rfl hj hjM hN cF
  have hpa : ω.rotate.case = .a := by simp [MarkedInner.rotate_case, hHH, AttachCase.rotate]
  have hpr : 2 ≤ ω.rotate.period := by simpa only [MarkedInner.period_rotate] using hp
  have hMr : j < span (rotate A) := by simpa only [span_rotate] using hjM
  have hNr : N + 1 = span (rotate A) * ω.rotate.period.toNat + ω.rotate.width := by
    simpa only [span_rotate, MarkedInner.width_rotate, MarkedInner.period_rotate] using hN
  have hgr : OrdinaryRibbonGridCuts (f true).diagram
      (span (rotate A)) ω.rotate.period.toNat ω.rotate.width := by
    change OrdinaryRibbonGridCuts (rotate (ω.compose A))
      (span (rotate A)) ω.rotate.period.toNat ω.rotate.width
    simpa only [span_rotate, MarkedInner.width_rotate, MarkedInner.period_rotate] using cFr
  have hExt : ω.widthZ - 0 = ω.rotate.widthZ := by rw [sub_zero, MarkedInner.widthZ_rotate]
  have h1 := ordinary_one_tail_source_marked_corner hω.rotate hpa hpr
    (isConnectedSkew_rotate hA) (SkewRibbonPeriod.interior_rotate_eq_empty hI)
    (hω.isPhases_rotate hph) (Or.inl hExt)
    (f true) (MarkedInner.rotate_compose hA.2.1 ω).symm hj hMr hNr hgr
  have ht1 : Q true 0 (Fin.last ω.width) =
      if ordinarySourceLiveBit (rotate A) j then -(noTailPanelMonic P)⁻¹ else 0 := by
    have he := congrArg (fun v : ℕ =>
      oneTailBand (f true) ω.rotate.period.toNat v j 0 (Fin.last v)) (MarkedInner.width_rotate ω)
    exact he.symm.trans (by simpa only [one_tail_turned_monic ω hω] using h1)
  change Q false 0 (Fin.last ω.width) = _ at h0
  cases e0 : ordinarySourceLiveBit A j <;> cases e1 : ordinarySourceLiveBit (rotate A) j
  · exact (hAs (e0.trans e1.symm)).elim
  · refine ⟨α, true, hα, ?_, ?_⟩
    · simpa only [e1, ite_true, hα] using ht1
    · simpa only [Bool.not_true, e0, Bool.false_eq_true, ite_false] using h0
  · refine ⟨α, false, hα, ?_, ?_⟩
    · simpa only [e0, ite_true, hα] using h0
    · simpa only [Bool.not_false, e1, Bool.false_eq_true, ite_false] using ht1
  · exact (hAs (e0.trans e1.symm)).elim

private noncomputable def oneTailCapsOfGrids {F : Diagram} {M p w : ℕ} (hM : 0 < M)
    (cF : OrdinaryRibbonGridCuts F M p w)
    (cFr : OrdinaryRibbonGridCuts (rotate F) M p w) :
    ∀ a : Bool, OneTailActualCap (if a then rotate F else F) w
  | false => OneTailActualCap.ofCut F w (by
      simpa only [Nat.zero_mul, Nat.zero_add] using cF.2 0 hM)
  | true => OneTailActualCap.ofCut (rotate F) w (by
      simpa only [Nat.zero_mul, Nat.zero_add] using cFr.2 0 hM)

/-- Produce the four true cap boards and two allocated tensors directly
from the original HH composition and its specified connected mate.
This is the complete first-pole input; it does not select a cap deletion
or infer the zero word at a remote double-zero stride. -/
theorem ordinary_one_tail_first_live_of_original {ω : MarkedInner} {A H : Diagram} {N j : ℕ}
    (hω : ω.IsLegalNonempty) (hHH : ω.case = .a) (hp : 2 ≤ ω.period)
    (hA : IsConnectedSkew A) (hI : SkewRibbonPeriod.interior A = ∅)
    {s : ℤ} (hph : ω.IsPhases s 0)
    (hH : IsConnectedSkew H) (hWhole : cellSchur (ω.compose A) = cellSchur H)
    (hj : 0 < j) (hjM : j < span A) (hAs : ordinarySourceLiveBit A j ≠
      ordinarySourceLiveBit (rotate A) j)
    (hN : N + 1 = span A * ω.period.toNat + ω.width) :
    let F := ω.compose A
    let w := ω.width
    let p := ω.period.toNat
    ∃ (hNF : span F = N + 1) (hNH : span H = N + 1)
      (hJ : j * p + (w + 1) ≤ N + 1)
      (src : ∀ a : Bool, OneTailActualCap (if a then rotate F else F) w)
      (mate : ∀ a : Bool, OneTailActualCap (if a then rotate H else H) w)
      (α : markedCapLowerField w) (σ τ : Bool)
      (S : OneTailSingleTensor α
        (fun a => liveCapGaugeResidue α (src a).lowerInverse (src a).no_zero)
        (oneTailOriginalRead F (hω.1.isConnectedSkew_compose hA) hNF) p j hJ σ)
      (T : OneTailSingleTensor α
        (fun a => liveCapGaugeResidue α (mate a).lowerInverse (mate a).no_zero)
        (oneTailOriginalRead H hH hNH) p j hJ τ),
      noTailTopEval w (X - C α) = noTailPanelMonic (cellProfile ω.W).2 ∧
      S.head false + S.head true = T.head false + T.head true := by
  intro F w p
  have hF : IsConnectedSkew F := hω.1.isConnectedSkew_compose hA
  have hw : 0 < w := by
    have h : (1 : ℤ) ≤ (w : ℤ) := hω.width_pos
    omega
  have hpw : w < p := by
    have h := hω.width_lt_period
    change (w : ℤ) < ω.period at h
    change w < ω.period.toNat
    rw [← hω.1.period_toNat_cast] at h
    exact_mod_cast h
  obtain ⟨hspan, cF, cFr⟩ := ordinary_ribbon_source_grid_cuts hω.1 hp hA hI
  obtain ⟨cH, cHr⟩ := ordinary_ribbon_mate_grid_cuts hF hH hWhole hspan hpw cF cFr
  have hNF : span F = N + 1 := hspan.trans hN.symm
  have hNH : span H = N + 1 := (span_eq_of_cellSchur_eq hF hH hWhole).symm.trans hNF
  have hJ : j * p + (w + 1) ≤ N + 1 := by
    have hMul := Nat.mul_le_mul_right p (show j + 1 ≤ span A by omega)
    rw [Nat.add_mul, one_mul] at hMul
    change N + 1 = span A * p + w at hN
    omega
  let src := oneTailCapsOfGrids (by omega) cF cFr
  let mate := oneTailCapsOfGrids (by omega) cH cHr
  obtain ⟨α, σ, hα, hσ⟩ := ordinary_one_tail_source_single_corner hω hHH hp hA hI hph
    hj hjM hAs hN hNF cF cFr
  obtain ⟨τ, S, T, hPair⟩ := ordinary_one_tail_original_single_tensor_pair hF hH hWhole
    hNF hNH hN hw hpw cF cFr cH cHr hj hjM hJ α σ src mate hσ
  exact ⟨hNF, hNH, hJ, src, mate, α, σ, τ, S, T, hα, hPair⟩

end NativeSource

end SkewRestorationBash
