/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.OrdinaryOneTailCapFlags
import SkewRestorationBash.OrdinaryNoTailsPanelAffine
import SkewRestorationBash.OrdinaryConnectedHeadResidues

/-!
# First-pole calibration of the two actual cap lists

Transport the original monic to the physical field with the same fixed
unit and signed proper corner. The source center solve and the live
mate tensor then supply the cap lists used by the original decoder.
This does not recognize an unobserved double-zero head
(`subsec:asymmetric-bit-allocations-e10`).
-/

open scoped Matrix Polynomial

namespace SkewRestorationBash

open Polynomial SkewGluing SkewGluing.MarkedInner SkewAreaInduction
open SkewCoframeRigidity.Coframe (CohField physInclude topQuotientOf
  properMatrixOf cornerOf schurOf_eq_cornerOf_mul_topQuotientOf rowSet colSet)
open SkewRibbonRecognition.Comparison (dh cornerIdx cornerIdx_coe kappa_ne_zero)

private theorem original_embed_physical_poly (q : Lambda) :
    positiveRawEmbedding (algebraMap Lambda PhysicalCoframeField q) = completeIntoCohField q := by
  unfold positiveRawEmbedding completeIntoCohField
  exact IsFractionRing.lift_algebraMap _ q

/-- The same literal proper corner calibrates the affine root in both
fields. The positive-raw inclusion does not introduce a variable at unit
entries. -/
theorem ordinary_one_tail_original_monic_physical {r : ℕ} (P : Profile r) :
    positiveRawEmbedding (topQuotientOf physicalCoframeLetters (profileBetaDiagram P)) =
      noTailPanelMonic P := by
  let B := profileBetaDiagram P
  let f := algebraMap Lambda PhysicalCoframeField
  let A := SkewGluing.jtMatrix (wholeProperRowFlags P) (wholeProperColFlags P)
  have hA : properMatrixOf physicalCoframeLetters B = f.mapMatrix A := by
    apply Matrix.ext
    intro i j
    change SkewCoframeRigidity.Coframe.letterOf physicalCoframeLetters
      (P.xi i.succ - P.zeta j.castSucc) = f (hh (P.xi i.succ - P.zeta j.castSucc))
    exact letterOf_physical _
  have hd : (properMatrixOf physicalCoframeLetters B).det ≠ 0 := by
    rw [hA, ← RingHom.map_det]
    exact (map_ne_zero_iff f (IsFractionRing.injective _ _)).mpr
      (SkewRibbonPeriod.kappa_ne_zero_profile P)
  have hκ : dh (cornerIdx P) P.schur = (-1 : Lambda) ^ r * A.det := by
    change MvPolynomial.pderiv (cornerIdx P) P.schur = _
    exact SkewRibbonPeriod.pderiv_schur_top P (cornerIdx P)
      (by rw [P.zeta_last, sub_zero, cornerIdx_coe])
  have hC : cornerOf physicalCoframeLetters B = f (dh (cornerIdx P) P.schur) := by
    rw [cornerOf, hA, ← RingHom.map_det, hκ]
    simp only [map_mul, map_pow, map_neg, map_one]
  have hq := schurOf_eq_cornerOf_mul_topQuotientOf physicalCoframeLetters B hd
  rw [physical_schur_eq P, hC] at hq
  have hn : f (dh (cornerIdx P) P.schur) ≠ 0 :=
    (map_ne_zero_iff f (IsFractionRing.injective _ _)).mpr (kappa_ne_zero P)
  have h : topQuotientOf physicalCoframeLetters B = f P.schur / f (dh (cornerIdx P) P.schur) :=
    (eq_div_iff hn).mpr (by rw [mul_comm]; exact hq.symm)
  rw [h]
  exact (map_div₀ positiveRawEmbedding (f P.schur) (f (dh (cornerIdx P) P.schur))).trans
    (congrArg₂ (· / ·) (original_embed_physical_poly _) (original_embed_physical_poly _))

/-- Reinterpret the original monic equality at the selected top raw as
the genuine physical cap creation equation at its root. -/
theorem ordinary_one_tail_physical_root {w r : ℕ} (P : Profile r) (α : markedCapLowerField w)
    (h : noTailTopEval w (X - C α) = noTailPanelMonic P) :
    topQuotientOf physicalCoframeLetters (profileBetaDiagram P) =
      physicalCoframeLetters w - algebraMap (markedCapLowerField w) PhysicalCoframeField α := by
  apply positiveRawEmbedding.injective
  rw [ordinary_one_tail_original_monic_physical P, ← h]
  change positiveRawEmbedding (markedCapRawEval w (X - C α)) = _
  exact congrArg positiveRawEmbedding (by
    rw [map_sub]
    exact congrArg₂ (· - ·) (Polynomial.aeval_X _) (Polynomial.aeval_C _ _))

/-- Complete whole equality transports the intrinsic monic at its own
actual highest variable. It does not transport either directed coframe. -/
theorem ordinary_one_tail_monic_of_whole {U V : Diagram}
    (hU : IsConnectedSkew U) (hV : IsConnectedSkew V) (h : cellSchur U = cellSchur V) :
    noTailPanelMonic (cellProfile U).2 = noTailPanelMonic (cellProfile V).2 := by
  have ht : (cellProfile U).2.xi 0 = (cellProfile V).2.xi 0 := by
    rw [← SkewRibbonPeriod.span_eq_xi_zero hU, ← SkewRibbonPeriod.span_eq_xi_zero hV,
      span_eq_of_cellSchur_eq hU hV h]
  have hWhole : (cellProfile U).2.schur = (cellProfile V).2.schur := by
    simpa only [cellSchur_of_isConnectedSkew hU, cellSchur_of_isConnectedSkew hV] using h
  unfold noTailPanelMonic
  rw [SkewRibbonRecognition.Comparison.cornerIdx_eq ht, hWhole]

section Calibration

open SkewCofactorIndependence (BetaDiagram)

variable {w : ℕ}
local notation "Seat" => Fin (w + 1)
local notation "Low" => markedCapLowerField w
local notation "PS" => PowerSeries Low
local notation "Kphys" => PhysicalCoframeField
local notation "inc" => algebraMap Low Kphys
local notation "Mat" => Matrix Seat Seat Kphys
local notation "trunc" => PowerSeries.trunc (w + 1)

private theorem one_tail_trunc_ext {f g : PS}
    (h : ∀ i : Seat, PowerSeries.coeff i.val f = PowerSeries.coeff i.val g) :
    trunc f = trunc g := by
  apply Polynomial.ext
  intro k
  by_cases hk : k < w + 1
  · rw [PowerSeries.coeff_trunc, PowerSeries.coeff_trunc, ite_eq_left hk, ite_eq_left hk]
    exact h ⟨k, hk⟩
  · simp only [PowerSeries.coeff_trunc, ite_eq_right hk]

/-- Complete source calibration in the live direction. The actual source
cap is solved at the genuine top root, including its terminal row when
present. The reference tensor has unit output and the intrinsic input. -/
theorem ordinary_one_tail_source_live_reference {F W : Diagram} (A : OneTailActualCap F w)
    (hW : IsConnectedSkew W) (hw : span W = w) (α : Low)
    (hα : noTailTopEval w (X - C α) = noTailPanelMonic (cellProfile W).2)
    (I : OneTailClosedFlags W w) (s : Seat) (hI : I.OmitsRow A.physicalBoard s)
    {P : Mat}
    (R : ConnectedMarkedPole (w := w) (profileBetaDiagram (cellProfile W).2)
      (liveCapGaugeResidue α A.lowerInverse A.no_zero) α P) :
    let f := R.right * R.left
    PowerSeries.constantCoeff f = 1 ∧
      HasClearedLiveMatrix (markedCapRawEval w) α P (-coframeTensor w 1 f) := by
  intro f
  have hm : A.rows.map Fin.valEmbedding ⊆
      insert w (rowSet (profileBetaDiagram (cellProfile W).2)) := by
    rw [← I.full_row_labels hW hw, show A.rows = I.rows.erase s from hI.2.1]
    intro x hx
    obtain ⟨i, hi, he⟩ := Finset.mem_map.mp hx
    exact Finset.mem_map.mpr ⟨i, Finset.mem_of_mem_erase hi, he⟩
  have hc : colSet (profileBetaDiagram (cellProfile W).2) ⊆ A.cols.map Fin.valEmbedding := by
    rw [← I.proper_column_labels, show A.cols = I.cols.erase 0 from hI.2.2]
  have hp := ordinary_one_tail_source_center_at_live_root A hW hw α
    (ordinary_one_tail_physical_root (cellProfile W).2 α hα) hm hc
  have he : trunc (liveCapGaugeResidue α A.lowerInverse A.no_zero : PS) = trunc R.right := by
    apply one_tail_trunc_ext
    intro i
    exact (algebraMap Low Kphys).injective ((hp i).trans (R.right_coeff i).symm)
  have hR : PowerSeries.constantCoeff R.right = 1 := by
    apply (algebraMap Low Kphys).injective
    simpa only [Fin.val_zero, PowerSeries.coeff_zero_eq_constantCoeff_apply,
      physicalCoframe_coeff_zero, map_one] using R.right_coeff (0 : Seat)
  have hL : PowerSeries.constantCoeff R.left = 1 := by
    apply (algebraMap Low Kphys).injective
    simpa only [Fin.val_zero, PowerSeries.coeff_zero_eq_constantCoeff_apply,
      physicalCoframe_coeff_zero, map_one] using R.left_coeff (0 : Seat)
  have hConst : PowerSeries.constantCoeff f = 1 := by
    change PowerSeries.constantCoeff (R.right * R.left) = 1
    rw [map_mul, hR, hL, one_mul]
  refine ⟨hConst, ?_⟩
  exact native_live_reference_of_cap_eq (markedCapRawEval w) α P
    (liveCapGaugeResidue α A.lowerInverse A.no_zero) R.right R.left f he rfl R.residue

/-- In the original paired first-live comparison, the regular opposite
source contributes zero after clearing, with no assumptions on its
individual full weak matrix. -/
theorem ordinary_one_tail_source_paired_live_reference {F W : Diagram}
    (A : OneTailActualCap F w) (hW : IsConnectedSkew W) (hw : span W = w) (α : Low)
    (hα : noTailTopEval w (X - C α) = noTailPanelMonic (cellProfile W).2)
    (I : OneTailClosedFlags W w) (s : Seat) (hI : I.OmitsRow A.physicalBoard s)
    {P Popp : Mat}
    (R : ConnectedMarkedPole (w := w) (profileBetaDiagram (cellProfile W).2)
      (liveCapGaugeResidue α A.lowerInverse A.no_zero) α P)
    (hReg : HasClearedLiveMatrix (markedCapRawEval w) α Popp 0) :
    let f := R.right * R.left
    PowerSeries.constantCoeff f = 1 ∧
      HasClearedLiveMatrix (markedCapRawEval w) α (P + Popp) (-coframeTensor w 1 f) := by
  intro f
  obtain ⟨hOne, hLive⟩ := ordinary_one_tail_source_live_reference A hW hw α hα I s hI R
  exact ⟨hOne, by
    have he := cleared_live_matrix_add (markedCapRawEval w) α hLive hReg
    rwa [add_zero] at he⟩

private theorem one_tail_turn_physical_coframe {U : Diagram} (hU : IsConnectedSkew U) :
    physicalCoframe (profileBetaDiagram (cellProfile U).2).rotation =
      cellPhysicalCoframe (rotate U) := by
  have h := congrArg (fun V : AnyProfile => physicalCoframe (profileBetaDiagram V.2))
    (cellProfile_rotate hU)
  change cellPhysicalCoframe (rotate U) =
    physicalCoframe (profileBetaDiagram (cellProfile U).2.rotate) at h
  rw [profileBetaDiagram_rotate] at h
  exact h.symm

private theorem one_tail_beta_width {U : Diagram} (hU : IsConnectedSkew U) :
    SkewCoframeRigidity.Coframe.span (profileBetaDiagram (cellProfile U).2) = span U := by
  obtain ⟨v, hv⟩ := hU.exists_translate_cells
  rw [profileBetaDiagram_span]
  conv_rhs => rw [hv, span_translate]

private theorem one_tail_cap_input_one {D : Diagram} (A : OneTailActualCap D w) (α : Low) :
    PowerSeries.constantCoeff (liveCapGaugeResidue α A.lowerInverse A.no_zero : PS) = 1 := by
  have h := live_cap_residue_coeff α A.lowerInverse A.no_zero (0 : Seat)
  rw [Fin.val_zero, PowerSeries.coeff_zero_eq_constantCoeff_apply] at h
  apply (algebraMap Low Kphys).injective
  rw [map_one, h]
  let P := embeddedNegativeInverse (capFlag A.rows) (capFlag A.cols) (A.lowerInverse.map inc)
  have hP (j : Seat) : P 0 j = 0 :=
    embedded_entry_zero _ _ _ _ _ (Or.inl (fun ⟨i, hi⟩ => A.no_zero (hi ▸ i.property)))
  unfold liveCapCreationAtPole
  change creationColumn P _ (Pi.single 0 1) 0 = _
  simp only [creationColumn, Pi.add_apply, Pi.single_eq_same, Matrix.mulVec, dotProduct,
    hP, zero_mul, Finset.sum_const_zero, add_zero]

private def oneTailIntrinsicAtlas {r : ℕ} (B : BetaDiagram (r + 1)) (a : Bool) :
    BetaDiagram (r + 1) := if a then B.rotation else B

set_option maxHeartbeats 1200000 in
-- The cap and atlas witnesses are indexed by the two original reads.
/-- Calibrate both complete mate cap lists from an actual single-live pair.
The input connected pole is the literal occupied occurrence; its slot
tells which of its two coframes is forward. Rank and the intrinsic
product use only complete Schur equality of full connected marks. -/
theorem ordinary_one_tail_calibrated_caps_from_pair {F H U : Diagram} {χ : Chart}
    (hχ : χ.IsSourceMinimal F) (hW : χ.ω.W.Nonempty) (hHH : χ.ω.case = .a)
    (hI : SkewRibbonPeriod.interior χ.D = ∅) (hH : IsConnectedSkew H)
    (hs : cellSchur F = cellSchur H) {s : ℤ} (hph : χ.ω.IsPhases s 0)
    (hshort : s < χ.ω.widthZ)
    (hU : IsConnectedSkew U) (hUw : span U = χ.ω.width)
    (hMark : cellSchur χ.ω.W = cellSchur U)
    (α : markedCapLowerField χ.ω.width)
    (hα : noTailTopEval χ.ω.width (X - C α) = noTailPanelMonic (cellProfile χ.ω.W).2)
    (hα' : noTailTopEval χ.ω.width (X - C α) = noTailPanelMonic (cellProfile (rotate χ.ω.W)).2)
    (source : ∀ a : Bool, OneTailActualCap (if a then rotate F else F) χ.ω.width)
    (mate : ∀ a : Bool, OneTailActualCap (if a then rotate H else H) χ.ω.width)
    (I : OneTailClosedFlags χ.ω.W χ.ω.width) (I' : OneTailClosedFlags (rotate χ.ω.W) χ.ω.width)
    (a : Fin (χ.ω.width + 1))
    (hI₀ : I.OmitsRow (source false).physicalBoard a)
    (hI₁ : I'.OmitsRow (source true).physicalBoard (Fin.last χ.ω.width))
    (Fpair : Matrix (Fin (χ.ω.width + 1)) (Fin (χ.ω.width + 1)) Kphys)
    (Q : Bool → Matrix (Fin (χ.ω.width + 1)) (Fin (χ.ω.width + 1)) Kphys)
    (hPair : Fpair = Q false + Q true)
    (S : PowerSeries (markedCapLowerField χ.ω.width)) (hS : PowerSeries.constantCoeff S = 1)
    (hFρ : HasClearedLiveMatrix (markedCapRawEval χ.ω.width) α Fpair (-coframeTensor χ.ω.width 1 S))
    (τ : Bool)
    (T : ConnectedMarkedPole (w := χ.ω.width)
      (oneTailIntrinsicAtlas (profileBetaDiagram (cellProfile U).2) τ)
      (liveCapGaugeResidue α (mate τ).lowerInverse (mate τ).no_zero) α (Q τ))
    (hOther : HasClearedLiveMatrix (markedCapRawEval χ.ω.width) α (Q (!τ)) 0) :
    let C₀ := OneTailClosedFlags.ofSpan U hU hUw
    let C₁ := OneTailClosedFlags.ofSpan (rotate U) (isConnectedSkew_rotate hU)
      (span_rotate.trans hUw)
    ∃ a₀ a₁ : Fin (χ.ω.width + 1),
      C₀.OmitsRow (mate false).physicalBoard a₀ ∧ C₁.OmitsRow (mate true).physicalBoard a₁ := by
  intro C₀ C₁
  let w := χ.ω.width
  let B := profileBetaDiagram (cellProfile U).2
  let W := χ.ω.W
  let E := oneTailIntrinsicAtlas B
  let incl := algebraMap (markedCapLowerField w) PhysicalCoframeField
  let R (σ : Bool) : PowerSeries (markedCapLowerField w) := if σ = τ then T.right else T.left
  have hWc := (show χ.ω.IsLegalNonempty from ⟨hχ.1.2.2.2, hW⟩).nonemptyMark.2.1
  have hw : 0 < w := hχ.1.2.2.2.width_pos_of_nonempty hW
  have hWr : span (rotate W) = w := span_rotate
  have hE (σ : Bool) : (E σ).Connected := by
    cases σ
    · exact profileBetaDiagram_connected _
    · exact (profileBetaDiagram_connected (cellProfile U).2).rotation
  have hEw (σ : Bool) : SkewCoframeRigidity.Coframe.span (E σ) = w := by
    cases σ
    · exact (one_tail_beta_width hU).trans hUw
    · exact (SkewCoframeRigidity.Coframe.span_rotation B).trans ((one_tail_beta_width hU).trans hUw)
  have hCoe (σ : Bool) (i : Fin (w + 1)) :
      incl (PowerSeries.coeff i.val (R σ)) = (physicalCoframe (E σ)).coeff i.val := by
    by_cases e : σ = τ
    · subst σ
      simpa only [R, ite_eq_left (rfl : τ = τ)] using T.right_coeff i
    · have he : (E τ).rotation = E σ := by
        cases σ <;> cases τ <;> simp_all [E, oneTailIntrinsicAtlas, BetaDiagram.rotation_rotation]
      simpa only [R, ite_eq_right e, ← he] using T.left_coeff i
  have hc₀ : (source false).cols.map Fin.valEmbedding =
      colSet (profileBetaDiagram (cellProfile W).2) := by
    rw [show (source false).cols = I.cols.erase 0 from hI₀.2.2]
    exact I.proper_column_labels
  have hc₁ : (source true).cols.map Fin.valEmbedding =
      colSet (profileBetaDiagram (cellProfile (rotate W)).2) := by
    rw [show (source true).cols = I'.cols.erase 0 from hI₁.2.2]
    exact I'.proper_column_labels
  have hr₀ : (source false).rows.map Fin.valEmbedding ⊆
      insert w (rowSet (profileBetaDiagram (cellProfile W).2)) := by
    rw [← I.full_row_labels hWc rfl, show (source false).rows = I.rows.erase a from hI₀.2.1]
    intro x hx
    obtain ⟨i, hi, he⟩ := Finset.mem_map.mp hx
    exact Finset.mem_map.mpr ⟨i, Finset.mem_of_mem_erase hi, he⟩
  have hr₁ : (source true).rows.map Fin.valEmbedding ⊆
      insert w (rowSet (profileBetaDiagram (cellProfile (rotate W)).2)) := by
    rw [← I'.full_row_labels (isConnectedSkew_rotate hWc) hWr,
      show (source true).rows = I'.rows.erase (Fin.last w) from hI₁.2.1]
    intro x hx
    obtain ⟨i, hi, he⟩ := Finset.mem_map.mp hx
    exact Finset.mem_map.mpr ⟨i, Finset.mem_of_mem_erase hi, he⟩
  have hRank := ordinary_one_tail_source_rank_of_literal_cols hWc hU hMark
    (source false) (source true) hc₀ hc₁
  have hRef := ordinary_one_tail_source_product_of_live_root hWc hU hMark hw rfl hUw
    α (source false) (source true) (ordinary_one_tail_physical_root _ α hα)
    (ordinary_one_tail_physical_root _ α hα') hr₀ hr₁
    (by rw [hc₀]) (by rw [hc₁]) R
    (fun i => hCoe false i) (fun i => (hCoe true i).trans
      (congrArg (fun f : Kphys[X] => f.coeff i.val) (one_tail_turn_physical_coframe hU)))
  have hV : PowerSeries.constantCoeff
      (T.left * (liveCapGaugeResidue α (mate τ).lowerInverse (mate τ).no_zero :
        PowerSeries (markedCapLowerField w))) = 1 := by
    rw [map_mul, one_tail_cap_input_one (mate τ) α, mul_one]
    apply incl.injective
    simpa only [Fin.val_zero, PowerSeries.coeff_zero_eq_constantCoeff_apply,
      physicalCoframe_coeff_zero, map_one] using T.left_coeff (0 : Fin (w + 1))
  have hResidue := T.residue
  have hR : R τ = T.right := ite_eq_left (rfl : τ = τ)
  rw [← hR] at hResidue
  have hReturn := ordinary_one_tail_live_flags_of_single_tensor hχ hW hHH hI hH hs hph hshort
    α source mate hRank E hE hEw R S hS hCoe hRef Fpair Q hPair τ
    (T.left * (liveCapGaugeResidue α (mate τ).lowerInverse (mate τ).no_zero :
      PowerSeries (markedCapLowerField w)))
    hV hFρ hResidue hOther
  obtain ⟨hc, u, hu, _, hr⟩ := hReturn false
  obtain ⟨hc', u', hu', _, hr'⟩ := hReturn true
  have hColsTurn := congrArg (fun V : AnyProfile => colSet (profileBetaDiagram V.2))
    (cellProfile_rotate hU)
  have hRowsTurn := congrArg (fun V : AnyProfile => rowSet (profileBetaDiagram V.2))
    (cellProfile_rotate hU)
  change colSet (profileBetaDiagram (cellProfile (rotate U)).2) =
    colSet (profileBetaDiagram (cellProfile U).2.rotate) at hColsTurn
  change rowSet (profileBetaDiagram (cellProfile (rotate U)).2) =
    rowSet (profileBetaDiagram (cellProfile U).2.rotate) at hRowsTurn
  rw [profileBetaDiagram_rotate] at hColsTurn hRowsTurn
  obtain ⟨a₀, _, ha₀⟩ := C₀.omitsRow_of_numerical hU hUw (mate false) hc hu hr
  have hc'' : (mate true).cols.map Fin.valEmbedding =
      colSet (profileBetaDiagram (cellProfile (rotate U)).2) := by
    rw [hColsTurn]
    exact hc'
  have hu'' : u' ∈ insert w (rowSet (profileBetaDiagram (cellProfile (rotate U)).2)) := by
    rw [hRowsTurn]
    exact hu'
  have hr'' : (mate true).rows.map Fin.valEmbedding =
      (insert w (rowSet (profileBetaDiagram (cellProfile (rotate U)).2))).erase u' := by
    rw [hRowsTurn]
    exact hr'
  obtain ⟨a₁, _, ha₁⟩ := C₁.omitsRow_of_numerical (isConnectedSkew_rotate hU)
    (span_rotate.trans hUw) (mate true) hc'' hu'' hr''
  exact ⟨a₀, a₁, ha₀, ha₁⟩

end Calibration

end SkewRestorationBash
