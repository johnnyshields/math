/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.OrdinaryOneTailCapReturn
import SkewRestorationBash.OrdinaryOneTailCalibration
import SkewRestorationBash.Exit.RibbonOrdinaryTwoTailCapWords

/-!
# Calibration of the mate caps at a two-tail live pole

The cap return of the one-tail case uses the source only through the equality of the inclusive
paired cap products and the omitted seat of each source cap.  Here the product equality is
`two_tail_original_cap_product`, valid for any ordinary mark, and the omitted seat of the turned
source cap is an arbitrary seat \(b_0\), which is \(w-t\) for two tails.
-/

open scoped Matrix Polynomial

namespace SkewRestorationBash

open Polynomial SkewGluing SkewGluing.MarkedInner SkewAreaInduction
open SkewCoframeRigidity.Coframe (CohField physInclude topQuotientOf
  properMatrixOf cornerOf schurOf_eq_cornerOf_mul_topQuotientOf rowSet colSet span)

section Calibration

open SkewCofactorIndependence (BetaDiagram)

-- TODO-COPIED from `OrdinaryOneTailCapReturn` and `OrdinaryOneTailCalibration` (private there):
-- `trunc_ext`, `turn_physical_coframe`, `beta_width`, `cap_input_one`, `IntrinsicAtlas`,
-- `center_product_matches_lower_gauges`.
variable {w : ℕ}
local notation "Seat" => Fin (w + 1)
local notation "Low" => markedCapLowerField w
local notation "PS" => PowerSeries Low
local notation "Kphys" => PhysicalCoframeField
local notation "inc" => algebraMap Low Kphys
local notation "Mat" => Matrix Seat Seat Kphys
local notation "trunc" => PowerSeries.trunc (w + 1)

private theorem two_tail_trunc_ext {f g : PS}
    (h : ∀ i : Seat, PowerSeries.coeff i.val f = PowerSeries.coeff i.val g) :
    trunc f = trunc g := by
  apply Polynomial.ext
  intro k
  by_cases hk : k < w + 1
  · rw [PowerSeries.coeff_trunc, PowerSeries.coeff_trunc, ite_eq_left hk, ite_eq_left hk]
    exact h ⟨k, hk⟩
  · simp only [PowerSeries.coeff_trunc, ite_eq_right hk]


private theorem two_tail_turn_physical_coframe {U : Diagram} (hU : IsConnectedSkew U) :
    physicalCoframe (profileBetaDiagram (cellProfile U).2).rotation =
      cellPhysicalCoframe (rotate U) := by
  have h := congrArg (fun V : AnyProfile => physicalCoframe (profileBetaDiagram V.2))
    (cellProfile_rotate hU)
  change cellPhysicalCoframe (rotate U) =
    physicalCoframe (profileBetaDiagram (cellProfile U).2.rotate) at h
  rw [profileBetaDiagram_rotate] at h
  exact h.symm

private theorem two_tail_beta_width {U : Diagram} (hU : IsConnectedSkew U) :
    SkewCoframeRigidity.Coframe.span (profileBetaDiagram (cellProfile U).2) = span U := by
  obtain ⟨v, hv⟩ := hU.exists_translate_cells
  rw [profileBetaDiagram_span]
  conv_rhs => rw [hv, span_translate]

private theorem two_tail_cap_input_one {D : Diagram} (A : OneTailActualCap D w) (α : Low) :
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

private def twoTailIntrinsicAtlas {r : ℕ} (B : BetaDiagram (r + 1)) (a : Bool) :
    BetaDiagram (r + 1) := if a then B.rotation else B

local notation "PMat" => Matrix (Fin (w + 1)) (Fin (w + 1)) Kphys
local notation "iLow" => algebraMap (markedCapLowerField w) Kphys
-- TODO-COPIED: `affine_cap_eval_center` (private).
private theorem affine_cap_eval_center (α : markedCapLowerField w) (R d : Polynomial (markedCapLowerField w)) :
    (ordinaryRawCoframe α R d).map (evalRingHom α) = R := by
  have hC : (evalRingHom α).comp (C : (markedCapLowerField w) →+* (markedCapLowerField w)[X]) =
      RingHom.id (markedCapLowerField w) := by
    apply RingHom.ext
    intro f
    exact eval_C
  have hX : (evalRingHom α) (X : (markedCapLowerField w)[X]) = α := eval_X
  simp only [ordinaryRawCoframe, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_map,
    Polynomial.map_C, hC, Polynomial.map_id, hX]
  ring

private theorem two_tail_center_product_matches_lower_gauges {F H : Diagram}
    (A : OneTailActualCap F w) (B : OneTailActualCap H w) (α : Low) (k : ℕ) (hk : k ≤ w) :
    PowerSeries.coeff k ((liveCapGaugeResidue α A.lowerInverse A.no_zero : PS) *
      (liveCapGaugeResidue α B.lowerInverse B.no_zero : PS)) =
      (directedMarkedCapCenter F w α * directedMarkedCapCenter H w α).coeff k := by
  rw [PowerSeries.coeff_mul, Polynomial.coeff_mul]
  refine Finset.sum_congr rfl ?_
  intro q hq
  have hsum := Finset.HasAntidiagonal.mem_antidiagonal.mp hq
  exact congrArg₂ (· * ·)
    (ordinary_one_tail_cap_gauge_residue_eq_center A α (⟨q.1, by omega⟩ : Seat))
    (ordinary_one_tail_cap_gauge_residue_eq_center B α (⟨q.2, by omega⟩ : Seat))

-- TODO-COPIED: `ordinary_one_tail_first_pole_product`, product clause from
-- `two_tail_original_cap_product`.
/-- Evaluate the inclusive original true cap product at the common live
root. The four actual cap centers become the four actual lower-field
gauges, with no equality of the individual cap factors. -/
theorem two_tail_first_pole_product {F H : Diagram} {χ : Chart}
    (hχ : χ.IsSourceMinimal F) (hW : χ.ω.W.Nonempty) (hHH : χ.ω.case = .a)
    (hI : SkewRibbonPeriod.interior χ.D = ∅) (hH : IsConnectedSkew H)
    (hs : cellSchur F = cellSchur H) {s t : ℤ} (hph : χ.ω.IsPhases s t)
    (α : markedCapLowerField χ.ω.width)
    (A : OneTailActualCap F χ.ω.width) (B : OneTailActualCap (rotate F) χ.ω.width)
    (C' : OneTailActualCap H χ.ω.width) (D : OneTailActualCap (rotate H) χ.ω.width) :
    let w := χ.ω.width
    let g (G : Diagram) (C : OneTailActualCap G w) : PowerSeries (markedCapLowerField w) :=
      liveCapGaugeResidue α C.lowerInverse C.no_zero
    PowerSeries.trunc (w + 1) (g F A * g (rotate F) B) =
      PowerSeries.trunc (w + 1) (g H C' * g (rotate H) D) := by
  intro w g
  have hp := two_tail_original_cap_product hχ hW hI hH hs α
  dsimp only at hp
  apply Polynomial.ext
  intro k
  by_cases hk : k < w + 1
  · rw [PowerSeries.coeff_trunc, PowerSeries.coeff_trunc, ite_eq_left hk, ite_eq_left hk]
    change PowerSeries.coeff k ((liveCapGaugeResidue α A.lowerInverse A.no_zero :
      PowerSeries (markedCapLowerField w)) *
        (liveCapGaugeResidue α B.lowerInverse B.no_zero : PowerSeries (markedCapLowerField w))) =
      PowerSeries.coeff k ((liveCapGaugeResidue α C'.lowerInverse C'.no_zero :
      PowerSeries (markedCapLowerField w)) *
        (liveCapGaugeResidue α D.lowerInverse D.no_zero : PowerSeries (markedCapLowerField w)))
    rw [two_tail_center_product_matches_lower_gauges A B α k (Nat.lt_succ_iff.mp hk),
      two_tail_center_product_matches_lower_gauges C' D α k (Nat.lt_succ_iff.mp hk)]
    have he := congrArg (Polynomial.evalRingHom α) (hp k (Nat.lt_succ_iff.mp hk))
    rw [← Polynomial.coeff_map, ← Polynomial.coeff_map, Polynomial.map_mul, Polynomial.map_mul,
      affine_cap_eval_center, affine_cap_eval_center, affine_cap_eval_center,
      affine_cap_eval_center] at he
    exact he
  · simp only [PowerSeries.coeff_trunc, ite_eq_right hk]

-- TODO-COPIED: `ordinary_one_tail_live_flags_of_single_tensor`.
/-- Read both literal one-tail cap lists from one allocated live tensor.
The first-window rank observation and the centered product are on the
unchanged originals; the supplied source intrinsic product can come
from a coequal live mark without supplying either individual source
cap gauge. The cleared head tensor hypotheses are the actual allocated
single-pole receipts, not assumed cap flag equalities. -/
theorem two_tail_live_flags_of_single_tensor {F H : Diagram} {χ : Chart} {r : ℕ}
    (hχ : χ.IsSourceMinimal F) (hW : χ.ω.W.Nonempty) (hHH : χ.ω.case = .a)
    (hI : SkewRibbonPeriod.interior χ.D = ∅) (hH : IsConnectedSkew H)
    (hs : cellSchur F = cellSchur H) {s t : ℤ} (hph : χ.ω.IsPhases s t)
    (α : markedCapLowerField χ.ω.width)
    (source : ∀ σ : Bool, OneTailActualCap (if σ then rotate F else F) χ.ω.width)
    (mate : ∀ σ : Bool, OneTailActualCap (if σ then rotate H else H) χ.ω.width)
    (hRank : (source false).cols.card + (source true).cols.card = r + r)
    (U : Bool → BetaDiagram (r + 1))
    (hU : ∀ σ, (U σ).Connected)
    (hUw : ∀ σ, span (U σ) = χ.ω.width)
    (R : Bool → PowerSeries (markedCapLowerField χ.ω.width))
    (S : PowerSeries (markedCapLowerField χ.ω.width)) (hS : PowerSeries.constantCoeff S = 1)
    (hcoframe : ∀ σ (i : Fin (χ.ω.width + 1)), algebraMap (markedCapLowerField χ.ω.width)
      Kphys (PowerSeries.coeff i.val (R σ)) = (physicalCoframe (U σ)).coeff i.val)
    (hRef : PowerSeries.trunc (χ.ω.width + 1)
      ((liveCapGaugeResidue α (source false).lowerInverse (source false).no_zero :
        PowerSeries (markedCapLowerField χ.ω.width)) *
        (liveCapGaugeResidue α (source true).lowerInverse (source true).no_zero :
          PowerSeries (markedCapLowerField χ.ω.width))) =
      PowerSeries.trunc (χ.ω.width + 1) (R false * R true))
    (Fpair : Matrix (Fin (χ.ω.width + 1)) (Fin (χ.ω.width + 1)) Kphys)
    (Hhead : Bool → Matrix (Fin (χ.ω.width + 1)) (Fin (χ.ω.width + 1)) Kphys)
    (hPair : Fpair = Hhead false + Hhead true)
    (σ : Bool) (V : PowerSeries (markedCapLowerField χ.ω.width))
    (hV : PowerSeries.constantCoeff V = 1)
    (hFρ : HasClearedLiveMatrix (markedCapRawEval χ.ω.width) α Fpair
      (-coframeTensor χ.ω.width 1 S))
    (hHρ : HasClearedLiveMatrix (markedCapRawEval χ.ω.width) α (Hhead σ)
      (-coframeTensor χ.ω.width
        ((↑(liveCapGaugeResidue α (mate σ).lowerInverse (mate σ).no_zero)⁻¹ :
          PowerSeries (markedCapLowerField χ.ω.width)) * R σ) V))
    (hOther : HasClearedLiveMatrix (markedCapRawEval χ.ω.width) α (Hhead (!σ)) 0) :
    ∀ τ, (mate τ).cols.map Fin.valEmbedding = colSet (U τ) ∧
      ∃ a ∈ insert χ.ω.width (rowSet (U τ)),
        a ∉ (mate τ).rows.map Fin.valEmbedding ∧
        (mate τ).rows.map Fin.valEmbedding = (insert χ.ω.width (rowSet (U τ))).erase a := by
  obtain ⟨hM, hw, hp, hFspan, hHspan, sf, sfr, sh, shr⟩ :=
    ordinary_one_tail_original_grid hχ hW hI hH hs
  let w := χ.ω.width
  let M := SkewGluing.span χ.D
  let p := χ.ω.period.toNat
  let N := M * p + w - 1
  have hN : N + 1 = M * p + w := by dsimp only [N, w, M, p]; omega
  have hF := isConnectedSkew_of_isSourceMinimal hχ
  have hm := ordinary_one_tail_original_true_cap_pair hF hH hs (hFspan.trans hN.symm)
    (hHspan.trans hN.symm) hN hp hM sf sfr sh shr
    (source false) (source true) (mate false) (mate true)
  have hpole := two_tail_first_pole_product hχ hW hHH hI hH hs hph α
    (source false) (source true) (mate false) (mate true)
  dsimp only at hpole
  have hTrace := trace_paired_live_caps (fun τ => (source τ).physicalBoard.inverse)
    (fun τ => (source τ).no_zero) (fun τ => (source τ).physicalBoard.inverse_mul_raw)
  change -Matrix.trace ((liveCapNormalized (source false).physicalBoard.inverse
      (source false).no_zero + liveCapNormalized (source true).physicalBoard.inverse
      (source true).no_zero) * rawBeforePole w) =
    (((source false).cols.card + (source true).cols.card : ℕ) : Kphys) at hTrace
  rw [← hm, hRank] at hTrace
  exact live_cap_assembly hw U hU hUw α (fun τ => (mate τ).rows) (fun τ => (mate τ).cols)
    (fun τ => (mate τ).lowerInverse) (fun τ => (mate τ).no_zero)
    (fun τ => (mate τ).lower_inverse_laws.1) (fun τ => (mate τ).lower_inverse_laws.2)
    R S hS hcoframe (hpole.symm.trans hRef) Fpair Hhead hPair
    (.one σ V hFρ hHρ hOther hV) hTrace

-- TODO-COPIED: `ordinary_one_tail_calibrated_caps_from_pair`, omitted seat `b₀`.
set_option maxHeartbeats 1200000 in
-- The cap and atlas witnesses are indexed by the two original reads.
/-- Calibrate both complete mate cap lists from an actual single-live pair.
The input connected pole is the literal occupied occurrence; its slot
tells which of its two coframes is forward. Rank and the intrinsic
product use only complete Schur equality of full connected marks. -/
theorem two_tail_calibrated_caps_from_pair {F H U : Diagram} {χ : Chart}
    (hχ : χ.IsSourceMinimal F) (hW : χ.ω.W.Nonempty) (hHH : χ.ω.case = .a)
    (hI : SkewRibbonPeriod.interior χ.D = ∅) (hH : IsConnectedSkew H)
    (hs : cellSchur F = cellSchur H) {s t : ℤ} (hph : χ.ω.IsPhases s t)
    (hU : IsConnectedSkew U) (hUw : span U = χ.ω.width)
    (hMark : cellSchur χ.ω.W = cellSchur U)
    (α : markedCapLowerField χ.ω.width)
    (hα : noTailTopEval χ.ω.width (X - C α) = noTailPanelMonic (cellProfile χ.ω.W).2)
    (hα' : noTailTopEval χ.ω.width (X - C α) = noTailPanelMonic (cellProfile (rotate χ.ω.W)).2)
    (source : ∀ a : Bool, OneTailActualCap (if a then rotate F else F) χ.ω.width)
    (mate : ∀ a : Bool, OneTailActualCap (if a then rotate H else H) χ.ω.width)
    (I : OneTailClosedFlags χ.ω.W χ.ω.width) (I' : OneTailClosedFlags (rotate χ.ω.W) χ.ω.width)
    (a b₀ : Fin (χ.ω.width + 1))
    (hI₀ : I.OmitsRow (source false).physicalBoard a)
    (hI₁ : I'.OmitsRow (source true).physicalBoard b₀)
    (Fpair : Matrix (Fin (χ.ω.width + 1)) (Fin (χ.ω.width + 1)) Kphys)
    (Q : Bool → Matrix (Fin (χ.ω.width + 1)) (Fin (χ.ω.width + 1)) Kphys)
    (hPair : Fpair = Q false + Q true)
    (S : PowerSeries (markedCapLowerField χ.ω.width)) (hS : PowerSeries.constantCoeff S = 1)
    (hFρ : HasClearedLiveMatrix (markedCapRawEval χ.ω.width) α Fpair (-coframeTensor χ.ω.width 1 S))
    (τ : Bool)
    (T : ConnectedMarkedPole (w := χ.ω.width)
      (twoTailIntrinsicAtlas (profileBetaDiagram (cellProfile U).2) τ)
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
  let E := twoTailIntrinsicAtlas B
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
    · exact (two_tail_beta_width hU).trans hUw
    · exact (SkewCoframeRigidity.Coframe.span_rotation B).trans ((two_tail_beta_width hU).trans hUw)
  have hCoe (σ : Bool) (i : Fin (w + 1)) :
      incl (PowerSeries.coeff i.val (R σ)) = (physicalCoframe (E σ)).coeff i.val := by
    by_cases e : σ = τ
    · subst σ
      simpa only [R, ite_eq_left (rfl : τ = τ)] using T.right_coeff i
    · have he : (E τ).rotation = E σ := by
        cases σ <;> cases τ <;> simp_all [E, twoTailIntrinsicAtlas, BetaDiagram.rotation_rotation]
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
      show (source true).rows = I'.rows.erase b₀ from hI₁.2.1]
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
      (congrArg (fun f : Kphys[X] => f.coeff i.val) (two_tail_turn_physical_coframe hU)))
  have hV : PowerSeries.constantCoeff
      (T.left * (liveCapGaugeResidue α (mate τ).lowerInverse (mate τ).no_zero :
        PowerSeries (markedCapLowerField w))) = 1 := by
    rw [map_mul, two_tail_cap_input_one (mate τ) α, mul_one]
    apply incl.injective
    simpa only [Fin.val_zero, PowerSeries.coeff_zero_eq_constantCoeff_apply,
      physicalCoframe_coeff_zero, map_one] using T.left_coeff (0 : Fin (w + 1))
  have hResidue := T.residue
  have hR : R τ = T.right := ite_eq_left (rfl : τ = τ)
  rw [← hR] at hResidue
  have hReturn := two_tail_live_flags_of_single_tensor hχ hW hHH hI hH hs hph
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
