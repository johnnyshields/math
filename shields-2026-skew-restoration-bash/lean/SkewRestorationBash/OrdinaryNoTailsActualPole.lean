/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.OrdinaryNoTailsPanelAffine
import SkewRestorationBash.OrdinaryNoTailsSeriesGauge
import SkewRestorationBash.OrdinaryConnectedHeadProducer

/-!
# The actual connected-pole receipt of the original panel

The existing full residue producer is used on the exact native row and column
lists. Its regular series is the original cap, and its physical matrix maps
to the actual normalized window in the whole comparison.
-/

open scoped Matrix BigOperators

namespace SkewRestorationBash

open Polynomial SkewGluing SkewAreaInduction
open SkewCoframeRigidity.Coframe (CohField rowPos colPos rowPos_cast colPos_cast)

section Receipt

variable {w r : ℕ}
local notation "Low" => markedCapLowerField w
local notation "Band" => Matrix (Fin (w + 1)) (Fin (w + 1))

private theorem no_tail_connected_labels (P : Profile r) (h : P.xi 0 = (w : ℤ)) :
    let rows := noTailPanelRows P h
    let cols := noTailPanelCols P h
    let D := profileBetaDiagram P
    rows (Sum.inr ()) = Fin.last w ∧ cols (Sum.inr ()) = 0 ∧
      (∀ i, (rows (Sum.inl i)).val = rowPos D i) ∧
      ∀ i, (cols (Sum.inl i)).val = colPos D i := by
  intro rows cols D
  refine ⟨?_, ?_, ?_, ?_⟩
  · change noTailFullRows P h ((finSuccEquiv r).symm none) = _
    rw [finSuccEquiv_symm_none]
    apply Fin.ext
    change (P.xi 0).toNat = w
    rw [h, Int.toNat_natCast]
  · change noTailFullCols P h (finSuccEquivLast.symm none) = _
    rw [finSuccEquivLast_symm_none]
    apply Fin.ext
    change (P.zeta (Fin.last r)).toNat = 0
    rw [P.zeta_last]
    rfl
  · intro i
    change (noTailFullRows P h ((finSuccEquiv r).symm (some i))).val = rowPos D i
    rw [finSuccEquiv_symm_some]
    change (P.xi i.succ).toNat = (P.xi i.succ - P.zeta (Fin.last r)).toNat
    rw [P.zeta_last, sub_zero]
  · intro i
    change (noTailFullCols P h (finSuccEquivLast.symm (some i))).val = colPos D i
    rw [finSuccEquivLast_symm_some]
    change (P.zeta i.castSucc).toNat = (P.zeta i.castSucc - P.zeta (Fin.last r)).toNat
    rw [P.zeta_last, sub_zero]

private theorem no_tail_pole_map_norm (g : (PowerSeries Low[X])ˣ)
    (A : Band PhysicalCoframeField) :
    (normalizedInverse (liveGauge w (markedCapRawEval w) g) A).map positiveRawEmbedding =
      normalizedInverse (liveGauge w (noTailTopEval w) g) (A.map positiveRawEmbedding) := by
  let J := liveGauge w (markedCapRawEval w) g
  let J' := liveGauge w (noTailTopEval w) g
  have hf : ((J : Band PhysicalCoframeField).map positiveRawEmbedding) = (J' : Band CohField) := rfl
  have hi : ((↑J⁻¹ : Band PhysicalCoframeField).map positiveRawEmbedding) =
      (↑J'⁻¹ : Band CohField) := rfl
  change ((↑J⁻¹ : Band PhysicalCoframeField) * A * (J : Band PhysicalCoframeField)).map
    positiveRawEmbedding = (↑J'⁻¹ : Band CohField) * A.map positiveRawEmbedding * (J' : Band CohField)
  rw [Matrix.map_mul, Matrix.map_mul, hi, hf]

/-- The actual pane produces the existing `ConnectedMarkedPole` residue and
its two individual bordering coframes. The physical-field panel maps to the
original whole's actual normalized window. The pole root is also identified
with the intrinsic original monic, independently of the cap. -/
theorem ordinary_no_tail_actual_connected_pole {n a : ℕ} (D : NoTailRead n)
    (hD : IsConnectedSkew D.diagram) (ha : 0 < a) (hw : 0 < w)
    (h : a + (w + 1) ≤ n + 1) (c₀ : HasPhysicalSquareCutBefore D.diagram a)
    (c₁ : HasPhysicalSquareCutBefore D.diagram (a + (w + 1)))
    (hCap : HasPhysicalSquareCutBefore D.diagram (w + 1)) (hVac : NoTailVacant D.diagram w)
    {U : Diagram} (hU : IsConnectedSkew U) (hspan : span U = w)
    (hword : ∀ k : ℕ, k ≤ w → Xw D.diagram ((a + k : ℕ) : ℤ) = Xw U k ∧
      Yw D.diagram ((a + k : ℕ) : ℤ) = Yw U k) :
    ∃ (α : Low) (h₀ : noTailLowerGauge D.diagram w α 0 = 1) (A : Band PhysicalCoframeField),
      Nonempty (ConnectedMarkedPole (profileBetaDiagram (cellProfile U).2)
        (noTailCapSeries (noTailLowerGauge D.diagram w α) h₀) α A) ∧
      A.map positiveRawEmbedding = D.Q.submatrix (strideWindow h) (strideWindow h) ∧
      noTailTopEval w (X - Polynomial.C α) = noTailPanelMonic (cellProfile U).2 := by
  let Q := (cellProfile U).2
  have hQ : Q.xi 0 = (w : ℤ) := by
    change (cellProfile U).2.xi 0 = _
    rw [← SkewRibbonPeriod.span_eq_xi_zero hU, hspan]
  let a₀ := livePhysicalLowerLetters w
  let rows := noTailPanelRows Q hQ
  let cols := noTailPanelCols Q hQ
  let B := (noTailProperLower Q hQ)⁻¹
  let α := liveSchurRoot a₀ rows cols B
  let J := (affineHeadRaw w a₀).submatrix rows cols
  let A₀ := J.map (markedCapRawEval w)
  let D₀ := profileBetaDiagram Q
  have hwD : SkewCoframeRigidity.Coframe.span D₀ = w := (native_profile_span hU).trans hspan
  obtain ⟨hr, hc, hrows, hcols⟩ := no_tail_connected_labels Q hQ
  have hAB : (Shields.toeplitzLower a₀ (w + 1)).submatrix
      (rows ∘ Sum.inl) (cols ∘ Sum.inl) * B = 1 :=
    Matrix.mul_nonsing_inv _ (no_tail_proper_lower_unit Q hQ hw)
  have hdet : IsUnit A₀.det := by
    change IsUnit (((markedCapRawEval w).mapMatrix J).det)
    rw [← RingHom.map_det, isUnit_iff_ne_zero]
    intro hzero
    have he : markedCapRawEval w (X - Polynomial.C α) = 0 :=
      (affine_head_det_map_eq_zero_iff (markedCapRawEval w) a₀ rows cols hr hc B hAB).mp hzero
    have hz := marked_cap_raw_eval_injective hw (he.trans (map_zero _).symm)
    have hi := congrArg (fun p : Low[X] => p.coeff 1) hz
    simp at hi
  have hInv : A₀⁻¹.map positiveRawEmbedding = (J.map (noTailTopEval w))⁻¹ := by
    have he : A₀.map positiveRawEmbedding = J.map (noTailTopEval w) := rfl
    have hu := congrArg positiveRawEmbedding.mapMatrix (Matrix.nonsing_inv_mul A₀ hdet)
    have hmul : (A₀⁻¹).map positiveRawEmbedding * A₀.map positiveRawEmbedding = 1 := by
      simpa only [map_mul, map_one, RingHom.mapMatrix_apply] using hu
    exact (Matrix.inv_eq_left_inv (he ▸ hmul)).symm
  obtain ⟨h₀, hG⟩ := ordinary_no_tail_gauge_lower D (by omega) hCap hVac α
  let c := noTailLowerGauge D.diagram w α
  let Γ := noTailCapSeriesLift c h₀
  let A := normalizedInverse (liveGauge w (markedCapRawEval w) Γ)
    (embeddedNegativeInverse rows cols A₀⁻¹)
  have hReg := ordinary_connected_pole_of_affine_anchor hw D₀
    (profileBetaDiagram_connected Q) Q.zeta_last hwD rows cols hr hc hrows hcols B hAB
    α rfl Γ (no_tail_cap_series_lift_constant c h₀)
  have hCert : Nonempty (ConnectedMarkedPole D₀ (noTailCapSeries c h₀) α A) := by
    dsimp only at hReg
    rw [no_tail_cap_series_lift_specialize α c h₀] at hReg
    exact hReg
  obtain ⟨hRaw, hχ⟩ := ordinary_no_tail_intrinsic_anchor Q hQ hw
  change embeddedNegativeInverse rows cols (J.map (noTailTopEval w))⁻¹ =
    noTailIntrinsicInverse Q hQ at hRaw
  change noTailTopEval w (X - Polynomial.C α) = noTailPanelMonic Q at hχ
  have hActual := ordinary_no_tail_actual_panel_inverse D hD ha h c₀ c₁ hU hspan hQ hword
  have he : (noTailTopEval w).comp Polynomial.C = noTailLowerEmbedding w := by
    ext x
    change positiveRawEmbedding (markedCapRawEval w (Polynomial.C x)) =
      positiveRawEmbedding ((algebraMap Low PhysicalCoframeField) x)
    exact congrArg positiveRawEmbedding (Polynomial.aeval_C (physicalCoframeLetters w) x)
  have hΓ := no_tail_live_gauge_of_constants w (noTailTopEval w) c h₀
  rw [he] at hΓ
  let P := (cellProfile D.diagram).2
  let g := wholeCreationCoefficients P D.top
  have hg : g 0 = 1 := embedded_creation_coefficient_zero (wholeProperRows P D.top)
    (wholeProperCols P D.top) (wholeProperInverse P) (whole_proper_cols_ne_zero P D.top)
  have he' : liveGauge w (noTailTopEval w) Γ = toeplitzGaugeUnit (w + 1) hg :=
    hΓ.trans hG.symm
  refine ⟨α, h₀, A, hCert, ?_, hχ⟩
  unfold A
  rw [no_tail_pole_map_norm, live_cap_embedded_map, hInv, hRaw]
  exact (congrArg (fun G : (Band CohField)ˣ => normalizedInverse G (noTailIntrinsicInverse Q hQ))
    he').trans hActual.symm

end Receipt

end SkewRestorationBash
