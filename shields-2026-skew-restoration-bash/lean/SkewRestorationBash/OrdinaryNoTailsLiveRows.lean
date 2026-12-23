/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.OrdinaryNoTailsInventory
import SkewRestorationBash.OrdinaryNoTailsAffineSupport

/-!
# A live window's affine decomposition and its true vacant regular ends

The regular coefficient is the actual inverse with the two extreme flags
removed, in the original cap gauge. The already polarized residue supplies
the whole pole, not only its highest entry.
-/

open scoped Matrix

namespace SkewRestorationBash

open Polynomial SkewGluing SkewAreaInduction
open SkewCoframeRigidity.Coframe (CohField)

variable {w : ℕ}
local notation "Low" => markedCapLowerField w
local notation "PS" => PowerSeries Low
local notation "Mat" K => Matrix (Fin (w + 1)) (Fin (w + 1)) K

private theorem no_tail_live_regular_extreme_labels {r : ℕ} (Q : Profile r)
    (hQ : Q.xi 0 = (w : ℤ)) :
    noTailPanelRows Q hQ (Sum.inr ()) = Fin.last w ∧ noTailPanelCols Q hQ (Sum.inr ()) = 0 := by
  constructor
  · change noTailFullRows Q hQ ((finSuccEquiv r).symm none) = _
    rw [finSuccEquiv_symm_none]
    apply Fin.ext
    change (Q.xi 0).toNat = w
    rw [hQ, Int.toNat_natCast]
  · change noTailFullCols Q hQ (finSuccEquivLast.symm none) = _
    rw [finSuccEquivLast_symm_none]
    apply Fin.ext
    change (Q.zeta (Fin.last r)).toNat = 0
    rw [Q.zeta_last]
    rfl

/-- The original affine parameter is exactly the selected monic. Once its
full residue is known, the proper regular part has both extreme flags
absent, with both actual lower Toeplitz factors retained. -/
theorem ordinary_no_tail_live_regular_window {N a : ℕ} (D : NoTailRead N)
    (hD : IsConnectedSkew D.diagram) (ha : 0 < a) (hw : 0 < w)
    (h : a + (w + 1) ≤ N + 1) (c₀ : HasPhysicalSquareCutBefore D.diagram a)
    (c₁ : HasPhysicalSquareCutBefore D.diagram (a + (w + 1)))
    (hCap : HasPhysicalSquareCutBefore D.diagram (w + 1)) (hVac : NoTailVacant D.diagram w)
    {U : Diagram} (hU : IsConnectedSkew U) (hspan : span U = w)
    (hword : ∀ k : ℕ, k ≤ w → Xw D.diagram ((a + k : ℕ) : ℤ) = Xw U k ∧
      Yw D.diagram ((a + k : ℕ) : ℤ) = Yw U k)
    (α : Low) (hα : noTailTopEval w (X - C α) = noTailPanelMonic (cellProfile U).2)
    (S : PS) (hRes : HasClearedLiveMatrix (noTailTopEval w) α
      (D.Q.submatrix (strideWindow h) (strideWindow h)) (-coframeTensor w 1 S)) :
    ∃ B : Mat Low,
      D.Q.submatrix (strideWindow h) (strideWindow h) = B.map (noTailLowerEmbedding w) -
        (noTailTopEval w (X - C α))⁻¹ • (coframeTensor w 1 S).map (noTailLowerEmbedding w) ∧
      (∀ q, B 0 q = 0) ∧ ∀ i, B i (Fin.last w) = 0 := by
  let Q := (cellProfile U).2
  have hQ : Q.xi 0 = (w : ℤ) := by
    change (cellProfile U).2.xi 0 = _
    rw [← SkewRibbonPeriod.span_eq_xi_zero hU, hspan]
  let a₀ := livePhysicalLowerLetters w
  let rows := noTailPanelRows Q hQ
  let cols := noTailPanelCols Q hQ
  let B := (noTailProperLower Q hQ)⁻¹
  let e := noTailTopEval w
  let J := (affineHeadRaw w a₀).submatrix rows cols
  let β := liveSchurRoot a₀ rows cols B
  have he : Function.Injective e :=
    positiveRawEmbedding.injective.comp (marked_cap_raw_eval_injective hw)
  obtain ⟨hRaw, hχ⟩ := ordinary_no_tail_intrinsic_anchor Q hQ hw
  change embeddedNegativeInverse rows cols (J.map e)⁻¹ = noTailIntrinsicInverse Q hQ at hRaw
  change e (X - C β) = noTailPanelMonic Q at hχ
  have hb : (Shields.toeplitzLower a₀ (w + 1)).submatrix
      (rows ∘ Sum.inl) (cols ∘ Sum.inl) * B = 1 :=
    Matrix.mul_nonsing_inv _ (no_tail_proper_lower_unit Q hQ hw)
  obtain ⟨hr, hc⟩ := no_tail_live_regular_extreme_labels Q hQ
  obtain ⟨hg, hGauge⟩ := ordinary_no_tail_gauge_lower D (by omega) hCap hVac α
  let c := noTailLowerGauge D.diagram w α
  let G := toeplitzGaugeUnit (w + 1) hg
  let P := noTailBorderParts a₀ rows cols B G
  have hConstant : e.comp Polynomial.C = noTailLowerEmbedding w := by
    ext x
    change positiveRawEmbedding (markedCapRawEval w (Polynomial.C x)) =
      positiveRawEmbedding ((algebraMap Low PhysicalCoframeField) x)
    exact congrArg positiveRawEmbedding (Polynomial.aeval_C (physicalCoframeLetters w) x)
  have hAff := ordinary_no_tail_affine_border e he a₀ rows cols hr hc B G hb
  dsimp only at hAff hGauge
  rw [hConstant, hRaw, hχ, ← hα] at hAff
  have hUpper := ordinary_no_tail_actual_panel_inverse D hD ha h c₀ c₁ hU hspan hQ hword
  let R := (cellProfile D.diagram).2
  let g := wholeCreationCoefficients R D.top
  have h₀ : g 0 = 1 := embedded_creation_coefficient_zero (wholeProperRows R D.top)
    (wholeProperCols R D.top) (wholeProperInverse R) (whole_proper_cols_ne_zero R D.top)
  have hG : toeplitzGaugeUnit (w + 1) h₀ =
      Units.map (noTailLowerEmbedding w).mapMatrix.toMonoidHom G := hGauge
  have hs := hUpper.trans ((congrArg (fun U : (Mat CohField)ˣ =>
    normalizedInverse U (noTailIntrinsicInverse Q hQ)) hG).trans hAff)
  have hs' : D.Q.submatrix (strideWindow h) (strideWindow h) = P.1.map (e.comp C) -
      (e (X - C α))⁻¹ • P.2.map (e.comp C) := by
    rw [hConstant]
    exact hs
  have hReturned := (ordinary_no_tail_lift_exact_residue e he α _ P.1 P.2 _ hs' hRes).1
  rw [neg_neg] at hReturned
  rw [hReturned] at hs
  have hEnds := ordinary_no_tail_regular_ends a₀ c hg rows cols B hr hc
  exact ⟨P.1, hs, hEnds.1, hEnds.2.1⟩

/-- The active original moving scalar is exactly the first row of the
returned common pole. There is no contribution from the proper deletion. -/
theorem ordinary_no_tail_live_regular_first_row (α : Low) (S : PS)
    (A : Mat CohField) (B : Mat Low)
    (hA : A = B.map (noTailLowerEmbedding w) - (noTailTopEval w (X - C α))⁻¹ •
      (coframeTensor w 1 S).map (noTailLowerEmbedding w))
    (h0 : ∀ q, B 0 q = 0) (q : Fin (w + 1)) :
    A 0 q = -(noTailTopEval w (X - C α))⁻¹ *
      noTailLowerEmbedding w (PowerSeries.coeff q.rev.val S) := by
  rw [hA]
  simp only [Matrix.sub_apply, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, h0, map_zero,
    zero_sub, coframeTensor, Matrix.vecMulVec_apply, coframeRow, coframeColumn, Fin.val_zero,
    PowerSeries.coeff_zero_eq_constantCoeff_apply, map_one, one_mul, neg_mul]

end SkewRestorationBash
