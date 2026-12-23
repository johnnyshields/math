/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.TerminalOriginalSpectrum

/-!
# The original affine cap observation yields the actual terminal spectrum

In one directed reading, the three complete product rows and the actual
local cap match give divisibility by the genuine affine anchor equation.
The resulting kernel comparison is on the complete actual weak matrices,
so the conclusion concerns literal flag sets, not surrogate local boards.
-/

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction SkewCornerDescent.Matrix MvPolynomial
open scoped Matrix

noncomputable section

private abbrev ConsumerK (q w : ℕ) (hq : 0 < q) :=
  TerminalCoefficientField (terminalRawWindow q w hq)

private abbrev consumerBeta (D : Diagram) := profileBetaDiagram (cellProfile D).2

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid in
/-- The complete actual terminal spectrum in either directed reading of the
original cap packet. The input product rows are the three complete measured
rows, supplied by `terminal_cell_product_affine_form` in their native initial
factors. Either actual cap order is retained, with its own affine constant. -/
theorem terminal_actual_spectrum_of_original_mapped_rows
    {Y D : CornerGluing.Diagram} {hY : CornerGluing.IsConnectedSkew Y}
    (c : SelectedCoordinate Y hY) (hD : CornerGluing.IsConnectedSkew D)
    (hPrime : CornerGluing.cellSchur D hD.1 = CornerGluing.cellSchur Y hY.1)
    {E : Diagram} {q w : ℕ} (hq : 0 < q) (hwq : w < q)
    (ht : (c.top : ℕ) = q + w) (hDspan : q + w = span D)
    (hl : HasPhysicalSquareCutBefore D q) (hu : HasPhysicalSquareCutBefore D (q + w + 1))
    (hlE : HasPhysicalSquareCutBefore E q) (huE : HasPhysicalSquareCutBefore E (q + w + 1))
    (G U : (Matrix (Fin (w + 1)) (Fin (w + 1)) (ConsumerK q w hq))ˣ)
    (T' N N' : Matrix (Fin (w + 1)) (Fin (w + 1)) (ConsumerK q w hq))
    (u u' r' a₀ a₁ a₂ : Fin (w + 1) → ConsumerK q w hq)
    (M L R : Polynomial c.RegularRing)
    (m l r₀ : Fin (w + 1) → MvPolynomial (Fin (w + 1)) (ConsumerK q w hq))
    (hMaps : ∀ i : Fin (w + 1),
      c.regularEmbedding (M.coeff (q + i.val)) =
        terminalOriginalEval (terminalRawWindow q w hq) (m i) ∧
      c.regularEmbedding (L.coeff (q + i.val)) =
        terminalOriginalEval (terminalRawWindow q w hq) (l i) ∧
      c.regularEmbedding (R.coeff (q + i.val)) =
        terminalOriginalEval (terminalRawWindow q w hq) (r₀ i))
    (hMatch :
      let f := algebraMap CornerGluing.Lambda c.RegularRing (CornerGluing.cellSchur Y hY.1)
      (∀ i : Fin (w + 1), f ∣ M.coeff (q + i.val) - L.coeff (q + i.val)) ∨
        (∀ i : Fin (w + 1), f ∣ M.coeff (q + i.val) - R.coeff (q + i.val))) :
    let K := ConsumerK q w hq
    let g := (↑G : Matrix (Fin (w + 1)) (Fin (w + 1)) K)
    let z := (↑U : Matrix (Fin (w + 1)) (Fin (w + 1)) K)
    let H := terminalWindowRawMatrix q w hq
    let T := terminalCellInverse D q w hq hl hu
    let A := terminalCellInverse E q w hq hlE huE
    let r := terminalResidual H T (Fin.last w)
    let I := Finset.univ.map (terminalActualRows (consumerBeta D) q w hl hu)
    let C₀ := Finset.univ.map (terminalActualCols (consumerBeta D) q w hl hu)
    let J := Finset.univ.map (terminalActualRows (consumerBeta E) q w hlE huE)
    let C₁ := Finset.univ.map (terminalActualCols (consumerBeta E) q w hlE huE)
    g = terminalCellToeplitz D q w hq →
    N = T + Matrix.vecMulVec u r → N' = T' + Matrix.vecMulVec u' r' → r' ᵥ* z = r ᵥ* g →
    (∀ i, m i = C (a₀ i) + terminalLinearForm ((z * A * g + g * T' * z).row i)) →
    (∀ i, l i = C (a₁ i) + terminalLinearForm ((z * N * g + g * T' * z).row i)) →
    (∀ i, r₀ i = C (a₂ i) + terminalLinearForm ((g * N' * z + z * T * g).row i)) →
    A = T + Matrix.vecMulVec (A.col (Fin.last w)) r ∧
      ((J = I ∧ C₁ = C₀) ∨
        (∃ i ∈ I, J = insert (Fin.last w) (I.erase i) ∧ C₁ = C₀) ∨
        ∃ j ∉ C₀, J = insert (Fin.last w) I ∧ C₁ = insert j C₀) := by
  intro K g z H T A r I C₀ J C₁ hG hN hN' hRow hM hL hR
  let b := terminalIncomingBase q w (terminalRawBase q w hq)
    (terminalActualPreceding (consumerBeta D) q w hq)
  let a := r ⬝ᵥ b
  let f := C a + terminalLinearForm (r ᵥ* g)
  obtain ⟨d⟩ := exists_selectedCoordinate hD
  have hd : (d.top : ℕ) = q + w := d.span_eq.trans hDspan.symm
  have hTop : d.top = c.top := PNat.coe_injective (hd.trans ht.symm)
  have hCoeff : d.coefficient = c.coefficient := by
    rw [← d.selected_prime_top_partial, ← c.selected_prime_top_partial, hTop, hPrime]
  have hNormal := terminal_cell_anchor_affine_normal d hq hwq hd hl hu
  rw [hPrime, hCoeff] at hNormal
  have hf : terminalCellAnchorAffine D q w hq hl hu = f := by
    change terminalAffineForm (terminalCellToeplitz D q w hq) b r = f
    rw [terminal_affine_form_normal_form, ← hG]
  rw [hf] at hNormal
  have hTop' : c.top = terminalRawWindow q w hq (Fin.last w) := by
    apply PNat.coe_injective
    rw [ht, terminalRawWindow_last]
  have hDg : SkewGluing.IsConnectedSkew D := hD
  have hSpan : SkewCoframeRigidity.Coframe.span (consumerBeta D) = q + w := by
    rw [profileBetaDiagram_span, hDspan]
    obtain ⟨v, hv⟩ := hDg.exists_translate_cells
    exact ((congrArg span hv).trans (span_translate v)).symm
  have hMonic : (r ᵥ* g) (Fin.last w) = 1 := by
    rw [hG]
    exact (terminal_actual_anchor_affine_form (consumerBeta D) q w hq hl hu
      (profileBetaDiagram_connected (cellProfile D).2) hwq hSpan).2
  have hRows := terminal_matched_cap_difference_rows g z A T T' N N' m l r₀
    a₀ a₁ a₂ hM hL hR
  let d₀ := fun i => a₀ i - a₁ i
  let d₁ := fun i => a₀ i - a₂ i
  have hPacket :
      (∀ i, f ∣ C (d₀ i) + terminalLinearForm ((z * (A - N) * g).row i)) ∨
      (∀ i, f ∣ C (d₁ i) +
        terminalLinearForm ((z * A * g + g * T' * z - g * N' * z - z * T * g).row i)) := by
    rcases hMatch with hO | hC
    · left
      intro i
      have he : c.regularEmbedding (M.coeff (q + i.val) - L.coeff (q + i.val)) =
          terminalOriginalEval (terminalRawWindow q w hq)
            (C (d₀ i) + terminalLinearForm ((z * (A - N) * g).row i)) := by
        rw [map_sub, (hMaps i).1, (hMaps i).2.1, ← map_sub]
        exact congrArg (terminalOriginalEval (terminalRawWindow q w hq)) (hRows.1 i)
      exact terminal_affine_dvd_of_original_congruence (terminalRawWindow q w hq) c (Fin.last w)
        hTop' a (d₀ i) (r ᵥ* g) ((z * (A - N) * g).row i)
        hMonic hNormal _ _ he (hO i)
    · right
      intro i
      let s := (z * A * g + g * T' * z - g * N' * z - z * T * g).row i
      have he : c.regularEmbedding (M.coeff (q + i.val) - R.coeff (q + i.val)) =
          terminalOriginalEval (terminalRawWindow q w hq) (C (d₁ i) + terminalLinearForm s) := by
        rw [map_sub, (hMaps i).1, (hMaps i).2.2, ← map_sub]
        exact congrArg (terminalOriginalEval (terminalRawWindow q w hq)) (hRows.2 i)
      exact terminal_affine_dvd_of_original_congruence (terminalRawWindow q w hq) c (Fin.last w)
        hTop' a (d₁ i) (r ᵥ* g) s
        hMonic hNormal _ _ he (hC i)
  have hK := terminal_actual_measured_kernel_of_cap_order hD hq hwq hDspan hl hu hlE huE
    G U T' N N' u u' r' d₀ d₁ a hG hN hN' hRow hPacket
  exact terminal_actual_spectrum_of_measured_kernel hD hq hwq hDspan hl hu hlE huE hK

/-- Exactly the lower (`false`) or upper (`true`) selected product of one
actual two-direction cut packet. -/
def terminalCutProduct {F T : Diagram} {q w : ℕ} (cuts : TerminalCapCuts F T q w)
    (hq : 0 < q) (side : Bool) : Polynomial (MvPolynomial (Fin (w + 1)) (ConsumerK q w hq)) :=
  if side then cuts.upper hq else cuts.lower hq

set_option maxHeartbeats 450000 in
-- Both typed read projections convert the four local lifts at a dependent coefficient index.
/-- Read the actual original packet in selected variables in both
directions. The same cap order is used for both rows; they are not matched
by two independent deductions. -/
theorem terminal_original_packet_measured_pair {Y : CornerGluing.Diagram}
    {hY : CornerGluing.IsConnectedSkew Y} (c : SelectedCoordinate Y hY)
    {F H A B : Diagram} {q w : ℕ} (hq : 0 < q) (hwq : w < q)
    (ht : (c.top : ℕ) = q + w)
    (mCut : TerminalCapCuts H B q w) (sCut : TerminalCapCuts F A q w)
    (h : TerminalOriginalLiftPacket c F H A B) :
    let f := algebraMap CornerGluing.Lambda c.RegularRing (CornerGluing.cellSchur Y hY.1)
    let φ := terminalOriginalEval (terminalRawWindow q w hq)
    ∃ M S : Bool → Polynomial c.RegularRing,
      (∀ side (i : Fin (w + 1)),
        c.regularEmbedding ((M side).coeff (q + i.val)) =
          φ ((terminalCutProduct mCut hq side).coeff (q + i.val)) ∧
        c.regularEmbedding ((S side).coeff (q + i.val)) =
          φ ((terminalCutProduct sCut hq side).coeff (q + i.val))) ∧
      ((∀ side (i : Fin (w + 1)), f ∣
          (M side).coeff (q + i.val) - (S side).coeff (q + i.val)) ∨
       (∀ side (i : Fin (w + 1)), f ∣
          (M side).coeff (q + i.val) - (S (!side)).coeff (q + i.val))) := by
  intro f φ
  obtain ⟨ML, MU, SL, SU, hRead, hMatch⟩ := h
  let M : Bool → Polynomial c.RegularRing := fun side => if side then MU else ML
  let S : Bool → Polynomial c.RegularRing := fun side => if side then SU else SL
  have hBound (i : Fin (w + 1)) : q + i.val ≤ q + w := by have := i.isLt; omega
  have hTop (i : Fin (w + 1)) : q + i.val ≤ (c.top : ℕ) := by rw [ht]; exact hBound i
  refine ⟨M, S, ?_, ?_⟩
  · intro side i
    obtain ⟨hML, hMU, hSL, hSU⟩ := hRead _ (hTop i)
    have hM : c.regularEmbedding (ML.coeff (q + i.val)) =
          φ ((mCut.lower hq).coeff (q + i.val)) ∧
        c.regularEmbedding (MU.coeff (q + i.val)) = φ ((mCut.upper hq).coeff (q + i.val)) :=
      terminal_original_polynomial_cap_lifts mCut hq c.regularEmbedding hwq
        ML MU (hBound i) hML hMU
    have hS : c.regularEmbedding (SL.coeff (q + i.val)) =
          φ ((sCut.lower hq).coeff (q + i.val)) ∧
        c.regularEmbedding (SU.coeff (q + i.val)) = φ ((sCut.upper hq).coeff (q + i.val)) :=
      terminal_original_polynomial_cap_lifts sCut hq c.regularEmbedding hwq
        SL SU (hBound i) hSL hSU
    cases side
    · simpa only [M, S, terminalCutProduct, Bool.false_eq_true, ite_false] using
        And.intro hM.1 hS.1
    · simpa only [M, S, terminalCutProduct, ↓reduceIte] using And.intro hM.2 hS.2
  · rcases hMatch with ho | hc
    · left
      intro side i
      cases side
      · exact ho.1 _ (hTop i)
      · exact ho.2 _ (hTop i)
    · right
      intro side i
      cases side
      · exact hc.1 _ (hTop i)
      · exact hc.2 _ (hTop i)

set_option maxHeartbeats 450000 in
-- The lower and upper product rows specialize the two concrete clipped coframes.
attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid in
/-- The actual lower and upper selected products in their common initial
native factors. Every embedded inverse below comes from a complete actual
cut board; the two preceding forests are not compared beyond width `w`. -/
theorem terminal_both_actual_cap_affine_rows {F T : Diagram} {q w : ℕ}
    (hq : 0 < q) (hwq : w < q) (cuts : TerminalCapCuts F T q w)
    (G U : Matrix (Fin (w + 1)) (Fin (w + 1)) (ConsumerK q w hq))
    (hGF : terminalCellToeplitz F q w hq = G)
    (hGT : terminalCellToeplitz T q w hq = G)
    (hUF : terminalCellToeplitz (rotate F) q w hq = U)
    (hUT : terminalCellToeplitz (rotate T) q w hq = U) :
    let P := terminalCellInverse F q w hq cuts.whole.1 cuts.whole.2
    let P' := terminalCellInverse (rotate F) q w hq cuts.wholeTurn.1 cuts.wholeTurn.2
    let Q := terminalCellInverse T q w hq cuts.core.1 cuts.core.2
    let Q' := terminalCellInverse (rotate T) q w hq cuts.coreTurn.1 cuts.coreTurn.2
    ∃ d d' : Fin (w + 1) → ConsumerK q w hq,
      (∀ i : Fin (w + 1), (terminalCutProduct cuts hq false).coeff (q + i.val) =
        C (d i) + terminalLinearForm ((U * P * G + G * Q' * U).row i)) ∧
      (∀ i : Fin (w + 1), (terminalCutProduct cuts hq true).coeff (q + i.val) =
        C (d' i) + terminalLinearForm ((G * P' * U + U * Q * G).row i)) := by
  intro P P' Q Q'
  have hlo (i : Fin (w + 1)) : ∃ d : ConsumerK q w hq,
      (terminalCutProduct cuts hq false).coeff (q + i.val) =
        C d + terminalLinearForm ((U * P * G + G * Q' * U).row i) := by
    obtain ⟨d, hd⟩ := terminal_cell_product_affine_form hq cuts.coreTurn.1 cuts.coreTurn.2
      cuts.whole.1 cuts.whole.2 hwq i
    rw [hGF, hUT] at hd
    refine ⟨d, ?_⟩
    simp only [terminalCutProduct, Bool.false_eq_true, ite_false, TerminalCapCuts.lower]
    rw [add_comm (U * P * G) (G * Q' * U)]
    exact hd
  have hup (i : Fin (w + 1)) : ∃ d : ConsumerK q w hq,
      (terminalCutProduct cuts hq true).coeff (q + i.val) =
        C d + terminalLinearForm ((G * P' * U + U * Q * G).row i) := by
    obtain ⟨d, hd⟩ := terminal_cell_product_affine_form hq cuts.wholeTurn.1 cuts.wholeTurn.2
      cuts.core.1 cuts.core.2 hwq i
    rw [hGT, hUF] at hd
    refine ⟨d, ?_⟩
    simpa only [terminalCutProduct, ↓reduceIte, TerminalCapCuts.upper] using hd
  choose d hd using hlo
  choose d' hd' using hup
  exact ⟨d, d', hd, hd'⟩

end

end SkewRestorationBash
