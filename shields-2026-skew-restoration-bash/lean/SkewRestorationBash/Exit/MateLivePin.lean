/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.LiveCapOnePinChartWords
import SkewRestorationBash.Exit.LiveCapCompose
import SkewRestorationBash.Exit.MateLiveWindow
import SkewRestorationBash.Exit.RowSetWords

/-!
# The mate's live window at a pin with one live head

The count-one cap flags of the mate, for the same `U` that carries the window words, feed
`mate_live_window_creation`: the live window of the mate in the frame of its own shape.
-/

open scoped Matrix

namespace SkewRestorationBash

open Polynomial SkewAreaInduction SkewGluing
open SkewCofactorIndependence (BetaDiagram)
open SkewCoframeRigidity.Coframe (CohField rowSet colSet)

theorem bounds_of_mem_insert_rowSet {m : ℕ} (U : BetaDiagram (m + 1)) {a : ℕ}
    (ha : a ∈ insert (SkewCoframeRigidity.Coframe.span U) (rowSet U)) :
    1 ≤ a ∧ a ≤ SkewCoframeRigidity.Coframe.span U := by
  have hX : (a : ℤ) ∈ Xpos U := (Xpos_mem_iff U a).mpr ha
  have hb := mem_Xpos_le U hX
  have hlab : (SkewCoframeRigidity.Coframe.span U : ℤ) = U.row 0 - U.col (Fin.last m) := by
    have hnn : 0 ≤ U.row 0 - U.col (Fin.last m) := by
      have := U.row_nonempty 0
      have := SkewCoframeRigidity.Coframe.col_last_le U 0
      omega
    unfold SkewCoframeRigidity.Coframe.span
    exact Int.toNat_of_nonneg (show 0 ≤ U.largestLabel from hnn)
  obtain ⟨i, -, hi⟩ := Finset.mem_image.mp hX
  have h1 := U.row_nonempty i
  have h2 := SkewCoframeRigidity.Coframe.col_last_le U i
  refine ⟨by omega, ?_⟩
  omega

theorem live_cap_flags_of_one_pin_compose_words {H : Diagram} {χ : Chart} {N : ℕ} {s₀ : ℤ}
    (hχ : χ.IsSourceMinimal (χ.ω.compose χ.D)) (hW : χ.ω.W.Nonempty) (hHH : χ.ω.case = .a)
    (hI : SkewRibbonPeriod.interior χ.D = ∅) (hH : IsConnectedSkew H)
    (hs : cellSchur (χ.ω.compose χ.D) = cellSchur H) (hp : 2 ≤ χ.ω.period) (hph : χ.ω.IsPhases s₀ 0)
    (hshort : s₀ < χ.ω.widthZ)
    (hNH : span H = N + 1) (hN : N + 1 = span χ.D * χ.ω.period.toNat + χ.ω.width)
    (α : markedCapLowerField χ.ω.width)
    {j : ℕ} (hj : 0 < j) (hjM : j < span χ.D)
    (hcapσ : ∀ σ : Bool, HasPhysicalSquareCutBefore (if σ then rotate H else H) (χ.ω.width + 1))
    (A : OneTailActualCap (χ.ω.compose χ.D) χ.ω.width) (B : OneTailActualCap (rotate (χ.ω.compose χ.D)) χ.ω.width)
    (hα' : noTailTopEval χ.ω.width (X - C α) = noTailPanelMonic (cellProfile (rotate χ.ω.W)).2)
    (hlivef : oneTailBand (oneTailOriginalRead H hH hNH false) χ.ω.period.toNat χ.ω.width j 0
      (Fin.last χ.ω.width) ≠ 0)
    (Qf Qt : Matrix (Fin (χ.ω.width + 1)) (Fin (χ.ω.width + 1)) PhysicalCoframeField)
    (hQf : Qf.map positiveRawEmbedding =
      oneTailBand (oneTailOriginalRead H hH hNH false) χ.ω.period.toNat χ.ω.width j)
    (Vf : Matrix (Fin (χ.ω.width + 1)) (Fin (χ.ω.width + 1)) (markedCapLowerField χ.ω.width))
    (hVf : Vf ≠ 0)
    (hclf : HasClearedLiveMatrix (markedCapRawEval χ.ω.width) α Qf Vf)
    (hZ : HasClearedLiveMatrix (markedCapRawEval χ.ω.width) α Qt 0)
    (hα : noTailTopEval χ.ω.width (X - C α) = noTailPanelMonic (cellProfile χ.ω.W).2)
    (S₀ : PowerSeries (markedCapLowerField χ.ω.width)) (hS : PowerSeries.constantCoeff S₀ = 1)
    (hS0 : ∀ i ≤ χ.ω.width, algebraMap (markedCapLowerField χ.ω.width) PhysicalCoframeField
      (PowerSeries.coeff i S₀) =
        (cellPhysicalCoframe χ.ω.W * cellPhysicalCoframe (rotate χ.ω.W)).coeff i)
    (hF : HasClearedLiveMatrix (markedCapRawEval χ.ω.width) α (Qf + Qt)
      (-coframeTensor χ.ω.width 1 S₀)) :
    ∃ (m : ℕ) (U : BetaDiagram (m + 1)) (hU : U.Connected),
      (∀ σ : Bool, ((OneTailActualCap.ofCut _ χ.ω.width (hcapσ σ)).cols.map Fin.valEmbedding =
          colSet (if σ then U.rotation else U)) ∧
        ∃ s ∈ insert χ.ω.width (rowSet (if σ then U.rotation else U)),
          s ∉ (OneTailActualCap.ofCut _ χ.ω.width (hcapσ σ)).rows.map Fin.valEmbedding ∧
          (OneTailActualCap.ofCut _ χ.ω.width (hcapσ σ)).rows.map Fin.valEmbedding =
            (insert χ.ω.width (rowSet (if σ then U.rotation else U))).erase s) ∧
      IsConnectedSkew (betaRealize U hU) ∧ span (betaRealize U hU) = χ.ω.width ∧
      cellSchur (betaRealize U hU) = cellSchur χ.ω.W ∧
      (∀ k : ℕ, k ≤ χ.ω.width →
        Xw H ((j * χ.ω.period.toNat + k : ℕ) : ℤ) = Xw (betaRealize U hU) (k : ℤ) ∧
        Yw H ((j * χ.ω.period.toNat + k : ℕ) : ℤ) = Yw (betaRealize U hU) (k : ℤ)) := by
  have hωL : χ.ω.IsLegalNonempty := ⟨hχ.1.2.2.2, hW⟩
  have hD := hχ.1.1
  have hWc := hωL.nonemptyMark.2.1
  obtain ⟨-, -, -, hFspan, -⟩ := ordinary_one_tail_original_grid hχ hW hI hH hs
  have hsize : span (χ.ω.compose χ.D) = N + 1 := hFspan.trans hN.symm
  obtain ⟨a, -, hI₀, hI₁, -, -⟩ := ordinary_one_tail_source_cap_flags hωL hHH hp hD hph hsize A B
  exact live_cap_flags_of_one_pin_chart_words hχ hW hHH hI hH hs hp hph hshort hNH hN α hj hjM hcapσ A B
    (OneTailClosedFlags.ofSpan χ.ω.W hWc rfl)
    (OneTailClosedFlags.ofSpan (rotate χ.ω.W) (isConnectedSkew_rotate hWc) span_rotate) a hI₀ hI₁ hα'
    hlivef Qf Qt hQf Vf hVf hclf hZ hα S₀ hS hS0 hF


theorem mate_live_pin_forward {H : Diagram} {χ : Chart} {N : ℕ} {s₀ : ℤ}
    (hχ : χ.IsSourceMinimal (χ.ω.compose χ.D)) (hW : χ.ω.W.Nonempty) (hHH : χ.ω.case = .a)
    (hI : SkewRibbonPeriod.interior χ.D = ∅) (hH : IsConnectedSkew H)
    (hs : cellSchur (χ.ω.compose χ.D) = cellSchur H) (hp : 2 ≤ χ.ω.period) (hph : χ.ω.IsPhases s₀ 0)
    (hshort : s₀ < χ.ω.widthZ)
    (hNH : span H = N + 1) (hN : N + 1 = span χ.D * χ.ω.period.toNat + χ.ω.width)
    (α : markedCapLowerField χ.ω.width)
    {j : ℕ} (hj : 0 < j) (hjM : j < span χ.D)
    (hcapσ : ∀ σ : Bool, HasPhysicalSquareCutBefore (if σ then rotate H else H) (χ.ω.width + 1))
    (A : OneTailActualCap (χ.ω.compose χ.D) χ.ω.width) (B : OneTailActualCap (rotate (χ.ω.compose χ.D)) χ.ω.width)
    (hα' : noTailTopEval χ.ω.width (X - C α) = noTailPanelMonic (cellProfile (rotate χ.ω.W)).2)
    (hlivef : oneTailBand (oneTailOriginalRead H hH hNH false) χ.ω.period.toNat χ.ω.width j 0
      (Fin.last χ.ω.width) ≠ 0)
    (Qf Qt : Matrix (Fin (χ.ω.width + 1)) (Fin (χ.ω.width + 1)) PhysicalCoframeField)
    (hQf : Qf.map positiveRawEmbedding =
      oneTailBand (oneTailOriginalRead H hH hNH false) χ.ω.period.toNat χ.ω.width j)
    (Vf : Matrix (Fin (χ.ω.width + 1)) (Fin (χ.ω.width + 1)) (markedCapLowerField χ.ω.width))
    (hVf : Vf ≠ 0)
    (hclf : HasClearedLiveMatrix (markedCapRawEval χ.ω.width) α Qf Vf)
    (hZ : HasClearedLiveMatrix (markedCapRawEval χ.ω.width) α Qt 0)
    (hα : noTailTopEval χ.ω.width (X - C α) = noTailPanelMonic (cellProfile χ.ω.W).2)
    (S₀ : PowerSeries (markedCapLowerField χ.ω.width)) (hS : PowerSeries.constantCoeff S₀ = 1)
    (hS0 : ∀ i ≤ χ.ω.width, algebraMap (markedCapLowerField χ.ω.width) PhysicalCoframeField
      (PowerSeries.coeff i S₀) =
        (cellPhysicalCoframe χ.ω.W * cellPhysicalCoframe (rotate χ.ω.W)).coeff i)
    (hF : HasClearedLiveMatrix (markedCapRawEval χ.ω.width) α (Qf + Qt)
      (-coframeTensor χ.ω.width 1 S₀)) :
    ∃ (m a : ℕ) (U : BetaDiagram (m + 1)) (hU : U.Connected),
      SkewCoframeRigidity.Coframe.span U = χ.ω.width ∧
      (∀ k : ℕ, k ≤ χ.ω.width →
        Xw H ((j * χ.ω.period.toNat + k : ℕ) : ℤ) = Xw (betaRealize U hU) (k : ℤ) ∧
        Yw H ((j * χ.ω.period.toNat + k : ℕ) : ℤ) = Yw (betaRealize U hU) (k : ℤ)) ∧
      let hTop : (cellProfile H).2.xi 0 = ((N + 1 : ℕ) : ℤ) :=
        (SkewRibbonPeriod.span_eq_xi_zero hH).symm.trans (by exact_mod_cast hNH)
      ∃ (hfit : j * χ.ω.period.toNat + (χ.ω.width + 1) ≤ N + 1)
        (hg : wholeCreationCoefficients (cellProfile H).2 hTop 0 = 1)
        (S : Finset (Fin (cellProfile H).1))
        (r c : ↥S ↪ Fin (χ.ω.width + 1)) (V : Matrix ↥S ↥S CohField) (t bot : ↥S),
        (r t).val = a ∧ (c bot).val = 0 ∧ V bot t ≠ 0 ∧
        (physicalRawMatrix (χ.ω.width + 1)).submatrix r c * V = 1 ∧
        V * (physicalRawMatrix (χ.ω.width + 1)).submatrix r c = 1 ∧
        (emptyRibbonPhysicalQ H hTop).submatrix (strideWindow hfit) (strideWindow hfit) =
          normalizedInverse (toeplitzGaugeUnit (χ.ω.width + 1) hg)
            (embeddedNegativeInverse r c V) ∧
        normalizedInverse (toeplitzGaugeUnit (χ.ω.width + 1) hg)
            (embeddedNegativeInverse (rowsWithout r t) (colsWithout c bot)
              (minorInverse V t bot)) -
          (emptyRibbonPhysicalQ H hTop).submatrix (strideWindow hfit) (strideWindow hfit) =
        Matrix.vecMulVec (Pi.single (0 : Fin (χ.ω.width + 1)) (1 : CohField))
          ((1 : CohField) • Matrix.vecMul (fun b => ∑ i, if r i = b then V bot i else 0)
            (Shields.toeplitzLower (fun n => wholeCreationCoefficients (cellProfile H).2 hTop n)
              (χ.ω.width + 1))) := by
  obtain ⟨hMn, hw0, hpw, hFspan, hHspan, sf, sfr, sh, shr⟩ :=
    ordinary_one_tail_original_grid hχ hW hI hH hs
  obtain ⟨m, U, hU, hfl, hconn, hspanR, hschur, hwords⟩ :=
    live_cap_flags_of_one_pin_compose_words hχ hW hHH hI hH hs hp hph hshort hNH hN α hj hjM hcapσ
      A B hα' hlivef Qf Qt hQf Vf hVf hclf hZ hα S₀ hS hS0 hF
  have hUs : SkewCoframeRigidity.Coframe.span U = χ.ω.width := by
    rw [← betaRealize_span U hU]; exact hspanR
  have hf := hfl false
  simp only [Bool.false_eq_true, ite_false] at hf
  obtain ⟨hcols, a, ha, hnot, hrows⟩ := hf
  have ha' : a ∈ insert (SkewCoframeRigidity.Coframe.span U) (rowSet U) := by
    rw [hUs]; exact ha
  obtain ⟨ha0, haw⟩ := bounds_of_mem_insert_rowSet U ha'
  rw [hUs] at haw
  have hp0 : 0 < χ.ω.period.toNat := by omega
  have hfit : j * χ.ω.period.toNat + (χ.ω.width + 1) ≤ N + 1 := by
    have hMul := Nat.mul_le_mul_right χ.ω.period.toNat (show j + 1 ≤ span χ.D by omega)
    rw [Nat.add_mul, one_mul] at hMul
    omega
  have hl : HasPhysicalSquareCutBefore H (j * χ.ω.period.toNat) := sh.1 j hj hjM.le
  have hr : HasPhysicalSquareCutBefore H (j * χ.ω.period.toNat + (χ.ω.width + 1)) := by
    have := sh.2 j hjM
    rwa [← Nat.add_assoc]
  have hcap0 : HasPhysicalSquareCutBefore H (χ.ω.width + 1) := hcapσ false
  have key := mate_live_window_creation (H := H) (N := N) (p := χ.ω.period.toNat)
    (w := χ.ω.width) (j := j) (a := a) (m := m) hH hNH hU hUs hj hp0 hfit hl hr hcap0 hwords
    (OneTailActualCap.ofCut H χ.ω.width hcap0) hrows hcols ha ha0 haw
  exact ⟨m, a, U, hU, hUs, hwords, hfit, key⟩

end SkewRestorationBash
