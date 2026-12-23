/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.BothLiveMate
import SkewRestorationBash.Exit.RibbonOrdinaryTwoTailSector
import SkewRestorationBash.Exit.RibbonOrdinaryTwoTailSourceBits
import SkewRestorationBash.Exit.RibbonOrdinaryTwoTailCalibration
import SkewRestorationBash.Exit.RibbonOrdinaryTwoTailReferenceProducts
import SkewRestorationBash.Exit.TwoTailBothLiveSource
import SkewRestorationBash.Exit.TwoTailLiveCapPinChartWords

/-!
TODO-COPIED: mechanical TwoTail copy of `Exit/BothLiveMate.lean` in the nonspanning-zero two-tail sector
(phases `(s,t)` with `s < w`, `0 < t`, bundled as `TwoTailSector`); declarations are renamed with a
`tt_` prefix.
-/

/-!
# The mate at a pin that is live in both readings of the source

The corners of the mate's two readings at the pin are those of the source, so both are at the
selected pole; each reading carries an occupied tensor.  With the source's cleared identities of
`tt_source_both_live_data` and the pair sum of the bands, `tt_live_cap_flags_of_pin_chart_words` returns
the cap flags and the words of both readings.
-/

open scoped Matrix Polynomial

namespace SkewRestorationBash

open Polynomial SkewGluing SkewAreaInduction
open SkewCofactorIndependence (BetaDiagram)
open SkewCoframeRigidity.Coframe (CohField rowSet colSet)

/-- **The cap flags and words of the mate at a pin live in both readings of the source.** -/
theorem tt_mate_both_live_flags {H : Diagram} {χ : Chart} {N : ℕ} {s₀ t : ℤ}
    (hχ : χ.IsSourceMinimal (χ.ω.compose χ.D)) (hW : χ.ω.W.Nonempty) (hHH : χ.ω.case = .a)
    (hI : SkewRibbonPeriod.interior χ.D = ∅) (hH : IsConnectedSkew H)
    (hs : cellSchur (χ.ω.compose χ.D) = cellSchur H) (hph : χ.ω.IsPhases s₀ t) (hTT : TwoTailSector χ.ω s₀ t)
    (hshort : s₀ < χ.ω.widthZ)
    (hNF : span (χ.ω.compose χ.D) = N + 1) (hNH : span H = N + 1)
    (α : markedCapLowerField χ.ω.width)
    (hα : noTailTopEval χ.ω.width (X - C α) = noTailPanelMonic (cellProfile χ.ω.W).2)
    {j : ℕ} (hj : 0 < j) (hjM : j < span χ.D)
    (hlf : ordinarySourceLiveBit χ.D j = true)
    (hlt : ordinarySourceLiveBit (rotate χ.D) j = true)
    (hd₀ : HasPhysicalSquareCutBefore H (χ.ω.width + 1))
    (hd₁ : HasPhysicalSquareCutBefore (rotate H) (χ.ω.width + 1)) :
    ∃ (m₀ m₁ : ℕ) (U₀ : BetaDiagram (m₀ + 1)) (U₁ : BetaDiagram (m₁ + 1)),
      m₁ = m₀ ∧
      (((OneTailActualCap.ofCut H χ.ω.width hd₀).cols.map Fin.valEmbedding = colSet U₀ ∧
        ∃ s ∈ insert χ.ω.width (rowSet U₀),
          s ∉ (OneTailActualCap.ofCut H χ.ω.width hd₀).rows.map Fin.valEmbedding ∧
          (OneTailActualCap.ofCut H χ.ω.width hd₀).rows.map Fin.valEmbedding =
            (insert χ.ω.width (rowSet U₀)).erase s) ∧
      ((OneTailActualCap.ofCut (rotate H) χ.ω.width hd₁).cols.map Fin.valEmbedding = colSet U₁ ∧
        ∃ s ∈ insert χ.ω.width (rowSet U₁),
          s ∉ (OneTailActualCap.ofCut (rotate H) χ.ω.width hd₁).rows.map Fin.valEmbedding ∧
          (OneTailActualCap.ofCut (rotate H) χ.ω.width hd₁).rows.map Fin.valEmbedding =
            (insert χ.ω.width (rowSet U₁)).erase s)) ∧
      (∃ (hU₀ : U₀.Connected) (hU₁ : U₁.Connected),
        IsConnectedSkew (betaRealize U₀ hU₀) ∧ IsConnectedSkew (betaRealize U₁ hU₁) ∧
        span (betaRealize U₀ hU₀) = χ.ω.width ∧ span (betaRealize U₁ hU₁) = χ.ω.width ∧
        cellSchur (betaRealize U₀ hU₀) = cellSchur χ.ω.W ∧
        cellSchur (betaRealize U₁ hU₁) = cellSchur χ.ω.W ∧
        (∀ k : ℕ, k ≤ χ.ω.width → Xw H ((j * χ.ω.period.toNat + k : ℕ) : ℤ) = Xw (betaRealize U₀ hU₀) (k : ℤ) ∧
          Yw H ((j * χ.ω.period.toNat + k : ℕ) : ℤ) = Yw (betaRealize U₀ hU₀) (k : ℤ)) ∧
        (∀ k : ℕ, k ≤ χ.ω.width → Xw (rotate H) ((j * χ.ω.period.toNat + k : ℕ) : ℤ) = Xw (betaRealize U₁ hU₁) (k : ℤ) ∧
          Yw (rotate H) ((j * χ.ω.period.toNat + k : ℕ) : ℤ) = Yw (betaRealize U₁ hU₁) (k : ℤ))) ∧
      ∃ (hU₀ : U₀.Connected) (hU₁ : U₁.Connected),
        cellProfile (betaRealize U₁ hU₁) = cellProfile (betaRealize U₀.rotation hU₀.rotation) := by
  classical
  have hω : χ.ω.IsLegalNonempty := ⟨hχ.1.2.2.2, hW⟩
  have hp : 2 ≤ χ.ω.period := by
    rw [← hω.1.period_toNat_cast]
    exact_mod_cast hχ.1.two_le_period
  have hD : IsConnectedSkew χ.D := hχ.1.1
  have hF : IsConnectedSkew (χ.ω.compose χ.D) := isConnectedSkew_of_isSourceMinimal hχ
  have hWc : IsConnectedSkew χ.ω.W := hω.nonemptyMark.2.1
  have hWr : IsConnectedSkew (rotate χ.ω.W) := isConnectedSkew_rotate hWc
  obtain ⟨hM, hw, hpw, hSF, hSH, cF, cFr, cH, cHr⟩ := ordinary_one_tail_original_grid hχ hW hI hH hs
  have hN : N + 1 = span χ.D * χ.ω.period.toNat + χ.ω.width := by rw [← hNF]; exact hSF
  have hMpos : 0 < span χ.D := by omega
  have hJ : j * χ.ω.period.toNat + (χ.ω.width + 1) ≤ N + 1 := by
    have hMul := Nat.mul_le_mul_right χ.ω.period.toNat (show j + 1 ≤ span χ.D by omega)
    rw [Nat.add_mul, one_mul] at hMul
    omega
  obtain ⟨S₀, F₀, F₁, hS, hS0, hF0, hF1, hcl0, hcl1, hcorF, hcorT⟩ :=
    tt_source_both_live_data hχ hW hHH hI hph hTT hNF α hα hj hjM hlf hlt
  -- the mate's corners
  have hi := ordinary_one_tail_original_top_inventory hF hH hs hNF hNH hN hw hpw cF cFr cH cHr hj hjM
  have hcorH : ∀ τ, oneTailBand (oneTailOriginalRead H hH hNH τ) χ.ω.period.toNat χ.ω.width j 0
      (Fin.last χ.ω.width) = -(noTailTopEval χ.ω.width (X - C α))⁻¹ := by
    intro τ
    change (_ = _ ∧ _ = _) ∨ (_ = _ ∧ _ = _) at hi
    rcases hi with ⟨h0, h1⟩ | ⟨h0, h1⟩
    · cases τ
      · exact h0.trans hcorF
      · exact h1.trans hcorT
    · cases τ
      · exact h0.trans hcorT
      · exact h1.trans hcorF
  -- the mate's occupied tensors
  have cutsH : ∀ τ, OrdinaryRibbonGridCuts (oneTailOriginalRead H hH hNH τ).diagram
      (span χ.D) χ.ω.period.toNat χ.ω.width := by
    intro τ; cases τ
    · exact cH
    · exact cHr
  let AH : ∀ τ, OneTailActualCap (oneTailOriginalRead H hH hNH τ).diagram χ.ω.width := fun τ => by
    cases τ
    · exact OneTailActualCap.ofCut H χ.ω.width hd₀
    · exact OneTailActualCap.ofCut (rotate H) χ.ω.width hd₁
  obtain ⟨Qf, rf, lf, hQf, hclf, hcolf, hrowf⟩ := both_live_occupied_tensors
    (oneTailOriginalRead H hH hNH) hN hw hpw cutsH hj hjM hJ AH α hcorH false
  obtain ⟨Qt, rt, lt, hQt, hclt, hcolt, hrowt⟩ := both_live_occupied_tensors
    (oneTailOriginalRead H hH hNH) hN hw hpw cutsH hj hjM hJ AH α hcorH true
  -- the pair sum
  have hpair := ordinary_one_tail_original_band_pair hF hH hs hNF hNH hN hpw (j := j) hjM
  have hsumQ : Qf + Qt = F₀ + F₁ := by
    apply Matrix.ext
    intro u v
    apply positiveRawEmbedding.injective
    have e := congrFun (congrFun hpair u) v
    simp only [Matrix.add_apply] at e
    have e1 := congrFun (congrFun hQf u) v
    have e2 := congrFun (congrFun hQt u) v
    have e3 := congrFun (congrFun hF0 u) v
    have e4 := congrFun (congrFun hF1 u) v
    simp only [Matrix.map_apply] at e1 e2 e3 e4
    simp only [Matrix.add_apply, map_add]
    rw [e1, e2, e3, e4]
    exact e
  have hFsum : HasClearedLiveMatrix (markedCapRawEval χ.ω.width) α (Qf + Qt)
      (-(coframeTensor χ.ω.width 1 S₀ + coframeTensor χ.ω.width 1 S₀)) := by
    rw [hsumQ, neg_add]
    exact cleared_live_matrix_add _ α hcl0 hcl1
  obtain ⟨a, b₀, -, -, h₀, h₁, -, -⟩ := two_tail_source_cap_flags hω hHH hp hD hph hTT.2.1 hNF
    (OneTailActualCap.ofCut (χ.ω.compose χ.D) χ.ω.width
      (by simpa only [Nat.zero_mul, Nat.zero_add] using cF.2 0 hMpos))
    (OneTailActualCap.ofCut (rotate (χ.ω.compose χ.D)) χ.ω.width
      (by simpa only [Nat.zero_mul, Nat.zero_add] using cFr.2 0 hMpos))
  have hα' : noTailTopEval χ.ω.width (X - C α) = noTailPanelMonic (cellProfile (rotate χ.ω.W)).2 :=
    hα.trans (ordinary_one_tail_monic_of_whole hWc hWr (cellSchur_rotate χ.ω.W).symm)
  exact tt_live_cap_flags_of_pin_chart_words hχ hW hHH hI hH hs hp hph hTT hshort hNH hN α hj hjM hd₀ hd₁
    (OneTailActualCap.ofCut (χ.ω.compose χ.D) χ.ω.width
      (by simpa only [Nat.zero_mul, Nat.zero_add] using cF.2 0 hMpos))
    (OneTailActualCap.ofCut (rotate (χ.ω.compose χ.D)) χ.ω.width
      (by simpa only [Nat.zero_mul, Nat.zero_add] using cFr.2 0 hMpos))
    (OneTailClosedFlags.ofSpan χ.ω.W hWc rfl)
    (OneTailClosedFlags.ofSpan (rotate χ.ω.W) hWr span_rotate) a h₀ b₀ h₁ hα'
    (by rw [hcorH false]; exact bl_live_corner_ne_zero hw α)
    (by rw [hcorH true]; exact bl_live_corner_ne_zero hw α)
    Qf Qt hQf hQt _ _
    (bl_cleared_tensor_ne_zero _ _ hcolf hrowf) (bl_cleared_tensor_ne_zero _ _ hcolt hrowt)
    hclf hclt hα S₀ hS hS0 hFsum

end SkewRestorationBash
