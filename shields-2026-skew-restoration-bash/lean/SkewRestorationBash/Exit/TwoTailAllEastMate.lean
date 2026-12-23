/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.TwoTailAllEastSource
import SkewRestorationBash.Exit.ZeroCapPinWords
import SkewRestorationBash.Exit.TwoTailSpBothLiveMate
import SkewRestorationBash.Exit.RibbonOrdinaryTwoTailSpZeroPinRank

/-!
# The mate at a pin that is zero in both readings of the source

The corners of the mate's two readings at the pin are those of the source, so both are at the root
of the spanning zero head \(Z\); each reading carries an occupied tensor.  With the source's
cleared identities of `tts_allEast_source_data` and the pair sum of the bands,
`zero_cap_flags_of_pin_windows_words` returns the cap shapes and the words of both readings.  The
paired trace is the source's, \(2\,\mathrm{rank}(W)\), which is \(2(\mathrm{rank}(Z) + 1)\).

The paper (`rs:spanning-zero`): "Applying the same polarization at every interior pair shows that
the actual intrinsic coframes there have those values, and intrinsic coframes themselves fix
\(h_w\). The whole flag atlas therefore gives the single literal actual \(Z'\) and its transported
turn in every interior."

Sorry-free.
-/

open scoped Matrix Polynomial

namespace SkewRestorationBash

open Polynomial SkewGluing SkewAreaInduction
open SkewCofactorIndependence (BetaDiagram)
open SkewCoframeRigidity.Coframe (CohField rowSet colSet)

/-- **The cap shapes and the words of the mate at a pin that is zero in both readings of the
source.** -/
theorem tts_allEast_mate_pin_flags {H : Diagram} {χ : Chart} {N : ℕ} {s t : ℤ}
    (hχ : χ.IsSourceMinimal (χ.ω.compose χ.D)) (hW : χ.ω.W.Nonempty) (hHH : χ.ω.case = .a)
    (hI : SkewRibbonPeriod.interior χ.D = ∅) (hH : IsConnectedSkew H)
    (hs : cellSchur (χ.ω.compose χ.D) = cellSchur H) (hph : χ.ω.IsPhases s t)
    (hTT : TwoTailSectorSp χ.ω s t)
    (hNF : span (χ.ω.compose χ.D) = N + 1) (hNH : span H = N + 1)
    (α : markedCapLowerField χ.ω.width)
    (hα : noTailTopEval χ.ω.width (X - C α) =
      noTailPanelMonic (cellProfile (spZ χ.ω s t hTT.2.2)).2)
    {j : ℕ} (hj : 0 < j) (hjM : j < span χ.D)
    (hlf : ordinarySourceLiveBit χ.D j = false)
    (hlt : ordinarySourceLiveBit (rotate χ.D) j = false)
    (hd₀ : HasPhysicalSquareCutBefore H (χ.ω.width + 1))
    (hd₁ : HasPhysicalSquareCutBefore (rotate H) (χ.ω.width + 1)) :
    ∃ (m₀ m₁ : ℕ) (U₀ : BetaDiagram (m₀ + 1)) (U₁ : BetaDiagram (m₁ + 1)),
      m₁ = m₀ ∧
      (ZeroCapShape χ.ω.width m₀ U₀ (OneTailActualCap.ofCut H χ.ω.width hd₀).rows
          (OneTailActualCap.ofCut H χ.ω.width hd₀).cols ∧
        ZeroCapShape χ.ω.width m₁ U₁ (OneTailActualCap.ofCut (rotate H) χ.ω.width hd₁).rows
          (OneTailActualCap.ofCut (rotate H) χ.ω.width hd₁).cols) ∧
      (∃ (hU₀ : U₀.Connected) (hU₁ : U₁.Connected),
        IsConnectedSkew (betaRealize U₀ hU₀) ∧ IsConnectedSkew (betaRealize U₁ hU₁) ∧
        span (betaRealize U₀ hU₀) = χ.ω.width ∧ span (betaRealize U₁ hU₁) = χ.ω.width ∧
        cellSchur (betaRealize U₀ hU₀) = cellSchur (spZ χ.ω s t hTT.2.2) ∧
        cellSchur (betaRealize U₁ hU₁) = cellSchur (spZ χ.ω s t hTT.2.2) ∧
        (∀ k : ℕ, k ≤ χ.ω.width →
          Xw H ((j * χ.ω.period.toNat + k : ℕ) : ℤ) = Xw (betaRealize U₀ hU₀) (k : ℤ) ∧
          Yw H ((j * χ.ω.period.toNat + k : ℕ) : ℤ) = Yw (betaRealize U₀ hU₀) (k : ℤ)) ∧
        (∀ k : ℕ, k ≤ χ.ω.width →
          Xw (rotate H) ((j * χ.ω.period.toNat + k : ℕ) : ℤ) =
            Xw (betaRealize U₁ hU₁) (k : ℤ) ∧
          Yw (rotate H) ((j * χ.ω.period.toNat + k : ℕ) : ℤ) =
            Yw (betaRealize U₁ hU₁) (k : ℤ))) ∧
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
  obtain ⟨hZc, hZs, hZr, hZcol⟩ := spZ_spec χ.ω s t hTT.2.2
  have hZw : span (spZ χ.ω s t hTT.2.2) = χ.ω.width := hZs
  obtain ⟨hM, hw, hpw, hSF, hSH, cF, cFr, cH, cHr⟩ :=
    ordinary_one_tail_original_grid hχ hW hI hH hs
  have hN : N + 1 = span χ.D * χ.ω.period.toNat + χ.ω.width := by rw [← hNF]; exact hSF
  have hMpos : 0 < span χ.D := by omega
  have hJ : j * χ.ω.period.toNat + (χ.ω.width + 1) ≤ N + 1 := by
    have hMul := Nat.mul_le_mul_right χ.ω.period.toNat (show j + 1 ≤ span χ.D by omega)
    rw [Nat.add_mul, one_mul] at hMul
    omega
  obtain ⟨S₀, F₀, F₁, hS, hS0, hF0, hF1, hcl0, hcl1, hcorF, hcorT⟩ :=
    tts_allEast_source_data hχ hW hHH hI hph hTT hNF α hα hj hjM hlf hlt
  -- the mate's corners
  have hi := ordinary_one_tail_original_top_inventory hF hH hs hNF hNH hN hw hpw cF cFr cH cHr
    hj hjM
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
  -- the source caps
  have hc₀ : HasPhysicalSquareCutBefore (χ.ω.compose χ.D) (χ.ω.width + 1) := by
    simpa only [Nat.zero_mul, Nat.zero_add] using cF.2 0 hMpos
  have hc₁ : HasPhysicalSquareCutBefore (rotate (χ.ω.compose χ.D)) (χ.ω.width + 1) := by
    simpa only [Nat.zero_mul, Nat.zero_add] using cFr.2 0 hMpos
  let A := OneTailActualCap.ofCut (χ.ω.compose χ.D) χ.ω.width hc₀
  let B := OneTailActualCap.ofCut (rotate (χ.ω.compose χ.D)) χ.ω.width hc₁
  obtain ⟨a, b₀, -, -, h₀, h₁, hA, hB⟩ := two_tail_source_cap_flags hω hHH hp hD hph hTT.2.1 hNF
    A B
  obtain ⟨-, -, hRefZ⟩ := tts_source_zero_centers hχ hW hHH hI hph hTT hNF hc₀ hc₁ α hα
  have hRefS : PowerSeries.trunc (χ.ω.width + 1)
      ((liveCapGaugeResidue α A.lowerInverse A.no_zero :
          PowerSeries (markedCapLowerField χ.ω.width)) *
        (liveCapGaugeResidue α B.lowerInverse B.no_zero :
          PowerSeries (markedCapLowerField χ.ω.width))) =
      PowerSeries.trunc (χ.ω.width + 1) S₀ := by
    apply Polynomial.ext
    intro n
    rw [PowerSeries.coeff_trunc, PowerSeries.coeff_trunc]
    by_cases hn : n < χ.ω.width + 1
    · rw [ite_eq_left hn, ite_eq_left hn]
      apply (algebraMap (markedCapLowerField χ.ω.width) PhysicalCoframeField).injective
      exact (hRefZ n (by omega)).trans (hS0 n (by omega)).symm
    · rw [ite_eq_right hn, ite_eq_right hn]
  -- the cap shapes
  obtain ⟨m₀, m₁, U₀, U₁, Rs₀, Rs₁, hmain⟩ :=
    zero_cap_flags_of_pin_windows_words hω hp hD hI hH hs hNH hN α hj hjM hd₀ hd₁
      (by rw [hcorH false]; exact tts_live_corner_ne_zero hw α)
      (by rw [hcorH true]; exact tts_live_corner_ne_zero hw α)
      Qf Qt hQf hQt _ _ (bl_cleared_tensor_ne_zero _ _ hcolf hrowf)
      (bl_cleared_tensor_ne_zero _ _ hcolt hrowt) hclf hclt hZc hZw hα S₀ hS hS0 hFsum
  refine ⟨m₀, m₁, U₀, U₁, ?_⟩
  have hm := ordinary_one_tail_original_true_cap_pair hF hH hs hNF hNH hN hpw hM cF cFr cH cHr A B
    (OneTailActualCap.ofCut H χ.ω.width hd₀) (OneTailActualCap.ofCut (rotate H) χ.ω.width hd₁)
  let src : ∀ τ : Bool, OneTailActualCap (if τ then rotate (χ.ω.compose χ.D)
      else χ.ω.compose χ.D) χ.ω.width := fun τ => by cases τ; exacts [A, B]
  have hTrace := trace_paired_live_caps (fun τ => (src τ).physicalBoard.inverse)
    (fun τ => (src τ).no_zero) (fun τ => (src τ).physicalBoard.inverse_mul_raw)
  have hRank := ordinary_one_tail_source_rank_of_literal_cols hWc hWc rfl A B hA hB
  change -Matrix.trace ((liveCapNormalized A.physicalBoard.inverse A.no_zero +
      liveCapNormalized B.physicalBoard.inverse B.no_zero) * rawBeforePole χ.ω.width) =
    ((A.cols.card + B.cols.card : ℕ) : PhysicalCoframeField) at hTrace
  have hrk := tts_zero_rank_succ hχ hW hHH hph hTT
  rw [← hm, hRank, ← hrk] at hTrace
  obtain ⟨hm₁, hfl, hsh, q₀, hR₁, hL₀, hq, hgt⟩ := hmain hTrace
  refine ⟨hm₁, hfl, hsh, ?_⟩
  obtain ⟨hU₀, hU₁, -, -, hsp₀, hsp₁, -, -, hwd₀, hwd₁⟩ := hsh
  have hpole := two_tail_first_pole_product hχ hW hHH hI hH hs hph α A B
    (OneTailActualCap.ofCut H χ.ω.width hd₀) (OneTailActualCap.ofCut (rotate H) χ.ω.width hd₁)
  dsimp only at hpole
  have hgprod := hpole.symm.trans hRefS
  have hrefl := turned_refl_of_gprod
    (liveCapGaugeResidue α (OneTailActualCap.ofCut H χ.ω.width hd₀).lowerInverse
      (OneTailActualCap.ofCut H χ.ω.width hd₀).no_zero) _ Rs₁ q₀ S₀ hgprod hgt hq
  exact ⟨hU₀, hU₁, window_turned_shape_eq U₀ U₁ hU₀ hU₁
    ((betaRealize_span U₀ hU₀).symm.trans hsp₀) ((betaRealize_span U₁ hU₁).symm.trans hsp₁)
    Rs₁ _ hR₁ hL₀ hrefl⟩

end SkewRestorationBash
