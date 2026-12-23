/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.RibbonOrdinaryTwoTailSpMateZeroPin
import SkewRestorationBash.Exit.RibbonOrdinaryTwoTailSpMateZeroProduct
import SkewRestorationBash.Exit.RibbonOrdinaryTwoTailSpZeroPinRank
import SkewRestorationBash.Exit.RibbonOrdinaryTwoTailSpSourceGap
import SkewRestorationBash.Exit.RibbonOrdinaryTwoTailSpSourceCorners
import SkewRestorationBash.Exit.RibbonOrdinaryTwoTailSpWindow

/-!
# The window of the mate at a pin that is zero in both readings

In the balanced sector, at a pin where both readings of the source carry the zero band, the window
of the mate has the flags of the first cap of the mate in the rows, and the reflected flags of the
second cap in the columns.
-/

open scoped Matrix Polynomial

namespace SkewRestorationBash

open Polynomial SkewGluing SkewAreaInduction
open SkewCoframeRigidity.Coframe (CohField)

/-- **The window flags of the mate at a double-zero pin.** -/
theorem tts_zero_zero_pin_flags {H : Diagram} {χ : Chart} {N : ℕ} {s t : ℤ}
    (hχ : χ.IsSourceMinimal (χ.ω.compose χ.D)) (hW : χ.ω.W.Nonempty) (hHH : χ.ω.case = .a)
    (hI : SkewRibbonPeriod.interior χ.D = ∅) (hH : IsConnectedSkew H)
    (hs : cellSchur (χ.ω.compose χ.D) = cellSchur H) (hph : χ.ω.IsPhases s t)
    (hTT : TwoTailSectorSp χ.ω s t)
    (hNF : span (χ.ω.compose χ.D) = N + 1) (hNH : span H = N + 1)
    (hna : ∀ j, 0 < j → j < span χ.D →
      ordinarySourceLiveBit χ.D j = ordinarySourceLiveBit (rotate χ.D) j)
    {j₀ : ℕ} (hj₀ : 0 < j₀) (hj₀M : j₀ < span χ.D)
    (hlf : ordinarySourceLiveBit χ.D j₀ = true)
    {j : ℕ} (hj : 0 < j) (hjM : j < span χ.D)
    (hbf : ordinarySourceLiveBit χ.D j = false)
    (hd₀ : HasPhysicalSquareCutBefore H (χ.ω.width + 1))
    (hd₁ : HasPhysicalSquareCutBefore (rotate H) (χ.ω.width + 1))
    (hJ : j * χ.ω.period.toNat + (χ.ω.width + 1) ≤ N + 1) (x : Fin (χ.ω.width + 1)) :
    (strideWindow hJ x ∈ Set.range
        (wholeProperRows (cellProfile (oneTailOriginalRead H hH hNH false).diagram).2
          (oneTailOriginalRead H hH hNH false).top) ↔
      x ∈ (OneTailActualCap.ofCut H χ.ω.width hd₀).rows) ∧
    (strideWindow hJ x ∈ Set.range
        (wholeProperCols (cellProfile (oneTailOriginalRead H hH hNH false).diagram).2
          (oneTailOriginalRead H hH hNH false).top) ↔
      x.rev ∈ (OneTailActualCap.ofCut (rotate H) χ.ω.width hd₁).rows) := by
  classical
  have hωL : χ.ω.IsLegalNonempty := ⟨hχ.1.2.2.2, hW⟩
  have hWc : IsConnectedSkew χ.ω.W := hωL.nonemptyMark.2.1
  have hD : IsConnectedSkew χ.D := hχ.1.1
  have hF : IsConnectedSkew (χ.ω.compose χ.D) := isConnectedSkew_of_isSourceMinimal hχ
  have hp2 : 2 ≤ χ.ω.period := by
    have h := hχ.1.two_le_period
    have hpZ : (χ.ω.period.toNat : ℤ) = χ.ω.period := hχ.1.2.2.2.period_toNat_cast
    rw [← hpZ]; exact_mod_cast h
  obtain ⟨hM, hw0, hpw, hSF, hSH, cF, cFr, cH, cHr⟩ :=
    ordinary_one_tail_original_grid hχ hW hI hH hs
  have hN : N + 1 = span χ.D * χ.ω.period.toNat + χ.ω.width := by rw [← hNF]; exact hSF
  have hJall : ∀ k, 0 < k → k < span χ.D →
      k * χ.ω.period.toNat + (χ.ω.width + 1) ≤ N + 1 := by
    intro k hk hkM
    have hMul := Nat.mul_le_mul_right χ.ω.period.toNat (show k + 1 ≤ span χ.D by omega)
    rw [Nat.add_mul, one_mul] at hMul
    omega
  -- the roots
  obtain ⟨hZc, hZs, -, -⟩ := spZ_spec χ.ω s t hTT.2.2
  let αW := ttAlpha χ.ω.W χ.ω.width
  have hαW : noTailTopEval χ.ω.width (X - C αW) = noTailPanelMonic (cellProfile χ.ω.W).2 :=
    ttAlpha_spec hWc hw0 rfl
  let αZ := ttAlpha (spZ χ.ω s t hTT.2.2) χ.ω.width
  have hαZ : noTailTopEval χ.ω.width (X - C αZ) =
      noTailPanelMonic (cellProfile (spZ χ.ω s t hTT.2.2)).2 :=
    ttAlpha_spec hZc hw0 (hZs.trans rfl)
  -- bits at the reflected pins
  have hrfl : ∀ k, 0 < k → k < span χ.D → ordinarySourceLiveBit (rotate χ.D) k =
      ordinarySourceLiveBit χ.D ((span χ.D - k : ℕ) : ℤ) := by
    intro k hk hkM
    rw [ordinary_source_live_bit_reflect hD hI hk hkM, Nat.cast_sub hkM.le]
  have hlt : ordinarySourceLiveBit (rotate χ.D) j₀ = true := (hna j₀ hj₀ hj₀M).symm.trans hlf
  have hbt : ordinarySourceLiveBit (rotate χ.D) j = false := (hna j hj hjM).symm.trans hbf
  have hj₀' : 0 < span χ.D - j₀ := by omega
  have hj₀'M : span χ.D - j₀ < span χ.D := by omega
  have hj' : 0 < span χ.D - j := by omega
  have hj'M : span χ.D - j < span χ.D := by omega
  have hlf' : ordinarySourceLiveBit χ.D (span χ.D - j₀ : ℕ) = true := by
    rw [← hrfl j₀ hj₀ hj₀M]; exact hlt
  have hbf' : ordinarySourceLiveBit χ.D (span χ.D - j : ℕ) = false := by
    rw [← hrfl j hj hjM]; exact hbt
  -- the two source gaps share their common row
  obtain ⟨-, -, g₁, h₁, -, -, hg₁, hh₁, c₁, -, -, -, hgap₁, -⟩ :=
    tts_source_gaps hχ hW hHH hI hph hTT hF hNF hN hj₀ hj₀M hj hjM hlf hbf
  obtain ⟨-, -, g₂, h₂, -, -, hg₂, hh₂, -, c₂, -, -, -, hgap₂⟩ :=
    tts_source_gaps hχ hW hHH hI hph hTT hF hNF hN hj₀' hj₀'M hj' hj'M hlf' hbf'
  have hgg : (g₁ : PowerSeries CohField) = g₂ := by
    ext i; rw [hg₁ i, hg₂ i]
  have hhh : (h₁ : PowerSeries CohField) = h₂ := by
    ext i; rw [hh₁ i, hh₂ i]
  rw [Nat.sub_sub_self hj₀M.le, Nat.sub_sub_self hjM.le] at hgap₂
  rw [← hgg, ← hhh] at hgap₂
  -- the source corners
  have hvj₀ := tts_source_corner_values hχ hW hHH hI hph hTT hF hNF hN hj₀ hj₀M
  have hvj := tts_source_corner_values hχ hW hHH hI hph hTT hF hNF hN hj hjM
  have hne : -(noTailTopEval χ.ω.width (X - C αZ))⁻¹ ≠
      -(noTailPanelMonic (cellProfile χ.ω.W).2)⁻¹ := by
    rw [hαZ, ← hαW]
    exact tts_zero_corner_ne_live hωL hD hHH hp2 hph hTT αW hαW
  have hsf : oneTailBand (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF false) χ.ω.period.toNat
      χ.ω.width j 0 (Fin.last χ.ω.width) = -(noTailTopEval χ.ω.width (X - C αZ))⁻¹ := by
    rw [hvj.1, hbf, hαZ]; simp
  have hst : oneTailBand (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF true) χ.ω.period.toNat
      χ.ω.width j 0 (Fin.last χ.ω.width) = -(noTailTopEval χ.ω.width (X - C αZ))⁻¹ := by
    rw [hvj.2, hbt, hαZ]; simp
  have hlfc : oneTailBand (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF false) χ.ω.period.toNat
      χ.ω.width j₀ 0 (Fin.last χ.ω.width) = -(noTailPanelMonic (cellProfile χ.ω.W).2)⁻¹ := by
    rw [hvj₀.1, hlf]; simp
  have hltc : oneTailBand (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF true) χ.ω.period.toNat
      χ.ω.width j₀ 0 (Fin.last χ.ω.width) = -(noTailPanelMonic (cellProfile χ.ω.W).2)⁻¹ := by
    rw [hvj₀.2, hlt]; simp
  -- the source caps
  let rdF := oneTailOriginalRead (χ.ω.compose χ.D) hF hNF
  have hc₀ : HasPhysicalSquareCutBefore (χ.ω.compose χ.D) (χ.ω.width + 1) := by
    simpa only [Nat.zero_mul, Nat.zero_add] using cF.2 0 (by omega)
  have hc₁ : HasPhysicalSquareCutBefore (rotate (χ.ω.compose χ.D)) (χ.ω.width + 1) := by
    simpa only [Nat.zero_mul, Nat.zero_add] using cFr.2 0 (by omega)
  let capF : ∀ σ, OneTailActualCap (rdF σ).diagram χ.ω.width
    | false => OneTailActualCap.ofCut (χ.ω.compose χ.D) χ.ω.width hc₀
    | true => OneTailActualCap.ofCut (rotate (χ.ω.compose χ.D)) χ.ω.width hc₁
  have cFσ : ∀ σ, OrdinaryRibbonGridCuts (rdF σ).diagram (span χ.D) χ.ω.period.toNat
      χ.ω.width
    | false => cF
    | true => cFr
  obtain ⟨Sf, St, hSf, hSt, ρ, hρ0, hρk, hres⟩ := tts_source_zero_rho rdF hN hw0 hpw cFσ capF
    αZ (-(noTailPanelMonic (cellProfile χ.ω.W).2)⁻¹) hne (hJall) hj hjM hj₀ hj₀M hj₀ hj₀M
    hsf hst hlfc hltc (h₁ * g₁ : PowerSeries CohField) c₁ c₂ hgap₁ hgap₂ hZc hZs hαZ
  -- the mate
  let rdH := oneTailOriginalRead H hH hNH
  let capH : ∀ σ, OneTailActualCap (rdH σ).diagram χ.ω.width
    | false => OneTailActualCap.ofCut H χ.ω.width hd₀
    | true => OneTailActualCap.ofCut (rotate H) χ.ω.width hd₁
  have cHσ : ∀ σ, OrdinaryRibbonGridCuts (rdH σ).diagram (span χ.D) χ.ω.period.toNat
      χ.ω.width
    | false => cH
    | true => cHr
  have hpair := ordinary_one_tail_original_band_pair hF hH hs hNF hNH hN hpw hjM
  have hSmaps : (Sf + St).map positiveRawEmbedding =
      oneTailBand (rdH false) χ.ω.period.toNat χ.ω.width j +
        oneTailBand (rdH true) χ.ω.period.toNat χ.ω.width j := by
    rw [Matrix.map_add _ (fun a b => map_add _ a b), hSf, hSt]
    exact hpair.symm
  obtain ⟨hrk0, hrk1⟩ := tts_zero_pin_ranks hχ hW hHH hI hH hs hph hTT hNF hNH hj₀ hj₀M hlf hlt
    hd₀ hd₁
  have hprod := tts_mate_zero_product hχ hW hHH hI hH hs hph hTT hNF hd₀ hd₁ hc₀ hc₁ αZ hαZ
  exact tts_mate_zero_pin_flags rdH hN hw0 hpw cHσ capH αZ hJall hj hjM hZc hZs hαZ hprod
    hrk0 hrk1 Sf St ρ hSmaps hρ0 hρk hres x

end SkewRestorationBash
