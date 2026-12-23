/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.RibbonOrdinaryAsymSourcePinData
import SkewRestorationBash.Exit.RibbonOrdinaryTwoTailSectorSp
import SkewRestorationBash.Exit.RibbonOrdinaryTwoTailLiveCornerBits
import SkewRestorationBash.Exit.RibbonOrdinaryTwoTailSpanningCalibration
import SkewRestorationBash.Exit.TwoTailSpRibbonOrdinaryAsymPinLive
import SkewRestorationBash.Exit.TwoTailSpRibbonOrdinaryAsymSourcePins
import SkewRestorationBash.Exit.RibbonOrdinaryAsymSourceBand
import SkewRestorationBash.Exit.TwoTailSpRibbonOrdinaryAsymCornerFull

/-!
TODO-COPIED: mechanical TwoTail copy of `Exit/RibbonOrdinaryAsymSourcePinData.lean` in the nonspanning-zero two-tail sector
(phases `(s,t)` with `s < w`, `0 < t`, bundled as `TwoTailSectorSp`); declarations are renamed with a
`tt_` prefix.
-/

/-!
# The source data of the all-pins corner value

At an asymmetric pin `j` and its mirror `span D - j`, each source reading has a live pin and a zero
pin among the two.  The live bands carry one residue tensor `-coframeTensor w 1 S₀`, and the zero
bands carry the residue zero.
-/

open scoped Matrix Polynomial

namespace SkewRestorationBash

open Polynomial SkewGluing SkewAreaInduction

/-- The two bands of one pin data, indexed by reading. -/
theorem tts_pin_residues_of_data (W : Diagram) {n w p k : ℕ} {read : Bool → NoTailRead n}
    {α : markedCapLowerField w} {S₀ : PowerSeries (markedCapLowerField w)} (σ : Bool)
    (L Z : Matrix (Fin (w + 1)) (Fin (w + 1)) PhysicalCoframeField)
    (hL : L.map positiveRawEmbedding = oneTailBand (read σ) p w k)
    (hZ : Z.map positiveRawEmbedding = oneTailBand (read (!σ)) p w k)
    (hb : ttCornerBit W (read σ) p w k = true) (hb' : ttCornerBit W (read (!σ)) p w k = false)
    (hcl : HasClearedLiveMatrix (markedCapRawEval w) α L (-coframeTensor w 1 S₀))
    (hcz : HasClearedLiveMatrix (markedCapRawEval w) α Z 0) (τ : Bool) :
    ∃ L' : Matrix (Fin (w + 1)) (Fin (w + 1)) PhysicalCoframeField,
      L'.map positiveRawEmbedding = oneTailBand (read τ) p w k ∧
      (ttCornerBit W (read τ) p w k = true →
        HasClearedLiveMatrix (markedCapRawEval w) α L' (-coframeTensor w 1 S₀)) ∧
      (ttCornerBit W (read τ) p w k = false →
        HasClearedLiveMatrix (markedCapRawEval w) α L' 0) := by
  by_cases hτ : τ = σ
  · subst hτ
    exact ⟨L, hL, fun _ => hcl, fun h => by rw [hb] at h; exact absurd h (by simp)⟩
  · have hτ' : τ = !σ := by cases τ <;> cases σ <;> simp_all
    subst hτ'
    exact ⟨Z, hZ, fun h => by rw [hb'] at h; exact absurd h (by simp), fun _ => hcz⟩

open Classical in
/-- The residues of each reading's band at the pins `j` and `span D - j`. -/
theorem tts_pin_residues {χ : Chart} {N : ℕ} {s t : ℤ} {H : Diagram}
    (hχ : χ.IsSourceMinimal (χ.ω.compose χ.D)) (hW : χ.ω.W.Nonempty) (hHH : χ.ω.case = .a)
    (hI : SkewRibbonPeriod.interior χ.D = ∅) (hH : IsConnectedSkew H)
    (hEq : cellSchur (χ.ω.compose χ.D) = cellSchur H) (hph : χ.ω.IsPhases s t) (hTT : TwoTailSectorSp χ.ω s t)
    (hNF : span (χ.ω.compose χ.D) = N + 1)
    (hSrc : ∀ (hF : IsConnectedSkew (χ.ω.compose χ.D)),
      TTSourceCornerBitsAreLive χ.ω.W (χ.ω.compose χ.D) χ.D hF hNF χ.ω.period.toNat χ.ω.width
        (span χ.D))
    {j : ℕ} (hj : 0 < j) (hjM : j < span χ.D)
    (hAs : ordinarySourceLiveBit χ.D j ≠ ordinarySourceLiveBit (rotate χ.D) j)
    (α : markedCapLowerField χ.ω.width)
    (hα : noTailTopEval χ.ω.width (X - C α) = noTailPanelMonic (cellProfile χ.ω.W).2) :
    ∃ S₀ : PowerSeries (markedCapLowerField χ.ω.width), PowerSeries.constantCoeff S₀ = 1 ∧
      (∀ i ≤ χ.ω.width, algebraMap (markedCapLowerField χ.ω.width) PhysicalCoframeField
          (PowerSeries.coeff i S₀) =
        (cellPhysicalCoframe χ.ω.W * cellPhysicalCoframe (rotate χ.ω.W)).coeff i) ∧
      ∀ k, (k = j ∨ k = span χ.D - j) → ∀ τ : Bool,
        ∃ L : Matrix (Fin (χ.ω.width + 1)) (Fin (χ.ω.width + 1)) PhysicalCoframeField,
          L.map positiveRawEmbedding = oneTailBand
            (oneTailOriginalRead (χ.ω.compose χ.D) (isConnectedSkew_of_isSourceMinimal hχ) hNF τ)
            χ.ω.period.toNat χ.ω.width k ∧
          (ttCornerBit χ.ω.W (oneTailOriginalRead (χ.ω.compose χ.D)
              (isConnectedSkew_of_isSourceMinimal hχ) hNF τ) χ.ω.period.toNat χ.ω.width k = true →
            HasClearedLiveMatrix (markedCapRawEval χ.ω.width) α L
              (-coframeTensor χ.ω.width 1 S₀)) ∧
          (ttCornerBit χ.ω.W (oneTailOriginalRead (χ.ω.compose χ.D)
              (isConnectedSkew_of_isSourceMinimal hχ) hNF τ) χ.ω.period.toNat χ.ω.width k = false →
            HasClearedLiveMatrix (markedCapRawEval χ.ω.width) α L 0) := by
  have hD : IsConnectedSkew χ.D := hχ.1.1
  have hmj : 0 < span χ.D - j := by omega
  have hmjM : span χ.D - j < span χ.D := by omega
  obtain ⟨σ₁, S₁, hS₁, hi₁, L₁, Z₁, hL₁, hZ₁, hb₁, hb₁', hc₁, hz₁⟩ :=
    tts_pin_live_data hχ hW hHH hI hH hEq hph hTT hNF hSrc hj hjM hAs α hα
  obtain ⟨σ₂, S₂, hS₂, hi₂, L₂, Z₂, hL₂, hZ₂, hb₂, hb₂', hc₂, hz₂⟩ :=
    tts_pin_live_data hχ hW hHH hI hH hEq hph hTT hNF hSrc hmj hmjM (asymmetric_mirror hD hI hj hjM hAs)
      α hα
  have hinj : Function.Injective (algebraMap (markedCapLowerField χ.ω.width)
      PhysicalCoframeField) := RingHom.injective _
  have hct : coframeTensor χ.ω.width 1 S₂ = coframeTensor χ.ω.width 1 S₁ :=
    coframeTensor_one_eq_of_image_eq hinj _ hi₂ hi₁
  refine ⟨S₁, hS₁, hi₁, fun k hk τ => ?_⟩
  rcases hk with rfl | rfl
  · exact tts_pin_residues_of_data χ.ω.W σ₁ L₁ Z₁ hL₁ hZ₁ hb₁ hb₁' hc₁ hz₁ τ
  · exact tts_pin_residues_of_data χ.ω.W σ₂ L₂ Z₂ hL₂ hZ₂ hb₂ hb₂' (by rw [← hct]; exact hc₂) hz₂ τ

open Classical in
/-- The source's live and zero pins in each reading, with the physical preimages of their bands,
the common residue tensor, and the pin independence of each reading. -/
theorem tts_source_pin_data {χ : Chart} {N : ℕ} {s t : ℤ} {H : Diagram}
    (hχ : χ.IsSourceMinimal (χ.ω.compose χ.D)) (hW : χ.ω.W.Nonempty) (hHH : χ.ω.case = .a)
    (hI : SkewRibbonPeriod.interior χ.D = ∅) (hH : IsConnectedSkew H)
    (hEq : cellSchur (χ.ω.compose χ.D) = cellSchur H) (hph : χ.ω.IsPhases s t) (hTT : TwoTailSectorSp χ.ω s t)
    (hNF : span (χ.ω.compose χ.D) = N + 1)
    (hSrc : ∀ (hF : IsConnectedSkew (χ.ω.compose χ.D)),
      TTSourceCornerBitsAreLive χ.ω.W (χ.ω.compose χ.D) χ.D hF hNF χ.ω.period.toNat χ.ω.width
        (span χ.D))
    {j : ℕ} (hj : 0 < j) (hjM : j < span χ.D)
    (hAs : ordinarySourceLiveBit χ.D j ≠ ordinarySourceLiveBit (rotate χ.D) j)
    (α : markedCapLowerField χ.ω.width)
    (hα : noTailTopEval χ.ω.width (X - C α) = noTailPanelMonic (cellProfile χ.ω.W).2) :
    ∃ S₀ : PowerSeries (markedCapLowerField χ.ω.width), PowerSeries.constantCoeff S₀ = 1 ∧
    (∀ i ≤ χ.ω.width, algebraMap (markedCapLowerField χ.ω.width) PhysicalCoframeField
          (PowerSeries.coeff i S₀) =
        (cellPhysicalCoframe χ.ω.W * cellPhysicalCoframe (rotate χ.ω.W)).coeff i) ∧
    ∃ (pl pz : Bool → ℕ)
      (L Z : Bool → Matrix (Fin (χ.ω.width + 1)) (Fin (χ.ω.width + 1)) PhysicalCoframeField),
      (∀ σ, 0 < pl σ ∧ pl σ < span χ.D) ∧ (∀ σ, 0 < pz σ ∧ pz σ < span χ.D) ∧
      (∀ σ, ttCornerBit χ.ω.W (oneTailOriginalRead (χ.ω.compose χ.D)
        (isConnectedSkew_of_isSourceMinimal hχ) hNF σ) χ.ω.period.toNat χ.ω.width (pl σ) = true) ∧
      (∀ σ, ttCornerBit χ.ω.W (oneTailOriginalRead (χ.ω.compose χ.D)
        (isConnectedSkew_of_isSourceMinimal hχ) hNF σ) χ.ω.period.toNat χ.ω.width (pz σ) = false) ∧
      (∀ σ, (L σ).map positiveRawEmbedding = oneTailBand (oneTailOriginalRead (χ.ω.compose χ.D)
        (isConnectedSkew_of_isSourceMinimal hχ) hNF σ) χ.ω.period.toNat χ.ω.width (pl σ)) ∧
      (∀ σ, (Z σ).map positiveRawEmbedding = oneTailBand (oneTailOriginalRead (χ.ω.compose χ.D)
        (isConnectedSkew_of_isSourceMinimal hχ) hNF σ) χ.ω.period.toNat χ.ω.width (pz σ)) ∧
      (∀ σ, HasClearedLiveMatrix (markedCapRawEval χ.ω.width) α (L σ)
        (-coframeTensor χ.ω.width 1 S₀)) ∧
      (∀ σ, HasClearedLiveMatrix (markedCapRawEval χ.ω.width) α (Z σ) 0) ∧
      (∀ σ : Bool, ∀ k k', 0 < k → k < span χ.D → 0 < k' → k' < span χ.D →
        ttCornerBit χ.ω.W (oneTailOriginalRead (χ.ω.compose χ.D) (isConnectedSkew_of_isSourceMinimal hχ)
          hNF σ) χ.ω.period.toNat χ.ω.width k =
        ttCornerBit χ.ω.W (oneTailOriginalRead (χ.ω.compose χ.D) (isConnectedSkew_of_isSourceMinimal hχ)
          hNF σ) χ.ω.period.toNat χ.ω.width k' →
        oneTailBand (oneTailOriginalRead (χ.ω.compose χ.D)
          (isConnectedSkew_of_isSourceMinimal hχ) hNF σ) χ.ω.period.toNat χ.ω.width k =
        oneTailBand (oneTailOriginalRead (χ.ω.compose χ.D)
          (isConnectedSkew_of_isSourceMinimal hχ) hNF σ) χ.ω.period.toNat χ.ω.width k') := by
  have hD : IsConnectedSkew χ.D := hχ.1.1
  have hF : IsConnectedSkew (χ.ω.compose χ.D) := isConnectedSkew_of_isSourceMinimal hχ
  obtain ⟨S₀, hS₀, hS0img, hres⟩ := tts_pin_residues hχ hW hHH hI hH hEq hph hTT hNF hSrc hj hjM hAs α hα
  have hgrid := ordinary_one_tail_original_grid hχ hW hI hH hEq
  dsimp only at hgrid
  obtain ⟨-, -, -, hSF, -, cF, cFr, -⟩ := hgrid
  have hN : N + 1 = span χ.D * χ.ω.period.toNat + χ.ω.width := by omega
  choose pl pz hpl hpz hbl hbz using fun σ =>
    tts_source_pins_exist χ.ω.W hD hI (hSrc hF) hj hjM hAs σ
  choose L hL hLc _ using fun σ => hres (pl σ) (hpl σ) σ
  choose Z hZ _ hZc using fun σ => hres (pz σ) (hpz σ) σ
  refine ⟨S₀, hS₀, hS0img, pl, pz, L, Z, fun σ => ?_, fun σ => ?_, hbl, hbz, hL, hZ,
    fun σ => hLc σ (hbl σ), fun σ => hZc σ (hbz σ), ?_⟩
  · rcases hpl σ with h | h <;> omega
  · rcases hpz σ with h | h <;> omega
  · intro σ k k' hk hkM hk' hk'M hbit
    have h1 := hSrc hF σ k hk hkM
    have h2 := hSrc hF σ k' hk' hk'M
    have h3 : sourceBits χ.D σ k = sourceBits χ.D σ k' := by
      rw [← h1, ← h2]; exact hbit
    cases σ
    · exact source_band_eq_of_bits hχ hW hHH hI hph hF hNF hN cF hk hkM hk' hk'M
        (by simpa [sourceBits] using h3)
    · exact source_turned_band_eq_of_bits hχ hW hHH hI hph hF hNF hN cFr hk hkM hk' hk'M
        (by simpa [sourceBits] using h3)

end SkewRestorationBash
