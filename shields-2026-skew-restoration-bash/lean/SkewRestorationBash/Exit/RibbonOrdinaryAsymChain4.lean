/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.RibbonOrdinaryAsymChain3
import SkewRestorationBash.Exit.RibbonOrdinaryAsymPrivate
import SkewRestorationBash.Exit.RibbonOrdinaryAsymChart

/-!
# The ordinary one-tail chain with a chart whose mark is nonempty

The chart assembled from the cap words, the pin words and the private stationarity has the mark
\(W=\mathrm{translate}(\mathrm{sw}\,H-\mathrm{sw}\,U)\,U\) with \(U\) the calibrated overlap, a
connected diagram, so the mark is nonempty.
-/

open scoped Matrix Polynomial

namespace SkewRestorationBash

open Polynomial SkewGluing
open SkewCoframeRigidity.Coframe (CohField)
open SkewAreaInduction (isConnectedSkew_of_isSourceMinimal)

/-- The chart of the specified mate from the pin words, with a nonempty mark. -/
theorem ordinary_one_tail_chart_of_pin_words_nonempty {F H : Diagram} {χ : Chart}
    (hχ : χ.IsSourceMinimal F) (hW : χ.ω.W.Nonempty) (hHH : χ.ω.case = .a)
    (hI : SkewRibbonPeriod.interior χ.D = ∅) (hH : IsConnectedSkew H)
    (hEq : cellSchur F = cellSchur H) {s : ℤ} (hph : χ.ω.IsPhases s 0)
    (hshort : s < χ.ω.widthZ) {j : ℕ} (hj : 0 < j) (hjM : j < span χ.D)
    (hAs : ordinarySourceLiveBit χ.D j ≠ ordinarySourceLiveBit (rotate χ.D) j)
    (hpins : ∀ (U : Diagram) (x y : ℤ), IsConnectedSkew U → span U = χ.ω.width →
      OrdinaryCapCalibratedWords H U (span χ.D) χ.ω.period.toNat χ.ω.width x y →
      OrdinaryPinWords H U (span χ.D) χ.ω.period.toNat χ.ω.width x y) :
    ∃ ψ : Chart, ψ.IsProperLegal ∧ ψ.IsChartOf H ∧ ψ.ω.W.Nonempty := by
  have hgrid := ordinary_one_tail_original_grid hχ hW hI hH hEq
  dsimp only at hgrid
  obtain ⟨hM, hw, hp, -, hN, -, -, hc, -⟩ := hgrid
  have hcap := ordinary_one_tail_calibrated_original_caps hχ hW hHH hI hH hEq hph hshort hj hjM hAs
  dsimp only at hcap
  obtain ⟨-, -, U, hU, hUw, a, b, -, -, -, -, hx0, hxw, hy0, hyw, -, hlo, hhi⟩ := hcap
  obtain ⟨η, hη, hηH, -, hWeq, -⟩ := ordinary_chart_of_cap_head_private_words hH hU hM hw hp hN
    hUw hc hx0 hxw hy0 hyw hlo hhi (hpins U _ _ hU hUw ⟨hlo, hhi⟩)
    (ordinary_private_stationary_of_asymmetric hχ hW hHH hI hH hEq hj hjM hAs)
  refine ⟨η, hη, hηH, ?_⟩
  rw [hWeq]
  exact hU.2.1.image _

/-- The ordinary one-tail chart, with the mate's bits its corner bits and the tensor row the image
of a polynomial row. -/
theorem ordinary_one_tail_chart_of_asymmetric_nonempty {F H : Diagram} {χ : Chart} {w N : ℕ}
    {L : Type*} [Field L]
    (hχ : χ.IsSourceMinimal F) (hW : χ.ω.W.Nonempty) (hHH : χ.ω.case = .a)
    (hI : SkewRibbonPeriod.interior χ.D = ∅) (hH : IsConnectedSkew H)
    (hEq : cellSchur F = cellSchur H) {s : ℤ} (hph : χ.ω.IsPhases s 0)
    (hshort : s < χ.ω.widthZ) {j : ℕ} (hj : 0 < j) (hjM : j < span χ.D)
    (hAs : ordinarySourceLiveBit χ.D j ≠ ordinarySourceLiveBit (rotate χ.D) j)
    (hw : χ.ω.width = w) (hNF : span F = N + 1) (hNH : span H = N + 1)
    -- the pole embedding and the polynomial row of the calibrated tensor
    (e : L[X] →+* CohField) (he : Function.Injective e) (α : L)
    (r : Fin (w + 1) → L[X]) (hr : (fun i => e (r i)) (Fin.last w) = 1)
    (hr₀ : (fun i => (r i).eval α) (Fin.last w) = 1)
    (R : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField)
    (X : ℕ → Matrix (Fin (w + 1)) (Fin (w + 1)) CohField)
    -- the source's corner bits are its coarse-step bits (the source head table)
    (hSrc : ∀ (hF : IsConnectedSkew F), SourceCornerBitsAreLive F χ.D hF hNF
      χ.ω.period.toNat χ.ω.width (span χ.D))
    -- the corner of the defect at every interior pin
    (hCornerLink : ∀ k, 0 < k → k < span χ.D → X k 0 (Fin.last w) = 0)
    -- the weak-board data at the pole from the known-site zero defect
    (hKnown : OrdinaryKnownSitesZeroDefect (span χ.D)
      (readingCornerBits (oneTailOriginalRead H hH hNH) χ.ω.period.toNat w) X)
    (hWeakOfKnown : OrdinaryKnownSitesZeroDefect (span χ.D)
      (readingCornerBits (oneTailOriginalRead H hH hNH) χ.ω.period.toNat w) X →
      ∃ X₀ : ℕ → Matrix (Fin (w + 1)) (Fin (w + 1)) L,
        (∀ k, 0 < k → k < span χ.D → RemoteMatrixValue (w := w) e α (X k) (X₀ k)) ∧
        Nonempty (RemoteOriginalWeakLift (w := w) (span χ.D)
          (fun k => readingCornerBits (oneTailOriginalRead H hH hNH) χ.ω.period.toNat w false k
            = true ∨ readingCornerBits (oneTailOriginalRead H hH hNH) χ.ω.period.toNat w true k
            = true) X₀ X))
    -- the calibrated native edge frames
    (hFrames : ∀ (hF : IsConnectedSkew F),
      OrdinaryCalibratedPinFrames (M := span χ.D) (p := χ.ω.period.toNat) hF hH hNF hNH e α
        (fun i => e (r i)) R
        (readingCornerBits (oneTailOriginalRead H hH hNH) χ.ω.period.toNat w)
        (sourceBits χ.D) X)
    -- from a vanishing northeast defect to the words of the mate at the interior pins
    (hWords : (∀ j, 0 < j → j < span χ.D → ∀ i k : Fin (w + 1), i ≤ k → X j i k = 0) →
      ∀ (U : Diagram) (x y : ℤ), IsConnectedSkew U → span U = χ.ω.width →
        OrdinaryCapCalibratedWords H U (span χ.D) χ.ω.period.toNat χ.ω.width x y →
        OrdinaryPinWords H U (span χ.D) χ.ω.period.toNat χ.ω.width x y) :
    ∃ ψ : Chart, ψ.IsProperLegal ∧ ψ.IsChartOf H ∧ ψ.ω.W.Nonempty := by
  subst hw
  have hF : IsConnectedSkew F := isConnectedSkew_of_isSourceMinimal hχ
  have hgrid := ordinary_one_tail_original_grid hχ hW hI hH hEq
  dsimp only at hgrid
  obtain ⟨hM, hw0, hp, hSF, hSH, cF, cFr, cH, cHr⟩ := hgrid
  have hN' : N + 1 = span χ.D * χ.ω.period.toNat + χ.ω.width := by omega
  have hBits0 := ordinary_cornerBits_match hF hH hEq hNF hNH hN' hw0 hp cF cFr cH cHr
  have hBits := hBits0.congr_source (fun σ k hk hkM => hSrc hF σ k hk hkM)
  have hCount := hBits.count
  have hAsb := (hBits.asymmetric_iff hj hjM).mpr (sourceBits_asymmetric hAs)
  have hMateRefl := cornerBits_reflect_of_cornerReflection
    (ordinaryCornerReflection_of_grid hH hNH hN' hw0 hp cH cHr)
  have hReflect := mate_signed_odd_of_bit_reflection hMateRefl
  obtain ⟨X₀, hValues, ⟨hWeak⟩⟩ := hWeakOfKnown hKnown
  have hU := remote_value_tensor_of_polynomial e α r
  have hρ₀ : ∀ i, (fun i => (r i).eval α) i = (fun i => (r i).eval α) i := fun _ => rfl
  have hUpper := ordinary_remote_return_of_calibrated_frames (M := span χ.D)
    (p := χ.ω.period.toNat) (a := j) hF hH hEq hNF hNH hN' hp cF cFr cH cHr e he α
    (readingCornerBits (oneTailOriginalRead H hH hNH) χ.ω.period.toNat χ.ω.width)
    (sourceBits χ.D) X₀ X (fun i => e (r i)) (fun i => (r i).eval α) hr hr₀ R (hFrames hF) hU
    hValues hCornerLink hj hjM hAsb hReflect hCount hWeak
  exact ordinary_one_tail_chart_of_pin_words_nonempty hχ hW hHH hI hH hEq hph hshort hj hjM hAs
    (hWords hUpper)

end SkewRestorationBash
