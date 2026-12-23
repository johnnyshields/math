/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.RibbonOrdinaryTwoTailSpSourceZeroCenters
import SkewRestorationBash.OrdinaryBalancedSpanning

/-!
# The paired cap product of the mate at the root of the spanning zero board

The inclusive paired cap product of a diagram is an invariant of its whole Schur function, so the
two actual caps of the mate, specialized at the root of the spanning zero board, have the same
product through the width as the two caps of the source; by the source side, that is the product of
the coframe of the zero board and of its half-turn.
-/

open scoped Matrix Polynomial

namespace SkewRestorationBash

open Polynomial SkewGluing SkewAreaInduction

section MateZeroProduct

variable {w : ℕ}
local notation "Seat" => Fin (w + 1)
local notation "Low" => markedCapLowerField w

/-- **The paired cap product of the mate at the root of the zero board.** -/
theorem tts_mate_zero_product {H : Diagram} {χ : Chart} {s t : ℤ} {N : ℕ}
    (hχ : χ.IsSourceMinimal (χ.ω.compose χ.D)) (hW : χ.ω.W.Nonempty) (hHH : χ.ω.case = .a)
    (hI : SkewRibbonPeriod.interior χ.D = ∅) (hH : IsConnectedSkew H)
    (hs : cellSchur (χ.ω.compose χ.D) = cellSchur H) (hph : χ.ω.IsPhases s t)
    (hTT : TwoTailSectorSp χ.ω s t)
    (hNF : span (χ.ω.compose χ.D) = N + 1)
    (hd₀ : HasPhysicalSquareCutBefore H (χ.ω.width + 1))
    (hd₁ : HasPhysicalSquareCutBefore (rotate H) (χ.ω.width + 1))
    (hc₀ : HasPhysicalSquareCutBefore (χ.ω.compose χ.D) (χ.ω.width + 1))
    (hc₁ : HasPhysicalSquareCutBefore (rotate (χ.ω.compose χ.D)) (χ.ω.width + 1))
    (αZ : markedCapLowerField χ.ω.width)
    (hαZ : noTailTopEval χ.ω.width (X - C αZ) =
      noTailPanelMonic (cellProfile (spZ χ.ω s t hTT.2.2)).2) :
    ∀ k ≤ χ.ω.width,
      algebraMap (markedCapLowerField χ.ω.width) PhysicalCoframeField
        (PowerSeries.coeff k
          ((liveCapGaugeResidue αZ (OneTailActualCap.ofCut H χ.ω.width hd₀).lowerInverse
              (OneTailActualCap.ofCut H χ.ω.width hd₀).no_zero :
            PowerSeries (markedCapLowerField χ.ω.width)) *
          (liveCapGaugeResidue αZ (OneTailActualCap.ofCut (rotate H) χ.ω.width hd₁).lowerInverse
              (OneTailActualCap.ofCut (rotate H) χ.ω.width hd₁).no_zero :
            PowerSeries (markedCapLowerField χ.ω.width)))) =
      (cellPhysicalCoframe (spZ χ.ω s t hTT.2.2) *
        cellPhysicalCoframe (rotate (spZ χ.ω s t hTT.2.2))).coeff k := by
  have hF : IsConnectedSkew (χ.ω.compose χ.D) := isConnectedSkew_of_isSourceMinimal hχ
  obtain ⟨hM, hw0, hpw, hSF, hSH, cF, cFr, cH, cHr⟩ :=
    ordinary_one_tail_original_grid hχ hW hI hH hs
  obtain ⟨-, -, hprod⟩ := tts_source_zero_centers hχ hW hHH hI hph hTT hNF hc₀ hc₁ αZ hαZ
  have hwF : χ.ω.width < span (χ.ω.compose χ.D) := by
    have := Nat.mul_pos (show 0 < span χ.D by omega) (show 0 < χ.ω.period.toNat by omega)
    omega
  have hwH : χ.ω.width < span H := by
    have := Nat.mul_pos (show 0 < span χ.D by omega) (show 0 < χ.ω.period.toNat by omega)
    omega
  have z : ∀ (D : Diagram) (hD : IsConnectedSkew D) (hh : χ.ω.width < span D)
      (cut : OrdinaryRibbonGridCuts D (span χ.D) χ.ω.period.toNat χ.ω.width),
      hwd D χ.ω.width = 1 := by
    intro D hD hh cut
    apply (physical_square_cut_after_iff_word_height hD hh).mp
    simpa only [Nat.zero_mul, Nat.zero_add] using cut.2 0 (show 0 < span χ.D by omega)
  have hwFr : χ.ω.width < span (rotate (χ.ω.compose χ.D)) := by rwa [span_rotate]
  have hwHr : χ.ω.width < span (rotate H) := by rwa [span_rotate]
  let capF : ∀ σ : Bool, OneTailActualCap (if σ then rotate (χ.ω.compose χ.D)
      else χ.ω.compose χ.D) χ.ω.width
    | false => OneTailActualCap.ofCut (χ.ω.compose χ.D) χ.ω.width hc₀
    | true => OneTailActualCap.ofCut (rotate (χ.ω.compose χ.D)) χ.ω.width hc₁
  let capH : ∀ σ : Bool, OneTailActualCap (if σ then rotate H else H) χ.ω.width
    | false => OneTailActualCap.ofCut H χ.ω.width hd₀
    | true => OneTailActualCap.ofCut (rotate H) χ.ω.width hd₁
  have hT := ordinary_spanning_cap_product_at_second_pole_of_whole hF hH hs hw0 hwF
    (z _ hF hwF cF) (z _ (isConnectedSkew_rotate hF) hwFr cFr) (z _ hH hwH cH)
    (z _ (isConnectedSkew_rotate hH) hwHr cHr)
    (fun σ => (capF σ).rows) (fun σ => (capF σ).cols) (fun σ => (capH σ).rows)
    (fun σ => (capH σ).cols) (fun σ => (capF σ).lowerInverse) (fun σ => (capH σ).lowerInverse)
    (fun σ => (capF σ).no_zero) (fun σ => (capH σ).no_zero) αZ
    (fun σ i => (ordinary_one_tail_actual_cap_creation (capF σ) i).symm)
    (fun σ i => (ordinary_one_tail_actual_cap_creation (capH σ) i).symm)
  intro k hk
  have hk' : k < χ.ω.width + 1 := by omega
  have h := congrArg (fun p : Polynomial (markedCapLowerField χ.ω.width) => p.coeff k) hT
  simp only [PowerSeries.coeff_trunc, ite_eq_left hk'] at h
  rw [← h]
  exact hprod k hk

end MateZeroProduct

end SkewRestorationBash
