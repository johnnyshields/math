/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.TwoTailLiveSiteFinal
import SkewRestorationBash.Exit.RibbonOrdinaryTwoTailLiveCornerBits
import SkewRestorationBash.Exit.BalancedPrivateExclusion

/-!
# The two-tail balanced live site, from the exclusion at the active span

At a balanced live site with two tails and a nonspanning native zero board, the marked bands of the
mate returned by `tt_live_site_exit_core` have the form `Z - e k • U + X`, `Z' - e k • U - X` with
`X` vanishing on and above the diagonal.  The private stationarity of the mate then follows from the
exclusion at the active span, `BalancedBandsExcluded`, which is the single named input: the
statement of the exclusion and the consumer `ordinary_private_stationary_of_marked_bands` are
independent of the phases.

Sorry-free.
-/

namespace SkewRestorationBash

open SkewGluing SkewGluing.MarkedInner SkewAreaInduction
open SkewCoframeRigidity.Coframe (CohField)

/-- **Private stationarity of the mate at a two-tail balanced live site, nonspanning zero board,
from the exclusion at the active span.**  Intermediate form: `hExcl` is the single named input. -/
theorem tt_private_stationary_of_excluded {H : Diagram} {χ : Chart} {N : ℕ} {s₀ t : ℤ}
    (hχ : χ.IsSourceMinimal (χ.ω.compose χ.D)) (hW : χ.ω.W.Nonempty) (hHH : χ.ω.case = .a)
    (hI : SkewRibbonPeriod.interior χ.D = ∅) (hH : IsConnectedSkew H)
    (hs : cellSchur (χ.ω.compose χ.D) = cellSchur H) (hph : χ.ω.IsPhases s₀ t)
    (hTT : TwoTailSector χ.ω s₀ t)
    (hNF : span (χ.ω.compose χ.D) = N + 1) (hNH : span H = N + 1)
    {j₀ : ℕ} (hj₀ : 0 < j₀) (hjM₀ : j₀ < span χ.D)
    (hlf₀ : ordinarySourceLiveBit χ.D j₀ = true)
    (hna : ∀ j, 0 < j → j < span χ.D →
      ordinarySourceLiveBit χ.D j = ordinarySourceLiveBit (rotate χ.D) j)
    (hExcl : BalancedBandsExcluded χ.ω χ.D H hH hNH) :
    OrdinaryPrivateStationary H χ.ω.period.toNat χ.ω.width := by
  have hshort := hTT.1
  obtain ⟨hM, hw0, -, -, hSH, cF, cFr, cH, cHr⟩ := ordinary_one_tail_original_grid hχ hW hI hH hs
  have hd₀ : HasPhysicalSquareCutBefore H (χ.ω.width + 1) := by
    simpa only [Nat.zero_mul, Nat.zero_add] using cH.2 0 (by omega)
  have hd₁ : HasPhysicalSquareCutBefore (rotate H) (χ.ω.width + 1) := by
    simpa only [Nat.zero_mul, Nat.zero_add] using cHr.2 0 (by omega)
  have hω : χ.ω.IsLegalNonempty := ⟨hχ.1.2.2.2, hW⟩
  have hp : 2 ≤ χ.ω.period := by
    rw [← hω.1.period_toNat_cast]
    exact_mod_cast hχ.1.two_le_period
  have hWc : IsConnectedSkew χ.ω.W := hω.nonemptyMark.2.1
  have hα := ttAlpha_spec hWc hw0 (rfl : span χ.ω.W = χ.ω.width)
  let α := ttAlpha χ.ω.W χ.ω.width
  obtain ⟨U, hU, hUw, a, b, hwords₀, hax, hbY, hOB, hOC, hUm, hdis⟩ := tt_live_site_exit_core hχ hW
    hHH hI hH hs hph hTT hshort hNF hNH α hα hj₀ hjM₀ hlf₀ hna hd₀ hd₁
  obtain ⟨-, -, -, -, -, -, hZero, -, -⟩ := tt_calibrated_caps_of_mate_flags hχ hW hHH hI hH hs
    hph hTT hshort hNF hNH α hα hd₀ hd₁ U hU hUw a b hOB hOC hUm
  rcases hdis with hsp | ⟨Ra, Rb, Sa, Sb, X, r, hbands, hup, -⟩
  · exact absurd hsp hZero
  exact ordinary_private_stationary_of_marked_bands hω hp hph hχ.1.1 hI hM hH hs hNF hNH
    ((mappedReading Ra).normalized (mappedReading Ra).zero.physicalInverse)
    ((mappedReading Rb).normalized (mappedReading Rb).zero.physicalInverse)
    (liveSiteCorrection Ra Rb) X (fun k => eloopBit (ordinarySourceLiveBit χ.D k)) hbands hup hExcl

/-- **The chart of the mate at a two-tail balanced live site, nonspanning zero board, from the
exclusion at the active span.**  Intermediate form: `hExcl` is the single named input. -/
theorem tt_chart_of_balanced_live_site_of_excluded {H : Diagram} {χ : Chart} {N : ℕ} {s₀ t : ℤ}
    (hχ : χ.IsSourceMinimal (χ.ω.compose χ.D)) (hW : χ.ω.W.Nonempty) (hHH : χ.ω.case = .a)
    (hI : SkewRibbonPeriod.interior χ.D = ∅) (hH : IsConnectedSkew H)
    (hs : cellSchur (χ.ω.compose χ.D) = cellSchur H) (hph : χ.ω.IsPhases s₀ t)
    (hTT : TwoTailSector χ.ω s₀ t)
    (hNF : span (χ.ω.compose χ.D) = N + 1) (hNH : span H = N + 1)
    {j₀ : ℕ} (hj₀ : 0 < j₀) (hjM₀ : j₀ < span χ.D)
    (hlf₀ : ordinarySourceLiveBit χ.D j₀ = true)
    (hna : ∀ j, 0 < j → j < span χ.D →
      ordinarySourceLiveBit χ.D j = ordinarySourceLiveBit (rotate χ.D) j)
    (hExcl : BalancedBandsExcluded χ.ω χ.D H hH hNH) :
    ∃ ψ : Chart, ψ.IsProperLegal ∧ ψ.IsChartOf H ∧ ψ.ω.W.Nonempty := by
  obtain ⟨hM, hw0, -, -, hSH, cF, cFr, cH, cHr⟩ := ordinary_one_tail_original_grid hχ hW hI hH hs
  have hd₀ : HasPhysicalSquareCutBefore H (χ.ω.width + 1) := by
    simpa only [Nat.zero_mul, Nat.zero_add] using cH.2 0 (by omega)
  have hd₁ : HasPhysicalSquareCutBefore (rotate H) (χ.ω.width + 1) := by
    simpa only [Nat.zero_mul, Nat.zero_add] using cHr.2 0 (by omega)
  have hω : χ.ω.IsLegalNonempty := ⟨hχ.1.2.2.2, hW⟩
  have hWc : IsConnectedSkew χ.ω.W := hω.nonemptyMark.2.1
  have hα := ttAlpha_spec hWc hw0 (rfl : span χ.ω.W = χ.ω.width)
  let α := ttAlpha χ.ω.W χ.ω.width
  exact tt_ordinary_one_tail_chart_of_balanced_live_site hχ hW hHH hI hH hs hph hTT hTT.1 hNF hNH
    α hα hj₀ hjM₀ hlf₀ hna hd₀ hd₁
    (tt_private_stationary_of_excluded hχ hW hHH hI hH hs hph hTT hNF hNH hj₀ hjM₀ hlf₀ hna hExcl)

end SkewRestorationBash
