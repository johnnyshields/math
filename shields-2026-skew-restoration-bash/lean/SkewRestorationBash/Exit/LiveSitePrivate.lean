/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.LiveSiteExitAssembly
import SkewRestorationBash.Exit.BalancedPrivateExclusion

/-!
# The live-site exit, conditional on the exclusion at the active span

The private stationarity of the mate needed by `ribbonOrdinaryOneTailLiveSiteExit_of_private`
follows from the marked bands of the mate returned by `live_site_exit_core` and the exclusion
`BalancedBandsExcluded`.  This is the one named input remaining on the one-tail live-site exit: the
conclusion of the two-window pole birth.

**Conditional on `BalancedBandsExcluded`.**  Intermediate form, not the delivered closer.

Sorry-free.
-/

namespace SkewRestorationBash

open SkewGluing SkewGluing.MarkedInner SkewAreaInduction
open SkewCoframeRigidity.Coframe (CohField)

section Private

/-- **The one-tail live-site exit, conditional on the exclusion at the active span.** -/
theorem ribbonOrdinaryOneTailLiveSiteExit_of_excluded
    (hExcl : ∀ (H : Diagram) (χ : Chart) (N : ℕ) (hH : IsConnectedSkew H) (hNH : span H = N + 1),
      BalancedBandsExcluded χ.ω χ.D H hH hNH) :
    RibbonOrdinaryOneTailLiveSiteExit := by
  apply ribbonOrdinaryOneTailLiveSiteExit_of_private
  intro H χ s₀ N hχ hH hEq hI hW hHH hph hshort hNF hNH hna hlive
  have hF₀ : IsConnectedSkew (χ.ω.compose χ.D) := isConnectedSkew_of_isSourceMinimal hχ
  obtain ⟨hM, hw0, -, -, hSH, cF, cFr, cH, cHr⟩ := ordinary_one_tail_original_grid hχ hW hI hH hEq
  have hd₀ : HasPhysicalSquareCutBefore H (χ.ω.width + 1) := by
    simpa only [Nat.zero_mul, Nat.zero_add] using cH.2 0 (by omega)
  have hd₁ : HasPhysicalSquareCutBefore (rotate H) (χ.ω.width + 1) := by
    simpa only [Nat.zero_mul, Nat.zero_add] using cHr.2 0 (by omega)
  have hω : χ.ω.IsLegalNonempty := ⟨hχ.1.2.2.2, hW⟩
  have hp : 2 ≤ χ.ω.period := by
    rw [← hω.1.period_toNat_cast]
    exact_mod_cast hχ.1.two_le_period
  obtain ⟨α, hα⟩ := exists_marked_pole hω
  obtain ⟨j₀, hj₀, hjM₀, hlf₀⟩ := hlive
  have hna' : ∀ j, 0 < j → j < span χ.D →
      ordinarySourceLiveBit χ.D j = ordinarySourceLiveBit (rotate χ.D) j := by
    intro j hj hjM
    by_contra hne
    exact hna ⟨j, hj, hjM, hne⟩
  obtain ⟨U, hU, hUw, a, b, hwords₀, hax, hbY, hOB, hOC, hUm, hdis⟩ := live_site_exit_core hχ hW
    hHH hI hH hEq hph hshort hNF hNH α hα hj₀ hjM₀ hlf₀ hna' hd₀ hd₁
  obtain ⟨-, -, -, -, -, -, hZero, -, -⟩ := calibrated_caps_of_mate_flags hχ hW hHH hI hH hEq hph
    hshort hNF hNH α hα hd₀ hd₁ U hU hUw a b hOB hOC hUm
  rcases hdis with hsp | ⟨Ra, Rb, Sa, Sb, X, r, hbands, hup, -⟩
  · exact absurd hsp hZero
  exact ordinary_private_stationary_of_marked_bands hω hp hph hχ.1.1 hI hM hH hEq hNF hNH
    ((mappedReading Ra).normalized (mappedReading Ra).zero.physicalInverse)
    ((mappedReading Rb).normalized (mappedReading Rb).zero.physicalInverse)
    (liveSiteCorrection Ra Rb) X (fun k => eloopBit (ordinarySourceLiveBit χ.D k)) hbands hup
    (hExcl H χ N hH hNH)

end Private

end SkewRestorationBash
