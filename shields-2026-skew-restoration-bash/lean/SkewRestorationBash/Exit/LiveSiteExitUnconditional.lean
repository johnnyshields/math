/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.LiveSiteGradientRank
import SkewRestorationBash.Exit.AllEastGridData
import SkewRestorationBash.BalancedChangingPrimeBirthProof
import SkewRestorationBash.BalancedExclusionCap
import SkewRestorationBash.Exit.LiveSiteExitAssembly
import SkewRestorationBash.Exit.AllEastLargeStartWords

/-!
# The one-tail live-site exit, with no exclusion premise

The exclusion for the cap log-gradient at the greatest nonzero index is a theorem here, not a
hypothesis: the product birth of a changing prime (`balanced_changing_prime_birth_of_cap`), the
cap-rank equality (`caps_mapped_rank_eq`) and the stride link (`connection_stride_of_bands`) are all
supplied inside the exit, and `balanced_cap_gradient_excluded` assembles them.

Sorry-free.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewGluing SkewGluing.MarkedInner SkewAreaInduction
open SkewCoframeRigidity.Coframe (CohField)

/-- **The one-tail live-site exit.** -/
theorem ribbonOrdinaryOneTailLiveSiteExit_unconditional :
    RibbonOrdinaryOneTailLiveSiteExit := by
  apply ribbonOrdinaryOneTailLiveSiteExit_of_private
  intro H χ s₀ N hχ hH hEq hI hW hHH hph hshort hNF hNH hna hlive
  obtain ⟨hM, hw0, hpw, -, hSH, cF, cFr, cH, cHr⟩ := ordinary_one_tail_original_grid hχ hW hI hH hEq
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
  rcases hdis with hsp | ⟨Ra, Rb, Sa, Sb, X, r, hbands, hup, -, -, -, -, -, -, hcapA, -, -, -,
    hcapB, hturn⟩
  · exact absurd hsp hZero
  have hN : N + 1 = span χ.D * χ.ω.period.toNat + χ.ω.width := hNH.symm.trans hSH
  have hfit : ∀ k, 0 < k → k < span χ.D →
      k * χ.ω.period.toNat + (χ.ω.width + 1) ≤ N + 1 := by
    intro k hk hkM
    have := Nat.mul_le_mul_right χ.ω.period.toNat (show k + 1 ≤ span χ.D by omega)
    rw [Nat.add_mul, one_mul] at this
    omega
  have hcut : ∀ k, 0 < k → k < span χ.D →
      HasPhysicalSquareCutBefore (oneTailOriginalRead H hH hNH false).diagram
          (k * χ.ω.period.toNat + χ.ω.width + 1) ∧
        HasPhysicalSquareCutBefore (oneTailOriginalRead H hH hNH true).diagram
          (k * χ.ω.period.toNat + χ.ω.width + 1) := by
    intro k hk hkM
    exact ⟨cH.2 k hkM, cHr.2 k hkM⟩
  have hlink : ∀ k, 0 < k → k < span χ.D → ∀ (q : ℕ) (hq : q ≤ χ.ω.width),
      noTailConnection (oneTailOriginalRead H hH hNH false) (k * χ.ω.period.toNat) q 0 -
          noTailConnection (oneTailOriginalRead H hH hNH true) (k * χ.ω.period.toNat) q 0 =
        capLogGradient (OneTailActualCap.ofCut H χ.ω.width hd₀).physicalBoard
          (OneTailActualCap.ofCut (rotate H) χ.ω.width hd₁).physicalBoard
          ⟨q, Nat.lt_succ_of_le hq⟩ := by
    intro k hk hkM q hq
    have h := connection_stride_of_bands (p := χ.ω.period.toNat) (w := χ.ω.width)
      (M := span χ.D) (oneTailOriginalRead H hH hNH false) (oneTailOriginalRead H hH hNH true)
      ((mappedReading Ra).normalized (mappedReading Ra).zero.physicalInverse)
      ((mappedReading Rb).normalized (mappedReading Rb).zero.physicalInverse)
      (liveSiteCorrection Ra Rb) X (fun k => eloopBit (ordinarySourceLiveBit χ.D k)) hfit hcut
      hbands hup k hk hkM q
    rw [h]
    simp only [hq, ↓reduceDIte]
    rw [Matrix.sub_apply, ← hcapA, ← hcapB,
      ← mapped_pair_zero_gradient Ra Rb hturn ⟨q, Nat.lt_succ_of_le hq⟩]
  have hF : IsConnectedSkew (χ.ω.compose χ.D) := isConnectedSkew_of_isSourceMinimal hχ
  have hwpZ : (χ.ω.width : ℤ) < χ.ω.period := hω.width_lt_period
  have hgrid := balanced_grid_data_of_chart hχ hW hHH hI hph hH hEq hNF hNH
  have hrank := caps_mapped_rank_eq hU hUw hd₀ hd₁ hOB hOC
  have hExcl : BalancedGradientExcluded χ.ω χ.D H hH hNH
      (fun q => capLogGradient (OneTailActualCap.ofCut H χ.ω.width hd₀).physicalBoard
        (OneTailActualCap.ofCut (rotate H) χ.ω.width hd₁).physicalBoard q) :=
    balanced_cap_gradient_excluded hH hNH hd₀ hd₁ hF hEq hwpZ hrank
      (fun B hB _ _ _ => by
        have h1 := hlink 1 Nat.one_pos (by omega) B hB
        exact h1)
      hgrid (balanced_changing_prime_birth_of_cap hH hNH hd₀ hd₁ hω hχ.1.1)
  refine ordinary_private_stationary_of_marked_bands_gradient hω hp hph hχ.1.1 hI hM hH hEq hNF hNH
    ((mappedReading Ra).normalized (mappedReading Ra).zero.physicalInverse)
    ((mappedReading Rb).normalized (mappedReading Rb).zero.physicalInverse)
    (liveSiteCorrection Ra Rb) X (fun k => eloopBit (ordinarySourceLiveBit χ.D k))
    (fun q => capLogGradient (OneTailActualCap.ofCut H χ.ω.width hd₀).physicalBoard
      (OneTailActualCap.ofCut (rotate H) χ.ω.width hd₁).physicalBoard q)
    (fun q => ?_) hbands hup hExcl
  rw [← hcapA, ← hcapB, ← mapped_pair_zero_gradient Ra Rb hturn q]
  rfl


/-- **The nonasymmetric one-tail exit, with no premise.**  The live-site half is
`ribbonOrdinaryOneTailLiveSiteExit_unconditional` and the all-east half is
`ribbonOrdinaryOneTailAllEastExit_unconditional`. -/
theorem ribbonOrdinaryOneTailNonAsymmetricExit_unconditional :
    RibbonOrdinaryOneTailNonAsymmetricExit :=
  ribbonOrdinaryOneTailNonAsymmetricExit_of_liveSite ribbonOrdinaryOneTailLiveSiteExit_unconditional

/-- **The empty-interior topology exit, with the one-tail nonasymmetric exit discharged.**
Remaining inputs: the one-tail asymmetric exit (lower-only HH form), the two-tail asymmetric and
balanced exits, and the mixed exit. -/
theorem topologyChartExitAt_empty_of_oneTail_nonasymmetric (n : ℕ)
    (hlow : RibbonOrdinaryOneTailLowerHHExit)
    (hta : RibbonOrdinaryTwoTailAsymmetricExit) (htb : RibbonOrdinaryTwoTailBalancedExit)
    (hmix : RibbonMixedChartExit) : TopologyChartExitAt n .empty :=
  topologyChartExitAt_empty_of_liveSite_cases n hlow ribbonOrdinaryOneTailLiveSiteExit_unconditional
    hta htb hmix

end SkewRestorationBash
