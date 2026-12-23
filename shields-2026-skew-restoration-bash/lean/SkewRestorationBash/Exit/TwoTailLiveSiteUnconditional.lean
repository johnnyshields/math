/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.TwoTailLiveSitePrivate
import SkewRestorationBash.Exit.LiveSiteExitUnconditional

/-!
# The two-tail balanced live site, nonspanning zero board, with no exclusion premise

The exclusion at the active span is a theorem here: the product birth of a changing prime
(`balanced_changing_prime_birth_of_cap`), the cap-rank equality (`caps_mapped_rank_eq`) and the
stride link (`connection_stride_of_bands`) assemble through `balanced_cap_gradient_excluded` into
`BalancedGradientExcluded` for the cap log-gradient, and
`ordinary_private_stationary_of_marked_bands_gradient` returns the private stationarity of the mate.

Sorry-free.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewGluing SkewGluing.MarkedInner SkewAreaInduction
open SkewCoframeRigidity.Coframe (CohField)

/-- **Private stationarity of the mate at a two-tail balanced live site, nonspanning zero
board.** -/
theorem tt_private_stationary_unconditional {H : Diagram} {χ : Chart} {N : ℕ} {s₀ t : ℤ}
    (hχ : χ.IsSourceMinimal (χ.ω.compose χ.D)) (hW : χ.ω.W.Nonempty) (hHH : χ.ω.case = .a)
    (hI : SkewRibbonPeriod.interior χ.D = ∅) (hH : IsConnectedSkew H)
    (hs : cellSchur (χ.ω.compose χ.D) = cellSchur H) (hph : χ.ω.IsPhases s₀ t)
    (hTT : TwoTailSector χ.ω s₀ t)
    (hNF : span (χ.ω.compose χ.D) = N + 1) (hNH : span H = N + 1)
    {j₀ : ℕ} (hj₀ : 0 < j₀) (hjM₀ : j₀ < span χ.D)
    (hlf₀ : ordinarySourceLiveBit χ.D j₀ = true)
    (hna : ∀ j, 0 < j → j < span χ.D →
      ordinarySourceLiveBit χ.D j = ordinarySourceLiveBit (rotate χ.D) j) :
    OrdinaryPrivateStationary H χ.ω.period.toNat χ.ω.width := by
  have hshort := hTT.1
  obtain ⟨hM, hw0, hpw, -, hSH, cF, cFr, cH, cHr⟩ := ordinary_one_tail_original_grid hχ hW hI hH hs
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
  have hgrid := balanced_grid_data_of_chart hχ hW hHH hI hph hH hs hNF hNH
  have hrank := caps_mapped_rank_eq hU hUw hd₀ hd₁ hOB hOC
  have hExcl : BalancedGradientExcluded χ.ω χ.D H hH hNH
      (fun q => capLogGradient (OneTailActualCap.ofCut H χ.ω.width hd₀).physicalBoard
        (OneTailActualCap.ofCut (rotate H) χ.ω.width hd₁).physicalBoard q) :=
    balanced_cap_gradient_excluded hH hNH hd₀ hd₁ hF hs hwpZ hrank
      (fun B hB _ _ _ => hlink 1 Nat.one_pos (by omega) B hB)
      hgrid (balanced_changing_prime_birth_of_cap hH hNH hd₀ hd₁ hω hχ.1.1)
  refine ordinary_private_stationary_of_marked_bands_gradient hω hp hph hχ.1.1 hI hM hH hs hNF hNH
    ((mappedReading Ra).normalized (mappedReading Ra).zero.physicalInverse)
    ((mappedReading Rb).normalized (mappedReading Rb).zero.physicalInverse)
    (liveSiteCorrection Ra Rb) X (fun k => eloopBit (ordinarySourceLiveBit χ.D k))
    (fun q => capLogGradient (OneTailActualCap.ofCut H χ.ω.width hd₀).physicalBoard
      (OneTailActualCap.ofCut (rotate H) χ.ω.width hd₁).physicalBoard q)
    (fun q => ?_) hbands hup hExcl
  rw [← hcapA, ← hcapB, ← mapped_pair_zero_gradient Ra Rb hturn q]
  rfl

/-- **The chart of the mate at a two-tail balanced live site, nonspanning zero board.** -/
theorem tt_chart_of_balanced_live_site_unconditional {H : Diagram} {χ : Chart} {N : ℕ} {s₀ t : ℤ}
    (hχ : χ.IsSourceMinimal (χ.ω.compose χ.D)) (hW : χ.ω.W.Nonempty) (hHH : χ.ω.case = .a)
    (hI : SkewRibbonPeriod.interior χ.D = ∅) (hH : IsConnectedSkew H)
    (hs : cellSchur (χ.ω.compose χ.D) = cellSchur H) (hph : χ.ω.IsPhases s₀ t)
    (hTT : TwoTailSector χ.ω s₀ t)
    (hNF : span (χ.ω.compose χ.D) = N + 1) (hNH : span H = N + 1)
    {j₀ : ℕ} (hj₀ : 0 < j₀) (hjM₀ : j₀ < span χ.D)
    (hlf₀ : ordinarySourceLiveBit χ.D j₀ = true)
    (hna : ∀ j, 0 < j → j < span χ.D →
      ordinarySourceLiveBit χ.D j = ordinarySourceLiveBit (rotate χ.D) j) :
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
    (tt_private_stationary_unconditional hχ hW hHH hI hH hs hph hTT hNF hNH hj₀ hjM₀ hlf₀ hna)

end SkewRestorationBash
