/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.LiveSiteGradient
import SkewRestorationBash.BalancedCapRank

/-!
# The live-site exit, with the cap-rank equality supplied

The same exit as `ribbonOrdinaryOneTailLiveSiteExit_of_gradient_excluded`, where the exclusion
hypothesis also receives the equality of the ranks of the two mapped caps.  The equality is supplied
inside the exit from the omitted-row flags of the calibrated caps by `caps_mapped_rank_eq`.

**Conditional on `BalancedGradientExcluded` for the cap gradient.**  Intermediate form, not the
delivered closer.

Sorry-free.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewGluing SkewGluing.MarkedInner SkewAreaInduction
open SkewCoframeRigidity.Coframe (CohField)

section Exit

/-- **The one-tail live-site exit, conditional on the exclusion for the cap log-gradient.**  The
hypothesis is the exclusion at the greatest nonzero index of the cap log-gradient of \(H\) and its
rotation: if that gradient has a greatest nonzero index \(B\), then no adjacent private difference
of the first reading changes at offset \(B\) once none changes above it.  Intermediate form,
superseded by `ribbonOrdinaryOneTailLiveSiteExit_unconditional`, which proves the exclusion instead
of assuming it. -/
theorem ribbonOrdinaryOneTailLiveSiteExit_of_gradient_excluded_rank
    (hExcl : ∀ (H : Diagram) (χ : Chart) (N : ℕ) (hH : IsConnectedSkew H) (hNH : span H = N + 1)
      (hd₀ : HasPhysicalSquareCutBefore H (χ.ω.width + 1))
      (hd₁ : HasPhysicalSquareCutBefore (rotate H) (χ.ω.width + 1))
      (_hrank : (((OneTailActualCap.ofCut H χ.ω.width hd₀).physicalBoard).mapBy
          (positiveRawEmbedding : PhysicalCoframeField →+* CohField)
          (one_tail_raw_before_pole_map χ.ω.width)).rank =
        (((OneTailActualCap.ofCut (rotate H) χ.ω.width hd₁).physicalBoard).mapBy
          (positiveRawEmbedding : PhysicalCoframeField →+* CohField)
          (one_tail_raw_before_pole_map χ.ω.width)).rank),
      BalancedGradientExcluded χ.ω χ.D H hH hNH
        (fun q => capLogGradient (OneTailActualCap.ofCut H χ.ω.width hd₀).physicalBoard
          (OneTailActualCap.ofCut (rotate H) χ.ω.width hd₁).physicalBoard q)) :
    RibbonOrdinaryOneTailLiveSiteExit := by
  apply ribbonOrdinaryOneTailLiveSiteExit_of_private
  intro H χ s₀ N hχ hH hEq hI hW hHH hph hshort hNF hNH hna hlive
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
  rcases hdis with hsp | ⟨Ra, Rb, Sa, Sb, X, r, hbands, hup, -, -, -, -, -, -, hcapA, -, -, -,
    hcapB, hturn⟩
  · exact absurd hsp hZero
  refine ordinary_private_stationary_of_marked_bands_gradient hω hp hph hχ.1.1 hI hM hH hEq hNF hNH
    ((mappedReading Ra).normalized (mappedReading Ra).zero.physicalInverse)
    ((mappedReading Rb).normalized (mappedReading Rb).zero.physicalInverse)
    (liveSiteCorrection Ra Rb) X (fun k => eloopBit (ordinarySourceLiveBit χ.D k))
    (fun q => capLogGradient (OneTailActualCap.ofCut H χ.ω.width hd₀).physicalBoard
      (OneTailActualCap.ofCut (rotate H) χ.ω.width hd₁).physicalBoard q)
    (fun q => ?_) hbands hup
    (hExcl H χ N hH hNH hd₀ hd₁ (caps_mapped_rank_eq hU hUw hd₀ hd₁ hOB hOC))
  rw [← hcapA, ← hcapB, ← mapped_pair_zero_gradient Ra Rb hturn q]
  rfl


/-- **The same exit, with the single-stride connection link supplied.**  The exclusion hypothesis
also receives, at every interior grid `k` and offset `q ≤ w`, the equality of the first-row
difference of the two connections with the cap log-gradient `d q`.  This is what ties the stride-one
coefficient of the private energy to `d`.   The
hypothesis is the exclusion at the greatest nonzero index of the cap log-gradient of \(H\) and its
rotation: if that gradient has a greatest nonzero index \(B\), then no adjacent private difference
of the first reading changes at offset \(B\) once none changes above it.  Intermediate form,
superseded by `ribbonOrdinaryOneTailLiveSiteExit_unconditional`, which proves the exclusion instead
of assuming it. -/
theorem ribbonOrdinaryOneTailLiveSiteExit_of_gradient_excluded_link
    (hExcl : ∀ (H : Diagram) (χ : Chart) (N : ℕ) (hH : IsConnectedSkew H) (hNH : span H = N + 1)
      (hd₀ : HasPhysicalSquareCutBefore H (χ.ω.width + 1))
      (hd₁ : HasPhysicalSquareCutBefore (rotate H) (χ.ω.width + 1))
      (_hrank : (((OneTailActualCap.ofCut H χ.ω.width hd₀).physicalBoard).mapBy
          (positiveRawEmbedding : PhysicalCoframeField →+* CohField)
          (one_tail_raw_before_pole_map χ.ω.width)).rank =
        (((OneTailActualCap.ofCut (rotate H) χ.ω.width hd₁).physicalBoard).mapBy
          (positiveRawEmbedding : PhysicalCoframeField →+* CohField)
          (one_tail_raw_before_pole_map χ.ω.width)).rank)
      (_hlink : ∀ k, 0 < k → k < span χ.D → ∀ (q : ℕ) (hq : q ≤ χ.ω.width),
        noTailConnection (oneTailOriginalRead H hH hNH false) (k * χ.ω.period.toNat) q 0 -
            noTailConnection (oneTailOriginalRead H hH hNH true) (k * χ.ω.period.toNat) q 0 =
          capLogGradient (OneTailActualCap.ofCut H χ.ω.width hd₀).physicalBoard
            (OneTailActualCap.ofCut (rotate H) χ.ω.width hd₁).physicalBoard
            ⟨q, Nat.lt_succ_of_le hq⟩),
      BalancedGradientExcluded χ.ω χ.D H hH hNH
        (fun q => capLogGradient (OneTailActualCap.ofCut H χ.ω.width hd₀).physicalBoard
          (OneTailActualCap.ofCut (rotate H) χ.ω.width hd₁).physicalBoard q)) :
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
    rw [h, dif_pos hq, Matrix.sub_apply, ← hcapA, ← hcapB,
      ← mapped_pair_zero_gradient Ra Rb hturn ⟨q, Nat.lt_succ_of_le hq⟩]
  refine ordinary_private_stationary_of_marked_bands_gradient hω hp hph hχ.1.1 hI hM hH hEq hNF hNH
    ((mappedReading Ra).normalized (mappedReading Ra).zero.physicalInverse)
    ((mappedReading Rb).normalized (mappedReading Rb).zero.physicalInverse)
    (liveSiteCorrection Ra Rb) X (fun k => eloopBit (ordinarySourceLiveBit χ.D k))
    (fun q => capLogGradient (OneTailActualCap.ofCut H χ.ω.width hd₀).physicalBoard
      (OneTailActualCap.ofCut (rotate H) χ.ω.width hd₁).physicalBoard q)
    (fun q => ?_) hbands hup
    (hExcl H χ N hH hNH hd₀ hd₁ (caps_mapped_rank_eq hU hUw hd₀ hd₁ hOB hOC) hlink)
  rw [← hcapA, ← hcapB, ← mapped_pair_zero_gradient Ra Rb hturn q]
  rfl

end Exit

end SkewRestorationBash
