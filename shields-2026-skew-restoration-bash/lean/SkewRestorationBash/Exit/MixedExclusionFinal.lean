/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.MixedMarkedGradient
import SkewRestorationBash.Exit.MixedPivotsFinal

/-!
# The cap-move inputs of the mixed (c) mate from the ceiling and the marked exclusion

`mixed_c_cap_move_inputs_of_exclusion_forward` and `mixed_c_cap_move_inputs_of_exclusion_turned`
state the cap-move inputs of the mixed (c) chain, for either owner order, with two premises beyond
the structure of the chart: the ceiling `hceil` (the first band agrees with the cap window at the
owner corner) and `hMarkedExcluded`, the exclusion of a change of the interior marked windows at the
owner offset `d = w - c_owner`.

**The exclusion is not proved.**  `hMarkedExcluded` is `BalancedOffsetExcluded` for the marked
windows at the offset `d`: if no adjacent marked change has an entry above `d`, then none has an
entry at `d`.  It is the conclusion of the paper's energy argument at the terminal suffix, and
nothing in this file is a step toward it.  The marked gradient of the outer-stride bias is not a
premise: it is the half-sum of the two outer-stride first-row connection differences, which
vanishes above `d` and is nonzero at `d`, so that `hMarkedExcluded` is exactly the exclusion at its
greatest nonzero index (`mixed_c_marked_gradient_of_excluded_forward`).  The inequality
`hcd` (the owner start lies in the first half of the width) is the hypothesis of the short
commutant test.

Sorry-free.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction SkewRibbonPeriod SkewCornerDescent.Matrix
open SkewCoframeRigidity.Coframe (CohField)


set_option maxHeartbeats 3200000 in
/-- **The cap-move inputs of the mixed (c) mate, forward owner, from the ceiling and the marked
exclusion.**  The premises beyond the chart are the ceiling `hceil` and `hMarkedExcluded`, the
exclusion of a change of the interior marked windows at the offset `w - cf`.  The exclusion is
not proved. -/
theorem mixed_c_cap_move_inputs_of_exclusion_forward {χ : Chart} {H : Diagram} {N : ℕ}
    (hχ : χ.IsSourceMinimal (χ.ω.compose χ.D))
    (hW : χ.ω.W.Nonempty) (hc : χ.ω.case = .c) (hI : SkewRibbonPeriod.interior χ.D = ∅)
    {s t : ℤ} (hph : χ.ω.IsPhases s t) (ht0 : 0 < t)
    (hF : IsConnectedSkew (χ.ω.compose χ.D)) (hNF : span (χ.ω.compose χ.D) = N + 1)
    (hFTop : (cellProfile (χ.ω.compose χ.D)).2.xi 0 = ((N + 1 : ℕ) : ℤ))
    (hH : IsConnectedSkew H) (hs : cellSchur (χ.ω.compose χ.D) = cellSchur H)
    (hNH : span H = N + 1) (hHTop : (cellProfile H).2.xi 0 = ((N + 1 : ℕ) : ℤ))
    (hAE : ∀ j : ℕ, 0 < j → j < span χ.D → ordinarySourceLiveBit χ.D j = false)
    (hM3 : 3 ≤ span χ.D)
    (hcut : HasPhysicalSquareCutBefore (χ.ω.compose χ.D) (χ.ω.width + 1))
    (hcutr : HasPhysicalSquareCutBefore (rotate (χ.ω.compose χ.D)) (χ.ω.width + 1))
    {cf ct : Fin (χ.ω.width + 1)}
    (hcf : BlockCorner.ReaderStart (OneTailActualCap.ofCut (χ.ω.compose χ.D) χ.ω.width hcut) cf)
    (hct : BlockCorner.ReaderStart
      (OneTailActualCap.ofCut (rotate (χ.ω.compose χ.D)) χ.ω.width hcutr) ct)
    (htf : t < (cf.val : ℤ)) (hst : (χ.ω.width : ℤ) - s < ct.val) (hlt : cf.val < ct.val)
    (hceil : ∀ σ : Bool,
      oneTailBand (oneTailOriginalRead H hH hNH σ) χ.ω.period.toNat χ.ω.width 1 cf
          (Fin.last χ.ω.width) =
        noTailWindow (oneTailOriginalRead H hH hNH σ) 0 (χ.ω.width + 1) cf (Fin.last χ.ω.width))
    (hcd : cf.val ≤ χ.ω.width - cf.val)
    (hMarkedExcluded : BalancedOffsetExcluded
      (fun j => noTailWindow (oneTailOriginalRead H hH hNH false)
        (χ.ω.period.toNat + j * χ.ω.period.toNat) (χ.ω.width + 1))
      (span χ.D - 1) (χ.ω.width - cf.val)) :
    ∃ (g₁ g₂ : (PowerSeries CohField)ˣ)
      (Z₁ Z₂ C₁ C₂ : OrdinaryGapBoard (physicalRawMatrix (χ.ω.width + 1))),
      ∃ X Y L I R C : Finset ℤ, X.card = Y.card ∧
          (∀ i ∈ X, 0 ≤ i ∧ i ≤ (χ.ω.width : ℤ)) ∧ (∀ i ∈ Y, 0 ≤ i ∧ i ≤ (χ.ω.width : ℤ)) ∧
          (∀ i ∈ C, 0 ≤ i ∧ i ≤ (χ.ω.width : ℤ)) ∧ (0 : ℤ) ∉ C ∧
          MixedCapDeletes X Y L I ∧
          MixedCapKeepsRows (mixedReflectFlags (χ.ω.width : ℤ) Y)
            (mixedReflectFlags (χ.ω.width : ℤ) X) R C ∧
          (∀ k, 0 ≤ height X Y k) ∧ (∀ k, 0 ≤ height L I k) ∧ (∀ k, 0 ≤ height R C k) ∧
          mixedFlagWeight L I + mixedFlagWeight R C =
            mixedFlagWeight X Y +
              mixedFlagWeight (mixedReflectFlags (χ.ω.width : ℤ) Y)
                (mixedReflectFlags (χ.ω.width : ℤ) X) + (s - t - (χ.ω.width : ℤ)) := by
  obtain ⟨grad, hBias, hgz, hex⟩ := mixed_c_marked_gradient_of_excluded_forward hχ hW hc hI hph ht0 hF
    hNF hFTop hH hs hNH hHTop hAE hM3 hcut hcutr hcf hct htf hst hlt hMarkedExcluded
  obtain ⟨U, hU, hcN, hwN, hspanU, hprime⟩ := BlockCorner.source_terminal_prime hF hNF hcut hcf
  exact mixed_c_cap_move_inputs_of_ceiling_forward hχ hW hc hI hph ht0 hF hNF hFTop hH hs hNH hHTop
    hAE hM3 hcut hcutr hcf hct htf hst hlt U hU hcN hwN hspanU hprime hceil hcd grad hBias hgz hex

set_option maxHeartbeats 3200000 in
/-- **The cap-move inputs of the mixed (c) mate, turned owner, from the ceiling and the marked
exclusion.**  The premises beyond the chart are the ceiling `hceil` and `hMarkedExcluded`, the
exclusion of a change of the interior marked windows at the offset `w - ct`.  The exclusion is
not proved. -/
theorem mixed_c_cap_move_inputs_of_exclusion_turned {χ : Chart} {H : Diagram} {N : ℕ}
    (hχ : χ.IsSourceMinimal (χ.ω.compose χ.D))
    (hW : χ.ω.W.Nonempty) (hc : χ.ω.case = .c) (hI : SkewRibbonPeriod.interior χ.D = ∅)
    {s t : ℤ} (hph : χ.ω.IsPhases s t) (ht0 : 0 < t)
    (hF : IsConnectedSkew (χ.ω.compose χ.D)) (hNF : span (χ.ω.compose χ.D) = N + 1)
    (hFTop : (cellProfile (χ.ω.compose χ.D)).2.xi 0 = ((N + 1 : ℕ) : ℤ))
    (hH : IsConnectedSkew H) (hs : cellSchur (χ.ω.compose χ.D) = cellSchur H)
    (hNH : span H = N + 1) (hHTop : (cellProfile H).2.xi 0 = ((N + 1 : ℕ) : ℤ))
    (hAE : ∀ j : ℕ, 0 < j → j < span χ.D → ordinarySourceLiveBit χ.D j = false)
    (hM3 : 3 ≤ span χ.D)
    (hcut : HasPhysicalSquareCutBefore (χ.ω.compose χ.D) (χ.ω.width + 1))
    (hcutr : HasPhysicalSquareCutBefore (rotate (χ.ω.compose χ.D)) (χ.ω.width + 1))
    {cf ct : Fin (χ.ω.width + 1)}
    (hcf : BlockCorner.ReaderStart (OneTailActualCap.ofCut (χ.ω.compose χ.D) χ.ω.width hcut) cf)
    (hct : BlockCorner.ReaderStart
      (OneTailActualCap.ofCut (rotate (χ.ω.compose χ.D)) χ.ω.width hcutr) ct)
    (htf : t < (cf.val : ℤ)) (hst : (χ.ω.width : ℤ) - s < ct.val) (hlt : ct.val < cf.val)
    (hceil : ∀ σ : Bool,
      oneTailBand (oneTailOriginalRead H hH hNH σ) χ.ω.period.toNat χ.ω.width 1 ct
          (Fin.last χ.ω.width) =
        noTailWindow (oneTailOriginalRead H hH hNH σ) 0 (χ.ω.width + 1) ct (Fin.last χ.ω.width))
    (hcd : ct.val ≤ χ.ω.width - ct.val)
    (hMarkedExcluded : BalancedOffsetExcluded
      (fun j => noTailWindow (oneTailOriginalRead H hH hNH false)
        (χ.ω.period.toNat + j * χ.ω.period.toNat) (χ.ω.width + 1))
      (span χ.D - 1) (χ.ω.width - ct.val)) :
    ∃ (g₁ g₂ : (PowerSeries CohField)ˣ)
      (Z₁ Z₂ C₁ C₂ : OrdinaryGapBoard (physicalRawMatrix (χ.ω.width + 1))),
      ∃ X Y L I R C : Finset ℤ, X.card = Y.card ∧
          (∀ i ∈ X, 0 ≤ i ∧ i ≤ (χ.ω.width : ℤ)) ∧ (∀ i ∈ Y, 0 ≤ i ∧ i ≤ (χ.ω.width : ℤ)) ∧
          (∀ i ∈ C, 0 ≤ i ∧ i ≤ (χ.ω.width : ℤ)) ∧ (0 : ℤ) ∉ C ∧
          MixedCapDeletes X Y L I ∧
          MixedCapKeepsRows (mixedReflectFlags (χ.ω.width : ℤ) Y)
            (mixedReflectFlags (χ.ω.width : ℤ) X) R C ∧
          (∀ k, 0 ≤ height X Y k) ∧ (∀ k, 0 ≤ height L I k) ∧ (∀ k, 0 ≤ height R C k) ∧
          mixedFlagWeight L I + mixedFlagWeight R C =
            mixedFlagWeight X Y +
              mixedFlagWeight (mixedReflectFlags (χ.ω.width : ℤ) Y)
                (mixedReflectFlags (χ.ω.width : ℤ) X) + (s - t - (χ.ω.width : ℤ)) := by
  obtain ⟨grad, hBias, hgz, hex⟩ := mixed_c_marked_gradient_of_excluded_turned hχ hW hc hI hph ht0 hF
    hNF hFTop hH hs hNH hHTop hAE hM3 hcut hcutr hcf hct htf hst hlt hMarkedExcluded
  obtain ⟨U, hU, hcN, hwN, hspanU, hprime⟩ := BlockCorner.source_terminal_prime
    (isConnectedSkew_rotate hF) (span_rotate.trans hNF) hcutr hct
  exact mixed_c_cap_move_inputs_of_ceiling_turned hχ hW hc hI hph ht0 hF hNF hFTop hH hs hNH hHTop
    hAE hM3 hcut hcutr hcf hct htf hst hlt U hU hcN hwN hspanU hprime hceil hcd grad hBias hgz hex

end SkewRestorationBash
