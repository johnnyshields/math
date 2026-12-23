/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.MixedMarkedExclusionOfSpans
import SkewRestorationBash.Exit.MixedCommutantGap

/-!
# The cap-move inputs of the mixed (c) mate from the primes of larger span

`mixed_c_cap_move_inputs_of_spans_forward` and `mixed_c_cap_move_inputs_of_spans_turned` replace the
marked exclusion of `mixed_c_cap_move_inputs_of_exclusion_forward_mid` by the premises of the
residue argument of the all-east chain, in the same shapes:

* `hexact`, the exactness of the first-site occupancy counts of the two readings at the owner prime
  (the mixed analog of `mate_exact_cap_counts`; the order `b + 1 ≤ a` is derived, `a = b + 1` is
not);
* `hcornerU`, the regularity at every selected prime other than the owner prime of the difference of
  the two first-row corners of the mate at the offset `d` (the mixed analog of
  `all_east_cap_edge_hcc`);
* `hLarger`, the regularity at the selected primes of span above `d` of the offset-`d` entries of an
  adjacent marked change (the shape of `hLargerSpans` of
`all_east_marked_gradient_of_larger_spans`).

Everything else in the exclusion is derived: the interior stationarity of the owner occupancy, the
primes of span `d` and of span below `d`.  **None of the three premises is proved for the mixed
source.**  The premise `hmid` (empty when the owner start is at most `d`) is that of
`mixed_c_cap_move_inputs_of_exclusion_forward_mid`.

Sorry-free.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction SkewRibbonPeriod SkewCornerDescent.Matrix
  SkewCornerDescent.Matrix.SelectedCoordinate
open SkewCoframeRigidity.Coframe (CohField)

set_option maxHeartbeats 3200000 in
/-- **The cap-move inputs of the mixed (c) mate, forward owner, from the ceiling and the regularity
at
the primes of larger span.**  The premises `hexact`, `hcornerU` and `hLarger` are not proved for the
mixed source; the marked exclusion is derived from them. -/
theorem mixed_c_cap_move_inputs_of_spans_forward {χ : Chart} {H : Diagram} {N : ℕ}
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
    (hmid : (χ.ω.width - cf.val) < cf.val → CapDefectMid (oneTailOriginalRead H hH hNH false)
      χ.ω.period.toNat χ.ω.width cf.val (χ.ω.width - cf.val))
    (hexact : ∀ (U : Diagram) (hU : IsConnectedSkew U) (hcN : cf.val < N + 1)
      (hwN : χ.ω.width < N + 1) (hspanU : span U = (χ.ω.width - cf.val))
      (hprime : OrdinaryPlacedPrivatePrime (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF false)
        ⟨cf.val, hcN⟩ ⟨χ.ω.width, hwN⟩ (cellSchur U)) (σ : Bool),
      occCount (oneTailOriginalRead H hH hNH (!σ)) χ.ω.period.toNat (χ.ω.width - cf.val)
          (cellSchur U) χ.ω.width 0 + 1 ≤
        occCount (oneTailOriginalRead H hH hNH σ) χ.ω.period.toNat (χ.ω.width - cf.val)
          (cellSchur U) χ.ω.width 0 →
      occCount (oneTailOriginalRead H hH hNH σ) χ.ω.period.toNat (χ.ω.width - cf.val)
          (cellSchur U) χ.ω.width 0 =
        occCount (oneTailOriginalRead H hH hNH (!σ)) χ.ω.period.toNat (χ.ω.width - cf.val)
          (cellSchur U) χ.ω.width 0 + 1)
    (hcornerU : ∀ (U : Diagram) (hU : IsConnectedSkew U) (hcN : cf.val < N + 1)
      (hwN : χ.ω.width < N + 1) (hspanU : span U = (χ.ω.width - cf.val))
      (hprime : OrdinaryPlacedPrivatePrime (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF false)
        ⟨cf.val, hcN⟩ ⟨χ.ω.width, hwN⟩ (cellSchur U))
      (P : CornerGluing.Diagram) (hP : CornerGluing.IsConnectedSkew P)
      (cS : SelectedCoordinate P hP),
      CornerGluing.cellSchur P hP.1 ≠ CornerGluing.cellSchur U hU.1 →
      ∃ z, positiveRawEmbedding (cS.regularEmbedding z) =
        (noTailWindow (oneTailOriginalRead H hH hNH false) χ.ω.period.toNat (χ.ω.width + 1) -
          noTailWindow (oneTailOriginalRead H hH hNH true) χ.ω.period.toNat (χ.ω.width + 1))
          0 ⟨(χ.ω.width - cf.val), by have := cf.isLt; omega⟩)
    (hLarger : (∀ j, j + 1 < span χ.D - 1 → BalancedPrivateUpperCut (χ.ω.width - cf.val)
        (noTailWindow (oneTailOriginalRead H hH hNH false)
            (χ.ω.period.toNat + (j + 1) * χ.ω.period.toNat) (χ.ω.width + 1) -
          noTailWindow (oneTailOriginalRead H hH hNH false)
            (χ.ω.period.toNat + j * χ.ω.period.toNat) (χ.ω.width + 1))) →
      ∀ (P : CornerGluing.Diagram) (hP : CornerGluing.IsConnectedSkew P)
        (cS : SelectedCoordinate P hP), (χ.ω.width - cf.val) < CornerGluing.span P →
        ∀ j, j + 1 < span χ.D - 1 → ∀ i k : Fin (χ.ω.width + 1),
          k.val = i.val + (χ.ω.width - cf.val) →
          ∃ z, positiveRawEmbedding (cS.regularEmbedding z) =
            (noTailWindow (oneTailOriginalRead H hH hNH false)
                (χ.ω.period.toNat + (j + 1) * χ.ω.period.toNat) (χ.ω.width + 1) -
              noTailWindow (oneTailOriginalRead H hH hNH false)
                (χ.ω.period.toNat + j * χ.ω.period.toNat) (χ.ω.width + 1)) i k) :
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
  classical
  have hc1 := cf.isLt
  have hc0 := hcf.pos
  have hcw := hcf.lt
  obtain ⟨U, hU, hcN, hwN, hspanU, hprime, σ, h1, hmin, hpair, -⟩ :=
    mixed_owner_package_forward hχ hW hc hI hph ht0 hF hNF hFTop hH hs hNH hHTop hAE hcut hcutr hcf
      hct htf hst hlt
  have hint := mixed_occupancy_interior_stationary_of_pair hχ hW hI hNF hH hs hNH
    (d := (χ.ω.width - cf.val)) (by omega) (by omega) U σ hmin h1 (hexact U hU hcN hwN hspanU
        hprime σ) hpair
  have hexcl := mixed_marked_exclusion_of_larger_spans hχ hW hc hI hph hF hNF hH hs hNH hAE
    (d := (χ.ω.width - cf.val)) (by omega) (by omega) U hU hspanU hint (hcornerU U hU hcN hwN
        hspanU hprime)
    hLarger
  exact mixed_c_cap_move_inputs_of_exclusion_forward_mid hχ hW hc hI hph ht0 hF hNF hFTop hH hs hNH
    hHTop hAE hM3 hcut hcutr hcf hct htf hst hlt hceil hmid hexcl

set_option maxHeartbeats 3200000 in
/-- **The cap-move inputs of the mixed (c) mate, turned owner, from the ceiling and the regularity
at
the primes of larger span.**  The premises `hexact`, `hcornerU` and `hLarger` are not proved for the
mixed source; the marked exclusion is derived from them. -/
theorem mixed_c_cap_move_inputs_of_spans_turned {χ : Chart} {H : Diagram} {N : ℕ}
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
    (hmid : (χ.ω.width - ct.val) < ct.val → CapDefectMid (oneTailOriginalRead H hH hNH false)
      χ.ω.period.toNat χ.ω.width ct.val (χ.ω.width - ct.val))
    (hexact : ∀ (U : Diagram) (hU : IsConnectedSkew U) (hcN : ct.val < N + 1)
      (hwN : χ.ω.width < N + 1) (hspanU : span U = (χ.ω.width - ct.val))
      (hprime : OrdinaryPlacedPrivatePrime (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF true)
        ⟨ct.val, hcN⟩ ⟨χ.ω.width, hwN⟩ (cellSchur U)) (σ : Bool),
      occCount (oneTailOriginalRead H hH hNH (!σ)) χ.ω.period.toNat (χ.ω.width - ct.val)
          (cellSchur U) χ.ω.width 0 + 1 ≤
        occCount (oneTailOriginalRead H hH hNH σ) χ.ω.period.toNat (χ.ω.width - ct.val)
          (cellSchur U) χ.ω.width 0 →
      occCount (oneTailOriginalRead H hH hNH σ) χ.ω.period.toNat (χ.ω.width - ct.val)
          (cellSchur U) χ.ω.width 0 =
        occCount (oneTailOriginalRead H hH hNH (!σ)) χ.ω.period.toNat (χ.ω.width - ct.val)
          (cellSchur U) χ.ω.width 0 + 1)
    (hcornerU : ∀ (U : Diagram) (hU : IsConnectedSkew U) (hcN : ct.val < N + 1)
      (hwN : χ.ω.width < N + 1) (hspanU : span U = (χ.ω.width - ct.val))
      (hprime : OrdinaryPlacedPrivatePrime (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF true)
        ⟨ct.val, hcN⟩ ⟨χ.ω.width, hwN⟩ (cellSchur U))
      (P : CornerGluing.Diagram) (hP : CornerGluing.IsConnectedSkew P)
      (cS : SelectedCoordinate P hP),
      CornerGluing.cellSchur P hP.1 ≠ CornerGluing.cellSchur U hU.1 →
      ∃ z, positiveRawEmbedding (cS.regularEmbedding z) =
        (noTailWindow (oneTailOriginalRead H hH hNH false) χ.ω.period.toNat (χ.ω.width + 1) -
          noTailWindow (oneTailOriginalRead H hH hNH true) χ.ω.period.toNat (χ.ω.width + 1))
          0 ⟨(χ.ω.width - ct.val), by have := ct.isLt; omega⟩)
    (hLarger : (∀ j, j + 1 < span χ.D - 1 → BalancedPrivateUpperCut (χ.ω.width - ct.val)
        (noTailWindow (oneTailOriginalRead H hH hNH false)
            (χ.ω.period.toNat + (j + 1) * χ.ω.period.toNat) (χ.ω.width + 1) -
          noTailWindow (oneTailOriginalRead H hH hNH false)
            (χ.ω.period.toNat + j * χ.ω.period.toNat) (χ.ω.width + 1))) →
      ∀ (P : CornerGluing.Diagram) (hP : CornerGluing.IsConnectedSkew P)
        (cS : SelectedCoordinate P hP), (χ.ω.width - ct.val) < CornerGluing.span P →
        ∀ j, j + 1 < span χ.D - 1 → ∀ i k : Fin (χ.ω.width + 1),
          k.val = i.val + (χ.ω.width - ct.val) →
          ∃ z, positiveRawEmbedding (cS.regularEmbedding z) =
            (noTailWindow (oneTailOriginalRead H hH hNH false)
                (χ.ω.period.toNat + (j + 1) * χ.ω.period.toNat) (χ.ω.width + 1) -
              noTailWindow (oneTailOriginalRead H hH hNH false)
                (χ.ω.period.toNat + j * χ.ω.period.toNat) (χ.ω.width + 1)) i k) :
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
  classical
  have hc1 := ct.isLt
  have hc0 := hct.pos
  have hcw := hct.lt
  obtain ⟨U, hU, hcN, hwN, hspanU, hprime, σ, h1, hmin, hpair, -⟩ :=
    mixed_owner_package_turned hχ hW hc hI hph ht0 hF hNF hFTop hH hs hNH hHTop hAE hcut hcutr hcf
      hct htf hst hlt
  have hint := mixed_occupancy_interior_stationary_of_pair hχ hW hI hNF hH hs hNH
    (d := (χ.ω.width - ct.val)) (by omega) (by omega) U σ hmin h1 (hexact U hU hcN hwN hspanU
        hprime σ) hpair
  have hexcl := mixed_marked_exclusion_of_larger_spans hχ hW hc hI hph hF hNF hH hs hNH hAE
    (d := (χ.ω.width - ct.val)) (by omega) (by omega) U hU hspanU hint (hcornerU U hU hcN hwN
        hspanU hprime)
    hLarger
  exact mixed_c_cap_move_inputs_of_exclusion_turned_mid hχ hW hc hI hph ht0 hF hNF hFTop hH hs hNH
    hHTop hAE hM3 hcut hcutr hcf hct htf hst hlt hceil hmid hexcl

end SkewRestorationBash
