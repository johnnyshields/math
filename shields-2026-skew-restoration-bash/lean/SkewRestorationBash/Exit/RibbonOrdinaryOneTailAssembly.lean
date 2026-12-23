/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.RibbonPositiveWidthAssembly
import SkewRestorationBash.Exit.RibbonMixedTurn
import SkewRestorationBash.OrdinaryFrameTransport

/-!
# The ordinary one-tail exit: split and reductions

The one-tail exit is split as the two-tail exit is: some reflected pair of coarse source steps
differs, or none does.  The asymmetric exit reduces to the lower-only HH exit, which is the form
of the asymmetric chain, by half-turning (upper-only tails) and antitransposition (case (b)).
-/

namespace SkewRestorationBash

open SkewGluing MarkedInner SkewAreaInduction

/-- Some reflected pair of coarse source steps differs. -/
def OneTailAsymmetric (χ : Chart) : Prop :=
  ∃ j : ℕ, 0 < j ∧ j < span χ.D ∧
    ordinarySourceLiveBit χ.D j ≠ ordinarySourceLiveBit (rotate χ.D) j

/-- The asymmetric part of the one-tail obligation. -/
def RibbonOrdinaryOneTailAsymmetricExit : Prop :=
  ∀ (F H : Diagram) (χ : Chart), χ.IsSourceMinimal F → IsConnectedSkew H →
    cellSchur F = cellSchur H → SkewRibbonPeriod.interior χ.D = ∅ → χ.ω.W.Nonempty →
    χ.ω.IsOrdinaryOneTail → OneTailAsymmetric χ →
    ∃ ψ : Chart, ψ.IsProperLegal ∧ ψ.IsChartOf H

/-- The nonasymmetric part: every reflected pair of coarse steps agrees. -/
def RibbonOrdinaryOneTailNonAsymmetricExit : Prop :=
  ∀ (F H : Diagram) (χ : Chart), χ.IsSourceMinimal F → IsConnectedSkew H →
    cellSchur F = cellSchur H → SkewRibbonPeriod.interior χ.D = ∅ → χ.ω.W.Nonempty →
    χ.ω.IsOrdinaryOneTail → ¬ OneTailAsymmetric χ →
    ∃ ψ : Chart, ψ.IsProperLegal ∧ ψ.IsChartOf H

/-- The one-tail exit is the asymmetric exit together with the nonasymmetric exit. -/
theorem ribbonOrdinaryOneTailChartExit_of_split (ha : RibbonOrdinaryOneTailAsymmetricExit)
    (hb : RibbonOrdinaryOneTailNonAsymmetricExit) : RibbonOrdinaryOneTailChartExit := by
  intro F H χ hχ hH hs hI hW ho
  by_cases h : OneTailAsymmetric χ
  · exact ha F H χ hχ hH hs hI hW ho h
  · exact hb F H χ hχ hH hs hI hW ho h

/-- The lower-only HH asymmetric exit: the form of the asymmetric chain, phases \((s,0)\) with
\(s<w\), attachment case (a). -/
def RibbonOrdinaryOneTailLowerHHExit : Prop :=
  ∀ (F H : Diagram) (χ : Chart) (s : ℤ), χ.IsSourceMinimal F → IsConnectedSkew H →
    cellSchur F = cellSchur H → SkewRibbonPeriod.interior χ.D = ∅ → χ.ω.W.Nonempty →
    χ.ω.case = .a → χ.ω.IsPhases s 0 → s < χ.ω.widthZ → OneTailAsymmetric χ →
    ∃ ψ : Chart, ψ.IsProperLegal ∧ ψ.IsChartOf H ∧ ψ.ω.W.Nonempty

/-- HH, with the tail on either side. -/
theorem oneTail_hh_of_lower (hlow : RibbonOrdinaryOneTailLowerHHExit)
    {F H : Diagram} {χ : Chart} {s t : ℤ} (hχ : χ.IsSourceMinimal F) (hH : IsConnectedSkew H)
    (hs : cellSchur F = cellSchur H) (hI : SkewRibbonPeriod.interior χ.D = ∅)
    (hW : χ.ω.W.Nonempty) (hca : χ.ω.case = .a) (hph : χ.ω.IsPhases s t)
    (htail : s < χ.ω.widthZ ∧ t = 0 ∨ s = χ.ω.widthZ ∧ 0 < t) (hAs : OneTailAsymmetric χ) :
    ∃ ψ : Chart, ψ.IsProperLegal ∧ ψ.IsChartOf H ∧ ψ.ω.W.Nonempty := by
  rcases htail with ⟨hs1, rfl⟩ | ⟨rfl, ht⟩
  · exact hlow F H χ s hχ hH hs hI hW hca hph hs1 hAs
  · have hω : χ.ω.IsLegalNonempty := ⟨hχ.1.2.2.2, hW⟩
    have hph' := hω.isPhases_rotate hph
    rw [sub_self] at hph'
    have hω' : χ.rotate.ω.IsLegalNonempty := hω.rotate
    have hD := hχ.1.1
    have hD' := isConnectedSkew_rotate hD
    have hcard : (rotate χ.D).card = χ.D.card := by
      rw [SkewGluing.rotate, Finset.card_image_of_injective _ neg_injective]
    have hI' : SkewRibbonPeriod.interior (rotate χ.D) = ∅ := by
      rw [SkewRibbonPeriod.interior_eq_empty_iff_card_eq_span hD'.1, hcard, span_rotate]
      exact (SkewRibbonPeriod.interior_eq_empty_iff_card_eq_span hD.1).mp hI
    have hca' : χ.rotate.ω.case = .a := by
      change χ.ω.rotate.case = .a
      simp [MarkedInner.rotate_case, AttachCase.rotate, hca]
    have hAs' : OneTailAsymmetric χ.rotate := by
      obtain ⟨j, hj, hjM, hne⟩ := hAs
      refine ⟨j, hj, by change j < span (rotate χ.D); rw [span_rotate]; exact hjM, ?_⟩
      change ordinarySourceLiveBit (rotate χ.D) j ≠ ordinarySourceLiveBit (rotate (rotate χ.D)) j
      rw [SkewGluing.rotate_rotate]
      exact fun h => hne h.symm
    obtain ⟨ψ, hp, hc, hWψ⟩ := hlow (rotate F) (rotate H) χ.rotate (χ.ω.widthZ - t)
      (isSourceMinimal_rotate hχ) (isConnectedSkew_rotate hH)
      (by rw [cellSchur_rotate, cellSchur_rotate]; exact hs) hI' hω'.2 hca'
      hph' (by change χ.ω.widthZ - t < χ.ω.rotate.widthZ; rw [MarkedInner.widthZ_rotate]; omega) hAs'
    have hc' := TwoRoots.chart_rotate hp hc
    rw [SkewGluing.rotate_rotate] at hc'
    refine ⟨ψ.rotate, hp.rotate, hc', ?_⟩
    exact (show ψ.ω.IsLegalNonempty from ⟨hp.2.2.2, hWψ⟩).rotate.2

/-- The asymmetric one-tail exit from the lower-only HH exit: upper-only tails by the half-turn
and attachment case (b) by antitransposition. -/
theorem ribbonOrdinaryOneTailAsymmetricExit_of_lowerHH (hlow : RibbonOrdinaryOneTailLowerHHExit) :
    RibbonOrdinaryOneTailAsymmetricExit := by
  intro F H χ hχ hH hs hI hW ho hAs
  have hω : χ.ω.IsLegalNonempty := ⟨hχ.1.2.2.2, hW⟩
  obtain ⟨s, t, hph⟩ := hω.exists_phases
  obtain ⟨hord, htl⟩ := (isOrdinaryOneTail_iff_phases hph).mp ho
  rcases isOrdinary_iff_case.mp hord with hca | hcb
  · obtain ⟨ψ, h1, h2, -⟩ := oneTail_hh_of_lower hlow hχ hH hs hI hW hca hph htl hAs
    exact ⟨ψ, h1, h2⟩
  · obtain ⟨hmin, hD, -, -, hw, hcaseA, hleg, hPh⟩ := ordinary_vv_source_frame hχ hcb hW hph
    have hanti : cellSchur (antitranspose F) = cellSchur (antitranspose H) :=
      (ordinary_antitranspose_whole_eq_iff F H).mpr hs
    have htl' : s < χ.at.ω.widthZ ∧ t = 0 ∨ s = χ.at.ω.widthZ ∧ 0 < t := by
      rw [hw]; exact htl
    have hAs' : OneTailAsymmetric χ.at := by
      obtain ⟨j, hj, hjM, hne⟩ := hAs
      exact ⟨j, hj, by rw [hD]; exact hjM, by rw [hD]; exact hne⟩
    have hI' : SkewRibbonPeriod.interior χ.at.D = ∅ := by rw [hD]; exact hI
    obtain ⟨ψ, hproper, hChart, hWψ⟩ := oneTail_hh_of_lower hlow hmin
      (isConnectedSkew_antitranspose hH) hanti hI' hleg.2 hcaseA hPh htl' hAs'
    have hηH := FoldSupplied.at_chartOf hproper hChart
    rw [antitranspose_antitranspose] at hηH
    exact ⟨ψ.at, hproper.at hWψ, hηH⟩

/-- The empty-interior exit rests on five named obligations: the one-tail asymmetric exit (through
its lower-only HH form), the one-tail nonasymmetric exit, the two-tail asymmetric and balanced
exits, and the mixed exit. -/
theorem topologyChartExitAt_empty_of_split_cases (n : ℕ) (hlow : RibbonOrdinaryOneTailLowerHHExit)
    (hone : RibbonOrdinaryOneTailNonAsymmetricExit)
    (hta : RibbonOrdinaryTwoTailAsymmetricExit) (htb : RibbonOrdinaryTwoTailBalancedExit)
    (hmix : RibbonMixedChartExit) : TopologyChartExitAt n .empty :=
  topologyChartExitAt_empty_of_tail_cases n
    (ribbonOrdinaryOneTailChartExit_of_split
      (ribbonOrdinaryOneTailAsymmetricExit_of_lowerHH hlow) hone)
    (ribbonOrdinaryTwoTailChartExit_of_split hta htb) hmix

end SkewRestorationBash
