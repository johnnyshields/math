/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.LiveSiteLowerHH

/-!
# The live-site exit from its lower-only HH form

The upper-tail case is the half-turn of the lower-tail case, and attachment case (b) is the
antitransposition of case (a), exactly as for the asymmetric exit.  Balance of the reflected source
steps and the existence of a live interior step are both preserved by the half-turn (the bit of the
turned coarse source at a step is the bit of the source there, by balance) and by the
antitransposition (which leaves the coarse source unchanged).

TODO-COPIED: `oneTail_hh_of_lower` and `ribbonOrdinaryOneTailAsymmetricExit_of_lowerHH`
(`RibbonOrdinaryOneTailAssembly.lean`), with the hypothesis `OneTailAsymmetric` replaced by
`¬OneTailAsymmetric` and `OneTailLiveSite`.

Sorry-free.
-/

namespace SkewRestorationBash

open SkewGluing MarkedInner SkewAreaInduction

section Assembly

/-- Both tail sides, from the lower-tail live-site exit. -/
theorem liveSite_hh_of_lower (hlow : RibbonOrdinaryOneTailLiveSiteLowerHHExit)
    {F H : Diagram} {χ : Chart} {s t : ℤ} (hχ : χ.IsSourceMinimal F) (hH : IsConnectedSkew H)
    (hs : cellSchur F = cellSchur H) (hI : SkewRibbonPeriod.interior χ.D = ∅)
    (hW : χ.ω.W.Nonempty) (hca : χ.ω.case = .a) (hph : χ.ω.IsPhases s t)
    (htail : s < χ.ω.widthZ ∧ t = 0 ∨ s = χ.ω.widthZ ∧ 0 < t) (hna : ¬ OneTailAsymmetric χ)
    (hlive : OneTailLiveSite χ) :
    ∃ ψ : Chart, ψ.IsProperLegal ∧ ψ.IsChartOf H ∧ ψ.ω.W.Nonempty := by
  rcases htail with ⟨hs1, rfl⟩ | ⟨rfl, ht⟩
  · exact hlow F H χ s hχ hH hs hI hW hca hph hs1 hna hlive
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
    have hna' : ¬ OneTailAsymmetric χ.rotate := by
      rintro ⟨j, hj, hjM, hne⟩
      apply hna
      refine ⟨j, hj, by change j < span (rotate χ.D) at hjM; rwa [span_rotate] at hjM, ?_⟩
      change ordinarySourceLiveBit (rotate χ.D) j ≠ ordinarySourceLiveBit (rotate (rotate χ.D)) j
        at hne
      rw [SkewGluing.rotate_rotate] at hne
      exact fun h => hne h.symm
    have hlive' : OneTailLiveSite χ.rotate := by
      obtain ⟨j, hj, hjM, hb⟩ := hlive
      refine ⟨j, hj, by change j < span (rotate χ.D); rw [span_rotate]; exact hjM, ?_⟩
      change ordinarySourceLiveBit (rotate χ.D) j = true
      by_contra hf
      apply hna
      refine ⟨j, hj, hjM, ?_⟩
      rw [hb]
      intro h
      exact hf h.symm
    obtain ⟨ψ, hp, hc, hWψ⟩ := hlow (rotate F) (rotate H) χ.rotate (χ.ω.widthZ - t)
      (isSourceMinimal_rotate hχ) (isConnectedSkew_rotate hH)
      (by rw [cellSchur_rotate, cellSchur_rotate]; exact hs) hI' hω'.2 hca'
      hph' (by change χ.ω.widthZ - t < χ.ω.rotate.widthZ; rw [MarkedInner.widthZ_rotate]; omega)
      hna' hlive'
    have hc' := TwoRoots.chart_rotate hp hc
    rw [SkewGluing.rotate_rotate] at hc'
    refine ⟨ψ.rotate, hp.rotate, hc', ?_⟩
    exact (show ψ.ω.IsLegalNonempty from ⟨hp.2.2.2, hWψ⟩).rotate.2

/-- **The one-tail live-site exit from its lower-only HH form.** -/
theorem ribbonOrdinaryOneTailLiveSiteExit_of_lowerHH
    (hlow : RibbonOrdinaryOneTailLiveSiteLowerHHExit) : RibbonOrdinaryOneTailLiveSiteExit := by
  intro F H χ hχ hH hs hI hW ho hna hlive
  have hω : χ.ω.IsLegalNonempty := ⟨hχ.1.2.2.2, hW⟩
  obtain ⟨s, t, hph⟩ := hω.exists_phases
  obtain ⟨hord, htl⟩ := (isOrdinaryOneTail_iff_phases hph).mp ho
  rcases isOrdinary_iff_case.mp hord with hca | hcb
  · obtain ⟨ψ, h1, h2, -⟩ := liveSite_hh_of_lower hlow hχ hH hs hI hW hca hph htl hna hlive
    exact ⟨ψ, h1, h2⟩
  · obtain ⟨hmin, hD, -, -, hw, hcaseA, hleg, hPh⟩ := ordinary_vv_source_frame hχ hcb hW hph
    have hanti : cellSchur (antitranspose F) = cellSchur (antitranspose H) :=
      (ordinary_antitranspose_whole_eq_iff F H).mpr hs
    have htl' : s < χ.at.ω.widthZ ∧ t = 0 ∨ s = χ.at.ω.widthZ ∧ 0 < t := by
      rw [hw]; exact htl
    have hna' : ¬ OneTailAsymmetric χ.at := by
      rintro ⟨j, hj, hjM, hne⟩
      apply hna
      exact ⟨j, hj, by rw [← hD]; exact hjM, by rw [← hD]; exact hne⟩
    have hlive' : OneTailLiveSite χ.at := by
      obtain ⟨j, hj, hjM, hb⟩ := hlive
      exact ⟨j, hj, by rw [hD]; exact hjM, by rw [hD]; exact hb⟩
    have hI' : SkewRibbonPeriod.interior χ.at.D = ∅ := by rw [hD]; exact hI
    obtain ⟨ψ, hproper, hChart, hWψ⟩ := liveSite_hh_of_lower hlow hmin
      (isConnectedSkew_antitranspose hH) hanti hI' hleg.2 hcaseA hPh htl' hna' hlive'
    have hηH := FoldSupplied.at_chartOf hproper hChart
    rw [antitranspose_antitranspose] at hηH
    exact ⟨ψ.at, hproper.at hWψ, hηH⟩

/-- **The one-tail live-site exit, conditional on the private stationarity of the mate.** -/
theorem ribbonOrdinaryOneTailLiveSiteExit_of_private
    (hPriv : ∀ (H : Diagram) (χ : Chart) (s₀ : ℤ) (N : ℕ),
      χ.IsSourceMinimal (χ.ω.compose χ.D) → IsConnectedSkew H →
      cellSchur (χ.ω.compose χ.D) = cellSchur H → SkewRibbonPeriod.interior χ.D = ∅ →
      χ.ω.W.Nonempty → χ.ω.case = .a → χ.ω.IsPhases s₀ 0 → s₀ < χ.ω.widthZ →
      span (χ.ω.compose χ.D) = N + 1 → span H = N + 1 → ¬ OneTailAsymmetric χ →
      OneTailLiveSite χ → OrdinaryPrivateStationary H χ.ω.period.toNat χ.ω.width) :
    RibbonOrdinaryOneTailLiveSiteExit :=
  ribbonOrdinaryOneTailLiveSiteExit_of_lowerHH (liveSite_lowerHH_exit_of_private hPriv)

end Assembly

end SkewRestorationBash
