/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.LiveSiteExitAssembly
import SkewRestorationBash.Exit.OneTailSourceBoundary

/-!
# The all-east one-tail exit, conditional on the private return and the cap words

At a balanced one-tail source with every interior step east, the chart of the specified mate
follows from the same three inputs as at a live site: cap words calibrated against an overlap
\(U\) and slots \(x,y\), the interior pin words against \(U\), and the private stationarity.  The
all-east source has no live pin from which to read \(U\), so the overlap is part of the input.

The input is split along the paper's cases.  Write \(c\) for the start of the last square
component of the source cap (`source_window_increments` returns it with \(0<c<w\), so the terminal
span \(d=w-c\) is positive), and \(M\) for the number of grids.

* **Item 1** (`AllEastPrivateInput`): the private stationarity of the mate.  Content of
  `subsec:private-suffix-e30` and `subsec:private-suffix-e31`.  **Open.**
* **Item 2** (`AllEastWordsInput`, \(c\le d\), \(M\ge 3\)): the cap words and the pin words, from
  `rs:interior-cap-separation`.  **Open.**
* **Item 3** (\(d<c\)): the same, from the corresponding section for the large start.  **Open.**
* **Item 4** (\(M=2\)): the same, from `rs:symmetric-pivot`.  **Open.**
* **Item 5** (\(d=0\)): does not arise in the formal setting, because \(c<w\) holds for every
  all-east source with phases \((s,0)\), \(s<w\) (`source_window_increments`, so \(d>0\)).  The
  manuscript says both of the following.  In `rs:active-terminal-span`: "Positivity of \(d\) is
  automatic: a genuine one-tail keeps the actual row \(w\) but the full \(W\) has no actual column
  \(w\), so this component cannot be a unit."  At the end of `subsec:private-suffix-e31`: "The
  case where the top true cap component is a detached unit (\(d=0\)) is not supplied by
  `subsec:private-suffix-e30`--`subsec:private-suffix-e31`."  The second sentence is read as
  concerning another setting.

**Conditional on the four inputs.**  Intermediate form, not the delivered closer.

Sorry-free.
-/

namespace SkewRestorationBash

open SkewGluing SkewGluing.MarkedInner SkewAreaInduction
open SkewCoframeRigidity.Coframe (CohField)

section Inputs

/-- The hypotheses common to every all-east input: the lower-only HH entrance with the source
balanced and every interior step east. -/
def AllEastEntrance (H : Diagram) (χ : Chart) (s₀ : ℤ) (N : ℕ) : Prop :=
  χ.IsSourceMinimal (χ.ω.compose χ.D) ∧ IsConnectedSkew H ∧
    cellSchur (χ.ω.compose χ.D) = cellSchur H ∧ SkewRibbonPeriod.interior χ.D = ∅ ∧
    χ.ω.W.Nonempty ∧ χ.ω.case = .a ∧ χ.ω.IsPhases s₀ 0 ∧ s₀ < χ.ω.widthZ ∧
    span (χ.ω.compose χ.D) = N + 1 ∧ span H = N + 1 ∧ ¬ OneTailAsymmetric χ ∧ OneTailAllEast χ

/-- The cap words and pin words of the mate against an overlap \(U\) and slots \(x,y\): the data
the chart construction consumes besides the private stationarity. -/
def AllEastChartWords (H : Diagram) (χ : Chart) : Prop :=
  ∃ (U : Diagram) (x y : ℤ), IsConnectedSkew U ∧ span U = χ.ω.width ∧ 0 < x ∧
    x ≤ χ.ω.width ∧ 0 ≤ y ∧ y < χ.ω.width ∧
    OrdinaryCapCalibratedWords H U (span χ.D) χ.ω.period.toNat χ.ω.width x y ∧
    OrdinaryPinWords H U (span χ.D) χ.ω.period.toNat χ.ω.width x y

/-- **Item 1.**  The private stationarity of the specified mate at an all-east source.  This is the
content of the sections on the no-collar all-east true active terminal prime and on the repeated
marked and private words. -/
def AllEastPrivateInput : Prop :=
  ∀ (H : Diagram) (χ : Chart) (s₀ : ℤ) (N : ℕ), AllEastEntrance H χ s₀ N →
    OrdinaryPrivateStationary H χ.ω.period.toNat χ.ω.width

/-- **Items 2 to 4.**  The cap words and pin words, for the entrances whose terminal start \(c\),
terminal span \(d=w-c\) and grid count \(M\) satisfy `cond c d M`. -/
def AllEastWordsInput (cond : ℕ → ℕ → ℕ → Prop) : Prop :=
  ∀ (H : Diagram) (χ : Chart) (s₀ : ℤ) (N : ℕ), AllEastEntrance H χ s₀ N →
    ∀ c : Fin (χ.ω.width + 1),
      (∀ hcF : HasPhysicalSquareCutBefore (χ.ω.compose χ.D) (χ.ω.width + 1),
        BlockCorner.ReaderStart (OneTailActualCap.ofCut _ χ.ω.width hcF) c) →
      cond c.val (χ.ω.width - c.val) (span χ.D) → AllEastChartWords H χ

/-- Item 2: the start does not exceed the span, and there are at least three grids. -/
def AllEastInterior : ℕ → ℕ → ℕ → Prop := fun c d M => c ≤ d ∧ 3 ≤ M

/-- Item 3: the start exceeds the span. -/
def AllEastLargeStart : ℕ → ℕ → ℕ → Prop := fun c d _ => d < c

/-- Item 4: two grids. -/
def AllEastTwoGrids : ℕ → ℕ → ℕ → Prop := fun _ _ M => M = 2

/-- The three cases cover every entrance, because the source has at least two grids. -/
theorem all_east_cases {c d M : ℕ} (hM : 2 ≤ M) :
    AllEastInterior c d M ∨ AllEastLargeStart c d M ∨ AllEastTwoGrids c d M := by
  unfold AllEastInterior AllEastLargeStart AllEastTwoGrids
  omega

end Inputs

section Chart

/-- **The chart of the mate from the cap words, the pin words and the private stationarity, with
the overlap given.** -/
theorem ordinary_one_tail_chart_of_all_east_words {F H : Diagram} {χ : Chart}
    (hχ : χ.IsSourceMinimal F) (hW : χ.ω.W.Nonempty)
    (hI : SkewRibbonPeriod.interior χ.D = ∅) (hH : IsConnectedSkew H)
    (hEq : cellSchur F = cellSchur H) (hWords : AllEastChartWords H χ)
    (hpriv : OrdinaryPrivateStationary H χ.ω.period.toNat χ.ω.width) :
    ∃ ψ : Chart, ψ.IsProperLegal ∧ ψ.IsChartOf H ∧ ψ.ω.W.Nonempty := by
  obtain ⟨U, x, y, hU, hUw, hx0, hxw, hy0, hyw, hcal, hpins⟩ := hWords
  have hgrid := ordinary_one_tail_original_grid hχ hW hI hH hEq
  dsimp only at hgrid
  obtain ⟨hM, hw, hp, -, hN, -, -, hc, -⟩ := hgrid
  obtain ⟨η, hη, hηH, -, hWeq, -⟩ := ordinary_chart_of_cap_head_private_words hH hU hM hw hp hN
    hUw hc hx0 hxw hy0 hyw hcal.1 hcal.2 hpins hpriv
  refine ⟨η, hη, hηH, ?_⟩
  rw [hWeq]
  exact hU.2.1.image _

end Chart

section LowerHH

/-- The lower-only HH all-east exit (attachment case (a), phases `(s, 0)` with `s < w`). -/
def RibbonOrdinaryOneTailAllEastLowerHHExit : Prop :=
  ∀ (F H : Diagram) (χ : Chart) (s : ℤ), χ.IsSourceMinimal F → IsConnectedSkew H →
    cellSchur F = cellSchur H → SkewRibbonPeriod.interior χ.D = ∅ → χ.ω.W.Nonempty →
    χ.ω.case = .a → χ.ω.IsPhases s 0 → s < χ.ω.widthZ → ¬ OneTailAsymmetric χ →
    OneTailAllEast χ → ∃ ψ : Chart, ψ.IsProperLegal ∧ ψ.IsChartOf H ∧ ψ.ω.W.Nonempty

/-- **The lower-only HH all-east exit, conditional on the four inputs.** -/
theorem allEast_lowerHH_exit_of_items (hPriv : AllEastPrivateInput)
    (h2 : AllEastWordsInput AllEastInterior) (h3 : AllEastWordsInput AllEastLargeStart)
    (h4 : AllEastWordsInput AllEastTwoGrids) :
    RibbonOrdinaryOneTailAllEastLowerHHExit := by
  intro F H χ s hχ hH hEq hI hW hHH hph hshort hna hae
  obtain ⟨v, hv⟩ := hχ.2.1
  have ht : F = translate v (χ.ω.compose χ.D) := hv
  have hχ₀ : χ.IsSourceMinimal (χ.ω.compose χ.D) :=
    (Chart.isSourceMinimal_translate_iff χ (χ.ω.compose χ.D) v).mp (by rwa [← ht])
  have hF₀ : IsConnectedSkew (χ.ω.compose χ.D) := isConnectedSkew_of_isSourceMinimal hχ₀
  have hEq₀ : cellSchur (χ.ω.compose χ.D) = cellSchur H := by
    rw [ht, cellSchur_translate] at hEq
    exact hEq
  obtain ⟨N, hNF⟩ : ∃ N, span (χ.ω.compose χ.D) = N + 1 :=
    ⟨span (χ.ω.compose χ.D) - 1, by have := span_pos hF₀; omega⟩
  obtain ⟨hM, hw0, -, -, hSH, -, -, -, -⟩ := ordinary_one_tail_original_grid hχ₀ hW hI hH hEq₀
  have hNH : span H = N + 1 := by
    have := (span_eq_of_cellSchur_eq hF₀ hH hEq₀).symm
    omega
  have hent : AllEastEntrance H χ s N :=
    ⟨hχ₀, hH, hEq₀, hI, hW, hHH, hph, hshort, hNF, hNH, hna, hae⟩
  have hFTop := (oneTailOriginalRead (χ.ω.compose χ.D) hF₀ hNF false).top
  obtain ⟨c, hcR, -⟩ := source_window_increments hχ₀ hW hHH hI hph hshort hF₀ hNF hFTop hae
  have hwords : AllEastChartWords H χ := by
    rcases all_east_cases (c := c.val) (d := χ.ω.width - c.val) hM with h | h | h
    · exact h2 H χ s N hent c hcR h
    · exact h3 H χ s N hent c hcR h
    · exact h4 H χ s N hent c hcR h
  exact ordinary_one_tail_chart_of_all_east_words hχ₀ hW hI hH hEq₀ hwords
    (hPriv H χ s N hent)

end LowerHH

section Assembly

/-- Both tail sides, from the lower-tail all-east exit. -/
theorem allEast_hh_of_lower (hlow : RibbonOrdinaryOneTailAllEastLowerHHExit)
    {F H : Diagram} {χ : Chart} {s t : ℤ} (hχ : χ.IsSourceMinimal F) (hH : IsConnectedSkew H)
    (hs : cellSchur F = cellSchur H) (hI : SkewRibbonPeriod.interior χ.D = ∅)
    (hW : χ.ω.W.Nonempty) (hca : χ.ω.case = .a) (hph : χ.ω.IsPhases s t)
    (htail : s < χ.ω.widthZ ∧ t = 0 ∨ s = χ.ω.widthZ ∧ 0 < t) (hna : ¬ OneTailAsymmetric χ)
    (hae : OneTailAllEast χ) :
    ∃ ψ : Chart, ψ.IsProperLegal ∧ ψ.IsChartOf H ∧ ψ.ω.W.Nonempty := by
  rcases htail with ⟨hs1, rfl⟩ | ⟨rfl, ht⟩
  · exact hlow F H χ s hχ hH hs hI hW hca hph hs1 hna hae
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
    have hae' : OneTailAllEast χ.rotate := by
      intro j hj hjM
      change j < span (rotate χ.D) at hjM
      rw [span_rotate] at hjM
      obtain ⟨h1, h2⟩ := hae j hj hjM
      change ordinarySourceLiveBit (rotate χ.D) j = false ∧
        ordinarySourceLiveBit (rotate (rotate χ.D)) j = false
      rw [SkewGluing.rotate_rotate]
      exact ⟨h2, h1⟩
    obtain ⟨ψ, hp, hc, hWψ⟩ := hlow (rotate F) (rotate H) χ.rotate (χ.ω.widthZ - t)
      (isSourceMinimal_rotate hχ) (isConnectedSkew_rotate hH)
      (by rw [cellSchur_rotate, cellSchur_rotate]; exact hs) hI' hω'.2 hca'
      hph' (by change χ.ω.widthZ - t < χ.ω.rotate.widthZ; rw [MarkedInner.widthZ_rotate]; omega)
      hna' hae'
    have hc' := TwoRoots.chart_rotate hp hc
    rw [SkewGluing.rotate_rotate] at hc'
    refine ⟨ψ.rotate, hp.rotate, hc', ?_⟩
    exact (show ψ.ω.IsLegalNonempty from ⟨hp.2.2.2, hWψ⟩).rotate.2

/-- **The one-tail all-east exit from its lower-only HH form.** -/
theorem ribbonOrdinaryOneTailAllEastExit_of_lowerHH
    (hlow : RibbonOrdinaryOneTailAllEastLowerHHExit) : RibbonOrdinaryOneTailAllEastExit := by
  intro F H χ hχ hH hs hI hW ho hna hae
  have hω : χ.ω.IsLegalNonempty := ⟨hχ.1.2.2.2, hW⟩
  obtain ⟨s, t, hph⟩ := hω.exists_phases
  obtain ⟨hord, htl⟩ := (isOrdinaryOneTail_iff_phases hph).mp ho
  rcases isOrdinary_iff_case.mp hord with hca | hcb
  · obtain ⟨ψ, h1, h2, -⟩ := allEast_hh_of_lower hlow hχ hH hs hI hW hca hph htl hna hae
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
    have hae' : OneTailAllEast χ.at := by
      intro j hj hjM
      rw [hD] at hjM ⊢
      exact hae j hj hjM
    have hI' : SkewRibbonPeriod.interior χ.at.D = ∅ := by rw [hD]; exact hI
    obtain ⟨ψ, hproper, hChart, hWψ⟩ := allEast_hh_of_lower hlow hmin
      (isConnectedSkew_antitranspose hH) hanti hI' hleg.2 hcaseA hPh htl' hna' hae'
    have hηH := FoldSupplied.at_chartOf hproper hChart
    rw [antitranspose_antitranspose] at hηH
    exact ⟨ψ.at, hproper.at hWψ, hηH⟩

/-- **The one-tail all-east exit, conditional on the private stationarity and the cap words.**  Four
named inputs, each open: the private stationarity (items 1), and the cap words and pin words in
the three cases of the terminal start and the grid count (items 2 to 4).  Intermediate form. -/
theorem ribbonOrdinaryOneTailAllEastExit_of_items (hPriv : AllEastPrivateInput)
    (h2 : AllEastWordsInput AllEastInterior) (h3 : AllEastWordsInput AllEastLargeStart)
    (h4 : AllEastWordsInput AllEastTwoGrids) : RibbonOrdinaryOneTailAllEastExit :=
  ribbonOrdinaryOneTailAllEastExit_of_lowerHH (allEast_lowerHH_exit_of_items hPriv h2 h3 h4)

end Assembly

end SkewRestorationBash
