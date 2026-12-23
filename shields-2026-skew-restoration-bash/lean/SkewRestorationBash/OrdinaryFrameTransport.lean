/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewGluing.Coding.Reversal
import SkewGluing.Decoder.Words
import SkewGluing.FoldSupplied.HypAnti
import SkewRestorationBash.ChartReceipt

/-!
# Whole antitransposition for the ordinary ribbon exit

In `rs:low-result`, the HH comparison is on the actual antitransposes of both
specified originals. The companion chart isometry keeps the outer of a
positive marked chart and transports the entire mark. To prove that the
transported source is still minimal, competitors of every attachment case
must be transported back; EMPTY uses its canonical horizontal gauge.
The prescribed fiber in `rs:fiber` is taken in the original frame only
once a proper chart of the specified original mate has returned.
-/

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction

/-- Transport any actual chart back from the antitransposed parent. A
positive mark is transported by the companion isometry, including mixed
supplements; an EMPTY mark is restored in its legal horizontal gauge. -/
theorem exists_original_chart_of_antitranspose {H : Diagram} {ψ : Chart}
    (hψ : ψ.IsProperLegal) (hψH : ψ.IsChartOf (antitranspose H)) :
    ∃ η : Chart, η.IsProperLegal ∧ η.IsChartOf H ∧
      η.period = ψ.period ∧ η.ω.width = ψ.ω.width := by
  by_cases hw : ψ.ω.W.Nonempty
  · have h := FoldSupplied.at_chartOf hψ hψH
    rw [antitranspose_antitranspose] at h
    exact ⟨ψ.at, hψ.at hw, h, ψ.at_period, MarkedInner.width_anti ψ.ω⟩
  · have hW := Finset.not_nonempty_iff_eq_empty.mp hw
    obtain ⟨hη, hηH, hp⟩ := FoldSupplied.emptyAt_spec hψ hW hψH
    refine ⟨FoldSupplied.emptyAt ψ, hη, hηH, hp, ?_⟩
    have hZ : (FoldSupplied.emptyAt ψ).ω.W = ∅ := rfl
    rw [MarkedInner.width_eq_zero_of_eq_empty hZ, MarkedInner.width_eq_zero_of_eq_empty hW]

private theorem ordinary_at_score (χ : Chart) : χ.at.score = χ.score := by
  change toLex (χ.ω.anti.width, span χ.ω.anti.E) = toLex (χ.ω.width, span χ.ω.E)
  rw [MarkedInner.width_anti, MarkedInner.anti_E, span_antitranspose]

/-- The literal transported source is a minimum over all proper charts of
its new parent, not only over ordinary charts of positive width. -/
theorem ordinary_source_minimal_antitranspose {F : Diagram} {χ : Chart}
    (hχ : χ.IsSourceMinimal F) (hW : χ.ω.W.Nonempty) :
    χ.at.IsSourceMinimal (antitranspose F) := by
  refine ⟨hχ.1.at hW, FoldSupplied.at_chartOf hχ.1 hχ.2.1, ?_⟩
  intro ψ hψ hψF
  obtain ⟨η, hη, hηF, hp, _⟩ := exists_original_chart_of_antitranspose hψ hψF
  have hscore : η.score = ψ.score := by
    rw [hη.score_eq hηF, hψ.score_eq hψF, hp, span_antitranspose]
  rw [ordinary_at_score, ← hscore]
  exact hχ.2.2 η hη hηF

/-- A nonline inner stays nonline after whole antitransposition. -/
theorem ordinary_nonline_antitranspose {ω : MarkedInner} (h : ¬ LineInner ω) :
    ¬ LineInner ω.anti := by
  intro hline
  change IsRowDiagram (antitranspose ω.E) ∨ IsColumnDiagram (antitranspose ω.E) at hline
  apply h
  rcases hline with ⟨r, hr⟩ | hcol
  · right
    refine ⟨-r, fun x hx => ?_⟩
    have hh := hr (atVec x) (mem_antitranspose'.mpr (by rw [atVec_atVec]; exact hx))
    change -x.2 = r at hh
    omega
  · left
    have hh := isRowDiagram_antitranspose hcol
    rwa [antitranspose_antitranspose] at hh

/-- The complete closed words of the same specified diagram are exchanged
and complemented at the same physical index, including both extremes.
Their height difference is unchanged. This is not the half-turn read. -/
theorem ordinary_closed_words_antitranspose {P : Diagram} (hP : IsConnectedSkew P)
    {k : ℤ} (hk₀ : 0 ≤ k) (hk₁ : k ≤ (span P : ℤ)) :
    Xw (antitranspose P) k = 1 - Yw P k ∧
      Yw (antitranspose P) k = 1 - Xw P k ∧ hwd (antitranspose P) k = hwd P k :=
  ⟨Xw_antitranspose hP hk₀ hk₁, Yw_antitranspose hP hk₀ hk₁,
    hwd_antitranspose hP hk₀ hk₁⟩

/-- On an actual isolated common seat, antitransposition exchanges the
occupied unit with the vacancy. The cut heights bounding that seat are
unchanged by `ordinary_closed_words_antitranspose`. -/
theorem ordinary_common_seat_antitranspose {P : Diagram} (hP : IsConnectedSkew P)
    {k : ℤ} (hk₀ : 0 ≤ k) (hk₁ : k ≤ (span P : ℤ)) :
    (Xw (antitranspose P) k = 1 ∧ Yw (antitranspose P) k = 1 ↔
      Xw P k = 0 ∧ Yw P k = 0) ∧
    (Xw (antitranspose P) k = 0 ∧ Yw (antitranspose P) k = 0 ↔
      Xw P k = 1 ∧ Yw P k = 1) := by
  obtain ⟨hX, hY, _⟩ := ordinary_closed_words_antitranspose hP hk₀ hk₁
  rw [hX, hY]
  constructor <;> constructor <;> rintro ⟨hx, hy⟩ <;> exact ⟨by omega, by omega⟩

/-- The geometric contact pair is unchanged by antitransposition. In the
self-turn of the same mark it is instead `(w - t, w - s)`. -/
theorem ordinary_contact_frames {ω : MarkedInner} (h : ω.IsLegalNonempty) {s t : ℤ}
    (hph : ω.IsPhases s t) :
    ω.anti.IsPhases s t ∧ ω.rotate.IsPhases (ω.widthZ - t) (ω.widthZ - s) :=
  ⟨h.isPhases_anti hph, h.isPhases_rotate hph⟩

/-- The actual whole functions are compared after applying the Schur
involution to both originals, not by identifying either function with
its own involute. -/
theorem ordinary_antitranspose_whole_eq_iff (F H : Diagram) :
    cellSchur (antitranspose F) = cellSchur (antitranspose H) ↔ cellSchur F = cellSchur H := by
  rw [cellSchur_antitranspose, cellSchur_antitranspose]
  constructor
  · intro he
    exact schurInvolution_involutive.injective he
  · exact congrArg (fun Q => schurInvolution Q)

/-- The positive VV source becomes a literal HH source: same outer, same
width and period, same physical contacts. The marked inner in this chart
is the actual full `ω.anti`, whose legality includes its hatted guard. -/
theorem ordinary_vv_source_frame {F : Diagram} {χ : Chart} (hχ : χ.IsSourceMinimal F)
    (hVV : χ.ω.case = .b) (hW : χ.ω.W.Nonempty) {s t : ℤ} (hph : χ.ω.IsPhases s t) :
    χ.at.IsSourceMinimal (antitranspose F) ∧ χ.at.D = χ.D ∧ χ.at.ω = χ.ω.anti ∧
      χ.at.period = χ.period ∧ χ.at.ω.widthZ = χ.ω.widthZ ∧ χ.at.ω.case = .a ∧
      χ.at.ω.IsLegalNonempty ∧ χ.at.ω.IsPhases s t := by
  have hleg : χ.ω.IsLegalNonempty := ⟨hχ.1.2.2.2, hW⟩
  have hHH : χ.at.ω.case = .a := by
    change χ.ω.case.anti = .a
    rw [hVV]
    rfl
  exact ⟨ordinary_source_minimal_antitranspose hχ hW, rfl, rfl, χ.at_period,
    MarkedInner.widthZ_anti χ.ω, hHH, hleg.anti, hleg.isPhases_anti hph⟩

/-- Recover the original prescribed fiber only after transporting an
actual chart to the original specified mate. Neither a claim about a third
representative nor an identification of fiber keys by raw equality is used. -/
theorem ordinary_original_fiber_of_antitransposed_chart {n : ℕ} (hJ : JointPackage n)
    {F H : Diagram} {χ ψ : Chart} (hχ : χ.IsSourceMinimal F) (hH : IsConnectedSkew H)
    (hs : cellSchur F = cellSchur H) (hn : F.card = n + 1)
    (hψ : ψ.IsProperLegal) (hψH : ψ.IsChartOf (antitranspose H)) :
    ∃ η : Chart, η.IsProperLegal ∧ η.IsChartOf H ∧ η.period = ψ.period ∧
      η.ω.width = ψ.ω.width ∧ (2 ≤ η.D.card ∧ η.D.card < n + 1) ∧
      (2 ≤ η.ω.E.card ∧ η.ω.E.card < n + 1) ∧
      H ∈ fiberClass cellSchur χ.ω (cellSchur χ.D) := by
  obtain ⟨η, hη, hηH, hp, hw⟩ := exists_original_chart_of_antitranspose hψ hψH
  have hHn : H.card = n + 1 :=
    (SkewAreaInduction.card_eq_of_cellSchur_eq
      (isConnectedSkew_of_isSourceMinimal hχ) hH hs).symm.trans hn
  refine ⟨η, hη, hηH, hp, hw, ⟨hη.2.1, ?_⟩, ⟨hη.2.2.1, ?_⟩,
    prescribed_fiber_of_chart hJ hχ hs hn hH hη hηH⟩
  · rw [← hHn]
    exact hη.outer_card_lt_of_chartOf hηH
  · rw [← hHn]
    exact hη.inner_card_lt_of_chartOf hηH

/-- When the HH decoder certifies the exact guard `μ.anti`, the returned
positive VV chart has exactly `μ` (both copies, displacement, attachments
and hatted separation), not merely a mark of the same width. The strict
bounds and fiber refer to the original specified mate and prescribed source. -/
theorem ordinary_original_exact_vv_mark_of_hh_chart {n : ℕ} (hJ : JointPackage n)
    {F H : Diagram} {χ ψ : Chart} {μ : MarkedInner} (hχ : χ.IsSourceMinimal F)
    (hH : IsConnectedSkew H) (hs : cellSchur F = cellSchur H) (hn : F.card = n + 1)
    (hψ : ψ.IsProperLegal) (hψH : ψ.IsChartOf (antitranspose H))
    (hW : ψ.ω.W.Nonempty) (hHH : ψ.ω.case = .a) (hmark : ψ.ω = μ.anti)
    {s t : ℤ} (hph : ψ.ω.IsPhases s t) :
    ψ.at.IsProperLegal ∧ ψ.at.IsChartOf H ∧ ψ.at.D = ψ.D ∧ ψ.at.ω = μ ∧
      μ.IsLegalNonempty ∧ μ.case = .b ∧ μ.IsPhases s t ∧
      μ.period = ψ.period ∧ μ.widthZ = ψ.ω.widthZ ∧
      (2 ≤ ψ.at.D.card ∧ ψ.at.D.card < n + 1) ∧
      (2 ≤ μ.E.card ∧ μ.E.card < n + 1) ∧
      H ∈ fiberClass cellSchur χ.ω (cellSchur χ.D) := by
  have hη := hψ.at hW
  have hηH := FoldSupplied.at_chartOf hψ hψH
  rw [antitranspose_antitranspose] at hηH
  have hμ : ψ.at.ω = μ := by
    change ψ.ω.anti = μ
    rw [hmark, MarkedInner.anti_anti]
  have hleg : ψ.ω.IsLegalNonempty := ⟨hψ.2.2.2, hW⟩
  have hl : μ.IsLegalNonempty := hμ ▸ hleg.anti
  have hc : μ.case = .b := by
    rw [← hμ]
    change ψ.ω.case.anti = .b
    rw [hHH]
    rfl
  have hPh : μ.IsPhases s t := hμ ▸ hleg.isPhases_anti hph
  have hp : μ.period = ψ.period := by rw [← hμ]; exact ψ.at_period
  have hw : μ.widthZ = ψ.ω.widthZ := by rw [← hμ]; exact MarkedInner.widthZ_anti ψ.ω
  have hHn : H.card = n + 1 :=
    (SkewAreaInduction.card_eq_of_cellSchur_eq
      (isConnectedSkew_of_isSourceMinimal hχ) hH hs).symm.trans hn
  refine ⟨hη, hηH, rfl, hμ, hl, hc, hPh, hp, hw, ⟨hη.2.1, ?_⟩, ?_,
    prescribed_fiber_of_chart hJ hχ hs hn hH hη hηH⟩
  · rw [← hHn]
    exact hη.outer_card_lt_of_chartOf hηH
  · rw [← hμ, ← hHn]
    exact ⟨hη.2.2.1, hη.inner_card_lt_of_chartOf hηH⟩

/-- Chart-producing part of the positive ordinary ribbon obligation. The
chosen return chart may have any legal mark, as in `rs:restoration`; an
exact positive HH output also has the stronger guarded transport above. -/
def PositiveOrdinaryRibbonChartExitAt (n : ℕ) (kind : AttachCase) : Prop :=
  ∀ (F H : Diagram) (χ : Chart), χ.IsSourceMinimal F → ¬ LineInner χ.ω →
    χ.D.card = span χ.D → χ.ω.case = kind → χ.ω.W.Nonempty →
    IsConnectedSkew H → cellSchur F = cellSchur H → F.card = n →
    ∃ ψ : Chart, ψ.IsProperLegal ∧ ψ.IsChartOf H

/-- A positive HH ribbon exit applies to the literal antitransposition of
both specified originals, with the identical occupied-area index. Its
output chart returns to the original specified mate, with both strict
occupied factor bounds and the original prescribed fiber. -/
theorem ordinary_vv_specified_mate_of_hh {n : ℕ} (hJ : JointPackage n)
    (hh : PositiveOrdinaryRibbonChartExitAt (n + 1) .a)
    {F H : Diagram} {χ : Chart} (hχ : χ.IsSourceMinimal F) (hnonline : ¬ LineInner χ.ω)
    (hrib : χ.D.card = span χ.D) (hVV : χ.ω.case = .b) (hW : χ.ω.W.Nonempty)
    (hH : IsConnectedSkew H) (hs : cellSchur F = cellSchur H) (hn : F.card = n + 1) :
    ∃ η : Chart, η.IsProperLegal ∧ η.IsChartOf H ∧
      (2 ≤ η.D.card ∧ η.D.card < n + 1) ∧ (2 ≤ η.ω.E.card ∧ η.ω.E.card < n + 1) ∧
      H ∈ fiberClass cellSchur χ.ω (cellSchur χ.D) := by
  have hleg : χ.ω.IsLegalNonempty := ⟨hχ.1.2.2.2, hW⟩
  obtain ⟨s, t, hph⟩ := hleg.exists_phases
  obtain ⟨hχ', _, _, _, _, hcase, hlegal, _⟩ := ordinary_vv_source_frame hχ hVV hW hph
  have hHA := isConnectedSkew_antitranspose hH
  have hsA := (ordinary_antitranspose_whole_eq_iff F H).mpr hs
  have hnA : (antitranspose F).card = n + 1 := (card_antitranspose F).trans hn
  obtain ⟨ψ, hψ, hψH⟩ := hh (antitranspose F) (antitranspose H) χ.at hχ'
    (ordinary_nonline_antitranspose hnonline) hrib hcase hlegal.2 hHA hsA hnA
  obtain ⟨η, hη, hηH, _, _, hD, hE, hf⟩ :=
    ordinary_original_fiber_of_antitransposed_chart hJ hχ hH hs hn hψ hψH
  exact ⟨η, hη, hηH, hD, hE, hf⟩

/-- Pointwise exact-mark version of `ordinary_vv_specified_mate_of_hh`.
The horizontal chart producer receives the transported source with its
actual contacts and original occupied-area index. The prescribed output
mark is returned as full geometric data, not up to a choice of gauge. -/
theorem ordinary_vv_specified_mate_with_exact_hh_return {n : ℕ} (hJ : JointPackage n)
    {F H : Diagram} {χ : Chart} {μ : MarkedInner}
    (hχ : χ.IsSourceMinimal F) (hnonline : ¬ LineInner χ.ω) (hrib : χ.D.card = span χ.D)
    (hVV : χ.ω.case = .b) (hW : χ.ω.W.Nonempty)
    (hH : IsConnectedSkew H) (hs : cellSchur F = cellSchur H) (hn : F.card = n + 1)
    {s t u v : ℤ} (hph : χ.ω.IsPhases s t)
    (hh : χ.at.IsSourceMinimal (antitranspose F) → ¬ LineInner χ.at.ω →
      χ.at.D.card = span χ.at.D → χ.at.ω.case = .a → χ.at.ω.IsLegalNonempty →
      χ.at.ω.IsPhases s t → IsConnectedSkew (antitranspose H) →
      cellSchur (antitranspose F) = cellSchur (antitranspose H) →
      (antitranspose F).card = n + 1 →
      ∃ ψ : Chart, ψ.IsProperLegal ∧ ψ.IsChartOf (antitranspose H) ∧
        ψ.ω.W.Nonempty ∧ ψ.ω.case = .a ∧ ψ.ω = μ.anti ∧ ψ.ω.IsPhases u v) :
    ∃ η : Chart, η.IsProperLegal ∧ η.IsChartOf H ∧ η.ω = μ ∧ μ.IsLegalNonempty ∧
      μ.case = .b ∧ μ.IsPhases u v ∧ (2 ≤ η.D.card ∧ η.D.card < n + 1) ∧
      (2 ≤ μ.E.card ∧ μ.E.card < n + 1) ∧
      H ∈ fiberClass cellSchur χ.ω (cellSchur χ.D) := by
  obtain ⟨hχ', _, _, _, _, hcase, hlegal, hph'⟩ := ordinary_vv_source_frame hχ hVV hW hph
  obtain ⟨ψ, hψ, hψH, hψW, hψHH, hmark, hψph⟩ := hh hχ'
    (ordinary_nonline_antitranspose hnonline) hrib hcase hlegal hph'
    (isConnectedSkew_antitranspose hH) ((ordinary_antitranspose_whole_eq_iff F H).mpr hs)
    ((card_antitranspose F).trans hn)
  obtain ⟨hη, hηH, _, hμ, hl, hc, hμph, _, _, hD, hE, hf⟩ :=
    ordinary_original_exact_vv_mark_of_hh_chart hJ hχ hH hs hn hψ hψH hψW hψHH hmark hψph
  exact ⟨ψ.at, hη, hηH, hμ, hl, hc, hμph, hD, hE, hf⟩

end SkewRestorationBash
