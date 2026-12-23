/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Strip/WordsLow.lean (closure of lem_windows_chart_source for the nonribbon chain)
import SkewRestorationClock.Strip.WordsDir

/-!
# The first and last windows of every composite board

Formalizes `shields-2026-skew-restoration-clock.tex`, «Ribbon outers and stationary private
intervals» (`eq:cap-table`): the lists of the head at the block `0` and at the block `span A` of
the words of `ω ∘ A` depend only on the mark.

`lowEnds_composite`: the first window `[0, w]` and the last window `[m - w, m]` of the proper board
of `ω ∘ A₁` have the selections of the proper board of `ω ∘ A₂`, for any connected outers `A₁`,
`A₂`: `LowEnds` of `W_low_eq_of_lowEnds` for a board that is the proper board of a composite.

Sorry-free.
-/

namespace SkewRestorationClock.Strip

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators
  SkewRestorationClock.Domino SkewRestorationClock.Ribbon SkewRestorationClock.Windows PowerSeries

variable {ω : MarkedInner} {s t p : ℕ}

/-- The head at the last block of a composite does not depend on the outer. -/
theorem headLists_last_compose_eq (hω : ω.IsLegal) (hp : ω.period = p) (hf : 2 ≤ p)
    (hph : ω.HasPhases s t) {A₁ A₂ : Diagram} (hA₁ : IsConnectedSkew A₁)
    (hA₂ : IsConnectedSkew A₂) :
    headLists (wordX (ω.compose A₁)) (wordY (ω.compose A₁)) p ω.width (span A₁) =
      headLists (wordX (ω.compose A₂)) (wordY (ω.compose A₂)) p ω.width (span A₂) := by
  have e0 := headLists_zero_compose_eq hω hp hf hph hA₁ hA₂
  rw [compose_head_eq hω hp hf hph hA₁ (le_refl _), compose_head_eq hω hp hf hph hA₂ (le_refl _),
    wordX_span hA₁, wordY_span hA₁, wordX_span hA₂, wordY_span hA₂, e0]

/-- **The first and last windows of a composite board.** -/
theorem lowEnds_composite (hω : ω.IsLegal) (hp : ω.period = p) (hf : 2 ≤ p)
    (hph : ω.HasPhases s t) {A₁ A₂ : Diagram} (hA₁ : IsConnectedSkew A₁)
    (hA₂ : IsConnectedSkew A₂) :
    LowEnds (Finset.univ.image (Prof.properCol (cellProfile (ω.compose A₁)).2))
      (Finset.univ.image (Prof.properRow (cellProfile (ω.compose A₁)).2)) ω p A₂ := by
  have hw := width_lt_of_legal hω hp
  have hp0 : 0 < p := by omega
  have hsp₁ := strip_span hω hp hA₁
  have hsp₂ := strip_span hω hp hA₂
  have hpos₁ := Words.span_pos hA₁
  have hpos₂ := Words.span_pos hA₂
  have hC₁ := hω.isConnectedSkew_compose hA₁
  have hC₂ := hω.isConnectedSkew_compose hA₂
  have hw₁ : 0 + (ω.width + 1) ≤ Prof.span (cellProfile (ω.compose A₁)).2 + 1 := by omega
  have hw₂ : 0 + (ω.width + 1) ≤ Prof.span (cellProfile (ω.compose A₂)).2 + 1 := by omega
  have hlt₁ : ω.width < Prof.span (cellProfile (ω.compose A₁)).2 := by
    rw [hsp₁]; nlinarith
  have hlt₂ : ω.width < Prof.span (cellProfile (ω.compose A₂)).2 := by
    rw [hsp₂]; nlinarith
  have e0 := headLists_zero_compose_eq hω hp hf hph hA₁ hA₂
  have eC : winSel 0 ω.width hw₁
      (Finset.univ.image (Prof.properCol (cellProfile (ω.compose A₁)).2)) =
      winSel 0 ω.width hw₂ (Finset.univ.image (Prof.properCol (cellProfile (ω.compose A₂)).2)) := by
    refine Finset.map_injective Fin.valEmbedding ?_
    rw [winSel_cols_map_zero (p := p) _ hw₁, winSel_cols_map_zero (p := p) _ hw₂,
      headLists_cellProfile hC₁, headLists_cellProfile hC₂, e0]
  have eI : winSel 0 ω.width hw₁
      (Finset.univ.image (Prof.properRow (cellProfile (ω.compose A₁)).2)) =
      winSel 0 ω.width hw₂ (Finset.univ.image (Prof.properRow (cellProfile (ω.compose A₂)).2)) := by
    refine Finset.map_injective Fin.valEmbedding ?_
    rw [winSel_rows_map_zero (p := p) _ hw₁ hlt₁, winSel_rows_map_zero (p := p) _ hw₂ hlt₂,
      headLists_cellProfile hC₁, headLists_cellProfile hC₂, e0]
  refine ⟨fun c hc => ?_, fun c hc => ?_, ?_⟩
  · rw [← mem_posSet_winSel_zero hw₁ _ hc, eC, mem_posSet_winSel_zero hw₂ _ hc]
  · rw [← mem_posSet_winSel_zero hw₁ _ hc, eI, mem_posSet_winSel_zero hw₂ _ hc]
  · have h₁ : (Prof.span (cellProfile (ω.compose A₁)).2 - ω.width) + (ω.width + 1) ≤
        Prof.span (cellProfile (ω.compose A₁)).2 + 1 := by omega
    have h₂ : span A₂ * p + (ω.width + 1) ≤ Prof.span (cellProfile (ω.compose A₂)).2 + 1 := by
      rw [hsp₂]; omega
    have h₃ : span A₁ * p + (ω.width + 1) ≤ Prof.span (cellProfile (ω.compose A₁)).2 + 1 := by
      rw [hsp₁]; omega
    have idx : Prof.span (cellProfile (ω.compose A₁)).2 - ω.width = span A₁ * p := by
      rw [hsp₁]; omega
    have eL := headLists_last_compose_eq hω hp hf hph hA₁ hA₂
    refine ⟨h₁, h₂, ?_, ?_⟩
    · rw [winSel_congr_idx idx h₁ h₃]
      refine Finset.map_injective Fin.valEmbedding ?_
      rw [winSel_cols_map _ h₃ (Nat.mul_pos hpos₁ hp0), winSel_cols_map _ h₂
        (Nat.mul_pos hpos₂ hp0), headLists_cellProfile hC₁, headLists_cellProfile hC₂, eL]
    · rw [winSel_congr_idx idx h₁ h₃]
      refine Finset.map_injective Fin.valEmbedding ?_
      rw [winSel_rows_map_last _ h₃ (by rw [hsp₁]), winSel_rows_map_last _ h₂ (by rw [hsp₂]),
        headLists_cellProfile hC₁, headLists_cellProfile hC₂, eL]

end SkewRestorationClock.Strip
