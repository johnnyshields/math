/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Grid/FreeActionLowEnds.lean (full module, restored from the slim version for the cell admission closure)
import SkewRestorationClock.Strip.WordsLow
import SkewRestorationClock.Grid.CapIdentChart

/-!
# The first and last windows of a board against a strip: `LowEnds` from the head lists

Formalizes `shields-2026-skew-restoration-clock.tex`, «Compensated inputs and the last column»
(`lem:free-action`, proof): "Each strip has the actual cut after the head and its two choices agree
on `R_0`", whose use of the Gram series of the board needs the first and last window selections of
the board to be those of the strip (`eq:cap-table`).

`lowEnds_of_headLists`: a profile `P` of span `K p + w` whose head lists at the block `0` and at the
block `K` are those of a composite `ω ∘ A` at the blocks `0` and `span A` has `LowEnds` against
`A`.  The head lists of the mate's proper board at `0` and `M` are the slot lists of the cap table
(`hI`, `hT` of `actionR0_of_free_action_strip_lf`), and those of every composite with the marked
inner `ω` at `0` and `span A` are the same slot lists (`headLists_zero_compose_eq`,
`headLists_last_compose_eq`); `lowEnds_of_slot` states the result with the slot lists as the
hypotheses on the board.

Sorry-free.
-/

namespace SkewRestorationClock.Grid

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators
  SkewRestorationClock.Domino SkewRestorationClock.Ribbon SkewRestorationClock.Windows
  SkewRestorationClock.Strip PowerSeries

variable {ω : MarkedInner} {s t p : ℕ}

/-- **`LowEnds` of a profile from its head lists at the two caps.** -/
theorem lowEnds_of_headLists (hω : ω.IsLegal) (hp : ω.period = p) (hf : 2 ≤ p)
    {n : ℕ} (P : Profile n) {A : Diagram} (hA : IsConnectedSkew A) {K : ℕ} (hK : 1 ≤ K)
    (hspP : Prof.span P = K * p + ω.width)
    (h0 : headLists (wordX P.cells) (wordY P.cells) p ω.width 0 =
      headLists (wordX (ω.compose A)) (wordY (ω.compose A)) p ω.width 0)
    (hT : headLists (wordX P.cells) (wordY P.cells) p ω.width K =
      headLists (wordX (ω.compose A)) (wordY (ω.compose A)) p ω.width (span A)) :
    LowEnds (Finset.univ.image (Prof.properCol P)) (Finset.univ.image (Prof.properRow P))
      ω p A := by
  have hw := width_lt_of_legal hω hp
  have hp0 : 0 < p := by omega
  have hsp₂ := strip_span hω hp hA
  have hpos₂ := Words.span_pos hA
  have hC₂ := hω.isConnectedSkew_compose hA
  have hKp : 0 < K * p := Nat.mul_pos hK hp0
  have hw₁ : 0 + (ω.width + 1) ≤ Prof.span P + 1 := by omega
  have hw₂ : 0 + (ω.width + 1) ≤ Prof.span (cellProfile (ω.compose A)).2 + 1 := by
    rw [hsp₂]; omega
  have hlt₁ : ω.width < Prof.span P := by omega
  have hlt₂ : ω.width < Prof.span (cellProfile (ω.compose A)).2 := by
    rw [hsp₂]; nlinarith
  have eC : winSel 0 ω.width hw₁ (Finset.univ.image (Prof.properCol P)) =
      winSel 0 ω.width hw₂ (Finset.univ.image (Prof.properCol (cellProfile (ω.compose A)).2)) := by
    refine Finset.map_injective Fin.valEmbedding ?_
    rw [winSel_cols_map_zero (p := p) _ hw₁, winSel_cols_map_zero (p := p) _ hw₂,
      headLists_cellProfile hC₂, h0]
  have eI : winSel 0 ω.width hw₁ (Finset.univ.image (Prof.properRow P)) =
      winSel 0 ω.width hw₂ (Finset.univ.image (Prof.properRow (cellProfile (ω.compose A)).2)) := by
    refine Finset.map_injective Fin.valEmbedding ?_
    rw [winSel_rows_map_zero (p := p) _ hw₁ hlt₁, winSel_rows_map_zero (p := p) _ hw₂ hlt₂,
      headLists_cellProfile hC₂, h0]
  refine ⟨fun c hc => ?_, fun c hc => ?_, ?_⟩
  · rw [← mem_posSet_winSel_zero hw₁ _ hc, eC, mem_posSet_winSel_zero hw₂ _ hc]
  · rw [← mem_posSet_winSel_zero hw₁ _ hc, eI, mem_posSet_winSel_zero hw₂ _ hc]
  · have h₁ : (Prof.span P - ω.width) + (ω.width + 1) ≤ Prof.span P + 1 := by omega
    have h₂ : span A * p + (ω.width + 1) ≤ Prof.span (cellProfile (ω.compose A)).2 + 1 := by
      rw [hsp₂]; omega
    have h₃ : K * p + (ω.width + 1) ≤ Prof.span P + 1 := by omega
    have idx : Prof.span P - ω.width = K * p := by omega
    refine ⟨h₁, h₂, ?_, ?_⟩
    · rw [winSel_congr_idx idx h₁ h₃]
      refine Finset.map_injective Fin.valEmbedding ?_
      rw [winSel_cols_map _ h₃ hKp, winSel_cols_map _ h₂ (Nat.mul_pos hpos₂ hp0),
        headLists_cellProfile hC₂, hT]
    · rw [winSel_congr_idx idx h₁ h₃]
      refine Finset.map_injective Fin.valEmbedding ?_
      rw [winSel_rows_map_last _ h₃ (by omega), winSel_rows_map_last _ h₂ (by rw [hsp₂]),
        headLists_cellProfile hC₂, hT]

/-- **`LowEnds` of a profile whose head lists at the two caps are the slot lists of a cap table,
against every composite whose inner `ω` has those phases.**  `hpair`: the lists of the composite
`ω ∘ A` at `0` and `span A` are the slot lists `Z₀`, `Z₁`; for the marked inner `ω` with phases
`s, t` they are the same for every connected `A` (`headLists_zero_compose_eq`,
`headLists_last_compose_eq`), so the hypothesis is the comparison of the board's lists with those
of one composite `ω ∘ R₀`. -/
theorem lowEnds_of_slot (hω : ω.IsLegal) (hp : ω.period = p) (hf : 2 ≤ p)
    (hph : ω.HasPhases s t) {n : ℕ} (P : Profile n) {A R₀ : Diagram} (hA : IsConnectedSkew A)
    (hR₀ : IsConnectedSkew R₀) {K : ℕ} (hK : 1 ≤ K) (hspP : Prof.span P = K * p + ω.width)
    (h0 : headLists (wordX P.cells) (wordY P.cells) p ω.width 0 =
      headLists (wordX (ω.compose R₀)) (wordY (ω.compose R₀)) p ω.width 0)
    (hT : headLists (wordX P.cells) (wordY P.cells) p ω.width K =
      headLists (wordX (ω.compose R₀)) (wordY (ω.compose R₀)) p ω.width (span R₀)) :
    LowEnds (Finset.univ.image (Prof.properCol P)) (Finset.univ.image (Prof.properRow P))
      ω p A :=
  lowEnds_of_headLists hω hp hf P hA hK hspP
    (h0.trans (headLists_zero_compose_eq hω hp hf hph hR₀ hA))
    (hT.trans (headLists_last_compose_eq hω hp hf hph hR₀ hA))

/-- **The head lists of a profile whose first and last windows agree with the inner of `ω` are those
of every composite `ω ∘ R` at the two caps.** -/
theorem headLists_ends_compose_of_windowsAgree (hω : ω.IsLegal) (hp : ω.period = p) (hf : 2 ≤ p)
    {n : ℕ} (P : Profile n) {K : ℕ} (hK : 1 ≤ K) (hspP : Prof.span P = K * p + ω.width)
    (hwin : WindowsAgree p ω.E P.cells) {R : Diagram} (hR : IsConnectedSkew R) :
    headLists (wordX P.cells) (wordY P.cells) p ω.width 0 =
      headLists (wordX (ω.compose R)) (wordY (ω.compose R)) p ω.width 0 ∧
    headLists (wordX P.cells) (wordY P.cells) p ω.width K =
      headLists (wordX (ω.compose R)) (wordY (ω.compose R)) p ω.width (span R) := by
  have hw := width_lt_of_legal hω hp
  have hE : IsConnectedSkew ω.E := hω.1.1
  have hspE : span ω.E = 1 * p + ω.width := by
    have h : (span ω.E : ℤ) = ω.period + ω.width := hω.1.span_eq
    rw [hp] at h
    have : span ω.E = p + ω.width := by exact_mod_cast h
    omega
  have hB := hω.isConnectedSkew_compose hR
  have hsB : span (ω.compose R) = span R * p + ω.width := span_compose_nat hω hp hR
  have hpos := Words.span_pos hR
  have hBE : WindowsAgree p (ω.compose R) ω.E :=
    windowsAgree_composite_inner (u := 0) hω hR hp (by rw [translate_zero])
  have hHc : IsConnectedSkew P.cells := P.isConnectedSkew_cells
  have hsH : span P.cells = K * p + ω.width := (Prof.span_cells (P := P)).trans hspP
  obtain ⟨b1, b2⟩ := headLists_ends_of_windowsAgree hB hE (by omega) hw hsB hspE
    (by rw [hsB]; nlinarith) (by omega) hBE
  obtain ⟨h1, h2⟩ := headLists_ends_of_windowsAgree hE hHc (by omega) hw hspE hsH
    (by omega) (by rw [hsH]; nlinarith) hwin
  exact ⟨h1.symm.trans b1.symm, h2.symm.trans b2.symm⟩

/-- **`LowEnds` of the proper board of a profile whose end windows agree with the inner of `ω`,
against every connected outer.** -/
theorem lowEnds_of_windowsAgree (hω : ω.IsLegal) (hp : ω.period = p) (hf : 2 ≤ p)
    {n : ℕ} (P : Profile n) {K : ℕ} (hK : 1 ≤ K) (hspP : Prof.span P = K * p + ω.width)
    (hwin : WindowsAgree p ω.E P.cells) {A : Diagram} (hA : IsConnectedSkew A) :
    LowEnds (Finset.univ.image (Prof.properCol P)) (Finset.univ.image (Prof.properRow P))
      ω p A := by
  obtain ⟨h0, hT⟩ := headLists_ends_compose_of_windowsAgree hω hp hf P hK hspP hwin hA
  exact lowEnds_of_headLists hω hp hf P hA hK hspP h0 hT

end SkewRestorationClock.Grid
