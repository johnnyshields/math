/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Cell/SourceCompose.lean (dependency closure of the cell admission)
import SkewRestorationClock.Cell.SourceTied
import SkewRestorationClock.Operators.TiedEndsFull
import SkewRestorationClock.Strip.Band
import SkewRestorationClock.Strip.Formula

/-!
# `SourceTiedWords` for the strip of a row outer

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`sec:heads`, `lem:tied`): "The source neutral head has separate components `[0, d]`,
`[w - d, w]`, so `2 d < w`.  Clipping at one end only shortens that component."

For the composite `ω ∘ R` of a legal mark and a row outer `R` of span `M ≥ 2` (the strip source),
`compose_row_ends` derives the agreement of the initial head with the neutral head from position
`d + 1` and of the terminal head up to position `w - d - 1`, from the heights `H(p + d) = 1`,
`H(p + w - d - 1) = 1` of the tied signature (`tied_ends_full`, with the head lists of
`compose_head_eq` and the heights `H((j + 1) p - 1) = 1` of `heightB_compose_private`).
`sourceTiedWords_of_compose` collects `SourceTiedWords`: the slot structure
(`slotWords_of_compose`), the neutral internal heads (`headLists_compose_row_neutral`) and these
agreements.

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Words
  SkewRestorationClock.Ribbon SkewRestorationClock.Strip Matrix PowerSeries

/-- **The initial and terminal heads of the strip of a row outer against the neutral head.** -/
theorem compose_row_ends {ω : MarkedInner} {s t p M d : ℕ} (hω : ω.IsLegal) (hp : ω.period = p)
    (hf : 2 ≤ p) (hph : ω.HasPhases s t) {R : Diagram} (hR : IsConnectedSkew R)
    (hspR : span R = M) (hRrow : ∀ i, 1 ≤ i → i ≤ M → wordY R i = 0) (hM : 2 ≤ M)
    (hdw2 : 2 * d + 1 ≤ ω.width)
    (hlead : heightB (ω.compose R) (p + d) = 1)
    (htrail : heightB (ω.compose R) (p + (ω.width - d - 1)) = 1) :
    (∀ i, d + 1 ≤ i →
      ((i ∈ (headLists (wordX (ω.compose R)) (wordY (ω.compose R)) p ω.width 0).1 ↔
        i ∈ (headLists (wordX (ω.compose R)) (wordY (ω.compose R)) p ω.width 1).1) ∧
      (i ∈ (headLists (wordX (ω.compose R)) (wordY (ω.compose R)) p ω.width 0).2 ↔
        i ∈ (headLists (wordX (ω.compose R)) (wordY (ω.compose R)) p ω.width 1).2))) ∧
    (∀ i, i ≤ ω.width - d - 1 →
      ((i ∈ (headLists (wordX (ω.compose R)) (wordY (ω.compose R)) p ω.width M).1 ↔
        i ∈ (headLists (wordX (ω.compose R)) (wordY (ω.compose R)) p ω.width 1).1) ∧
      (i ∈ (headLists (wordX (ω.compose R)) (wordY (ω.compose R)) p ω.width M).2 ↔
        i ∈ (headLists (wordX (ω.compose R)) (wordY (ω.compose R)) p ω.width 1).2))) := by
  have hC := hω.isConnectedSkew_compose hR
  have hsp := span_compose_nat hω hp hR
  have hw := width_lt_of_legal hω hp
  obtain ⟨hs, ht, hmix⟩ := phases_le hω hph
  have hcw := closedWord_wordX_wordY hC
  set X := wordX (ω.compose R) with hX
  set Y := wordY (ω.compose R) with hY
  set H0 := headLists X Y p ω.width 0 with hH0
  have e0 : headLists X Y p ω.width 0 = slotHead ω.case s t H0.1 H0.2 0 1 := by
    have := compose_head_eq hω hp hf hph hR (j := 0) (by omega)
    rw [wordX_zero, wordY_zero] at this
    exact this
  have eM : headLists X Y p ω.width M = slotHead ω.case s t H0.1 H0.2 1 0 := by
    have := compose_head_eq hω hp hf hph hR (j := M) (by omega)
    have hX1 : wordX R M = 1 := by rw [← hspR]; exact wordX_span hR
    have hY0 : wordY R M = 0 := by rw [← hspR]; exact wordY_span hR
    rw [hX1, hY0] at this
    exact this
  have e1 : headLists X Y p ω.width 1 = slotHead ω.case s t H0.1 H0.2 0 0 := by
    have := compose_head_eq hω hp hf hph hR (j := 1) (by omega)
    rw [wordX_row_eq_zero hR hspR hRrow (le_refl 1) (by omega),
      hRrow 1 (le_refl 1) (by omega)] at this
    exact this
  have hcut : ∀ j, j < M → wordHeight X Y ((j + 1) * p - 1) = 1 := by
    intro j hj
    have := heightB_compose_private hω hp hf hR (j := j) (by omega)
    rw [heightB_row hR hspR hRrow (j := j) hj] at this
    exact this
  have h := tied_ends_full X Y (M := M) (p := p) (w := ω.width) (d := d) ω.case s t H0.1 H0.2 hmix
    (by omega) (by omega) hdw2 hM (fun k hk => hcw.binary_le (by rw [hsp, hspR]; omega))
    (fun k hk => hcw.height_pos k (by rw [hsp, hspR]; omega)) hcut e0 eM (Or.inl e1) hlead htrail
  exact ⟨h.2.2.2.2.1, h.2.2.2.2.2⟩

/-- **`SourceTiedWords` for the strip of a row outer.**  The profile `PF` of the composite
`ω ∘ R`, `R` a row outer of span `M ≥ 2`; `d` the span of the tied color, `2 d + 1 ≤ w`; the heights
`H(p + d) = H(p + w - d - 1) = 1` are those of the tied signature. -/
theorem sourceTiedWords_of_compose {r : ℕ} {PF : Profile (r + 1)} {ω : MarkedInner}
    {s t p M d : ℕ} (hω : ω.IsLegal) (hp : ω.period = p) (hf : 2 ≤ p) (hph : ω.HasPhases s t)
    {R : Diagram} (hR : IsConnectedSkew R) (hspR : span R = M)
    (hRrow : ∀ i, 1 ≤ i → i ≤ M → wordY R i = 0) (hM : 2 ≤ M) (hdw2 : 2 * d + 1 ≤ ω.width)
    (hPF : PF.cells = ω.compose R) (hlead : heightB PF.cells (p + d) = 1)
    (htrail : heightB PF.cells (p + (ω.width - d - 1)) = 1) :
    SourceTiedWords PF p M ω.width d := by
  have hC := hω.isConnectedSkew_compose hR
  have hsp := span_compose_nat hω hp hR
  have hw := width_lt_of_legal hω hp
  rw [hPF] at hlead htrail
  obtain ⟨h0, hMM⟩ := compose_row_ends hω hp hf hph hR hspR hRrow hM hdw2 hlead htrail
  refine ⟨?_, ?_⟩
  · rw [hPF]
    exact slotWords_of_compose hω hp hf hph hR hC hM hw (by rw [hsp, hspR])
  · refine ⟨fun i hi hiM => ?_, fun i hi => ?_, fun i hi => ?_⟩
    · rw [hPF]
      exact headLists_compose_row_neutral hω hp hf hph hR hspR hRrow hi hiM
    · rw [hPF]; exact hMM i hi
    · rw [hPF]; exact h0 i hi

end SkewRestorationClock.Cell
