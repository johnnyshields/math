/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Domino/SourceCornerLocal.lean (spanning ribbon head inclusions (prop:spanning chain))
import SkewRestorationClock.Domino.SplitRestSrc
import SkewRestorationClock.Strip.WordsGrid
import SkewRestorationClock.Operators.TiedMiddleSource
import SkewRestorationClock.Grid.PrivateBitsChain

/-!
# The window corners of the source over a ribbon outer take at most two values

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`sec:heads`, `lem:neighbors`, third case) and «Composition from the closed boundary words»
(`eq:ports`).

For a ribbon outer `D` the height is `1` on `0, …, span D - 1`, so the outer bits agree,
`X_D(j) = Y_D(j)` for `1 ≤ j < span D` (`ribbon_bits_eq`), and form one bit `e_j`.  For a proper
legal chart `F = D ∘_ω E` the words of the head `[j p, j p + w]` of the composite depend only on
the outer bits at `j` (`compose_head_words_eq`), hence so do the selected columns and rows of the
proper padded inverse of a profile `PF` of `F` in that window; at a window with cuts at both ends
the block of the padded inverse is then determined (`blk_eq_of_winSel`).  So the corner
`L[j p, j p + w]` depends only on `e_j` (`source_corner_eq_of_bits`) and takes at most two values
over the internal windows: `ribbonSourceCornerTwoValues` proves `RibbonSourceCornerTwoValues`, and
`ribbonSelIncl_final` is `RibbonSelIncl` with no hypothesis left.

Sorry-free.
-/

namespace SkewRestorationClock.Domino

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Ribbon
  SkewRestorationClock.Words SkewRestorationClock.Strip SkewRestorationClock.Grid PowerSeries Matrix

/-- **The two bits of a ribbon outer agree at an internal index.** -/
theorem ribbon_bits_eq {D : Diagram} (hD : IsRibbon D) {j : ℕ} (h1 : 1 ≤ j) (h2 : j < span D) :
    wordX D j = wordY D j := by
  obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
  have a := hD.2 j' (by omega)
  have b := hD.2 (j' + 1) h2
  unfold heightB at a b
  rw [wordHeight_succ] at b
  omega

/-- **The corner at the window `j p` of the proper padded inverse of the source depends only on the
outer bits at `j`.** -/
theorem source_corner_eq_of_bits {F : Diagram} {χ : Chart} {p : ℕ}
    (hχ : IsProperLegalOfPitch χ p) (hF : χ.IsChartOf F) (hD : IsRibbon χ.D) {r : ℕ}
    (PF : Profile (r + 1)) (v : ℤ × ℤ) (hFeq : F = translate v PF.cells)
    {j j' : ℕ} (hj1 : 1 ≤ j) (hj2 : j < span χ.D) (hj1' : 1 ≤ j') (hj2' : j' < span χ.D)
    (hX : wordX χ.D j = wordX χ.D j') (hY : wordY χ.D j = wordY χ.D j') :
    blk (Prof.properPaddedInverse PF) (j * p) (j * p) (χ.ω.width + 1) 0 (Fin.last χ.ω.width) =
      blk (Prof.properPaddedInverse PF) (j' * p) (j' * p) (χ.ω.width + 1) 0
        (Fin.last χ.ω.width) := by
  obtain ⟨hwin, hp1, hspanP, h1, h2, -⟩ := chart_span_data hχ hF hD PF v hFeq
  have hsd := hχ.span_data hF
  have hf : 2 ≤ p := hsd.2.2.2.1
  have hwp : χ.ω.width < p := hsd.2.2.2.2
  obtain ⟨⟨hDc, -, -, hω⟩, hpχ⟩ := hχ
  have hpp : χ.ω.period = (p : ℤ) := hpχ
  obtain ⟨s0, t0, hph⟩ := MarkedInner.IsLegal.exists_hasPhases hω
  obtain ⟨⟨hs0, -, ht0, -⟩, -⟩ := MarkedInner.HasPhases.facts hω hph
  obtain ⟨s1, rfl⟩ := Int.eq_ofNat_of_zero_le hs0
  obtain ⟨t1, rfl⟩ := Int.eq_ofNat_of_zero_le ht0
  set M := span χ.D with hM
  set w := χ.ω.width with hw
  have hparC : IsConnectedSkew (χ.ω.compose χ.D) := hω.isConnectedSkew_compose hDc
  -- the words of `PF` are those of the composite
  obtain ⟨t, ht⟩ := hF
  have hspF : span F = Prof.span PF := span_cells_of_translate ⟨v, hFeq⟩
  have hspPar : span (χ.ω.compose χ.D) = Prof.span PF := by
    have : span F = span (χ.ω.compose χ.D) := by
      rw [ht]; exact SkewGluing.span_translate (D := χ.ω.compose χ.D) t
    omega
  have hwords : ∀ k, k ≤ Prof.span PF →
      wordX PF.cells k = wordX (χ.ω.compose χ.D) k ∧
        wordY PF.cells k = wordY (χ.ω.compose χ.D) k := by
    intro k hk
    obtain ⟨a, b⟩ := word_cells_of_translate (PF := PF) (B := F) ⟨v, hFeq⟩ hk
    rw [ht] at a b
    exact ⟨a.trans (wordX_translate hparC t (by omega)),
      b.trans (wordY_translate hparC t (by omega))⟩
  have hwin_words : ∀ x, x ≤ w →
      wordX PF.cells (j * p + x) = wordX PF.cells (j' * p + x) ∧
        wordY PF.cells (j * p + x) = wordY PF.cells (j' * p + x) := by
    intro x hx
    have e1 : j * p + x ≤ Prof.span PF := by
      have : j * p + p ≤ M * p := by
        have := Nat.mul_le_mul_right p (show j + 1 ≤ M by omega)
        rw [Nat.add_mul, one_mul] at this; exact this
      omega
    have e2 : j' * p + x ≤ Prof.span PF := by
      have : j' * p + p ≤ M * p := by
        have := Nat.mul_le_mul_right p (show j' + 1 ≤ M by omega)
        rw [Nat.add_mul, one_mul] at this; exact this
      omega
    obtain ⟨c1, c2⟩ := compose_head_words_eq hω hpp hf hph hDc (by omega) (by omega) hX hY hx
    obtain ⟨a1, a2⟩ := hwords _ e1
    obtain ⟨b1, b2⟩ := hwords _ e2
    exact ⟨a1.trans (c1.trans b1.symm), a2.trans (c2.trans b2.symm)⟩
  -- equal selections
  have hjp : ∀ i, i < M → i * p + p ≤ M * p := fun i hi => by
    have := Nat.mul_le_mul_right p (show i + 1 ≤ M by omega)
    rw [Nat.add_mul, one_mul] at this; exact this
  have hjw : j * p + (w + 1) ≤ Prof.span PF + 1 := hwin j hj2
  have hjw' : j' * p + (w + 1) ≤ Prof.span PF + 1 := hwin j' hj2'
  have hpos : 1 ≤ j * p := Nat.mul_pos (by omega) (by omega)
  have hpos' : 1 ≤ j' * p := Nat.mul_pos (by omega) (by omega)
  have hC : winSel (j * p) w hjw (Finset.univ.image (Prof.properCol PF)) =
      winSel (j' * p) w hjw' (Finset.univ.image (Prof.properCol PF)) := by
    ext i
    simp only [winSel, Finset.mem_filter, Finset.mem_univ, true_and]
    have := i.2
    rw [word_iff_mem_properCol PF hjw i (by omega), word_iff_mem_properCol PF hjw' i (by omega),
      (hwin_words i (by omega)).2]
  have hI : winSel (j * p) w hjw (Finset.univ.image (Prof.properRow PF)) =
      winSel (j' * p) w hjw' (Finset.univ.image (Prof.properRow PF)) := by
    ext i
    simp only [winSel, Finset.mem_filter, Finset.mem_univ, true_and]
    have := i.2
    have := hjp j hj2
    have := hjp j' hj2'
    rw [word_iff_mem_properRow PF hjw i (by omega), word_iff_mem_properRow PF hjw' i (by omega),
      (hwin_words i (by omega)).1]
  -- cuts at the two windows
  obtain ⟨-, ⟨a1, a2, -, -⟩, -⟩ := head_cuts_of_heights PF PF rfl hp1 hspanP h1 h2 hj2
  obtain ⟨-, ⟨b1, b2, -, -⟩, -⟩ := head_cuts_of_heights PF PF rfl hp1 hspanP h1 h2 hj2'
  rw [Nat.add_assoc] at a2 b2
  have hL := Prof.isPaddedInverse_properPaddedInverse PF
  have := blk_eq_of_winSel hL hjw hjw' a1 a2 b1 b2 hC hI
  exact congrFun (congrFun this 0) (Fin.last w)

/-- **The window corners of the source over a ribbon outer take at most two values.** -/
theorem ribbonSourceCornerTwoValues : RibbonSourceCornerTwoValues := by
  intro F χ p hχ hF hD r PF v hFeq _ i k l hi1 hi2 hk1 hk2 hl1 hl2
  have hDc : IsConnectedSkew χ.D := hχ.1.1
  have hbit : ∀ j, 1 ≤ j → j < span χ.D →
      (wordX χ.D j = 0 ∨ wordX χ.D j = 1) ∧ wordX χ.D j = wordY χ.D j := fun j h1 h2 =>
    ⟨((closedWord_wordX_wordY hDc).binary_le (by omega)).1, ribbon_bits_eq hD h1 h2⟩
  obtain ⟨bi, ei⟩ := hbit i hi1 hi2
  obtain ⟨bk, ek⟩ := hbit k hk1 hk2
  obtain ⟨bl, el⟩ := hbit l hl1 hl2
  have key : ∀ {a b : ℕ}, 1 ≤ a → a < span χ.D → 1 ≤ b → b < span χ.D →
      wordX χ.D a = wordX χ.D b →
      blk (Prof.properPaddedInverse PF) (a * p) (a * p) (χ.ω.width + 1) 0 (Fin.last χ.ω.width) =
        blk (Prof.properPaddedInverse PF) (b * p) (b * p) (χ.ω.width + 1) 0
          (Fin.last χ.ω.width) := by
    intro a b ha1 ha2 hb1 hb2 hx
    have hya := (hbit a ha1 ha2).2
    have hyb := (hbit b hb1 hb2).2
    exact source_corner_eq_of_bits hχ hF hD PF v hFeq ha1 ha2 hb1 hb2 hx (by omega)
  rcases bi with h | h <;> rcases bk with h' | h' <;> rcases bl with h'' | h''
  all_goals first
    | exact Or.inl (key hi1 hi2 hk1 hk2 (by omega))
    | exact Or.inr (Or.inl (key hk1 hk2 hl1 hl2 (by omega)))
    | exact Or.inr (Or.inr (key hi1 hi2 hl1 hl2 (by omega)))

/-- **`RibbonSelIncl`, with no hypothesis left.** -/
theorem ribbonSelIncl_final : RibbonSelIncl :=
  ribbonSelIncl_of_sourceTwoValues_final ribbonSourceCornerTwoValues

end SkewRestorationClock.Domino
