/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Cell/SourceCellBlocks.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Cell.LemCellBlocks
import SkewRestorationClock.Cell.SourceCellCapsChart
import SkewRestorationClock.Cell.CrossB20

/-!
# `eq:cell-blocks` for a cell of the source

Formalizes `shields-2026-skew-restoration-clock.tex`, «The whole cell and the first internal head»
(`lem:cell-blocks`): "The same formulas apply to the source with its own signals."

For the source `P₁` of a proper legal chart and an occurrence `[g, g + p + w]` of the cell prime
(`g = i p` a coarse cell of the outer, outer bits `(0, 1)` at `i` and `(1, 0)` at `i + 1`), the first
`p` positions of the source have the words of the positions `g, …, g + p - 1` (`source_window_words`:
heads by `compose_head_words_cross`, private positions by `privateWindowWords_compose`), and its last
`p` positions those of `y, …, y - p + 1` (`y = g + p + w`).  Taking for `K` the profile of the cell
itself (`compProfile`), the hypotheses of `cell_blocks_paper` hold with `PH = PF = P₁`, so the head
blocks of the source board at the first and last head of the cell are `A_σ + e r_σ` and
`T_σ + b_σ ρ`, with the end heads `A_σ`, `T_σ` of the source's own cell board.

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Domino
  SkewRestorationClock.Ribbon SkewRestorationClock.Windows SkewRestorationClock.Compensation
  SkewRestorationClock.Words SkewRestorationClock.Grid SkewRestorationClock.Strip Matrix
  PowerSeries Finset

/-- **The first and last `p` positions of a chart source are those of its cells.**  For the
occurrence of the source opening at `g = i p`, `y = g + p + w`: the words at `g + x` and `x`
agree for `x < p`, and those at `span - c` and `y - c` for `c < p`. -/
theorem source_window_words {r p w M' s : ℕ} {f : Lambda} {P₁ P₂ : Profile (r + 1)}
    {χ : Chart} (hχ : χ.IsProperLegal) (hch : χ.IsChartOf P₁.cells)
    (hper : χ.period = p) (hwid : χ.ω.width = w) (hM : span χ.D = M' + 1) (hM1 : 1 ≤ M')
    (hw : w < p) (St : Setting p w s f P₁ P₂) (hs : s = p + w) {i : ℕ}
    (hi : St.O₁.a 1 = i * p) :
    (∀ x, x < p → wordX P₁.cells (i * p + x) = wordX P₁.cells x ∧
      wordY P₁.cells (i * p + x) = wordY P₁.cells x) ∧
    (∀ c, c < p → wordX P₁.cells (Prof.span P₁ - c) = wordX P₁.cells ((i + 1) * p + w - c) ∧
      wordY P₁.cells (Prof.span P₁ - c) = wordY P₁.cells ((i + 1) * p + w - c)) := by
  obtain ⟨hspF, -, hM2, hp2, hwp⟩ := IsProperLegalOfPitch.span_data ⟨hχ, hper⟩ hch
  have hω : χ.ω.IsLegal := hχ.2.2.2
  have hD : IsConnectedSkew χ.D := hχ.1
  have hωp : χ.ω.period = (p : ℤ) := by rw [← hper]; rfl
  obtain ⟨hi1, hiM, -, -, -, bx, bY, bx1, bY1, -⟩ :=
    source_cell_outer hχ hch hper hwid hM hM1 hw St hs (k := 0) St.O₁.r_pos hi
  obtain ⟨u, hu⟩ := hch
  have hv : ∃ v, χ.ω.compose χ.D = translate v P₁.cells := ⟨-u, Windows.eq_translate_symm hu⟩
  have hsp : Prof.span P₁ = (M' + 1) * p + w := by
    have := prof_span_of_composite (P := P₁) hω hωp hD hu
    rw [hM, hwid] at this; exact this
  obtain ⟨s', t', hph⟩ := hω.exists_hasPhases
  obtain ⟨⟨hs0, -, ht0, -⟩, -⟩ := MarkedInner.HasPhases.facts hω hph
  lift s' to ℕ using hs0
  lift t' to ℕ using ht0
  have priv : ∀ j, j < M' + 1 → ∀ r', w < r' → r' < p →
      wordX P₁.cells (j * p + r') = wordX χ.ω.E r' ∧ wordY P₁.cells (j * p + r') = wordY χ.ω.E r' := by
    intro j hj r' h1 h2
    have := privateWindowWords_compose hω hωp hp2 hph hD (j := j) (by omega)
    rw [hwid] at this
    obtain ⟨e1, e2⟩ := this r' h1 h2
    have hb : j * p + r' ≤ Prof.span P₁ := by
      have : (j + 1) * p ≤ (M' + 1) * p := Nat.mul_le_mul_right p hj
      have e : (j + 1) * p = j * p + p := by ring
      omega
    rw [(word_cells_of_translate hv hb).1, (word_cells_of_translate hv hb).2]
    exact ⟨e1, e2⟩
  refine ⟨fun x hx => ?_, fun c hc => ?_⟩
  · by_cases hxw : x ≤ w
    · have := source_head_words hχ ⟨u, hu⟩ hper hwid hM hM1 hw St hs hi x hxw
      rwa [hi] at this
    · obtain ⟨a1, a2⟩ := priv i (by omega) x (by omega) hx
      obtain ⟨b1, b2⟩ := priv 0 (by omega) x (by omega) hx
      rw [zero_mul, zero_add] at b1 b2
      exact ⟨a1.trans b1.symm, a2.trans b2.symm⟩
  · have hiy : (i + 1) * p + w - c ≤ Prof.span P₁ := by
      have : (i + 1) * p ≤ (M' + 1) * p := Nat.mul_le_mul_right p (by omega)
      omega
    have hsc : Prof.span P₁ - c ≤ Prof.span P₁ := Nat.sub_le _ _
    by_cases hcw : c ≤ w
    · have hcross := compose_head_words_cross hω hωp hp2 hph hD hD (j := M' + 1) (j' := i + 1)
        (by omega) (by omega)
        (by rw [← hM, wordX_span hD, bx1]) (by rw [← hM, wordY_span hD, bY1]) (r := w - c)
        (by omega)
      rw [(word_cells_of_translate hv hsc).1, (word_cells_of_translate hv hsc).2,
        (word_cells_of_translate hv hiy).1, (word_cells_of_translate hv hiy).2]
      rw [show Prof.span P₁ - c = (M' + 1) * p + (w - c) by omega,
        show (i + 1) * p + w - c = (i + 1) * p + (w - c) by omega]
      exact hcross
    · obtain ⟨a1, a2⟩ := priv M' (by omega) (p + w - c) (by omega) (by omega)
      obtain ⟨b1, b2⟩ := priv i (by omega) (p + w - c) (by omega) (by omega)
      rw [show Prof.span P₁ - c = M' * p + (p + w - c) by
        have : (M' + 1) * p = M' * p + p := by ring
        omega, a1, a2,
        show (i + 1) * p + w - c = i * p + (p + w - c) by
          have : (i + 1) * p = i * p + p := by ring
          omega, b1, b2]
      exact ⟨rfl, rfl⟩

/-- **The words of the profile of a positive component are those of the parent.** -/
theorem compProfile_words {n : ℕ} (P : Profile n) {a b : ℕ}
    (h : IsPosComp (profRows P, profCols P) a b) (hb : b < Prof.span P) {j : ℕ}
    (hj : j ≤ b - a) :
    wordX (compProfile h).cells j = wordX P.cells (a + j) ∧
      wordY (compProfile h).cells j = wordY P.cells (a + j) := by
  have hsK := span_compProfile h
  obtain ⟨hR, hC⟩ := compProfile_flags_iff P h
  have hab : a < b := h.1
  have bin : ∀ x y : ℤ, (x = 0 ∨ x = 1) → (y = 0 ∨ y = 1) → (x = 1 ↔ y = 1) → x = y := by
    intro x y hx hy hxy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> simp_all
  have hPb := Ribbon.word_binary P.isConnectedSkew_cells
  have hKb := Ribbon.word_binary (compProfile h).isConnectedSkew_cells
  have rowI : ∀ {m : ℕ} (Q : Profile m) {k : ℕ}, k ≤ Prof.span Q → k ≠ Prof.span Q →
      (wordX Q.cells k = 1 ↔ k ∈ profRows Q) := by
    intro m Q k hk hne
    exact (and_iff_left hne).symm.trans (Ribbon.row_iff_flags Q hk)
  have colI : ∀ {m : ℕ} (Q : Profile m) {k : ℕ}, k ≤ Prof.span Q → k ≠ 0 →
      (wordY Q.cells k = 1 ↔ k ∈ profCols Q) := by
    intro m Q k hk hne
    exact (and_iff_left hne).symm.trans (Ribbon.col_iff_flags Q hk)
  have hK0 : 0 < b - a := by omega
  rcases Nat.lt_or_ge j (b - a) with hlt | hge
  · constructor
    · refine bin _ _ (hKb j).1 (hPb (a + j)).1 ?_
      rw [rowI (compProfile h) (by omega) (by omega), rowI P (by omega) (by omega)]
      exact hR j hlt
    · rcases Nat.eq_zero_or_pos j with rfl | hj0
      · have ha0 : a ≠ 0 := by
          have := cols_pos _ (posComp_a h).1
          omega
        rw [Words.wordY_zero, add_zero]
        exact ((colI P (by omega) ha0).2 (posComp_a h).1).symm
      · refine bin _ _ (hKb j).2 (hPb (a + j)).2 ?_
        rw [colI (compProfile h) (by omega) (by omega), colI P (by omega) (by omega)]
        rw [hC j hlt]
        exact ⟨fun hh => hh.2, fun hh => ⟨by omega, hh⟩⟩
  · have hj' : j = b - a := by omega
    subst hj'
    have hspc : span (compProfile h).cells = b - a := (Prof.span_cells (P := compProfile h)).trans hsK
    have hbP : b ≠ 0 := by omega
    have hY1 : wordY P.cells b = 0 := by
      rcases (hPb b).2 with h0 | h1
      · exact h0
      · exact absurd ((colI P (by omega) hbP).1 h1) (posComp_b h).2
    have hX1 : wordX P.cells b = 1 := (rowI P (by omega) (by omega)).2 (posComp_b h).1
    constructor
    · rw [← hspc, Words.wordX_span (compProfile h).isConnectedSkew_cells, hspc,
        show a + (b - a) = b by omega, hX1]
    · rw [← hspc, Words.wordY_span (compProfile h).isConnectedSkew_cells, hspc,
        show a + (b - a) = b by omega, hY1]

/-- **`eq:cell-blocks` for the first cell of the source occurrence**, with the source's own end
heads: `K` is the profile of the cell, `E` its end heads, and the head blocks of the source board at
the first and last head of the cell (both reads) are `A_σ + e r_σ` and `T_σ + b_σ ρ`. -/
theorem source_cell_blocks {r p w M' s : ℕ} {f : Lambda} {P₁ P₂ : Profile (r + 1)}
    {χ : Chart} (hχ : χ.IsProperLegal) (hch : χ.IsChartOf P₁.cells)
    (hper : χ.period = p) (hwid : χ.ω.width = w) (hM : span χ.D = M' + 1) (hM1 : 1 ≤ M')
    (hw : w < p) (St : Setting p w s f P₁ P₂) (hs : s = p + w)
    (hsK : Prof.span (compProfile (St.O₁.flags.comp 0 St.O₁.r_pos)) = p + w)
    (hgs : St.O₁.a 1 + (p + w) ≤ Prof.span P₁) :
    CellBlocksAt P₁ (compProfile (St.O₁.flags.comp 0 St.O₁.r_pos)) p w hsK (St.O₁.a 1) hgs := by
  obtain ⟨hspF, -, hM2, hp2, hwp⟩ := IsProperLegalOfPitch.span_data ⟨hχ, hper⟩ hch
  have hω : χ.ω.IsLegal := hχ.2.2.2
  have hD : IsConnectedSkew χ.D := hχ.1
  have hωp : χ.ω.period = (p : ℤ) := by rw [← hper]; rfl
  obtain ⟨u, hu⟩ := hch
  have hv : ∃ v, χ.ω.compose χ.D = translate v P₁.cells := ⟨-u, Windows.eq_translate_symm hu⟩
  have hLH := Domino.chart_largeHeights (χ := χ) (p := p) ⟨hχ, hper⟩ (v := u) hu
  have hsp : Prof.span P₁ = (M' + 1) * p + χ.ω.width := by
    have := prof_span_of_composite (P := P₁) hω hωp hD hu
    rw [hM] at this; exact this
  obtain ⟨i, hi, hi1, -⟩ := occOnGrid_of_largeHeights_len (t := 1) hv hsp hLH le_rfl
    (by rw [hs, hwid]; ring) St.O₁ 1 le_rfl St.O₁.r_pos
  obtain ⟨-, hiM, -, -, -, -, -, -, -, h2, h3⟩ :=
    source_cell_outer hχ ⟨u, hu⟩ hper hwid hM hM1 hw St hs (k := 0) St.O₁.r_pos hi
  obtain ⟨hwA, hwB⟩ := source_window_words hχ ⟨u, hu⟩ hper hwid hM hM1 hw St hs hi
  rw [hwid] at hsp
  have hc := St.O₁.flags.comp 0 St.O₁.r_pos
  have h01 : St.O₁.a (0 + 1) = St.O₁.a 1 := rfl
  have he : St.O₁.e 0 = St.O₁.a 1 + (p + w) := by
    have := St.O₁.e_eq 0 St.O₁.r_pos
    omega
  have hba : St.O₁.e 0 - St.O₁.a (0 + 1) = p + w := by omega
  have hbs : St.O₁.e 0 < Prof.span P₁ := by
    have : (i + 1) * p ≤ M' * p := Nat.mul_le_mul_right p hiM
    have e : (i + 1) * p = i * p + p := by ring
    have : M' * p + w < (M' + 1) * p + w := by
      have : (M' + 1) * p = M' * p + p := by ring
      omega
    omega
  have hcomp' : IsPosComp (profRows P₁, profCols P₁) (St.O₁.a 1) (St.O₁.a 1 + (p + w)) := by
    have := hc
    rw [he] at this
    exact this
  obtain ⟨hR, hC⟩ := compProfile_flags_iff P₁ hc
  have hKw : ∀ j, j ≤ p + w → wordX (compProfile hc).cells j = wordX P₁.cells (i * p + j) ∧
      wordY (compProfile hc).cells j = wordY P₁.cells (i * p + j) := by
    intro j hj
    have := compProfile_words P₁ hc hbs (j := j) (by omega)
    refine ⟨this.1.trans ?_, this.2.trans ?_⟩ <;> rw [h01, hi]
  -- heights and cuts of the cell
  have hK1 : heightB (compProfile hc).cells w = 1 := by
    rw [heightB_compProfile P₁ hc hbs (by omega), h01, hi, h2]; rfl
  have hK2 : heightB (compProfile hc).cells (p - 1) = 1 := by
    rw [heightB_compProfile P₁ hc hbs (by omega), h01, hi]
    have : i * p + (p - 1) = (i + 1) * p - 1 := by
      have : 1 ≤ p := by omega
      rw [Nat.add_mul, one_mul]; omega
    rw [this, h3]; rfl
  have c1 : IsCut (Prof.properPaddedInverse (compProfile hc)) (w + 1) :=
    Strip.isCut_properPadded_generic _ (by omega) (by omega) (by rw [Nat.add_sub_cancel]; exact hK1)
  have c2 : IsCut (Prof.properPaddedInverse (compProfile hc)) p :=
    Strip.isCut_properPadded_generic _ (by omega) (by omega) hK2
  refine cellBlocksAt_of_paper (F := P₁.cells) ⟨hχ, hper⟩ ⟨u, hu⟩ hwid P₁ P₁ (compProfile hc) 0
    (by rw [SkewGluing.translate_zero]) rfl rfl hsK c1 c2 ?_ ?_ (St.O₁.a 1) hgs hcomp' ?_ ?_
  · intro j hj
    obtain ⟨a1, a2⟩ := hKw j (by omega)
    obtain ⟨b1, b2⟩ := hwA j hj
    exact ⟨b1.symm.trans a1.symm, b2.symm.trans a2.symm⟩
  · intro c hc'
    obtain ⟨a1, a2⟩ := hKw (p + w - c) (by omega)
    obtain ⟨b1, b2⟩ := hwB c hc'
    have e : i * p + (p + w - c) = (i + 1) * p + w - c := by
      have : 1 ≤ p := by omega
      rw [Nat.add_mul, one_mul]; omega
    rw [e] at a1 a2
    rw [hsp] at b1 b2 ⊢
    exact ⟨b1.trans a1.symm, b2.trans a2.symm⟩
  · intro x hx1 hx2
    rcases lt_or_eq_of_le hx2 with hlt | rfl
    · have := hC x (by omega)
      exact ⟨fun hh => this.2 ⟨by omega, hh⟩, fun hh => (this.1 hh).2⟩
    · have h1 : St.O₁.a 1 + (p + w) ∉ profCols P₁ := (posComp_b hcomp').2
      have h2' : p + w ∉ profCols (compProfile hc) := fun hh => by
        have := cols_lt_span (compProfile hc) hh
        omega
      exact ⟨fun hh => absurd hh h1, fun hh => absurd hh h2'⟩
  · intro x hx
    exact (hR x (by omega)).symm

end SkewRestorationClock.Cell
