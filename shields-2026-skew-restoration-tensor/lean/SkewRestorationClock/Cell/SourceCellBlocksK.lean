/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Cell/SourceCellBlocksK.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Cell.SourceCellBlocks

/-!
# `eq:cell-blocks` for any occurrence of the source

Formalizes `shields-2026-skew-restoration-clock.tex`, «The whole cell and the first internal head»
(`lem:cell-blocks`): "The same formulas apply to the source with its own signals."
`source_cell_blocksK` is `source_cell_blocks` for the occurrence `k` (`g = St.O₁.a (k + 1) = i p`), not
only the first one: `source_head_wordsK`, `source_window_wordsK` are the word identifications at
that cell.

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Domino
  SkewRestorationClock.Ribbon SkewRestorationClock.Windows SkewRestorationClock.Compensation
  SkewRestorationClock.Words SkewRestorationClock.Grid SkewRestorationClock.Strip Matrix
  PowerSeries Finset

/-- **The head words of the source at an occurrence `k` opening at `i p` are those at `0`**, for the
coarse cell of the outer with outer bits `(0, 1)` at `i` (`compose_head_words_cross`). -/
theorem source_head_wordsK {r p w M' s : ℕ} {f : Lambda} {P₁ P₂ : Profile (r + 1)}
    {χ : Chart} (hχ : χ.IsProperLegal) (hch : χ.IsChartOf P₁.cells)
    (hper : χ.period = p) (hwid : χ.ω.width = w) (hM : span χ.D = M' + 1) (hM1 : 1 ≤ M')
    (hw : w < p) (St : Setting p w s f P₁ P₂) (hs : s = p + w) {k : ℕ}
    (hk : k < St.O₁.r) {i : ℕ} (hi : St.O₁.a (k + 1) = i * p) :
    ∀ x, x ≤ w → wordX P₁.cells (St.O₁.a (k + 1) + x) = wordX P₁.cells x ∧
      wordY P₁.cells (St.O₁.a (k + 1) + x) = wordY P₁.cells x := by
  obtain ⟨hspF, -, hM2, hp2, hwp⟩ := IsProperLegalOfPitch.span_data ⟨hχ, hper⟩ hch
  have hω : χ.ω.IsLegal := hχ.2.2.2
  have hD : IsConnectedSkew χ.D := hχ.1
  have hωp : χ.ω.period = (p : ℤ) := by rw [← hper]; rfl
  obtain ⟨-, hiM, -, -, -, bx, bY, -⟩ :=
    source_cell_outer hχ hch hper hwid hM hM1 hw St hs (k := k) hk hi
  obtain ⟨u, hu⟩ := hch
  have hv : ∃ v, χ.ω.compose χ.D = translate v P₁.cells := ⟨-u, Windows.eq_translate_symm hu⟩
  have hsp : Prof.span P₁ = (M' + 1) * p + χ.ω.width := by
    have := prof_span_of_composite (P := P₁) hω hωp hD hu
    rw [hM] at this; exact this
  obtain ⟨s', t', hph⟩ := hω.exists_hasPhases
  obtain ⟨⟨hs0, -, ht0, -⟩, -⟩ := MarkedInner.HasPhases.facts hω hph
  lift s' to ℕ using hs0
  lift t' to ℕ using ht0
  intro x hx
  have hip : i * p + x ≤ Prof.span P₁ := by
    have : (i + 1) * p ≤ (M' + 1) * p := Nat.mul_le_mul_right p (by omega)
    have e : (i + 1) * p = i * p + p := by ring
    rw [hsp]; omega
  have hx0 : x ≤ Prof.span P₁ := by omega
  have hcross := compose_head_words_cross hω hωp hp2 hph hD hD (j := i) (j' := 0)
    (by omega) (by omega) (by rw [bx, wordX_zero]) (by rw [bY, wordY_zero]) (r := x)
    (by omega)
  rw [zero_mul, zero_add] at hcross
  rw [hi, (word_cells_of_translate hv hip).1, (word_cells_of_translate hv hip).2,
    (word_cells_of_translate hv hx0).1, (word_cells_of_translate hv hx0).2]
  exact hcross

/-- **The first and last `p` positions of a chart source are those of its cells.**  For the
occurrence of the source opening at `g = i p`, `y = g + p + w`: the words at `g + x` and `x`
agree for `x < p`, and those at `span - c` and `y - c` for `c < p`. -/
theorem source_window_wordsK {r p w M' s : ℕ} {f : Lambda} {P₁ P₂ : Profile (r + 1)}
    {χ : Chart} (hχ : χ.IsProperLegal) (hch : χ.IsChartOf P₁.cells)
    (hper : χ.period = p) (hwid : χ.ω.width = w) (hM : span χ.D = M' + 1) (hM1 : 1 ≤ M')
    (hw : w < p) (St : Setting p w s f P₁ P₂) (hs : s = p + w) {k : ℕ}
    (hk : k < St.O₁.r) {i : ℕ} (hi : St.O₁.a (k + 1) = i * p) :
    (∀ x, x < p → wordX P₁.cells (i * p + x) = wordX P₁.cells x ∧
      wordY P₁.cells (i * p + x) = wordY P₁.cells x) ∧
    (∀ c, c < p → wordX P₁.cells (Prof.span P₁ - c) = wordX P₁.cells ((i + 1) * p + w - c) ∧
      wordY P₁.cells (Prof.span P₁ - c) = wordY P₁.cells ((i + 1) * p + w - c)) := by
  obtain ⟨hspF, -, hM2, hp2, hwp⟩ := IsProperLegalOfPitch.span_data ⟨hχ, hper⟩ hch
  have hω : χ.ω.IsLegal := hχ.2.2.2
  have hD : IsConnectedSkew χ.D := hχ.1
  have hωp : χ.ω.period = (p : ℤ) := by rw [← hper]; rfl
  obtain ⟨hi1, hiM, -, -, -, bx, bY, bx1, bY1, -⟩ :=
    source_cell_outer hχ hch hper hwid hM hM1 hw St hs (k := k) hk hi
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
    · have := source_head_wordsK hχ ⟨u, hu⟩ hper hwid hM hM1 hw St hs hk hi x hxw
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

/-- **`eq:cell-blocks` for the first cell of the source occurrence**, with the source's own end
heads: `K` is the profile of the cell, `E` its end heads, and the head blocks of the source board at
the first and last head of the cell (both reads) are `A_σ + e r_σ` and `T_σ + b_σ ρ`. -/
theorem source_cell_blocksK {r p w M' s : ℕ} {f : Lambda} {P₁ P₂ : Profile (r + 1)}
    {χ : Chart} (hχ : χ.IsProperLegal) (hch : χ.IsChartOf P₁.cells)
    (hper : χ.period = p) (hwid : χ.ω.width = w) (hM : span χ.D = M' + 1) (hM1 : 1 ≤ M')
    (hw : w < p) (St : Setting p w s f P₁ P₂) (hs : s = p + w) {k : ℕ} (hk : k < St.O₁.r)
    (hsK : Prof.span (compProfile (St.O₁.flags.comp k hk)) = p + w)
    (hgs : St.O₁.a (k + 1) + (p + w) ≤ Prof.span P₁) :
    CellBlocksAt P₁ (compProfile (St.O₁.flags.comp k hk)) p w hsK (St.O₁.a (k + 1)) hgs := by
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
    (by rw [hs, hwid]; ring) St.O₁ (k + 1) (by omega) (by omega)
  obtain ⟨-, hiM, -, -, -, -, -, -, -, h2, h3⟩ :=
    source_cell_outer hχ ⟨u, hu⟩ hper hwid hM hM1 hw St hs (k := k) hk hi
  obtain ⟨hwA, hwB⟩ := source_window_wordsK hχ ⟨u, hu⟩ hper hwid hM hM1 hw St hs hk hi
  rw [hwid] at hsp
  have hc := St.O₁.flags.comp k hk
  have he : St.O₁.e k = St.O₁.a (k + 1) + (p + w) := by
    have := St.O₁.e_eq k hk
    omega
  have hba : St.O₁.e k - St.O₁.a (k + 1) = p + w := by omega
  have hbs : St.O₁.e k < Prof.span P₁ := by
    have : (i + 1) * p ≤ M' * p := Nat.mul_le_mul_right p hiM
    have e : (i + 1) * p = i * p + p := by ring
    have : M' * p + w < (M' + 1) * p + w := by
      have : (M' + 1) * p = M' * p + p := by ring
      omega
    omega
  have hcomp' : IsPosComp (profRows P₁, profCols P₁) (St.O₁.a (k + 1)) (St.O₁.a (k + 1) + (p + w)) := by
    have := hc
    rw [he] at this
    exact this
  obtain ⟨hR, hC⟩ := compProfile_flags_iff P₁ hc
  have hKw : ∀ j, j ≤ p + w → wordX (compProfile hc).cells j = wordX P₁.cells (i * p + j) ∧
      wordY (compProfile hc).cells j = wordY P₁.cells (i * p + j) := by
    intro j hj
    have := compProfile_words P₁ hc hbs (j := j) (by omega)
    refine ⟨this.1.trans ?_, this.2.trans ?_⟩ <;> rw [hi]
  -- heights and cuts of the cell
  have hK1 : heightB (compProfile hc).cells w = 1 := by
    rw [heightB_compProfile P₁ hc hbs (by omega), hi, h2]; rfl
  have hK2 : heightB (compProfile hc).cells (p - 1) = 1 := by
    rw [heightB_compProfile P₁ hc hbs (by omega), hi]
    have : i * p + (p - 1) = (i + 1) * p - 1 := by
      have : 1 ≤ p := by omega
      rw [Nat.add_mul, one_mul]; omega
    rw [this, h3]; rfl
  have c1 : IsCut (Prof.properPaddedInverse (compProfile hc)) (w + 1) :=
    Strip.isCut_properPadded_generic _ (by omega) (by omega) (by rw [Nat.add_sub_cancel]; exact hK1)
  have c2 : IsCut (Prof.properPaddedInverse (compProfile hc)) p :=
    Strip.isCut_properPadded_generic _ (by omega) (by omega) hK2
  refine cellBlocksAt_of_paper (F := P₁.cells) ⟨hχ, hper⟩ ⟨u, hu⟩ hwid P₁ P₁ (compProfile hc) 0
    (by rw [SkewGluing.translate_zero]) rfl rfl hsK c1 c2 ?_ ?_ (St.O₁.a (k + 1)) hgs hcomp' ?_ ?_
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
    · have h1 : St.O₁.a (k + 1) + (p + w) ∉ profCols P₁ := (posComp_b hcomp').2
      have h2' : p + w ∉ profCols (compProfile hc) := fun hh => by
        have := cols_lt_span (compProfile hc) hh
        omega
      exact ⟨fun hh => absurd hh h1, fun hh => absurd hh h2'⟩
  · intro x hx
    exact (hR x (by omega)).symm

end SkewRestorationClock.Cell
