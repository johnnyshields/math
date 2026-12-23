/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Cell.SourceCellOperator
import SkewRestorationClock.Cell.SourceCellBlocksK
import SkewRestorationClock.Strip.RowOuter

/-!
# A source occurrence is a translate of `ω ∘ A` with `span A = 1`

Formalizes `shields-2026-skew-restoration-clock.tex`, «Admitting a mark on a single copy»
(`sec:cell`) and «The whole cell and the first internal head» (`lem:cell-blocks`): "every source
cell component is a translate of `E`", `E = ω ∘ A` for an outer of span one.

The words of the source at `i p + x`, `0 ≤ x ≤ p + w`, for an occurrence opening at `i p` (outer
bits `(0, 1)` at `i` and `(1, 0)` at `i + 1`, `source_cell_outer`), are those of `ω ∘ A₀` at `x`, for
`A₀` the row outer of span one: the head phases depend only on the outer bits
(`compose_head_words_cross`), the private phases are those of `ω.E`
(`privateWindowWords_compose`).  Two connected diagrams of span `p + w` with the same internal words
are translates (`eq_translate_of_window_words`).

* `source_cell_is_composite`: the cells of the profile of the occurrence are a translate of
  `ω.compose (rowOuter 1)`.
* `operator_of_legal_mark_gen`: `operator_of_legal_mark` for a profile of any index.
* `source_cell_operator`: `π Δ_+|_{R_0} = 0` on the proper board of a source occurrence.

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Domino
  SkewRestorationClock.Ribbon SkewRestorationClock.Windows SkewRestorationClock.Words
  SkewRestorationClock.Grid SkewRestorationClock.Strip Matrix PowerSeries

/-- **`operator_of_legal_mark` for a profile of any index.** -/
theorem operator_of_legal_mark_gen {p w : ℕ} {ω : MarkedInner} (hω : ω.IsLegal)
    (hp : ω.period = p) (hwd : ω.width = w) (hf : 2 ≤ p) {A : Diagram} (hA : IsConnectedSkew A)
    (hA1 : span A = 1) {n : ℕ} (PF : Profile n) (v : ℤ × ℤ)
    (hPF : PF.cells = translate v (ω.compose A)) :
    ∀ x, rhoRow w (boardW (Prof.span PF) (Prof.properPaddedInverse PF) jtSeries) ⬝ᵥ x = 0 →
      InKe w ((headA (Prof.span PF) w (Prof.properPaddedInverse PF) jtSeries -
        headT (Prof.span PF) w p (Prof.properPaddedInverse PF) jtSeries) *ᵥ x) := by
  subst hwd
  have hB : IsConnectedSkew (ω.compose A) := hω.isConnectedSkew_compose hA
  have e : cellProfile (ω.compose A) = ⟨n, PF⟩ := by
    rw [← cellProfile_translate hB v, ← hPF]
    exact cellProfile_cells PF
  obtain ⟨hnp, -⟩ := sourceNeutral_of_legal hω hp hf hA
  have h0 : neutralHead ω A p 0 = Operators.blk
      (projOp (Prof.span PF) (Prof.properPaddedInverse PF) jtSeries) (0 * p) (0 * p)
      (ω.width + 1) := by unfold neutralHead bdL; rw [e]
  have h1 : neutralHead ω A p (span A) = Operators.blk
      (projOp (Prof.span PF) (Prof.properPaddedInverse PF) jtSeries) (span A * p) (span A * p)
      (ω.width + 1) := by unfold neutralHead bdL; rw [e]
  rw [hA1] at hnp h1
  rw [zero_mul] at h0
  rw [one_mul] at h1
  have hW : boardW (Prof.span (cellProfile (ω.compose A)).2) (bdL (ω.compose A)) jtSeries =
      boardW (Prof.span PF) (Prof.properPaddedInverse PF) jtSeries := by
    unfold bdL; rw [e]
  rw [hW] at hnp
  intro x hx
  have := inKe_of_sourceNeutral hnp hx
  rw [h0, h1] at this
  exact this

/-- **The cells of a source occurrence are a translate of `ω ∘ A` for the row outer `A` of span
one.** -/
theorem source_cell_is_composite {r p w M' s : ℕ} {f : Lambda} {P₁ P₂ : Profile (r + 1)}
    {χ : Chart} (hχ : χ.IsProperLegal) (hch : χ.IsChartOf P₁.cells)
    (hper : χ.period = p) (hwid : χ.ω.width = w) (hM : span χ.D = M' + 1) (hM1 : 1 ≤ M')
    (hw : w < p) (St : Setting p w s f P₁ P₂) (hs : s = p + w) {k : ℕ} (hk : k < St.O₁.r) :
    ∃ v, (compProfile (St.O₁.flags.comp k hk)).cells =
      translate v (χ.ω.compose (rowOuter 1 (by norm_num))) := by
  obtain ⟨hspF, -, hM2, hp2, hwp⟩ := IsProperLegalOfPitch.span_data ⟨hχ, hper⟩ hch
  have hω : χ.ω.IsLegal := hχ.2.2.2
  have hD : IsConnectedSkew χ.D := hχ.1
  have hωp : χ.ω.period = (p : ℤ) := by rw [← hper]; rfl
  have hA₀ : IsConnectedSkew (rowOuter 1 (by norm_num)) := rowOuter_connected 1 (by norm_num)
  have hA₀1 : span (rowOuter 1 (by norm_num)) = 1 := span_rowOuter 1 (by norm_num)
  obtain ⟨u, hu⟩ := hch
  have hv : ∃ v, χ.ω.compose χ.D = translate v P₁.cells := ⟨-u, Windows.eq_translate_symm hu⟩
  have hLH := Domino.chart_largeHeights (χ := χ) (p := p) ⟨hχ, hper⟩ (v := u) hu
  have hsp : Prof.span P₁ = (M' + 1) * p + χ.ω.width := by
    have := prof_span_of_composite (P := P₁) hω hωp hD hu
    rw [hM] at this; exact this
  obtain ⟨i, hi, hi1, -⟩ := occOnGrid_of_largeHeights_len (t := 1) hv hsp hLH le_rfl
    (by rw [hs, hwid]; ring) St.O₁ (k + 1) (by omega) (by omega)
  obtain ⟨-, hiM, -, -, -, bx, bY, bx1, bY1, -, -⟩ :=
    source_cell_outer hχ ⟨u, hu⟩ hper hwid hM hM1 hw St hs (k := k) hk hi
  obtain ⟨s', t', hph⟩ := hω.exists_hasPhases
  obtain ⟨⟨hs0, -, ht0, -⟩, -⟩ := MarkedInner.HasPhases.facts hω hph
  lift s' to ℕ using hs0
  lift t' to ℕ using ht0
  have hc := St.O₁.flags.comp k hk
  have he : St.O₁.e k = St.O₁.a (k + 1) + (p + w) := by
    have := St.O₁.e_eq k hk
    omega
  have hbs : St.O₁.e k < Prof.span P₁ := rows_lt_span P₁ (posComp_b hc).1
  have hsK : Prof.span (compProfile hc) = p + w := by
    rw [span_compProfile]; omega
  have hspA : span (χ.ω.compose (rowOuter 1 (by norm_num))) = p + w := by
    rw [span_compose_nat hω hωp hA₀, hA₀1, hwid]; ring
  have hA₀x : wordX (rowOuter 1 (by norm_num)) 1 = 1 := by
    have := wordX_span hA₀; rwa [hA₀1] at this
  have hA₀y : wordY (rowOuter 1 (by norm_num)) 1 = 0 := by
    have := wordY_span hA₀; rwa [hA₀1] at this
  have hMp : (M' + 1) * p = M' * p + p := by ring
  have hw' : ∀ x, x ≤ p + w → ∀ hx : i * p + x ≤ Prof.span P₁,
      wordX P₁.cells (i * p + x) = wordX (χ.ω.compose (rowOuter 1 (by norm_num))) x ∧
      wordY P₁.cells (i * p + x) = wordY (χ.ω.compose (rowOuter 1 (by norm_num))) x := by
    intro x hx hxs
    rw [(word_cells_of_translate hv hxs).1, (word_cells_of_translate hv hxs).2]
    by_cases hxw : x ≤ w
    · have := compose_head_words_cross hω hωp hp2 hph hD hA₀ (j := i) (j' := 0) (by omega)
        (by omega) (by rw [bx, wordX_zero]) (by rw [bY, wordY_zero]) (r := x) (by rw [hwid]; exact hxw)
      rw [zero_mul, zero_add] at this
      exact this
    · by_cases hxp : x < p
      · have h1 := privateWindowWords_compose hω hωp hp2 hph hD (j := i) (by omega) x
          (by rw [hwid]; omega) hxp
        have h2 := privateWindowWords_compose hω hωp hp2 hph hA₀ (j := 0) (by omega) x
          (by rw [hwid]; omega) hxp
        rw [zero_mul, zero_add] at h2
        exact ⟨h1.1.trans h2.1.symm, h1.2.trans h2.2.symm⟩
      · obtain ⟨r', rfl⟩ : ∃ r', x = p + r' := ⟨x - p, by omega⟩
        have := compose_head_words_cross hω hωp hp2 hph hD hA₀ (j := i + 1) (j' := 1) (by omega)
          (by omega) (by rw [bx1]; exact hA₀x.symm) (by rw [bY1]; exact hA₀y.symm)
          (r := r') (by rw [hwid]; omega)
        rw [show i * p + (p + r') = (i + 1) * p + r' by ring, hA₀1] at *
        rw [one_mul] at this
        exact this
  have hall : ∀ x, x ≤ p + w →
      wordX (compProfile hc).cells x = wordX (χ.ω.compose (rowOuter 1 (by norm_num))) x ∧
      wordY (compProfile hc).cells x = wordY (χ.ω.compose (rowOuter 1 (by norm_num))) x := by
    intro x hx
    have hxs : i * p + x ≤ Prof.span P₁ := by omega
    obtain ⟨a1, a2⟩ := compProfile_words P₁ hc hbs (j := x) (by omega)
    obtain ⟨b1, b2⟩ := hw' x hx hxs
    have ea : St.O₁.a (k + 1) = i * p := hi
    exact ⟨a1.trans ((congrArg (wordX P₁.cells) (by rw [ea])).trans b1),
      a2.trans ((congrArg (wordY P₁.cells) (by rw [ea])).trans b2)⟩
  have hKc : IsConnectedSkew (compProfile hc).cells := (compProfile hc).isConnectedSkew_cells
  have hKs : span (compProfile hc).cells = p + w := by
    rw [Prof.span_cells (P := compProfile hc)]; exact hsK
  obtain ⟨v, hvv⟩ := eq_translate_of_window_words hKc (hω.isConnectedSkew_compose hA₀)
    (p := p) (w := w) hw hKs hspA (fun k' h1 h2 => hall k' (by omega))
    (fun k' h1 h2 => hall k' (by omega))
  exact ⟨-v, Windows.eq_translate_symm hvv⟩

/-- **`π Δ_+|_{R_0} = 0` on the proper board of a source occurrence.** -/
theorem source_cell_operator {r p w M' s : ℕ} {f : Lambda} {P₁ P₂ : Profile (r + 1)}
    {χ : Chart} (hχ : χ.IsProperLegal) (hch : χ.IsChartOf P₁.cells)
    (hper : χ.period = p) (hwid : χ.ω.width = w) (hM : span χ.D = M' + 1) (hM1 : 1 ≤ M')
    (hw : w < p) (St : Setting p w s f P₁ P₂) (hs : s = p + w) {k : ℕ} (hk : k < St.O₁.r) :
    ∀ x, rhoRow w (boardW (Prof.span (compProfile (St.O₁.flags.comp k hk)))
        (Prof.properPaddedInverse (compProfile (St.O₁.flags.comp k hk))) jtSeries) ⬝ᵥ x = 0 →
      InKe w ((headA (Prof.span (compProfile (St.O₁.flags.comp k hk))) w
          (Prof.properPaddedInverse (compProfile (St.O₁.flags.comp k hk))) jtSeries -
        headT (Prof.span (compProfile (St.O₁.flags.comp k hk))) w p
          (Prof.properPaddedInverse (compProfile (St.O₁.flags.comp k hk))) jtSeries) *ᵥ x) := by
  obtain ⟨hspF, -, hM2, hp2, hwp⟩ := IsProperLegalOfPitch.span_data ⟨hχ, hper⟩ hch
  obtain ⟨v, hv⟩ := source_cell_is_composite hχ hch hper hwid hM hM1 hw St hs hk
  exact operator_of_legal_mark_gen hχ.2.2.2 (by rw [← hper]; rfl) hwid hp2
    (rowOuter_connected 1 (by norm_num)) (span_rowOuter 1 (by norm_num))
    (compProfile (St.O₁.flags.comp k hk)) v hv

end SkewRestorationClock.Cell
