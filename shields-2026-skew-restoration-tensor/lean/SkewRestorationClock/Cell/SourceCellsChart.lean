/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Cell/SourceCellsChart.lean (full module, restored from the slim version for the cell admission closure)
import SkewRestorationClock.Cell.FreeFirstChartPaired
import SkewRestorationClock.Strip.WordsCellCuts
import SkewRestorationClock.Strip.WordsLargeBridge
import SkewRestorationClock.Windows.BordersWinOccGrid
import SkewRestorationClock.Cell.CompHeights
import SkewRestorationClock.Strip.WordsNoOcc

/-!
# The cells of a chart source: outer heights, outer words and equal boards

Formalizes `shields-2026-skew-restoration-clock.tex`, «Heads on a grid» (`prop:two-slots`: "a
coarse component on `[a, a + l]` has opening and closing support pairs `11`, `00`") and «The whole
cell and the first internal head» (`lem:cell-blocks`: "every source cell component is a translate
of `E`").

For a proper legal chart source `P₁` over the outer `D` of span `M' + 1` and a `Setting` of a cell prime
(`s = p + w`), an occurrence of the source that starts at `a p` is a positive component of the
proper flags of span `p + w`:

* `source_cell_outer`: the outer has heights `1, 2, 1` at `i - 1, i, i + 1` and the outer bits
  `(X, Y) = (0, 1)` at `i`, `(1, 0)` at `i + 1`: the coarse component of span one opens with a rise
  and closes with a fall.  The bits at the two cells of any two occurrences are therefore equal
  (`hports` of `equalSourceCells_composite_of_onGrid`).
* `source_children_eq`: all child boards of the source occurrence are one board
  (`Strip.equalSourceCells_composite_of_onGrid` for consecutive cells, and induction).
* `source_cell_cuts`: the child board of an occurrence has the cuts at `w + 1` and `p`
  (`childBoard_isCut_of_height`, `heightB_compProfile`).

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Windows
  SkewRestorationClock.Words SkewRestorationClock.Grid SkewRestorationClock.Ribbon
  SkewRestorationClock.Strip Matrix PowerSeries

/-- **An occurrence of the source starting at `i p` is a coarse cell of the outer.** -/
theorem source_cell_outer {r p w M' s : ℕ} {f : Lambda} {P₁ P₂ : Profile (r + 1)}
    {χ : Chart} (hχ : χ.IsProperLegal) (hch : χ.IsChartOf P₁.cells)
    (hper : χ.period = p) (hwid : χ.ω.width = w) (hM : span χ.D = M' + 1) (hM1 : 1 ≤ M')
    (hw : w < p) (St : Setting p w s f P₁ P₂) (hs : s = p + w) {k : ℕ} (hk : k < St.O₁.r)
    {i : ℕ} (hi : St.O₁.a (k + 1) = i * p) :
    1 ≤ i ∧ i + 1 ≤ M' ∧ heightB χ.D (i - 1) = 1 ∧ heightB χ.D i = 2 ∧ heightB χ.D (i + 1) = 1 ∧
      wordX χ.D i = 0 ∧ wordY χ.D i = 1 ∧ wordX χ.D (i + 1) = 1 ∧ wordY χ.D (i + 1) = 0 ∧
      heightB P₁.cells (i * p + w) = 2 ∧ heightB P₁.cells ((i + 1) * p - 1) = 2 := by
  obtain ⟨hspF, -, hM2, hp2, hwp⟩ := IsProperLegalOfPitch.span_data ⟨hχ, hper⟩ hch
  rw [hM, hwid] at hspF
  have hN : SkewGluing.span P₁.cells = (M' + 1) * p + w := hspF
  have hspan : Prof.span P₁ = (M' + 1) * p + w := (Prof.span_cells (P := P₁)).symm.trans hN
  obtain ⟨-, -, -, -, hfacts⟩ :=
    chart_facts P₁.isConnectedSkew_cells hχ hch hper hwid hp2 (by omega : 2 ≤ M' + 1) hw hN
  have hc := St.O₁.flags.comp k hk
  have he : St.O₁.e k = St.O₁.a (k + 1) + s := St.O₁.e_eq k hk
  have hA1 : 1 ≤ St.O₁.a (k + 1) := by
    have := cols_pos P₁ (posComp_a hc).1
    omega
  have hBs : St.O₁.e k < Prof.span P₁ := by
    have := (posComp_b hc).1
    exact rows_lt_span P₁ (by simpa [profRows] using this)
  have h0c : 0 ∉ profCols P₁ := fun h => by have := cols_pos P₁ h; omega
  have h0r : 0 ∉ profRows P₁ := Strip.profRows_zero_notMem P₁
  have hAlow : heightB P₁.cells (St.O₁.a (k + 1) - 1) = 1 := by
    have h := Strip.hAt_eq_heightB P₁ h0c h0r (k := St.O₁.a (k + 1) - 1) (by omega)
    rw [show St.O₁.a (k + 1) - 1 + 1 = St.O₁.a (k + 1) by omega, hc.2.1] at h
    omega
  have hBhigh : heightB P₁.cells (St.O₁.e k) = 1 := by
    have h := Strip.hAt_eq_heightB P₁ h0c h0r (k := St.O₁.e k) hBs
    rw [hc.2.2.2] at h
    omega
  have hmid : ∀ j, St.O₁.a (k + 1) ≤ j → j < St.O₁.e k → 2 ≤ heightB P₁.cells j := by
    intro j h1 h2
    have h := Strip.hAt_eq_heightB P₁ h0c h0r (k := j) (by omega)
    have := hc.2.2.1 j h1 h2
    omega
  have hip : 1 ≤ i := by
    rcases Nat.eq_zero_or_pos i with rfl | h
    · rw [zero_mul] at hi; omega
    · exact h
  have hiM : i + 1 < M' + 1 := by
    have : (i + 1) * p < (M' + 1) * p := by
      have e : (i + 1) * p = i * p + p := by ring
      omega
    exact Nat.lt_of_mul_lt_mul_right this
  have f0 := hfacts (i - 1) (by omega)
  have f1 := hfacts i (by omega)
  have f2 := hfacts (i + 1) (by omega)
  have eA : (i - 1 + 1) * p - 1 = St.O₁.a (k + 1) - 1 := by rw [Nat.sub_add_cancel hip, hi]
  have hH0 : heightB χ.D (i - 1) = 1 := by rw [f0.1, f0.2.1, eA]; exact hAlow
  have hH1 : 2 ≤ heightB χ.D i := by
    rw [f1.1]
    exact hmid _ (by nlinarith) (by nlinarith)
  have hH2 : heightB χ.D (i + 1) = 1 := by
    rw [f2.1, show (i + 1) * p + w = St.O₁.e k by rw [he, hi, hs]; ring]
    exact hBhigh
  have hD : IsConnectedSkew χ.D := hχ.1
  obtain ⟨⟨bx1, bx2⟩, ⟨by1, by2⟩⟩ := And.intro (Ribbon.word_binary hD i) (Ribbon.word_binary hD (i + 1))
  have s1 := Strip.heightB_succ χ.D (i - 1)
  rw [Nat.sub_add_cancel hip] at s1
  have s2 := Strip.heightB_succ χ.D i
  have hH1' : heightB χ.D i = 2 := by
    rcases bx1 with h | h <;> rcases by1 with h' | h' <;> omega
  refine ⟨hip, by omega, hH0, hH1', hH2, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rcases bx1 with h | h <;> rcases by1 with h' | h' <;> omega
  · rcases bx1 with h | h <;> rcases by1 with h' | h' <;> omega
  · rcases bx2 with h | h <;> rcases by2 with h' | h' <;> omega
  · rcases bx2 with h | h <;> rcases by2 with h' | h' <;> omega
  · rw [← f1.1]; exact hH1'
  · rw [← f1.2.1, ← f1.1]; exact hH1'

/-- **All child boards of the source occurrence are one board.** -/
theorem source_children_eq {r p w M' s : ℕ} {f : Lambda} {P₁ P₂ : Profile (r + 1)}
    {χ : Chart} (hχ : χ.IsProperLegal) (hch : χ.IsChartOf P₁.cells)
    (hper : χ.period = p) (hwid : χ.ω.width = w) (hM : span χ.D = M' + 1) (hM1 : 1 ≤ M')
    (hw : w < p) (St : Setting p w s f P₁ P₂) (hs : s = p + w) :
    ∀ (k k' : ℕ) (L L' : Matrix (Fin (s + 1)) (Fin (s + 1)) LambdaField)
      (C I C' I' : Finset (Fin (s + 1))), k < St.O₁.r → k' < St.O₁.r →
      IsChildBoard St.O₁.mate k L C I → IsChildBoard St.O₁.mate k' L' C' I' → L = L' := by
  classical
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
  have hgrid := occOnGrid_of_largeHeights_len (t := 1) hv hsp hLH le_rfl
    (by rw [hs, hwid]; ring) St.O₁
  have hg : OccOnGrid St.O₁ p (M' + 1) := by
    intro j h1 h2
    obtain ⟨c, hc1, hc2, hc3⟩ := hgrid j h1 h2
    exact ⟨c, hc2, hc3, hc1⟩
  obtain ⟨s', t', hph⟩ := hω.exists_hasPhases
  obtain ⟨⟨hs0, -, ht0, -⟩, -⟩ := MarkedInner.HasPhases.facts hω hph
  lift s' to ℕ using hs0
  lift t' to ℕ using ht0
  have hcons : ∀ k, k + 1 < St.O₁.r → ∀ (L L' : Matrix (Fin (s + 1)) (Fin (s + 1)) LambdaField)
      (C I C' I' : Finset (Fin (s + 1))), IsChildBoard St.O₁.mate k L C I →
      IsChildBoard St.O₁.mate (k + 1) L' C' I' → L = L' := by
    intro k hk L L' C I C' I' hl hr'
    refine equalSourceCells_composite_of_onGrid hω hωp hp2 hph hD hM hv (by rw [hs, hwid])
      St.O₁ hg hk ?_ hl hr'
    intro i i' h1 h2
    obtain ⟨-, -, -, -, -, a1, a2, a3, a4, -, -⟩ :=
      source_cell_outer hχ ⟨u, hu⟩ hper hwid hM hM1 hw St hs (k := k) (by omega) h1
    obtain ⟨-, -, -, -, -, b1, b2, b3, b4, -, -⟩ :=
      source_cell_outer hχ ⟨u, hu⟩ hper hwid hM hM1 hw St hs (k := k + 1) hk h2
    exact ⟨⟨by rw [a1, b1], by rw [a2, b2]⟩, ⟨by rw [a3, b3], by rw [a4, b4]⟩⟩
  have hex : ∀ k, k < St.O₁.r → ∃ (L : Matrix (Fin (s + 1)) (Fin (s + 1)) LambdaField)
      (C I : Finset (Fin (s + 1))), IsChildBoard St.O₁.mate k L C I := by
    intro k hk
    obtain ⟨L, C, I, hY, hC, hI⟩ := child_board_sel St.O₁.mate St.hs hk St.hd
      (St.O₁.mate_occ_eq hk)
    exact ⟨L, C, I, hY, hC, hI⟩
  obtain ⟨L0, C0, I0, h0⟩ := hex 0 St.O₁.r_pos
  have hall : ∀ k, k < St.O₁.r → ∀ (L : Matrix (Fin (s + 1)) (Fin (s + 1)) LambdaField)
      (C I : Finset (Fin (s + 1))), IsChildBoard St.O₁.mate k L C I → L = L0 := by
    intro k
    induction k with
    | zero =>
      intro _ L C I h
      exact (isChildBoard_unique St.O₁.mate h h0).1
    | succ k ih =>
      intro hk L C I h
      obtain ⟨Lk, Ck, Ik, hk'⟩ := hex k (by omega)
      exact (hcons k hk Lk L Ck Ik C I hk' h).symm.trans (ih (by omega) Lk Ck Ik hk')
  intro k k' L L' C I C' I' hk hk' h h'
  exact (hall k hk L C I h).trans (hall k' hk' L' C' I' h').symm

/-- **The child boards of the source occurrence have the cuts of a cell at `w + 1` and `p`.** -/
theorem source_cell_cuts {r p w M' s : ℕ} {f : Lambda} {P₁ P₂ : Profile (r + 1)}
    {χ : Chart} (hχ : χ.IsProperLegal) (hch : χ.IsChartOf P₁.cells)
    (hper : χ.period = p) (hwid : χ.ω.width = w) (hM : span χ.D = M' + 1) (hM1 : 1 ≤ M')
    (hw : w < p) (St : Setting p w s f P₁ P₂) (hs : s = p + w) {k : ℕ} (hk : k < St.O₁.r)
    {LY : Matrix (Fin (s + 1)) (Fin (s + 1)) LambdaField} {CY IY : Finset (Fin (s + 1))}
    (h : IsChildBoard St.O₁.mate k LY CY IY) : IsCut LY (w + 1) ∧ IsCut LY p := by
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
  obtain ⟨c, hc1, hc2, -⟩ := occOnGrid_of_largeHeights_len (t := 1) hv hsp hLH le_rfl
    (by rw [hs, hwid]; ring) St.O₁ (k + 1) (by omega) (by omega)
  obtain ⟨-, -, -, -, -, -, -, -, -, e1, e2⟩ :=
    source_cell_outer hχ ⟨u, hu⟩ hper hwid hM hM1 hw St hs hk hc1
  have hcomp := St.O₁.flags.comp k hk
  have he : St.O₁.e k = St.O₁.a (k + 1) + s := St.O₁.e_eq k hk
  have hBs : St.O₁.e k < Prof.span P₁ := by
    have := (posComp_b hcomp).1
    exact rows_lt_span P₁ (by simpa [profRows] using this)
  constructor
  · refine childBoard_isCut_of_height St.O₁ hk h (by omega) (by omega) ?_
    rw [Nat.add_sub_cancel, heightB_compProfile P₁ hcomp hBs (by omega), hc1, e1]; norm_num
  · refine childBoard_isCut_of_height St.O₁ hk h (by omega) (by omega) ?_
    rw [heightB_compProfile P₁ hcomp hBs (by omega), hc1]
    have : c * p + (p - 1) = (c + 1) * p - 1 := by
      have : 1 ≤ p := by omega
      rw [Nat.add_mul, one_mul]; omega
    rw [this, e2]; norm_num

end SkewRestorationClock.Cell
