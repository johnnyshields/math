/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Cell/PropAdmissionOfFinal.lean (full module, restored from the slim version for the cell admission closure)
import SkewRestorationClock.Cell.AdmCellEitherFinalK
import SkewRestorationClock.Cell.FreeFirstAll
import SkewRestorationClock.Grid.CellSandwichChart
import SkewRestorationClock.Probes.ParentCutsRows
import SkewRestorationClock.Domino.ChartLargeHeights

/-!
# `PropAdmission` from the final statement of the cell setting

Formalizes `shields-2026-skew-restoration-clock.tex`, «Admitting a mark on a single copy»
(`prop:admission`), in the form consumed by `thm:pitch` (`Grid.PropAdmission`).

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Ribbon SkewRestorationClock.Grid
  SkewRestorationClock.Words SkewRestorationClock.Strip SkewRestorationClock.Domino
  SkewRestorationClock.Windows SkewRestorationClock.Compensation PowerSeries Matrix

private theorem xi_zero_eq_schur' {r : ℕ} {Q R : Profile (r + 1)} (h : Q.schur = R.schur) :
    Q.xi 0 = R.xi 0 := by
  have h1 := span_eq_of_cellSchur_eq Q.isConnectedSkew_cells R.isConnectedSkew_cells
    (by rw [cellSchur_cells, cellSchur_cells]; exact h)
  rw [Prof.span_cells (P := Q), Prof.span_cells (P := R)] at h1
  have a1 := Q.xi_pos 0
  have a2 := R.xi_pos 0
  have : (Q.xi 0).toNat = (R.xi 0).toNat := h1
  omega

/-- A component profile depends only on the endpoints. -/
theorem compProfile_cells_congr {n : ℕ} (P : Profile n) {A B A' B' : ℕ}
    (h : IsPosComp (profRows P, profCols P) A B) (h' : IsPosComp (profRows P, profCols P) A' B')
    (hA : A = A') (hB : B = B') : (compProfile h).cells = (compProfile h').cells := by
  subst hA; subst hB; rfl

/-- **The windows of a large component of the mate of a chart source.** -/
theorem compWindows_of_chart {r p w M : ℕ} {P₁ P₂ : Profile (r + 1)}
    (hS : P₁.schur = P₂.schur) {χ : Chart} (hχ : χ.IsProperLegal) (hch : χ.IsChartOf P₁.cells)
    (hper : χ.period = p) (hwid : χ.ω.width = w) (hM2 : 2 ≤ M) (hp : 2 ≤ p) (hw : w < p)
    (hspD : span χ.D = M) (hN : SkewGluing.span P₁.cells = M * p + w) {A B : ℕ}
    (h0 : IsPosComp (profRows P₂, profCols P₂) A B) (hl : p ≤ B - A) (hsp : B - A = p + w) :
    WindowsAgree p (compProfile h0).cells P₂.cells := by
  have hP := Cell.properDet_eq_of_schur_eq hS (xi_zero_eq_schur' hS)
  obtain ⟨u, hu⟩ := hch
  obtain ⟨S, ⟨i, hi, hai⟩, -⟩ := setting_of_component_of_chart ⟨hχ, hper⟩ hu hwid hS hP h0 hl
  have hW := Probes.windows_of_chart_source_rows S hχ ⟨u, hu⟩ hper hwid hp hM2 hw (by omega) hN
    (t := 1) le_rfl (by rw [hsp, hwid]; ring)
  have h1 := hW (i + 1) (by omega)
  have hc : S.cellOf (i + 1) = (compProfile (S.O₂.flags.comp i hi)).cells := by
    simp only [Setting.cellOf, dif_pos hi]
  rw [hc] at h1
  have hb : S.O₂.e i = A + (B - A) := by rw [S.O₂.e_eq i hi, hai]
  rw [compProfile_cells_congr P₂ (S.O₂.flags.comp i hi) h0 hai (by omega)] at h1
  exact h1

/-- **The cell flags of the large components are those of `K`**, from the windows of each. -/
theorem kwin_of_windows {n kK p w : ℕ} (P₂ : Profile n) (K : Profile kK) (hw : w < p)
    (hsK : Prof.span K = p + w)
    (hWAK : WindowsAgree p K.cells P₂.cells)
    (hall : ∀ g (hC : IsPosComp (profRows P₂, profCols P₂) g (g + (p + w))),
      WindowsAgree p (compProfile hC).cells P₂.cells) :
    ∀ g, IsPosComp (profRows P₂, profCols P₂) g (g + (p + w)) →
      (∀ x, 1 ≤ x → x ≤ p + w → (g + x ∈ profCols P₂ ↔ x ∈ profCols K)) ∧
        (∀ x, x < p + w → (g + x ∈ profRows P₂ ↔ x ∈ profRows K)) := by
  intro g hC
  have hKs : span K.cells = p + w := (Prof.span_cells (P := K)).trans hsK
  have hCs : span (compProfile hC).cells = p + w := by
    exact (Prof.span_cells (P := compProfile hC)).trans ((span_compProfile hC).trans (by omega))
  obtain ⟨u, hu⟩ := eq_translate_of_windowsAgree (Profile.isConnectedSkew_cells K)
    (isConnectedSkew_compProfile hC) hw hKs hCs hWAK (hall g hC)
  have hga := (posComp_a hC).1
  have hgb := (posComp_b hC).1
  have hbs := rows_lt_span P₂ hgb
  have hg0 := cols_pos P₂ hga
  have wy : ∀ x, 1 ≤ x → x ≤ p + w →
      wordY P₂.cells (g + x) = wordY K.cells x := by
    intro x h1 h2
    have e := (wordsComp_eq P₂ hC h1 (by omega)).2
    rw [← e, hu, SkewRestorationClock.Operators.wordY_translate u (Profile.isConnectedSkew_cells K) x]
  have wx : ∀ x, 1 ≤ x → x ≤ p + w →
      wordX P₂.cells (g + x) = wordX K.cells x := by
    intro x h1 h2
    have e := (wordsComp_eq P₂ hC h1 (by omega)).1
    rw [← e, hu, SkewRestorationClock.Operators.wordX_translate u (Profile.isConnectedSkew_cells K) x]
  refine ⟨fun x h1 h2 => ?_, fun x h2 => ?_⟩
  · rw [← word_col_iff_mem P₂ (by omega), ← word_col_iff_mem K (by omega), wy x h1 h2]
    constructor
    · rintro ⟨h, -⟩; exact ⟨h, by omega⟩
    · rintro ⟨h, -⟩; exact ⟨h, by omega⟩
  · rcases Nat.eq_zero_or_pos x with rfl | hx
    · have h1 : g + 0 ∉ profRows P₂ := by simpa using (posComp_a hC).2
      simp only [add_zero] at h1 ⊢
      exact ⟨fun h => absurd h h1, fun h => absurd h (profRows_zero_notMem K)⟩
    · rw [← word_row_iff_mem P₂ (by omega), ← word_row_iff_mem K (by omega), wx x hx (by omega)]
      constructor
      · rintro ⟨h, -⟩; exact ⟨h, by omega⟩
      · rintro ⟨h, -⟩; exact ⟨h, by omega⟩

/-- **The earliest start of a large component, in either read.** -/
theorem earliest_start {n p w M : ℕ} (P : Profile n) (hp : 0 < p) (hsp : Prof.span P = M * p + w)
    (hex : ∃ a l, LargeComp P p w a l) :
    ∃ k, 1 ≤ k ∧ k < M ∧ (∀ a l, LargeComp P p w a l → k ≤ a) ∧
      (∀ a l, LargeComp P p w a l → k ≤ M - (a + l)) ∧
      ((∃ l, LargeComp P p w k l) ∨ ∃ a l, LargeComp P p w a l ∧ a + l = M - k) := by
  classical
  have hQ : ∃ k, (∃ l, LargeComp P p w k l) ∨ ∃ a l, LargeComp P p w a l ∧ a + l = M - k := by
    obtain ⟨a, l, h⟩ := hex
    exact ⟨a, Or.inl ⟨l, h⟩⟩
  refine ⟨Nat.find hQ, ?_, ?_, ?_, ?_, Nat.find_spec hQ⟩
  · rcases Nat.find_spec hQ with ⟨l, h⟩ | ⟨a, l, h, e⟩
    · exact h.pos
    · have := h.lt_M hp hsp
      have := h.pos
      omega
  · rcases Nat.find_spec hQ with ⟨l, h⟩ | ⟨a, l, h, e⟩
    · have := h.lt_M hp hsp; omega
    · have := h.pos; omega
  · intro a l h
    exact Nat.find_min' hQ (Or.inl ⟨l, h⟩)
  · intro a l h
    refine Nat.find_min' hQ (Or.inr ⟨a, l, h, ?_⟩)
    have := h.lt_M hp hsp
    omega

theorem heightB_congr_words {A B : Diagram} {k : ℕ}
    (h : ∀ j, j ≤ k → wordX A j = wordX B j ∧ wordY A j = wordY B j) :
    heightB A k = heightB B k := by
  unfold heightB wordHeight
  refine Finset.sum_congr rfl fun i hi => ?_
  have := h i (by have := Finset.mem_range.1 hi; omega)
  rw [this.1, this.2]

/-- **The first and last `w + 1` words of the source and of its Schur mate agree** (the first-window
equality of `lem:cell-blocks`), for the data of `PropAdmission`.  Not derived in this development, and
false for a mate that is the half-turn of the source (`b20_rotate_words_ne`); `WordsEither` of
`Cell/PropAdmissionEither` replaces it. -/
def FirstLastWords : Prop :=
  ∀ (F : Diagram) (χ : Chart) (p : ℕ), IsProperLegalOfPitch χ p → χ.IsChartOf F →
    ¬ IsRibbon χ.D → 0 < χ.ω.width →
    ∀ (m : ℕ) (P₁ P₂ : Profile (m + 1)) (u : ℤ × ℤ),
      F = translate u P₁.cells → P₂.schur = P₁.schur →
      (∀ (A B : ℕ) (_ : IsPosComp (profRows P₂, profCols P₂) A B), p ≤ B - A →
        B - A = p + χ.ω.width) →
      (∀ j, j ≤ χ.ω.width → wordX P₁.cells j = wordX P₂.cells j ∧
        wordY P₁.cells j = wordY P₂.cells j) ∧
      (∀ j, j ≤ χ.ω.width → wordX P₁.cells (Prof.span P₁ - j) = wordX P₂.cells (Prof.span P₂ - j) ∧
        wordY P₁.cells (Prof.span P₁ - j) = wordY P₂.cells (Prof.span P₂ - j))

/-- **No large component of the mate is a single row**, for the data of `PropAdmission`: its flags
have at least two columns, so its profile has at least two rows.  Not needed: a single-row cell is
handled by `admits_row_cell`. -/
def NoRowCells : Prop :=
  ∀ (F : Diagram) (χ : Chart) (p : ℕ), IsProperLegalOfPitch χ p → χ.IsChartOf F →
    ¬ IsRibbon χ.D → 0 < χ.ω.width →
    ∀ (m : ℕ) (P₁ P₂ : Profile (m + 1)) (u : ℤ × ℤ),
      F = translate u P₁.cells → P₂.schur = P₁.schur →
      (∀ (A B : ℕ) (_ : IsPosComp (profRows P₂, profCols P₂) A B), p ≤ B - A →
        B - A = p + χ.ω.width) →
      ∀ (A B : ℕ) (_ : IsPosComp (profRows P₂, profCols P₂) A B), p ≤ B - A →
        1 ≤ (compSet (profCols P₂) A B).card - 1

/-- **`PropAdmission` from `prop_admission_cell_either_final'`**, given the first-window equality of
the source and the mate (`FirstLastWords`) and that no large component is a single row (`NoRowCells`). -/
theorem propAdmission_of_final (hwords : FirstLastWords) (hrow : NoRowCells) :
    Grid.PropAdmission := by
  intro F χ p hχp hF hD hpos m P₁ P₂ u hFu hS hlarge A B h0 hl S k hk1 hk2
  classical
  have hwd := hwords F χ p hχp hF hD hpos m P₁ P₂ u hFu hS hlarge
  obtain ⟨hχ, hper⟩ := hχp
  have hS' : P₁.schur = P₂.schur := hS.symm
  have hch : χ.IsChartOf P₁.cells := isChartOf_cells hF P₁ u hFu
  obtain ⟨hspF, -, hM2, hp2, hwp⟩ := IsProperLegalOfPitch.span_data ⟨hχ, hper⟩ hch
  obtain ⟨M, hM⟩ : ∃ M, span χ.D = M := ⟨_, rfl⟩
  obtain ⟨w, hwid⟩ : ∃ w, χ.ω.width = w := ⟨_, rfl⟩
  subst hwid
  rw [hM] at hM2 hspF
  have hspan : Prof.span P₂ = Prof.span P₁ := span_eq_of_schur_eq' P₂ P₁ hS
  have hsp₁ : Prof.span P₁ = M * p + χ.ω.width := (Prof.span_cells (P := P₁)).symm.trans hspF
  have hsp₂ : Prof.span P₂ = M * p + χ.ω.width := hspan.trans hsp₁
  have hp0 : 0 < p := by omega
  have hmp : p ≤ M * p := Nat.le_mul_of_pos_left p (by omega)
  have hcells : ∀ A B, IsPosComp (profRows P₂, profCols P₂) A B → p ≤ B - A →
      B = A + (p + χ.ω.width) := fun A B h hl' => by
    have := hlarge A B h hl'; have := h.1; omega
  have hsB : B - A = p + χ.ω.width := hlarge A B h0 hl
  -- the cell of the occurrence
  obtain ⟨i, rfl⟩ : ∃ i, k = i + 1 := ⟨k - 1, by omega⟩
  have hi : i < S.O₂.r := by omega
  have hKc := S.O₂.flags.comp i hi
  have hKe : S.O₂.e i = S.O₂.a (i + 1) + (B - A) := S.O₂.e_eq i hi
  have hKcell : S.cellOf (i + 1) = (compProfile hKc).cells := by
    simp only [Setting.cellOf, dif_pos hi]
  rw [hKcell]
  have hKl : p ≤ S.O₂.e i - S.O₂.a (i + 1) := by omega
  have hKsp : S.O₂.e i - S.O₂.a (i + 1) = p + χ.ω.width := by omega
  -- windows
  have hWA := compWindows_of_chart hS' hχ hch hper rfl hM2 hp2 hwp hM
    hspF hKc hKl hKsp
  have hall : ∀ g (hC : IsPosComp (profRows P₂, profCols P₂) g (g + (p + χ.ω.width))),
      WindowsAgree p (compProfile hC).cells P₂.cells := fun g hC =>
    compWindows_of_chart hS' hχ hch hper rfl hM2 hp2 hwp hM hspF hC (by omega) (by omega)
  have hsK : Prof.span (compProfile hKc) = p + χ.ω.width := by
    rw [span_compProfile hKc]; omega
  have hKwin := kwin_of_windows P₂ (compProfile hKc) hwp hsK hWA hall
  -- the heights of the end windows
  obtain ⟨hini, hterm⟩ := words_of_WA P₂ (compProfile hKc) hwp hsK (by omega) hWA
  obtain ⟨M', rfl⟩ : ∃ M', M = M' + 1 := ⟨M - 1, by omega⟩
  obtain ⟨⟨c1, -⟩, ⟨c2, -⟩, -, -⟩ := chart_source_end_cuts_of_lt (M' := M') hS' hχ hch hper rfl hp2
    (by omega) hwp hspF
  have hh1 : heightB P₂.cells χ.ω.width = 1 := by
    have := Domino.heightB_of_isCut P₂ (d := χ.ω.width + 1) (by omega) (by omega) c1
    simpa using this
  have hh2 : heightB P₂.cells (p - 1) = 1 :=
    Domino.heightB_of_isCut P₂ (d := p) (by omega) (by omega) c2
  have hhK1 : heightB (compProfile hKc).cells χ.ω.width = 1 := by
    rw [heightB_congr_words (A := (compProfile hKc).cells) (B := P₂.cells) (k := χ.ω.width)
      (fun j hj => ⟨(hini j (by omega)).1.symm, (hini j (by omega)).2.symm⟩), hh1]
  have hhK2 : heightB (compProfile hKc).cells (p - 1) = 1 := by
    rw [heightB_congr_words (A := (compProfile hKc).cells) (B := P₂.cells) (k := p - 1)
      (fun j hj => ⟨(hini j (by omega)).1.symm, (hini j (by omega)).2.symm⟩), hh2]
  have hc1 : IsCut (Prof.properPaddedInverse (compProfile hKc)) (χ.ω.width + 1) :=
    isCut_properPadded_generic _ (by omega) (by omega) (by simpa using hhK1)
  have hcp : IsCut (Prof.properPaddedInverse (compProfile hKc)) p :=
    isCut_properPadded_generic _ (by omega) (by omega) hhK2
  -- the earliest start
  have hex : ∃ a l, LargeComp P₂ p χ.ω.width a l := by
    obtain ⟨t, ht⟩ := hch
    obtain ⟨a, l, hA, hB⟩ := largeOnGrid_of_chart ⟨hχ, hper⟩ ht rfl hS'
      (Cell.properDet_eq_of_schur_eq hS' (xi_zero_eq_schur' hS')) A B h0 hl
    exact ⟨a, l, A, B, h0, hl, hA, hB⟩
  obtain ⟨k₀, hk₀1, hk₀M, hearlyP, hearlyT, hattain⟩ := earliest_start P₂ hp0 hsp₂ hex
  have hKk : 1 ≤ (compSet (profCols P₂) (S.O₂.a (i + 1)) (S.O₂.e i)).card - 1 :=
    hrow F χ p ⟨hχ, hper⟩ hF hD hpos m P₁ P₂ u hFu hS hlarge _ _ hKc hKl
  have := prop_admission_cell_either_final' (compProfile hKc) hS' hχ hch hper rfl hM hspan hk₀1 hk₀M
    hsK hKk (Profile.isConnectedSkew_cells _) hc1 hcp hWA hcells hKwin hearlyP hearlyT hattain
    hwd.1 hwd.2 hpos
  exact this

end SkewRestorationClock.Cell
