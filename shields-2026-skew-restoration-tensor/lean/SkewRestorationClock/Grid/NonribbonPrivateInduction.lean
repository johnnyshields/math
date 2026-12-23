/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Grid/NonribbonPrivateInduction.lean (full module, restored from the slim version for the cell admission closure)
import SkewRestorationClock.Grid.NonribbonPrivateChart
import SkewRestorationClock.Windows.BordersWinIH
import SkewRestorationClock.Cell.Admission

/-!
# `NonribbonPrivate` from the induction hypothesis and `prop:admission`

Formalizes `shields-2026-skew-restoration-clock.tex`, «Calibration on the pitch grid»
(`lem:private-return`) and «Whole components and the two end windows» (`lem:windows`: "The induction
hypothesis and `prop:two-slots` give the matched component an actual chart of pitch `p`"; "with only cell
components ... `prop:admission` at positive width").

`privateCalibrationInputs_of_induction`: for a chart source with a nonribbon outer, `ThmPitchAt m` for
`m` below the area of the source gives `PrivateCalibrationInputs`.  When some large component of the mate
has span above `p + w`, its occurrences have charts (`hIH_of_thmPitch`) and the mark is the mark of the
chart of an occurrence, whose first and last windows agree with the mate by `lem:windows`.  When every
large component has span `p + w` (all occurrences are cells), `hIH` is vacuous and the mark is the legal
mark of the cell given by `prop:admission` (`Cell.AdmitsLegalMark`).

`CellOnlyAdmission`: the single statement left, `prop:admission`: when every large component of the mate
has span `p + w` (all large components are cells), the cells admit a legal mark of pitch `p` and width `w`,
at a nonribbon chart with `0 < w` and `w + 2 ≤ p`.  At width zero the mark is the horizontal empty mark
(`admitsLegalMark_of_width_zero`), as in the paper's "use the horizontal edges at width zero"; its producers are `Cell.admitsLegalMark_of_inclusion` (from
`TerminalInInitial`), `Cell.admission_of_cases` and `Cell.admission_of_profiles_none`, each conditional on the
named inputs of the case.

`nonribbonPrivate_of_induction`: `NonribbonPrivate` from `CellOnlyAdmission` alone.

Sorry-free.
-/

namespace SkewRestorationClock.Grid

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Windows
  SkewRestorationClock.Ribbon SkewRestorationClock.Words SkewRestorationClock.Strip
  SkewRestorationClock.Probes SkewRestorationClock.Domino SkewRestorationClock.Cell PowerSeries

/-- A translate of a nonempty diagram has the windows of the diagram. -/
theorem windowsAgree_translate_self {Y : Diagram} (hY : Y.Nonempty) (u : ℤ × ℤ) (p : ℕ) :
    WindowsAgree p (translate u Y) Y :=
  ⟨⟨u, firstWindow_translate hY u p⟩, ⟨u, lastWindowP_translate hY u p⟩⟩

/-- **`PrivateCalibrationInputs` from the induction hypothesis and `prop:admission`.** -/
theorem privateCalibrationInputs_of_induction {r p w : ℕ} {P₁ P₂ : Profile (r + 1)}
    (hS : P₁.schur = P₂.schur) {χ : Chart} (hχ : χ.IsProperLegal) (hch : χ.IsChartOf P₁.cells)
    (hper : χ.period = p) (hwid : χ.ω.width = w) (hD : ¬ IsRibbon χ.D)
    (ih : ∀ m < P₁.cells.card, Ribbon.ThmPitchAt m)
    (hadmit : (∀ (A B : ℕ) (_ : IsPosComp (profRows P₂, profCols P₂) A B), p ≤ B - A →
        B - A = p + w) →
      ∀ (A B : ℕ) (h0 : IsPosComp (profRows P₂, profCols P₂) A B), p ≤ B - A →
      ∀ (S : Setting p w (B - A) (compProfile h0).schur P₁ P₂) (k : ℕ), 1 ≤ k → k ≤ S.O₂.r →
        AdmitsLegalMark p w (S.cellOf k)) :
    PrivateCalibrationInputs P₁ P₂ p w := by
  have hχp : IsProperLegalOfPitch χ p := ⟨hχ, hper⟩
  obtain ⟨v, hv⟩ := hch
  have hF : P₁.cells = translate v χ.parent := hv
  have hIH : ∀ (A B : ℕ) (h0 : IsPosComp (profRows P₂, profCols P₂) A B), p ≤ B - A →
      ∀ (S : Setting p w (B - A) (compProfile h0).schur P₁ P₂) (k : ℕ), 1 ≤ k →
      k ≤ S.O₂.r → p + w < span (S.cellOf k) →
      ∃ χ' : Chart, χ'.IsProperLegal ∧ χ'.period = p ∧ χ'.ω.width = w ∧
        χ'.IsChartOf (S.cellOf k) :=
    fun A B h0 hl S k hk1 hk2 hsp => hIH_of_thmPitch hS hχp hF hwid h0 hl ih S k hk1 hk2 hsp
  refine ⟨hIH, ?_⟩
  obtain ⟨⟨A, B, h0, hl⟩, K, -, -, hall⟩ :=
    lem_windows_of_nonribbon_chart hS hχ ⟨v, hv⟩ hper hwid hD hIH
  obtain ⟨S, -, hWA, -⟩ := hall A B h0 hl
  have hr0 : 0 < S.O₂.r := S.O₂.r_pos
  have hr : 1 ≤ S.O₂.r := hr0
  have hspan : span (S.cellOf 1) = B - A := by
    rw [S.span_cellOf 1 hr, if_neg (by omega)]
  have hcell : S.cellOf 1 = (compProfile (S.O₂.flags.comp 0 hr0)).cells := by
    show S.cellOf (0 + 1) = _
    simp only [Setting.cellOf, hr0, dite_true]
  have hne : (S.cellOf 1).Nonempty := by
    rw [hcell]; exact (compProfile (S.O₂.flags.comp 0 hr0)).isConnectedSkew_cells.2.1
  obtain ⟨-, -, -, -, hwp⟩ := IsProperLegalOfPitch.span_data hχp ⟨v, hv⟩
  rw [hwid] at hwp
  by_cases hlong : ∃ (A' B' : ℕ) (_ : IsPosComp (profRows P₂, profCols P₂) A' B'), p + w < B' - A'
  · obtain ⟨A', B', h0', hlong'⟩ := hlong
    have hl' : p ≤ B' - A' := by omega
    obtain ⟨S', -, hWA', -⟩ := hall A' B' h0' hl'
    have hr' : 1 ≤ S'.O₂.r := S'.O₂.r_pos
    have hspan' : span (S'.cellOf 1) = B' - A' := by
      rw [S'.span_cellOf 1 hr', if_neg (by omega)]
    obtain ⟨χ', hχ'1, hχ'p, hχ'w, hch'⟩ :=
      hIH A' B' h0' hl' S' 1 le_rfl hr' (by rw [hspan']; exact hlong')
    obtain ⟨u, hu⟩ := hch'
    have hspE := (IsProperLegalOfPitch.span_data ⟨hχ'1, hχ'p⟩ ⟨u, hu⟩).2.1
    refine ⟨χ'.ω, hχ'1.2.2.2, hχ'p, by rw [hspE, hχ'w], ?_⟩
    exact (windowsAgree_composite_inner (ω := χ'.ω) (p := p) hχ'1.2.2.2 hχ'1.1 hχ'p hu).symm.trans
      (hWA' 1 hr')
  · push_neg at hlong
    have hcells : ∀ (A' B' : ℕ) (_ : IsPosComp (profRows P₂, profCols P₂) A' B'), p ≤ B' - A' →
        B' - A' = p + w := by
      intro A' B' h0' hl'
      obtain ⟨S', -⟩ := hall A' B' h0' hl'
      obtain ⟨t, ht⟩ := exists_t_of_setting S' hl' hwp
      have hle := hlong A' B' h0'
      have h3 : t ≤ 1 := by
        by_contra h
        have : 2 * p ≤ t * p := Nat.mul_le_mul_right p (by omega)
        omega
      have h4 : 1 ≤ t := by
        by_contra h
        have : t = 0 := by omega
        subst this; omega
      have : t = 1 := by omega
      subst this; omega
    obtain ⟨ω, hω, hωp, hωw, u, hu⟩ := hadmit hcells A B h0 hl S 1 le_rfl hr
    have hspE : (span ω.E : ℤ) = ω.period + ω.width := hω.1.span_eq
    rw [hωp, hωw] at hspE
    refine ⟨ω, hω, hωp, by exact_mod_cast hspE, ?_⟩
    rw [hu]
    exact (windowsAgree_translate_self hne u p).trans (hWA 1 hr)

/-- **`prop:admission`**: when every large component of a Schur mate of the source of a nonribbon chart
(`w + 2 ≤ p`) has span `p + w` (all large components are cells), the cells admit a legal mark of pitch `p` and
width `w` (`AdmitsLegalMark p w`, whose inner is a translate of the cell).  The producers are
`Cell.admitsLegalMark_of_inclusion` (from `TerminalInInitial`), `Cell.admission_of_cases` and
`Cell.admission_of_profiles_none`, each conditional on the named inputs of its case. -/
def CellOnlyAdmission : Prop :=
  ∀ (F : Diagram) (χ : Chart) (p : ℕ), IsProperLegalOfPitch χ p → χ.IsChartOf F →
    ¬ IsRibbon χ.D → 0 < χ.ω.width → χ.ω.width + 2 ≤ p →
      ∀ (m : ℕ) (P₁ P₂ : Profile (m + 1)) (u : ℤ × ℤ),
      F = translate u P₁.cells → P₂.schur = P₁.schur →
      (∀ (A B : ℕ) (_ : IsPosComp (profRows P₂, profCols P₂) A B), p ≤ B - A →
        B - A = p + χ.ω.width) →
      ∀ (A B : ℕ) (h0 : IsPosComp (profRows P₂, profCols P₂) A B), p ≤ B - A →
        ∀ (S : Setting p χ.ω.width (B - A) (compProfile h0).schur P₁ P₂) (k : ℕ), 1 ≤ k →
          k ≤ S.O₂.r → AdmitsLegalMark p χ.ω.width (S.cellOf k)

/-- **At width zero every cell admits a legal mark**: the horizontal empty mark `(K, ∅, v_H, a)` of a
connected diagram `K` of span `p` is legal of period `p` and width `0`. -/
theorem admitsLegalMark_of_width_zero {p w : ℕ} (hw : w = 0) {K : Diagram} (hK : IsConnectedSkew K)
    (hspan : span K = p + w) : AdmitsLegalMark p w K := by
  subst hw
  have hspK : span K = p := hspan
  have hwd : (emptyInner K).width = 0 := by simp [MarkedInner.width, emptyInner, span, contents]
  refine ⟨emptyInner K, emptyInner_isLegal hK, ?_, hwd, 0, ?_⟩
  · rw [emptyInner_period hK, hspK]
  · exact SkewGluing.translate_zero.symm

/-- The cells of an occurrence are connected. -/
theorem connected_cellOf {p w s : ℕ} {f : Lambda} {n₁ n₂ : ℕ} {P₁ : Profile n₁} {P₂ : Profile n₂}
    (S : Setting p w s f P₁ P₂) {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ S.O₂.r) :
    IsConnectedSkew (S.cellOf k) := by
  obtain ⟨i, rfl⟩ : ∃ i, k = i + 1 := ⟨k - 1, by omega⟩
  have hi : i < S.O₂.r := by omega
  have hcell : S.cellOf (i + 1) = (compProfile (S.O₂.flags.comp i hi)).cells := by
    simp only [Setting.cellOf, hi, dite_true]
  rw [hcell]
  exact Profile.isConnectedSkew_cells _

/-- **`NonribbonPrivate` from the induction and `prop:admission` for the cells.**  At width zero the
mark of the cell is the horizontal empty mark; at positive width it is `CellOnlyAdmission`. -/
theorem nonribbonPrivate_of_induction (hadmit : CellOnlyAdmission) : Ribbon.NonribbonPrivate := by
  refine nonribbonPrivate_of_calibration_inputs ?_
  intro n ih F χ p hχ hF hn hD H hH hS m P₁ P₂ u v hu hv hw2
  have hS' : P₁.schur = P₂.schur := by
    have h1 : cellSchur H = P₂.schur := by rw [hv, cellSchur_translate, cellSchur_cells]
    have h2 : cellSchur F = P₁.schur := by rw [hu, cellSchur_translate, cellSchur_cells]
    rw [← h1, ← h2]; exact hS.symm
  have hch : χ.IsChartOf P₁.cells := by
    obtain ⟨t, ht⟩ := hF
    refine ⟨-u + t, ?_⟩
    rw [eq_translate_symm hu, ht, SkewGluing.translate_translate]
  have hcard : P₁.cells.card = n := by rw [← hn, hu, card_translate]
  exact privateCalibrationInputs_of_induction hS' hχ.1 hch hχ.2 rfl hD (hcard ▸ ih)
    (fun hcells A B h0 hl S k hk1 hk2 => by
      rcases Nat.eq_zero_or_pos χ.ω.width with h0w | hpos
      · refine admitsLegalMark_of_width_zero h0w (connected_cellOf S hk1 hk2) ?_
        have e : span (S.cellOf k) = B - A := by
          obtain ⟨i, rfl⟩ : ∃ i, k = i + 1 := ⟨k - 1, by omega⟩
          rw [S.span_cellOf (i + 1) hk2, if_neg (by omega)]
        rw [e]; exact hcells A B h0 hl
      · exact hadmit F χ p hχ hF hD hpos hw2 m P₁ P₂ u hu hS'.symm hcells A B h0 hl S k hk1 hk2)

end SkewRestorationClock.Grid
