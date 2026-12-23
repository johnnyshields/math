/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Cell/FreeStopFreeFirst.lean (full module, restored from the slim version for the cell admission closure)
import SkewRestorationClock.Cell.FreeStopSettingSmall
import SkewRestorationClock.Cell.TwoStartsKEnd
import SkewRestorationClock.Operators.HeadsHalfTurn
import SkewRestorationClock.Grid.PosCompReflect
import SkewRestorationClock.Strip.WordsExtensionMate

/-!
# `eq:free-first` of the mate in the form of the stop lemma

Formalizes `shields-2026-skew-restoration-clock.tex`, «The whole cell and the first internal head»
(`lem:cell-blocks`, `eq:free-first`: "In any read with first internal head free,
`B_1^σ|_{R_0} = T_σ|_{R_0}`").

`hfree_of_setting`: lane-cell-n2's `freeFirst_chart_source_paired` (plus read) and
`freeFirst_chart_source_turn_paired` (minus read, on the rotated profiles) with the `Setting`s of the
cell of the mate and of its reflection assembled from a large cell of the mate
(`setting_of_component_of_chart`, `isPosComp_reflect`), the heights of the outer from the cuts of
the mate (`free_heads_heights`), and the freeness of the head `1` of the rotated mate from that of the
head `M - 1` (`largeComp_rotate`).  The conclusions are converted to the boards
`castBoard P₂ hspan` and `antiT (castBoard P₂ hspan)` over `Prof.span P₁` at the windows `1 * p`, `M * p`
(`properPaddedInverse_rotate`, `blk_projOp_cast`, `boardW_antiT_board`).  The inputs left are the
`SourceHeadSums` of the two reads, quantified over the `Setting`.

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Ribbon SkewRestorationClock.Grid
  SkewRestorationClock.Words SkewRestorationClock.Strip SkewRestorationClock.Domino
  SkewRestorationClock.Windows SkewRestorationClock.Compensation PowerSeries Matrix

theorem boardW_cast_eq {m m' : ℕ} (h : m = m') (L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField) :
    boardW m' (h ▸ L) jtSeries = boardW m L jtSeries := by
  subst h; rfl

theorem hfree_of_setting {r p w M g : ℕ} {P₁ P₂ : Profile (r + 1)}
    (hS : P₁.schur = P₂.schur) {χ : Chart} (hχ : χ.IsProperLegal) (hch : χ.IsChartOf P₁.cells)
    (hper : χ.period = p) (hwid : χ.ω.width = w) (hM : span χ.D = M) (hM3 : 3 ≤ M)
    (hspan : Prof.span P₂ = Prof.span P₁)
    (hpc : IsPosComp (profRows P₂, profCols P₂) g (g + (p + w)))
    (cR : IsCut (castBoard P₂ hspan) (p + (w + 1)))
    (cL : IsCut (castBoard P₂ hspan) ((M - 1) * p))
    (hfr1 : ¬ CoverHead P₂ p w 1) (hfrM : ¬ CoverHead P₂ p w (M - 1))
    (hsrcP : ∀ {s : ℕ} {f : Lambda} (St : Setting p w s f P₁ P₂), s = p + w →
      SourceHeadSums St (boardW (Prof.span P₂) (Prof.properPaddedInverse P₂) jtSeries)
        (Operators.blk (projOp (Prof.span P₂) (Prof.properPaddedInverse P₂) jtSeries)
            (Prof.span P₂ - w) (Prof.span P₂ - w) (w + 1) +
          Operators.blk (projOp (Prof.span P₂) (antiT (Prof.properPaddedInverse P₂)) jtSeries)
            (Prof.span P₂ - w) (Prof.span P₂ - w) (w + 1)))
    (hsrcM : ∀ {s : ℕ} {f : Lambda} (St : Setting p w s f P₁.rotate P₂.rotate), s = p + w →
      SourceHeadSums St (boardW (Prof.span P₂.rotate) (Prof.properPaddedInverse P₂.rotate) jtSeries)
        (Operators.blk (projOp (Prof.span P₂.rotate) (Prof.properPaddedInverse P₂.rotate) jtSeries)
            (Prof.span P₂.rotate - w) (Prof.span P₂.rotate - w) (w + 1) +
          Operators.blk (projOp (Prof.span P₂.rotate)
            (antiT (Prof.properPaddedInverse P₂.rotate)) jtSeries)
            (Prof.span P₂.rotate - w) (Prof.span P₂.rotate - w) (w + 1))) :
    (∀ x, rhoRow w (boardW (Prof.span P₁) (castBoard P₂ hspan) jtSeries) ⬝ᵥ x = 0 →
      Operators.blk (projOp (Prof.span P₁) (castBoard P₂ hspan) jtSeries) (1 * p) (1 * p) (w + 1) *ᵥ
        x = Operators.blk (projOp (Prof.span P₁) (castBoard P₂ hspan) jtSeries) (M * p) (M * p)
          (w + 1) *ᵥ x) ∧
    (∀ x, rhoRow w (boardW (Prof.span P₁) (castBoard P₂ hspan) jtSeries) ⬝ᵥ x = 0 →
      Operators.blk (projOp (Prof.span P₁) (antiT (castBoard P₂ hspan)) jtSeries) (1 * p) (1 * p)
          (w + 1) *ᵥ x =
        Operators.blk (projOp (Prof.span P₁) (antiT (castBoard P₂ hspan)) jtSeries) (M * p) (M * p)
          (w + 1) *ᵥ x) := by
  classical
  obtain ⟨hspF, -, hM2, hp2, hwp⟩ := IsProperLegalOfPitch.span_data ⟨hχ, hper⟩ hch
  rw [hM, hwid] at hspF
  rw [hwid] at hwp
  have hsp : Prof.span P₁ = M * p + w := (Prof.span_cells (P := P₁)).symm.trans hspF
  obtain ⟨hh1, hh⟩ := free_heads_heights ⟨hχ, hper⟩ hch P₁ P₂ 0
    (SkewGluing.translate_zero).symm hS hspan (by rw [hwid]; exact cR)
    (by rw [hM]; exact cL)
  rw [hM] at hh
  have hxi : ∀ Q R : Profile (r + 1), Q.schur = R.schur → Q.xi 0 = R.xi 0 := by
    intro Q R hQR
    have h1 := span_eq_of_cellSchur_eq Q.isConnectedSkew_cells R.isConnectedSkew_cells
      (by rw [cellSchur_cells, cellSchur_cells]; exact hQR)
    rw [Prof.span_cells (P := Q), Prof.span_cells (P := R)] at h1
    have a1 := Q.xi_pos 0
    have a2 := R.xi_pos 0
    have : (Q.xi 0).toNat = (R.xi 0).toNat := h1
    omega
  obtain ⟨u, hu⟩ := hch
  have hch0 : χ.IsChartOf P₁.cells := ⟨u, hu⟩
  have hD : IsConnectedSkew χ.D := hχ.1
  obtain ⟨M', rfl⟩ : ∃ M', M = M' + 1 := ⟨M - 1, by omega⟩
  have hh' : heightB χ.D (M' - 1) = 1 := by
    have e : M' + 1 - 2 = M' - 1 := by omega
    rw [e] at hh; exact hh
  have hspan2 : Prof.span P₂ - w = (M' + 1) * p := by
    have := hspan.trans hsp; omega
  -- plus read
  have hplus : ∀ x, rhoRow w (boardW (Prof.span P₂) (Prof.properPaddedInverse P₂) jtSeries) ⬝ᵥ x = 0 →
      Operators.blk (projOp (Prof.span P₂) (Prof.properPaddedInverse P₂) jtSeries) p p (w + 1) *ᵥ
        x = Operators.blk (projOp (Prof.span P₂) (Prof.properPaddedInverse P₂) jtSeries)
          (Prof.span P₂ - w) (Prof.span P₂ - w) (w + 1) *ᵥ x := by
    have hP := Cell.properDet_eq_of_schur_eq hS (hxi P₁ P₂ hS)
    obtain ⟨S, -, -⟩ := setting_of_component_of_chart ⟨hχ, hper⟩ hu hwid hS hP hpc
      (by omega : p ≤ g + (p + w) - g)
    exact freeFirst_chart_source_paired hS hχ hch0 hper hwid hM (by omega) hwp
      (by simpa using hh1) hh' S (by omega) hfr1 (hsrcP S (by omega))
  -- minus read
  have hminus : ∀ x, rhoRow w (boardW (Prof.span P₂.rotate) (Prof.properPaddedInverse P₂.rotate)
        jtSeries) ⬝ᵥ x = 0 →
      Operators.blk (projOp (Prof.span P₂.rotate) (Prof.properPaddedInverse P₂.rotate) jtSeries)
          p p (w + 1) *ᵥ x =
        Operators.blk (projOp (Prof.span P₂.rotate) (Prof.properPaddedInverse P₂.rotate) jtSeries)
          (Prof.span P₂.rotate - w) (Prof.span P₂.rotate - w) (w + 1) *ᵥ x := by
    have hch' : χ.rotate.IsChartOf P₁.rotate.cells := by
      obtain ⟨t, ht⟩ := SkewRibbonPeriod.Chart.isChartOf_rotate hχ hch0
      exact ⟨(((r + 1 : ℕ) : ℤ), P₁.xi 0 + ((r + 1 : ℕ) : ℤ) - 1) + t, by
        rw [Profile.cells_rotate, ht, translate_translate_eq]⟩
    obtain ⟨t', ht'⟩ := hch'
    have hSR : P₁.rotate.schur = P₂.rotate.schur := by
      rw [Profile.schur_rotate, Profile.schur_rotate]; exact hS
    have hPR := Cell.properDet_eq_of_schur_eq hSR (hxi P₁.rotate P₂.rotate hSR)
    have hlt : g + (p + w) < Prof.span P₂ := rows_lt_span P₂ (posComp_b hpc).1
    have hpcR := isPosComp_reflect P₂ hpc
    obtain ⟨S, -, -⟩ := setting_of_component_of_chart (χ := χ.rotate) ⟨hχ.rotate, hper⟩ ht'
      ((MarkedInner.width_rotate χ.ω).trans hwid) hSR hPR hpcR
      (by omega)
    have hfrR : ¬ ∃ a l, LargeComp P₂.rotate p w a l ∧ a ≤ 1 ∧ 1 ≤ a + l := by
      rintro ⟨a, l, hl, h1, h2⟩
      obtain ⟨hle, hL'⟩ := largeComp_rotate (hspan.trans hsp) hl
      exact hfrM ⟨M' + 1 - a - l, l, hL', by omega, by omega⟩
    have hch'' : χ.rotate.IsChartOf P₁.rotate.cells := ⟨t', ht'⟩
    exact freeFirst_chart_source_turn_paired hS hχ hch0 hper hwid hM (by omega) hwp
      (by simpa using hh1) hh' S (by omega) hfrR (hsrcM S (by omega))
  -- conversion to the boards over `span P₁`
  have e1 : ∀ a, Operators.blk (projOp (Prof.span P₁) (castBoard P₂ hspan) jtSeries) a a (w + 1) =
      Operators.blk (projOp (Prof.span P₂) (Prof.properPaddedInverse P₂) jtSeries) a a (w + 1) :=
    fun a => blk_projOp_cast P₂ hspan a (w + 1)
  have e2 : ∀ a, Operators.blk (projOp (Prof.span P₁) (antiT (castBoard P₂ hspan)) jtSeries) a a
      (w + 1) = Operators.blk (projOp (Prof.span P₂) (antiT (Prof.properPaddedInverse P₂))
        jtSeries) a a (w + 1) := fun a => blk_projOp_cast_turn P₂ hspan a (w + 1)
  have hrot : ∀ a, Operators.blk (projOp (Prof.span P₂.rotate) (Prof.properPaddedInverse P₂.rotate)
      jtSeries) a a (w + 1) = Operators.blk (projOp (Prof.span P₂)
        (antiT (Prof.properPaddedInverse P₂)) jtSeries) a a (w + 1) := by
    intro a
    have h := Strip.blk_projOp_cast (span_rotate_eq P₂) (Prof.properPaddedInverse P₂.rotate) a w
    rw [Operators.properPaddedInverse_rotate P₂] at h
    exact h.symm
  have hW1 : boardW (Prof.span P₁) (castBoard P₂ hspan) jtSeries =
      boardW (Prof.span P₂) (Prof.properPaddedInverse P₂) jtSeries := boardW_castBoard P₂ hspan
  have hW2 : boardW (Prof.span P₂.rotate) (Prof.properPaddedInverse P₂.rotate) jtSeries =
      boardW (Prof.span P₂) (Prof.properPaddedInverse P₂) jtSeries := by
    rw [← boardW_cast_eq (span_rotate_eq P₂) (Prof.properPaddedInverse P₂.rotate),
      Operators.properPaddedInverse_rotate P₂, boardW_antiT_board]
  have hsr : Prof.span P₂.rotate - w = (M' + 1) * p := by
    rw [span_rotate_eq P₂]; exact hspan2
  refine ⟨fun x hx => ?_, fun x hx => ?_⟩
  · rw [hW1] at hx
    rw [e1, e1, one_mul, ← hspan2]
    exact hplus x hx
  · rw [hW1, ← hW2] at hx
    have := hminus x hx
    rw [hrot, hrot, hsr] at this
    rw [e2, e2, one_mul]
    exact this

end SkewRestorationClock.Cell
