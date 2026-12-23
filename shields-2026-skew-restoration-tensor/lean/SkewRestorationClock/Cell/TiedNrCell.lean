/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Cell/TiedNrCell.lean (full module, restored from the slim version for the cell admission closure)
import SkewRestorationClock.Cell.TiedNrMain
import SkewRestorationClock.Cell.TiedNrSig
import SkewRestorationClock.Cell.FreeStopPair
import SkewRestorationClock.Operators.Tied2Hsep
import SkewRestorationClock.Cell.FreeStopSpanLocal

/-!
# The tied branch of `prop:admission` in the cell setting

Formalizes `shields-2026-skew-restoration-clock.tex`, «Admitting a mark on a single copy»
(`prop:admission`): "If both top signatures coincide at positive span, use the shorter pole argument of
`lem:tied` at just the initial, first internal, last internal and terminal sites.  The first and
reflected last internal heads are free; the required subcuts transfer at those sites.  Thus the first
leading support is contained in the initial one and the trailing interval is unchanged [...].  The
inclusion now follows on the entire head."

`tiedIncl_of_cell`: for a chart source `P₁` and a Schur mate `P₂`, board data `D` of the first internal
head (the six cuts of the source board of `lem:enter` at the free heads `0`, `1`) whose bare source first
rows are tied (`SourceTied`) and nonspanning (the source corner `(0, w)` of the first head vanishes), and
`eq:free-first` for the mate board, the initial inclusion `Incl w p` at the first head.  The outer is not
assumed to be a ribbon.  The derived facts: the tied signature of both source reads, the end of the
leading component (`2 d + 1 ≤ w`), the agreement of the source heads `M - 1` and `1`
(`source_heads_eq_loc`) and the heights of the source word at the four sites.

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing PowerSeries Matrix SkewRestorationClock.Operators SkewRestorationClock.Ribbon
  SkewRestorationClock.Words

/-- The corner of the turned block at the window `a'` is the corner of the block at the reflected
window `a`. -/
theorem blk_corner_antiT {m : ℕ} (L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField) {a a' w : ℕ}
    (h : a + (w + 1) + a' = m + 1) :
    Operators.blk (antiT L) a' a' (w + 1) 0 (Fin.last w) =
      Operators.blk L a a (w + 1) 0 (Fin.last w) := by
  rw [Operators.blk_antiT L h]
  simp [antiT_apply]

/-- **The tied branch of `prop:admission` in the cell setting.** -/
theorem tiedIncl_of_cell {r p w M : ℕ} {P₁ P₂ : Profile (r + 1)} (hS : P₁.schur = P₂.schur)
    {χ : Chart} (hχ : χ.IsProperLegal) (hch : χ.IsChartOf P₁.cells) (hper : χ.period = p)
    (hwid : χ.ω.width = w) (hM : span χ.D = M) (hspan : Prof.span P₂ = Prof.span P₁)
    (D : EnterBoardData (Prof.span P₁) w p) (hLF : D.LF = Prof.properPaddedInverse P₁)
    (hLH : D.LH = castBoard P₂ hspan) {eF : D.CF ≃ D.IF}
    (heF : ∀ c d : D.CF, ((c : Fin (Prof.span P₁ + 1)) : ℕ) < (d : Fin (Prof.span P₁ + 1)) →
      ((eF c : Fin (Prof.span P₁ + 1)) : ℕ) < ((eF d : Fin (Prof.span P₁ + 1)) : ℕ))
    (hwF' : ∀ c : D.CF, ((c : Fin (Prof.span P₁ + 1)) : ℕ) ≤
      ((eF c : Fin (Prof.span P₁ + 1)) : ℕ))
    (hST : SourceTied D heF hwF')
    (hcorner : Operators.blk D.LF p p (w + 1) 0 (Fin.last w) = 0)
    (hfree : ∀ x, rhoRow w (boardW (Prof.span P₁) D.LH jtSeries) ⬝ᵥ x = 0 →
      Operators.blk (projOp (Prof.span P₁) D.LH jtSeries) p p (w + 1) *ᵥ x =
        Operators.blk (projOp (Prof.span P₁) D.LH jtSeries) (M * p) (M * p) (w + 1) *ᵥ x) :
    Incl w p (by have := D.hws; omega) D.hws D.CH D.IH := by
  classical
  subst hwid
  subst hM
  have hchart : IsProperLegalOfPitch χ p := ⟨hχ, hper⟩
  obtain ⟨hspF, -, hM2, hp2, hwp⟩ := hchart.span_data hch
  have hsp : Prof.span P₁ = span χ.D * p + χ.ω.width := (Prof.span_cells (P := P₁)).symm.trans hspF
  have hp1 : 1 ≤ p := by omega
  have hMp2 : 2 * p ≤ span χ.D * p := Nat.mul_le_mul_right p hM2
  have hM1p : (span χ.D - 1) * p = span χ.D * p - p := Nat.sub_mul (span χ.D) 1 p ▸ by simp
  obtain ⟨d, hd0, hdw, rP, rT, hcol, hvan⟩ := readSig_of_sourceTied D heF hwF' hST
  rw [hLF] at rP rT hcol hvan hcorner
  have cF1 : IsCut (Prof.properPaddedInverse P₁) p := hLF ▸ D.cF1
  have cF2 : IsCut (Prof.properPaddedInverse P₁) (p + (χ.ω.width + 1)) := hLF ▸ D.cF2
  have cF0 : IsCut (Prof.properPaddedInverse P₁) (χ.ω.width + 1) := hLF ▸ D.cF0
  have cG1 : IsCut (antiT (Prof.properPaddedInverse P₁)) p := hLF ▸ D.cG1
  have cG2 : IsCut (antiT (Prof.properPaddedInverse P₁)) (p + (χ.ω.width + 1)) := hLF ▸ D.cG2
  have cG0 : IsCut (antiT (Prof.properPaddedInverse P₁)) (χ.ω.width + 1) := hLF ▸ D.cG0
  -- the first head is nonspanning, so `d < w`
  have hdlt : d < χ.ω.width := by
    by_contra h
    have hdw' : d = χ.ω.width := by omega
    subst hdw'
    exact rP.2 hcorner
  -- the source corners at the heads `1` and `M - 1` vanish
  have hcor1 : Operators.blk (Prof.properPaddedInverse P₁) p p (χ.ω.width + 1) 0
      (Fin.last χ.ω.width) = 0 := by
    have := (hvan χ.ω.width hdlt le_rfl).1
    exact this
  have hcorM : Operators.blk (Prof.properPaddedInverse P₁) ((span χ.D - 1) * p)
      ((span χ.D - 1) * p) (χ.ω.width + 1) 0 (Fin.last χ.ω.width) = 0 := by
    rw [← blk_corner_antiT (Prof.properPaddedInverse P₁) (a := (span χ.D - 1) * p) (a' := p)
      (w := χ.ω.width) (by omega)]
    exact (hvan χ.ω.width hdlt le_rfl).2
  -- the cuts of the source board at the windows `0`, `1`, `M - 1`
  have hcuts : ∀ i, i < span χ.D → (i = 0 ∨ i = 1 ∨ i = span χ.D - 1) →
      IsCut (Prof.properPaddedInverse P₁) (i * p) ∧
      IsCut (Prof.properPaddedInverse P₁) (i * p + (χ.ω.width + 1)) ∧
      IsCut (antiT (Prof.properPaddedInverse P₁)) (i * p) ∧
      IsCut (antiT (Prof.properPaddedInverse P₁)) (i * p + (χ.ω.width + 1)) := by
    intro i hi hiS
    rcases hiS with rfl | rfl | rfl
    · exact ⟨by simpa using Strip.isCut_zero' _, by simpa using cF0,
        by simpa using Strip.isCut_zero' _, by simpa using cG0⟩
    · exact ⟨by simpa using cF1, by simpa using cF2, by simpa using cG1, by simpa using cG2⟩
    · refine ⟨?_, ?_, ?_, ?_⟩
      · exact isCut_of_antiT _ (by omega)
          (by rw [show Prof.span P₁ + 1 - (span χ.D - 1) * p = p + (χ.ω.width + 1) by omega]
              exact cG2)
      · exact isCut_of_antiT _ (by omega)
          (by rw [show Prof.span P₁ + 1 - ((span χ.D - 1) * p + (χ.ω.width + 1)) = p by omega]
              exact cG1)
      · exact isCut_antiT_of _ (by rw [show Prof.span P₁ + 1 - (span χ.D - 1) * p =
            p + (χ.ω.width + 1) by omega]; exact cF2)
      · exact isCut_antiT_of _ (by rw [show Prof.span P₁ + 1 - ((span χ.D - 1) * p +
            (χ.ω.width + 1)) = p by omega]; exact cF1)
  have hlast := source_heads_eq_loc hchart hch P₁ 0 (SkewGluing.translate_zero).symm
    (by omega) (J := span χ.D - 1) hcuts
    (fun t ht1 htM ht => by
      rcases ht with rfl | rfl
      · simpa using hcor1
      · exact hcorM) (span χ.D - 1) (by omega) (by omega) rfl
  -- the heights of the source word at the four sites
  have hcp := heights_of_cut4 P₁ (q := p) hp1 (by omega) cF1 cG1
  have hcpw := heights_of_cut4 P₁ (q := p + (χ.ω.width + 1)) (by omega) (by omega) cF2 cG2
  have hcd := heights_of_cut4 P₁ (q := p + (d + 1)) (by omega) (by omega) rP.1 rT.1
  -- `2 d + 1 ≤ w`: a cut before the trailing component would split the leading component
  have hsep : 2 * d + 1 ≤ χ.ω.width := by
    by_contra hcon
    obtain ⟨hpdL, hMpd⟩ := tied_trailing_heights P₁ (M := span χ.D) (w := χ.ω.width) (d := d) hp1 hM2
      (by omega) hsp
      (by have := hcp.1; simpa using this)
      (by have := hcpw.2; rwa [show Prof.span P₁ - (p + (χ.ω.width + 1)) =
        Prof.span P₁ - (p + χ.ω.width + 1) by omega] at this)
      ⟨by have := hcd.1; rwa [show p + (d + 1) - 1 = p + d by omega] at this,
        by have := hcd.2; rwa [show Prof.span P₁ - (p + (d + 1)) = Prof.span P₁ - (p + d + 1) by
          omega] at this⟩ hlast
    have hq := source_cuts_of_heights P₁ (q := p + (χ.ω.width - d)) (by omega) (by omega)
      (by rw [show p + (χ.ω.width - d) - 1 = p + (χ.ω.width - d - 1) by omega]; exact hpdL)
      (by rw [show Prof.span P₁ - (p + (χ.ω.width - d)) = span χ.D * p - p + d by omega]
          exact hMpd)
    exact rP.2 (blk_corner_zero_of_cut _ hq.1 (a := p) (d := d) (by omega) (by omega))
  have hH' : IsPaddedInverse (mulMat (Prof.span P₁) jtSeries) (castBoard P₂ hspan) D.CH D.IH := by
    rw [← hLH]; exact D.hH
  have hfree' : ∀ x, rhoRow χ.ω.width (boardW (Prof.span P₁) (castBoard P₂ hspan) jtSeries) ⬝ᵥ x
      = 0 →
    Operators.blk (projOp (Prof.span P₁) (castBoard P₂ hspan) jtSeries) p p (χ.ω.width + 1) *ᵥ x =
      Operators.blk (projOp (Prof.span P₁) (castBoard P₂ hspan) jtSeries) (span χ.D * p)
        (span χ.D * p) (χ.ω.width + 1) *ᵥ x := by
    rw [← hLH]; exact hfree
  exact incl_tied_chart hchart hch P₁ P₂ 0 (SkewGluing.translate_zero).symm hS hspan hd0 hsep
    ⟨cF1, cG1⟩ ⟨cF2, cG2⟩ ⟨cF0, cG0⟩ ⟨rP.1, rT.1⟩ hlast
    (by simpa using rP.2) (by simpa using rT.2) (by simpa using hcol) hH' D.h0H D.hlastH hfree'
    (by have := D.hws; omega) D.hws

/-- **The tied branch with a spanning first head.**  If the bare first rows of the two source heads agree
and are nonzero at the greatest index, and the source corner `(0, w)` of the first head is nonzero (so
the greatest index is `w`), then one of the two mate corners at the first head equals the common source
corner (the pair of source corners is the pair of mate corners), so the mate spans and
`incl_of_chart_corner` gives the initial inclusion. -/
theorem tiedIncl_spanning_of_cell {r p w M : ℕ} {P₁ P₂ : Profile (r + 1)}
    (hS : P₁.schur = P₂.schur) {χ : Chart} (hχ : χ.IsProperLegal) (hch : χ.IsChartOf P₁.cells)
    (hper : χ.period = p) (hwid : χ.ω.width = w) (hM : span χ.D = M)
    (hspan : Prof.span P₂ = Prof.span P₁)
    (D : EnterBoardData (Prof.span P₁) w p) (hLF : D.LF = Prof.properPaddedInverse P₁)
    (hLH : D.LH = castBoard P₂ hspan) {eF : D.CF ≃ D.IF}
    (heF : ∀ c d : D.CF, ((c : Fin (Prof.span P₁ + 1)) : ℕ) < (d : Fin (Prof.span P₁ + 1)) →
      ((eF c : Fin (Prof.span P₁ + 1)) : ℕ) < ((eF d : Fin (Prof.span P₁ + 1)) : ℕ))
    (hwF' : ∀ c : D.CF, ((c : Fin (Prof.span P₁ + 1)) : ℕ) ≤
      ((eF c : Fin (Prof.span P₁ + 1)) : ℕ))
    (hST : SourceTied D heF hwF')
    (hc : Operators.blk D.LF p p (w + 1) 0 (Fin.last w) ≠ 0) :
    Incl w p (by have := D.hws; omega) D.hws D.CH D.IH := by
  classical
  subst hwid
  subst hM
  have hchart : IsProperLegalOfPitch χ p := ⟨hχ, hper⟩
  obtain ⟨hspF, -, hM2, hp2, hwp⟩ := hchart.span_data hch
  have hsp : Prof.span P₁ = span χ.D * p + χ.ω.width := (Prof.span_cells (P := P₁)).symm.trans hspF
  have hp1 : 1 ≤ p := by omega
  have hMp2 : 2 * p ≤ span χ.D * p := Nat.mul_le_mul_right p hM2
  have hM1p : (span χ.D - 1) * p = span χ.D * p - p := Nat.sub_mul (span χ.D) 1 p ▸ by simp
  obtain ⟨d, hd0, hdw, rP, rT, hcol, hvan⟩ := readSig_of_sourceTied D heF hwF' hST
  rw [hLF] at rP rT hcol hvan hc
  have hdeq : d = χ.ω.width := by
    by_contra h
    exact hc ((hvan χ.ω.width (by omega) le_rfl).1)
  subst hdeq
  have cF1 : IsCut (Prof.properPaddedInverse P₁) p := hLF ▸ D.cF1
  have cF2 : IsCut (Prof.properPaddedInverse P₁) (p + (χ.ω.width + 1)) := hLF ▸ D.cF2
  have cF0 : IsCut (Prof.properPaddedInverse P₁) (χ.ω.width + 1) := hLF ▸ D.cF0
  have cG1 : IsCut (antiT (Prof.properPaddedInverse P₁)) p := hLF ▸ D.cG1
  have cG2 : IsCut (antiT (Prof.properPaddedInverse P₁)) (p + (χ.ω.width + 1)) := hLF ▸ D.cG2
  have cG0 : IsCut (antiT (Prof.properPaddedInverse P₁)) (χ.ω.width + 1) := hLF ▸ D.cG0
  have hcp := heights_of_cut4 P₁ (q := p) hp1 (by omega) cF1 cG1
  have hcpw := heights_of_cut4 P₁ (q := p + (χ.ω.width + 1)) (by omega) (by omega) cF2 cG2
  have hcw := heights_of_cut4 P₁ (q := χ.ω.width + 1) (by omega) (by omega) cF0 cG0
  have wc1 : WinCuts P₁ P₂ hspan (1 * p) (1 * p + (χ.ω.width + 1)) := by
    refine winCuts_of_heights P₁ P₂ hS hspan (Or.inr ⟨by omega, by omega, ?_, ?_⟩)
      ⟨by omega, by omega, ?_, ?_⟩
    · simpa using hcp.1
    · rw [one_mul]; exact hcp.2
    · rw [show 1 * p + (χ.ω.width + 1) - 1 = p + χ.ω.width by omega]
      have := hcpw.1
      rwa [show p + (χ.ω.width + 1) - 1 = p + χ.ω.width by omega] at this
    · rw [show 1 * p + (χ.ω.width + 1) = p + (χ.ω.width + 1) by omega]; exact hcpw.2
  have hpair := source_mate_corner_pair p P₁ P₂ hS 1 hspan wc1 hd0 (by omega)
  have hcM : Operators.blk (castBoard P₂ hspan) (1 * p) (1 * p) (χ.ω.width + 1) 0 (Fin.last χ.ω.width) ≠ 0 := by
    rcases hpair with ⟨e1, -⟩ | ⟨-, e2⟩
    · intro h
      apply hc
      rw [one_mul] at e1
      have : Operators.blk (castBoard P₂ hspan) (1 * p) (1 * p) (χ.ω.width + 1) 0 (Fin.last χ.ω.width) =
        Operators.blk (hspan ▸ Prof.properPaddedInverse P₂) (1 * p) (1 * p) (χ.ω.width + 1) 0 (Fin.last χ.ω.width) :=
        rfl
      rw [this] at h
      rw [one_mul] at h
      rw [e1]; exact h
    · intro h
      apply hc
      have : Operators.blk (castBoard P₂ hspan) (1 * p) (1 * p) (χ.ω.width + 1) 0 (Fin.last χ.ω.width) =
        Operators.blk (hspan ▸ Prof.properPaddedInverse P₂) (1 * p) (1 * p) (χ.ω.width + 1) 0 (Fin.last χ.ω.width) :=
        rfl
      rw [this, one_mul] at h
      rw [one_mul] at e2
      rw [hcol, e2]; exact h
  exact incl_of_chart_corner hchart hch P₁ P₂ 0 (SkewGluing.translate_zero).symm hS hspan
    (t := 1) rfl hcw.1
    (by have := hcw.2; rwa [show Prof.span P₁ - (χ.ω.width + 1) = span χ.D * p - 1 by omega] at this)
    (by simpa using hcp.1)
    (by have := hcpw.1; rwa [show p + (χ.ω.width + 1) - 1 = 1 * p + χ.ω.width by omega] at this)
    (by have := hcp.2; rwa [show Prof.span P₁ - p = (span χ.D - 1) * p + χ.ω.width by omega] at this)
    (by have := hcpw.2; rwa [show Prof.span P₁ - (p + (χ.ω.width + 1)) = (span χ.D - 1) * p - 1 by omega]
      at this)
    (by omega) (by omega) hcM D hLH (by omega)

end SkewRestorationClock.Cell
