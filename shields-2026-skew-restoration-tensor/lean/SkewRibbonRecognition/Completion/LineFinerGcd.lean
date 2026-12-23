-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/LineFinerGcd.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/LineFinerGcd.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/LineFinerGcd.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.BoundaryApp.LineInflation
import SkewRibbonRecognition.Completion.WholeAntitranspose

/-!
# The row-inflation branch of a line finer

Formalizes `shields-2026-skew-ribbon-recognition.tex`, "A line finer and the complete grouped
cofactor deck" (`app:boundary`, `rt:line-finer`, the case `g = gcd (r, Q) > 1`, `w < r`).

`lineChart_of_rowFrame`: let the inner `E` of a legal mark `ω` of period `Q` and width `w < r` be
a translate of `V ∘_μ J` with `J` a row of period `r`, `r ∤ Q` and `g = gcd (r, Q) ≥ 2`.  Every
composite `ω ∘ D` with at least two rows has the residues of `Row_{g + t}`, `t = v mod g`
(`compose_wordResidue`), and is therefore a composite of that row mark: it has a proper legal
chart with a row inner.

`lineFinerGcd` proves `LineFinerGcd`.  A vertical finer is made horizontal by antitransposing the
whole chart (`atChart`).  A whole parent in a single row (or, after antitransposition, a single
column) has its original inner in that line.  Either way the whole parent `F` acquires a proper
chart with a line inner, which the original pair excludes on the whole class of `F`.

**Differs from the paper's route.**  The paper reads the row-inflation formula off the strict
flags, divided by `g`, and compares scores `(t, g + t) < (w, S)`; here the residues of the flags
feed the row-division theorem of the companion gluing paper, and the resulting line chart of `F`
contradicts the line-free hypothesis of the original pair, which needs no score comparison.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewGluing.MarkedInner SkewRibbonPeriod

theorem WordResidue.congr {F : Diagram} {g v v' : ℤ} (h : WordResidue F g v) (hv : g ∣ v - v') :
    WordResidue F g v' := by
  refine ⟨fun k h1 h2 h3 => ?_, h.2.1, ?_⟩
  · have := h.1 k h1 h2 h3
    have e : k - v' = (k - v) + (v - v') := by ring
    rw [e]; exact dvd_add this hv
  · have e : (span F : ℤ) - v' = ((span F : ℤ) - v) + (v - v') := by ring
    rw [e]; exact dvd_add h.2.2 hv

/-- **The row frame.**  A composite through a mark whose inner is a horizontal-line composite, with
`w < r`, `r ∤ Q` and `gcd (r, Q) ≥ 2`, has a proper legal chart with a row inner once it has at
least two rows. -/
theorem lineChart_of_rowFrame {ω μ : MarkedInner} {D V : Diagram} {t0 : ℤ × ℤ}
    (hω : ω.IsLegal) (hD : IsConnectedSkew D) (hμ : (⟨V, μ⟩ : Chart).IsProperLegal)
    (hrow : IsRowDiagram μ.E) (hE : ω.E = SkewGluing.translate t0 (μ.compose V))
    (hwr : (ω.width : ℤ) < μ.period) (hnd : ¬ μ.period ∣ ω.period)
    (hg2 : 2 ≤ Int.gcd μ.period ω.period) (hrows : 0 < (cellProfile (ω.compose D)).1) :
    ∃ χ : Chart, χ.IsProperLegal ∧ χ.IsChartOf (ω.compose D) ∧ IsRowDiagram χ.ω.E := by
  have hVc : IsConnectedSkew (μ.compose V) := hμ.2.2.2.isConnectedSkew_compose hμ.1
  have hR : WordResidue ω.E μ.period μ.width := by
    rw [hE]; exact (wordResidue_row_compose hμ hrow).translate hVc t0
  set g : ℕ := Int.gcd μ.period ω.period with hg
  have hF := compose_wordResidue (D := D) hω hD hR hwr hnd (Int.gcd_dvd_left _ _)
    (Int.gcd_dvd_right _ _)
  set s : RowShift := ⟨g, μ.width % g, hg2, Nat.mod_lt _ (by omega)⟩ with hs
  refine exists_rowChart_of_wordResidue (hω.isConnectedSkew_compose hD) s (hF.congr ?_) hrows
  change (g : ℤ) ∣ (μ.width : ℤ) - ((μ.width % g : ℕ) : ℤ)
  push_cast
  exact Int.dvd_sub_emod _ _
where
  Int.dvd_sub_emod (a b : ℤ) : b ∣ a - a % b := by
    have := Int.emod_add_mul_ediv a b
    exact ⟨a / b, by linarith⟩

/-- The inner of a proper legal chart of a row is a row. -/
theorem isRowDiagram_inner {χ : Chart} (hχ : χ.IsProperLegal) (hrow : IsRowDiagram χ.parent) :
    IsRowDiagram χ.ω.E := by
  obtain ⟨d, hd⟩ := hχ.1.2.1
  obtain ⟨a, ha⟩ := hrow
  refine ⟨a - (χ.ω.origin χ.D d).1, fun x hx => ?_⟩
  have hmem : x + χ.ω.origin χ.D d ∈ χ.parent := by
    apply (mem_compose hχ.1.2.1).mpr
    left
    exact ⟨d, hd, by rw [mem_translate, add_sub_cancel_right]; exact hx⟩
  have := ha _ hmem
  simp only [Prod.fst_add] at this
  omega

/-- A connected diagram with one row is a row. -/
theorem isRowDiagram_of_rows_zero {F : Diagram} (hF : IsConnectedSkew F)
    (h : (cellProfile F).1 = 0) : IsRowDiagram F :=
  isRowDiagram_of_numRows_eq_one (by rw [← (cellProfile_spec hF).1, h])

/-- **`rt:line-finer`, `g > 1`, `w < r`.** -/
theorem lineFinerGcd : LineFinerGcd := by
  intro n F H χ ψ η₂ μ V V' hset hg2 hw
  exfalso
  obtain ⟨h, -, -, -, -, hVmin, -, -, hline, hnd, -⟩ := hset
  have hχ : χ.IsProperLegal := h.properF
  obtain ⟨tF, htF⟩ := h.minF.2.1
  have hFc : IsConnectedSkew F := by
    rw [htF]; exact (isConnectedSkew_translate_iff tF).mpr (hχ.2.2.2.isConnectedSkew_compose hχ.1)
  apply h.noLine F ⟨hFc, rfl⟩
  -- a proper line chart of the parent of `χ` is one of `F`
  have lift : ∀ χ' : Chart, χ'.IsProperLegal → χ'.IsChartOf χ.parent →
      (IsRowDiagram χ'.ω.E ∨ IsColumnDiagram χ'.ω.E) → HasProperLineInnerChart F :=
    fun χ' h1 h2 h3 => ⟨χ', h1, by rw [htF, Chart.isChartOf_translate_iff]; exact h2, h3⟩
  have hself : χ.IsChartOf χ.parent := ⟨0, by rw [SkewGluing.translate_zero]⟩
  obtain ⟨t0, ht0⟩ := hVmin.2.1
  have hμ : (⟨V, μ⟩ : Chart).IsProperLegal := hVmin.1
  have hE : χ.ω.E = SkewGluing.translate t0 (μ.compose V) := ht0
  have hPc : IsConnectedSkew χ.parent := hχ.2.2.2.isConnectedSkew_compose hχ.1
  rcases hline with hrow | hcol
  · by_cases hr : (cellProfile χ.parent).1 = 0
    · exact lift χ hχ hself (Or.inl (isRowDiagram_inner hχ (isRowDiagram_of_rows_zero hPc hr)))
    · obtain ⟨χ', h1, h2, h3⟩ := lineChart_of_rowFrame hχ.2.2.2 hχ.1 hμ hrow hE hw hnd hg2
        (Nat.pos_of_ne_zero hr)
      exact lift χ' h1 h2 (Or.inl h3)
  · -- antitranspose the whole chart and the finer chart
    set α := atChart χ with hα
    set β := atChart (⟨V, μ⟩ : Chart) with hβ
    have hαp : α.IsProperLegal := atChart_isProperLegal hχ
    have hβp : β.IsProperLegal := atChart_isProperLegal hμ
    have hαpar : α.parent = antitranspose χ.parent := atChart_parent hχ
    have hβpar : β.parent = antitranspose (μ.compose V) := atChart_parent hμ
    have hβrow : IsRowDiagram β.ω.E := by rw [hβ, atChart_E]; exact isRowDiagram_antitranspose hcol
    have hαE : α.ω.E = SkewGluing.translate (atVec t0) (β.ω.compose β.D) := by
      rw [hα, atChart_E, hE, antitranspose_translate]
      congr 1
      exact hβpar.symm
    have hαw : (α.ω.width : ℤ) = χ.ω.width := by rw [hα, atChart_width]
    have hαq : α.ω.period = χ.ω.period := period_atChart hχ
    have hβq : β.ω.period = μ.period := period_atChart hμ
    have hαPc : IsConnectedSkew α.parent := hαp.2.2.2.isConnectedSkew_compose hαp.1
    -- back from the antitransposed parent
    have back : ∀ χ' : Chart, χ'.IsProperLegal → χ'.IsChartOf α.parent →
        IsRowDiagram χ'.ω.E → HasProperLineInnerChart F := by
      intro χ' h1 h2 h3
      refine lift (atChart χ') (atChart_isProperLegal h1) ?_ (Or.inr ?_)
      · have := atChart_isChartOf h1 h2
        rwa [hαpar, antitranspose_antitranspose] at this
      · rw [atChart_E]; exact isColumnDiagram_antitranspose h3
    by_cases hr : (cellProfile α.parent).1 = 0
    · have hrα := isRowDiagram_inner hαp (isRowDiagram_of_rows_zero hαPc hr)
      refine lift χ hχ hself (Or.inr ?_)
      have := isColumnDiagram_antitranspose hrα
      rwa [hα, atChart_E, antitranspose_antitranspose] at this
    · have hβμ : (⟨β.D, β.ω⟩ : Chart) = β := rfl
      obtain ⟨χ', h1, h2, h3⟩ := lineChart_of_rowFrame (V := β.D) (μ := β.ω) hαp.2.2.2 hαp.1
        (by rw [hβμ]; exact hβp) hβrow hαE (by rw [hαw, hβq]; exact hw)
        (by rw [hαq, hβq]; exact hnd) (by rw [hαq, hβq]; exact hg2) (Nat.pos_of_ne_zero hr)
      exact back χ' h1 h2 h3

end SkewRibbonRecognition
