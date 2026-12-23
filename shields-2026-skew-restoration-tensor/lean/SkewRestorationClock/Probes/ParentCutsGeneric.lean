/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Probes/ParentCutsGeneric.lean (full module, needed by a sibling lane in addition to `freeHeadIsNative_twoMark`)
import SkewRestorationClock.Probes.P4Source
import SkewRestorationClock.Windows.BordersWinParentCuts
import SkewRestorationClock.Ribbon.HeadCuts
import SkewRestorationClock.Windows.BordersWinStripEndsComposite

/-!
# `ParentCuts` of a `Setting` for any mate, from the cuts of the source

Formalizes `shields-2026-skew-restoration-clock.tex`, «Whole components and the two end windows» (`lem:windows`,
proof: "The cuts before `p` from each end hold in the parent") and «The two readings of the Jacobi--Trudi
determinant» (`lem:paired`, cut transfer).

For profiles `P₁` (source) and `P₂` (mate) with the same number of rows and equal skew Schur functions, a cut at `d` of the
proper board of the source and of its turn is a cut of the proper board of the mate and of its turn
(`mate_cuts_of_source_cuts`: `Ribbon.isCut_transfer` with the common terminal value `χ`).  The source cuts at `p`
and `span + 1 - p` are the heights `H_F(p - 1) = H_F(span - p) = 1` of the closed word (first and last outer
diagonal, `Ribbon.isCut_properPadded`); `parentCuts_of_source_heights` then gives `Setting.ParentCuts` for every
`Setting` with `p ≤ s`, `w < p`, with no hypothesis on the mate: `MatchingC` (`Setting.matchingC`) and `last_gap` are
generic.

Sorry-free.
-/

namespace SkewRestorationClock.Probes

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators SkewRestorationClock.Strip
  SkewRestorationClock.Windows SkewRestorationClock.Ribbon SkewRestorationClock.Domino
  SkewRestorationClock.Grid PowerSeries

theorem antiT_bcast {m₁ m₂ : ℕ} (h : m₁ = m₂) (L : Matrix (Fin (m₁ + 1)) (Fin (m₁ + 1)) LambdaField) :
    antiT (bcast h L) = bcast h (antiT L) := by
  subst h; rfl

theorem isCut_bcast {m₁ m₂ : ℕ} (h : m₁ = m₂) (L : Matrix (Fin (m₁ + 1)) (Fin (m₁ + 1)) LambdaField)
    {d : ℕ} : IsCut (bcast h L) d ↔ IsCut L d := by
  subst h; exact Iff.rfl

set_option maxHeartbeats 1600000 in
/-- **Cut transfer for the proper boards of two Schur mates** (generic: no chart, no composition). -/
theorem mate_cuts_of_source_cuts {r : ℕ} (P₁ P₂ : Profile (r + 1)) (hS : P₁.schur = P₂.schur) {d : ℕ}
    (c1 : IsCut (Prof.properPaddedInverse P₁) d) (c2 : IsCut (antiT (Prof.properPaddedInverse P₁)) d) :
    IsCut (Prof.properPaddedInverse P₂) d ∧ IsCut (antiT (Prof.properPaddedInverse P₂)) d := by
  have hs1 : SkewGluing.span P₁.cells = Prof.span P₁ := Prof.span_cells
  have hs2 : SkewGluing.span P₂.cells = Prof.span P₂ := Prof.span_cells
  have hsp : SkewGluing.span P₁.cells = SkewGluing.span P₂.cells :=
    span_eq_of_cellSchur_eq P₁.isConnectedSkew_cells P₂.isConnectedSkew_cells
      (by rw [cellSchur_cells, cellSchur_cells]; exact hS)
  have hm : Prof.span P₁ = Prof.span P₂ := by omega
  have hpos : 0 < SkewGluing.span P₁.cells := by
    have := P₁.isConnectedSkew_cells
    have h := span_eq_of_isConnectedSkew this
    have h2 := minContent_le (maxContent_mem this.2.1)
    omega
  obtain ⟨CF, IF, hF, h0F, hlF, hχF⟩ := board_of_profile_bcast P₁ (⟨SkewGluing.span P₁.cells, hpos⟩ : ℕ+)
    rfl (Prof.span P₂) hm
  obtain ⟨CH, IH, hH, h0H, hlH, hχH⟩ := board_of_profile P₂ (⟨SkewGluing.span P₁.cells, hpos⟩ : ℕ+)
    hsp (Prof.span P₂) rfl
  have hχ : coeff (Prof.span P₂) (valueV (Prof.span P₂) (bcast hm (Prof.properPaddedInverse P₁))
      jtSeries) = coeff (Prof.span P₂) (valueV (Prof.span P₂) (Prof.properPaddedInverse P₂) jtSeries) := by
    have e : coeff (Prof.span P₂) (valueV (Prof.span P₂) (Prof.properPaddedInverse P₂) jtSeries) =
        algebraMap Lambda LambdaField P₂.schur /
          algebraMap Lambda LambdaField (MvPolynomial.pderiv (⟨SkewGluing.span P₁.cells, hpos⟩ : ℕ+)
            P₂.schur) := hχH
    rw [e, ← hS]
    exact hχF
  have c1' : IsCut (bcast hm (Prof.properPaddedInverse P₁)) d := (isCut_bcast hm _).2 c1
  have c2' : IsCut (antiT (bcast hm (Prof.properPaddedInverse P₁))) d := by
    rw [antiT_bcast]; exact (isCut_bcast hm _).2 c2
  exact isCut_transfer hF hH h0F h0H hlF hlH hχ c1' c2'

theorem span_eq_of_schur_eq {n : ℕ} (P₁ P₂ : Profile n) (hS : P₁.schur = P₂.schur) :
    Prof.span P₁ = Prof.span P₂ := by
  have hs1 : SkewGluing.span P₁.cells = Prof.span P₁ := Prof.span_cells
  have hs2 : SkewGluing.span P₂.cells = Prof.span P₂ := Prof.span_cells
  have hsp : SkewGluing.span P₁.cells = SkewGluing.span P₂.cells :=
    span_eq_of_cellSchur_eq P₁.isConnectedSkew_cells P₂.isConnectedSkew_cells
      (by rw [cellSchur_cells, cellSchur_cells]; exact hS)
  omega

/-- **`ParentCuts` of a `Setting`, for any mate**, from the heights `H_F(p - 1) = H_F(span - p) = 1` of the source (the
first and last outer diagonals of a chart source): the cuts of the source board and of its turn at `p` and
`span + 1 - p` transfer to the mate (`mate_cuts_of_source_cuts`); the other fields of `ParentCuts` are generic
(`Setting.span_ge`, `Setting.last_gap`, `Setting.matchingC`). -/
theorem parentCuts_of_source_heights {r p w s : ℕ} {f : Lambda} {P₁ P₂ : Profile (r + 1)}
    (S : Setting p w s f P₁ P₂) (hwp : w < p) (hps : p ≤ s)
    (hh1 : heightB P₁.cells (p - 1) = 1) (hh2 : heightB P₁.cells (Prof.span P₁ - p) = 1) :
    S.ParentCuts := by
  have hm := span_eq_of_schur_eq P₁ P₂ S.hM
  have hpP : p ≤ Prof.span P₁ := by have := S.span_ge hps; omega
  have hp1 : 1 ≤ p := S.hp
  have cA : IsCut (Prof.properPaddedInverse P₁) p := isCut_properPadded P₁ hp1 hpP hh1
  have cB : IsCut (Prof.properPaddedInverse P₁) (Prof.span P₁ + 1 - p) :=
    isCut_properPadded P₁ (by omega) (by omega) (by rwa [show Prof.span P₁ + 1 - p - 1 =
      Prof.span P₁ - p by omega])
  have tA : IsCut (antiT (Prof.properPaddedInverse P₁)) p := isCut_antiT_of _ (by omega) (by
    rwa [show Prof.span P₁ + 1 - p = Prof.span P₁ + 1 - p from rfl])
  have tB : IsCut (antiT (Prof.properPaddedInverse P₁)) (Prof.span P₁ + 1 - p) :=
    isCut_antiT_of _ (by omega) (by rwa [show Prof.span P₁ + 1 - (Prof.span P₁ + 1 - p) = p by omega])
  have m1 := mate_cuts_of_source_cuts P₁ P₂ S.hM cA tA
  have m2 := mate_cuts_of_source_cuts P₁ P₂ S.hM cB tB
  have e : Prof.span P₂ + 1 - p = Prof.span P₁ + 1 - p := by omega
  have hB2 : IsCut (Prof.properPaddedInverse P₂) (Prof.span P₂ + 1 - p) := by
    rw [e]; exact m2.1
  exact S.parentCuts_of_isCut S.matchingC (by omega) hps m1.1 hB2

/-- **`ParentCuts` of a `Setting` whose source is a proper legal chart**, for any mate: the first and last outer
diagonals of the chart have height one, and `chart_facts` carries them to `H_F(p - 1)` and `H_F(span - p)`. -/
theorem parentCuts_of_chart {r p w s M : ℕ} {f : Lambda} {P₁ P₂ : Profile (r + 1)}
    (S : Setting p w s f P₁ P₂) {χ : Chart} (hχ : χ.IsProperLegal) (hch : χ.IsChartOf P₁.cells)
    (hper : χ.period = p) (hwid : χ.ω.width = w) (hp : 2 ≤ p) (hM : 2 ≤ M) (hw : w < p) (hps : p ≤ s)
    (hN : SkewGluing.span P₁.cells = M * p + w) : S.ParentCuts := by
  obtain ⟨hDM, -, -, -, hfacts⟩ := chart_facts P₁.isConnectedSkew_cells hχ hch hper hwid hp hM hw hN
  have hDc := hχ.1
  have hspan : Prof.span P₁ = M * p + w := (Prof.span_cells (P := P₁)).symm.trans hN
  have a1 := hfacts 0 (by omega)
  have a2 := hfacts (M - 1) (by omega)
  have z1 : heightB χ.D 0 = 1 := heightB_zero _
  have z2 : heightB χ.D (M - 1) = 1 := by
    have := heightB_pred hDc
    rwa [hDM] at this
  have e1 : heightB P₁.cells (p - 1) = 1 := by
    have h0 : heightB P₁.cells (0 * p + w) = 1 := a1.1.symm.trans z1
    have h1 := a1.2.1.symm.trans h0
    rwa [show (0 + 1) * p - 1 = p - 1 by omega] at h1
  have e2 : heightB P₁.cells (Prof.span P₁ - p) = 1 := by
    have h3 : Prof.span P₁ - p = (M - 1) * p + w := by
      obtain ⟨k, rfl⟩ : ∃ k, M = k + 1 := ⟨M - 1, by omega⟩
      simp only [Nat.add_sub_cancel]
      rw [hspan, Nat.add_mul, one_mul]; omega
    rw [h3, ← a2.1]; exact z2
  exact parentCuts_of_source_heights S hw hps e1 e2

/-- **`lem:windows`, second clause, for ANY mate of a chart source**: the first and last windows of every occurrence
agree with those of the mate (`WindowsAgree`), from the chart of the source, the heights of its large components
(`LargeHeights`) and the `Setting`; nothing is assumed of the mate beyond the Schur equality inside the `Setting`. -/
theorem windows_of_chart_source {r p w s M t : ℕ} {f : Lambda} {P₁ P₂ : Profile (r + 1)}
    (S : Setting p w s f P₁ P₂) {χ : Chart} (hχ : χ.IsProperLegal) (hch : χ.IsChartOf P₁.cells)
    (hper : χ.period = p) (hwid : χ.ω.width = w) (hp : 2 ≤ p) (hM : 2 ≤ M) (hw : w < p) (hps : p ≤ s)
    (hN : SkewGluing.span P₁.cells = M * p + w)
    (hLH : LargeHeights (χ.ω.compose χ.D) p χ.ω.width (Prof.span P₁)) (ht : 1 ≤ t)
    (hs : s = t * p + χ.ω.width) : ∀ k ≤ S.O₂.r, WindowsAgree p (S.cellOf k) P₂.cells := by
  obtain ⟨u, hu⟩ := hch
  have hωp : χ.ω.period = (p : ℤ) := by rw [← hper]; rfl
  have hends := S.sourceEnds_of_strips (S.stripEnds_of_largeHeights hχ.2.2.2 hωp hp hχ.1 hχ.1 hu hLH ht hs)
  exact S.windows_of_ends (parentCuts_of_chart S hχ ⟨u, hu⟩ hper hwid hp hM hw hps hN) hends

end SkewRestorationClock.Probes
