/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Domino/VaryGFinal.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Domino.VaryGWords
import SkewRestorationClock.Domino.VaryGAssemble
import SkewRestorationClock.Domino.VaryRegular
import SkewRestorationClock.Operators.ChartVaries

/-!
# `lem:smaller` at an arbitrary grid

Formalizes `shields-2026-skew-restoration-clock.tex`, «Individual entries and the smaller pitch»
(`lem:smaller`): "Let \(1<g<p\), \(g\mid p\).  Suppose in each source reading the individual upper
row lists on rows off the \(g\)-grid have period \(g\), including their missing-end zeros.  Then
the source domino composition has a proper legal chart of pitch \(g\)."

`rowPeriodicVaries : RowPeriodicVaries`: for the strip `S₁` of the source
parent and the strip `S₂` of its half-turn, the periodicity of the off-grid rows gives the one-strip
results of `VaryGWords` on `[0, 2p)`; they are assembled by `varyBandsAll_of_halves` and
`card_varies_le_two_all`.  The private cut `H_B(p - 1) = 1` of the parent and of its half-turn
comes from the chart (`varies_le_two_chart`, `eq:samples`); `thm:pitch` is not used.

`lemSmallerG`: `LemSmallerG`.  `regularVaries_of_offgrid`:
`RegularVaries` by the same route (regularity gives period `q` on the off-grid
rows).

Sorry-free.
-/

namespace SkewRestorationClock.Domino

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators PowerSeries

/-- **`RowPeriodicVaries`.** -/
theorem rowPeriodicVaries : RowPeriodicVaries := by
  intro p r w PF PH χ χ' S₁ S₂ S₃ S₄ ctx g hg1 hgp hgd hr1 hr2
  obtain ⟨hχ, -, -⟩ := ctx.base.pair
  have hp2 : 2 ≤ p := ctx.hp
  have hw : w < p := ctx.hw
  have hgpos : 0 < g := by omega
  have hch : χ.IsChartOf χ.parent := ⟨0, (translate_zero).symm⟩
  have hFc := hχ.1.isConnectedSkew_parent_of hch
  have hspanPF : Prof.span PF = 2 * p + w := ctx.spanF
  have hNF : span χ.parent = 2 * p + w := by
    have h1 := span_cellProfile hFc
    rw [ctx.base.hcF] at h1
    exact h1.symm.trans hspanPF
  have hVF := Operators.varies_le_two_chart hχ
  have hrF := isConnectedSkew_rotate hFc
  have hVrF : (diagramVariesSet (rotate χ.parent) p).card ≤ 2 :=
    (card_varies_rotate hFc (by omega) (by omega)).trans hVF
  have hNrF : span (rotate χ.parent) = 2 * p + w := by rw [span_rotate]; exact hNF
  have hcF := ctx.base.hcF
  have hcrF := cellProfile_rotate hFc
  rw [hcF] at hcrF
  -- the cuts at `p`
  have hcutF : heightB PF.cells (p - 1) = 1 := by
    have h1 := (domino_word_facts hFc hp2 hw hNF hVF).2.1
    have e := heightB_cellProfile hFc (k := p - 1) (by omega)
    rw [hcF] at e
    exact e.trans h1
  have hcutR : heightB PF.rotate.cells (p - 1) = 1 := by
    have h1 := (domino_word_facts hrF hp2 hw hNrF hVrF).2.1
    have e := heightB_cellProfile hrF (k := p - 1) (by rw [span_rotate]; omega)
    rw [hcrF] at e
    exact e.trans h1
  -- the strips
  obtain ⟨T₃, T₄, hcan, -⟩ := ctx.strips
  obtain ⟨⟨hU, hL1, hL2, -, -⟩, -⟩ := hcan
  have hSU1 : S₁.U = unitU (Prof.span PF) (Prof.properPaddedInverse PF) jtSeries := hU.1
  have hSU2 : S₂.U = unitU (Prof.span PF.rotate) (Prof.properPaddedInverse PF.rotate) jtSeries :=
    hU.2.1.trans (unitU_rotate PF).symm
  have hL1' : IsPaddedInverse (phaseMat p jtSeries) S₁.L (neutralC PF p) (neutralI PF p) := by
    rw [hcF] at hL1; exact hL1
  have hL2' : IsPaddedInverse (phaseMat p jtSeries) S₂.L (neutralC PF.rotate p)
      (neutralI PF.rotate p) := by
    rw [hcrF] at hL2; exact hL2
  have hm1 : 2 * p ≤ Prof.span PF := by omega
  have hspR : Prof.span PF.rotate = Prof.span PF := span_rotate_eq PF
  have hm2 : 2 * p ≤ Prof.span PF.rotate := by omega
  have hqle : g ≤ p := Nat.le_of_dvd (by omega) hgd
  -- the one-strip results
  have cut1 := height_cut_offgrid PF hgpos hgd hgp hm1 hcutF hSU1 hL1' hr1
  have cut2 := height_cut_offgrid PF.rotate hgpos hgd hgp hm2 hcutR hSU2 hL2' hr2
  have R1 : HalfResultsAll p g (wordX PF.cells) (wordY PF.cells) :=
    ⟨fun i hi => words_up_offgrid PF hgpos hgd hm1 hcutF hSU1 hL1' hr1 i hi,
      fun k hk => words_link_of_strip PF (by omega) hm1 hcutF hSU1 hL1' k hk (S₁ := S₁) (S₂ := S₂),
      block_support_count hgpos cut1⟩
  have R2 : HalfResultsAll p g (wordX PF.rotate.cells) (wordY PF.rotate.cells) :=
    ⟨fun i hi => words_up_offgrid PF.rotate hgpos hgd hm2 hcutR hSU2 hL2' hr2 i hi,
      fun k hk => words_link_of_strip PF.rotate (by omega) hm2 hcutR hSU2 hL2' k hk
        (S₁ := S₁) (S₂ := S₂),
      block_support_count hgpos cut2⟩
  have hrot := fun j (hj : j ≤ Prof.span PF) => rot_words PF hj
  have hconn := PF.isConnectedSkew_cells
  have hVB := varyBandsAll_of_halves (N := 2 * p + w) (p := p) (q := g) (w := w)
    (X := wordX PF.cells) (Y := wordY PF.cells)
    (X' := wordX PF.rotate.cells) (Y' := wordY PF.rotate.cells) hgpos hgd hgp hw rfl
    (fun i _ => wordY_01 hconn i) (fun i _ => wordX_01 hconn i)
    (fun j hj => (hrot j (by omega)).1.trans (by rw [hspanPF]))
    (fun j hj => (hrot j (by omega)).2.trans (by rw [hspanPF])) R1 R2
  have hcard := card_varies_le_two_all hVB
  have hwx : wordX χ.parent = wordX PF.cells := funext fun k => by
    have := wordX_cellProfile hFc k
    rw [hcF] at this
    exact this
  have hwy : wordY χ.parent = wordY PF.cells := funext fun k => by
    have := wordY_cellProfile hFc k
    rw [hcF] at this
    exact this
  unfold diagramVariesSet
  rw [hNF, hwx, hwy]
  exact hcard

/-- **`lem:smaller`**: if the individual upper row lists of the two source readings
have period `g` on the rows off the `g`-grid, the source parent has a proper legal chart of pitch
`g`. -/
theorem lemSmallerG : LemSmallerG :=
  lemSmallerG_of_varies rowPeriodicVaries

/-- **`RegularVaries` through the periodicity of the off-grid rows**: regularity of
the individual levels gives period `q` on the rows off the `q`-grid. -/
theorem regularVaries_of_offgrid : RegularVaries :=
  regularVaries_of_rowPeriodicVaries rowPeriodicVaries

end SkewRestorationClock.Domino
