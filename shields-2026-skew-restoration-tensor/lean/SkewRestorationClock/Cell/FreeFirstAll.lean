/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Cell/FreeFirstAll.lean (full module, restored from the slim version for the cell admission closure)
import SkewRestorationClock.Cell.SourceMatchedChart
import SkewRestorationClock.Cell.SourceFunction
import SkewRestorationClock.Cell.FreeFirstBorderData
import SkewRestorationClock.Cell.SourceHeadLast
import SkewRestorationClock.Cell.RotNrSetting

/-!
# `hFreeP` and `hFreeT` in the cell setting with no height condition

Formalizes `shields-2026-skew-restoration-clock.tex`, «The whole cell and the first internal head»
(`lem:cell-blocks`, `eq:free-first`).

* `freeFirst_of_border_data_M` (and `_turn_M`, `_antiT_M`): `freeFirst_of_border_data` with
  `SourceHeadSumsM`.
* `o2_a1_ge`: a mate whose head 1 is free opens its first cell at `2 p` at the earliest.
* `hFreeP_of_border_data_all`: `hFreeP` of `prop_admission_cell_free` in the cell setting from the
  cell hypotheses alone, for every height of the outer: the guard is `guard_of_complete`, and when
  `H_D(M' - 1) != 1` the last source occurrence is the cell ending at `M' p + w`
  (`last_occ_of_function`, `hfn_of_cells`), so the last border of the source has span `2 p + w`, not
  the span `O₂.a 1 + p + w >= 3 p + w` of the matched border.

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Domino
  SkewRestorationClock.Ribbon SkewRestorationClock.Windows SkewRestorationClock.Words
  SkewRestorationClock.Grid SkewRestorationClock.Strip SkewRestorationClock.Compensation Matrix
  PowerSeries MvPolynomial

private theorem xi_zero_eq_schur {r : ℕ} {Q R : Profile (r + 1)} (h : Q.schur = R.schur) :
    Q.xi 0 = R.xi 0 := by
  have h1 := span_eq_of_cellSchur_eq Q.isConnectedSkew_cells R.isConnectedSkew_cells
    (by rw [cellSchur_cells, cellSchur_cells]; exact h)
  rw [Prof.span_cells (P := Q), Prof.span_cells (P := R)] at h1
  have a1 := Q.xi_pos 0
  have a2 := R.xi_pos 0
  have : (Q.xi 0).toNat = (R.xi 0).toNat := h1
  omega

/-- **`eq:free-first` on the mate's board for a free first head, from the border data.**  The inputs
beyond the chart and the `Setting` are the end cut `cF2` of the free head and `SourceHeadSums`. -/
theorem freeFirst_of_border_data_M {r p w M' s : ℕ} {f : Lambda} {P₁ P₂ : Profile (r + 1)}
    (hS : P₁.schur = P₂.schur) {χ : Chart} (hχ : χ.IsProperLegal) (hch : χ.IsChartOf P₁.cells)
    (hper : χ.period = p) (hwid : χ.ω.width = w) (hM : span χ.D = M' + 1) (hM1 : 1 ≤ M')
    (hw : w < p) (St : Setting p w s f P₁ P₂) (hs : s = p + w)
    (hfree : ¬ ∃ a l, LargeComp P₂ p w a l ∧ a ≤ 1 ∧ 1 ≤ a + l)
    (cF2 : IsCut (Prof.properPaddedInverse P₂) (p + (w + 1)))
    (hsrcSums : SourceHeadSumsM St (boardW (Prof.span P₂) (Prof.properPaddedInverse P₂) jtSeries)
      (Operators.blk (projOp (Prof.span P₂) (Prof.properPaddedInverse P₂) jtSeries)
          (Prof.span P₂ - w) (Prof.span P₂ - w) (w + 1) +
        Operators.blk (projOp (Prof.span P₂) (antiT (Prof.properPaddedInverse P₂)) jtSeries)
          (Prof.span P₂ - w) (Prof.span P₂ - w) (w + 1))) :
    ∀ x, rhoRow w (boardW (Prof.span P₂) (Prof.properPaddedInverse P₂) jtSeries) ⬝ᵥ x = 0 →
      Operators.blk (projOp (Prof.span P₂) (Prof.properPaddedInverse P₂) jtSeries) p p (w + 1) *ᵥ
        x =
        Operators.blk (projOp (Prof.span P₂) (Prof.properPaddedInverse P₂) jtSeries)
          (Prof.span P₂ - w) (Prof.span P₂ - w) (w + 1) *ᵥ x := by
  obtain ⟨hspF, -, hM2, hp2, hwp⟩ := IsProperLegalOfPitch.span_data ⟨hχ, hper⟩ hch
  rw [hM, hwid] at hspF
  have hN : SkewGluing.span P₁.cells = (M' + 1) * p + w := hspF
  have hspan : Prof.span P₁ = (M' + 1) * p + w := (Prof.span_cells (P := P₁)).symm.trans hN
  obtain ⟨⟨cM, cMT⟩, ⟨cF1, cF1T⟩, -, -⟩ :=
    chart_source_end_cuts_of_lt hS hχ hch hper hwid hp2 hM1 hw hN
  have hspan2 : Prof.span P₂ = Prof.span P₁ := by
    have h1 := span_eq_of_cellSchur_eq P₁.isConnectedSkew_cells P₂.isConnectedSkew_cells
      (by rw [cellSchur_cells, cellSchur_cells]; exact hS)
    rw [Prof.span_cells (P := P₁), Prof.span_cells (P := P₂)] at h1
    exact h1.symm
  have hpM : p ≤ (M' + 1) * p := Nat.le_mul_of_pos_left p (by omega)
  have cFR : IsCut (Prof.properPaddedInverse P₂) (Prof.span P₂ + 1 - p) :=
    isCut_of_antiT _ (by omega) (by rwa [show Prof.span P₂ + 1 - (Prof.span P₂ + 1 - p) = p by
      omega])
  have hps : p ≤ s := by omega
  have hLH := Domino.chart_largeHeights (χ := χ) (p := p) ⟨hχ, hper⟩ (v := hch.choose)
    hch.choose_spec
  have hWAall := Probes.windows_of_chart_source St hχ hch hper hwid hp2 (by omega : 2 ≤ M' + 1) hw
    hps hN hLH (t := 1) le_rfl (by rw [hwid]; omega)
  have hWA : WindowsAgree p (compProfile (St.O₂.flags.comp 0 St.O₂.r_pos)).cells P₂.cells := by
    have := hWAall 1 St.O₂.r_pos
    simpa only [Setting.cellOf, St.O₂.r_pos, dite_true] using this
  have hmatch := St.matchingC
  have hr := St.O₂.r_pos
  have hcomp := St.O₂.flags.comp 0 hr
  have he : St.O₂.e 0 = St.O₂.a 1 + s := St.O₂.e_eq 0 hr
  obtain ⟨q, hq⟩ : ∃ q, St.O₂.a 1 = q * p := by
    obtain ⟨q, hq'⟩ := Int.natCast_dvd_natCast.mp (hmatch.2.2 1 hr)
    exact ⟨q, by rw [hq', mul_comm]⟩
  have hlc : LargeComp P₂ p w q 1 := by
    refine ⟨St.O₂.a 1, St.O₂.e 0, hcomp, by omega, hq, ?_⟩
    rw [he]; nlinarith
  have hq2 := largeComp_opening_ge_two rfl hfree hlc
  have hsa : s < St.O₂.a 1 := by rw [hq]; nlinarith
  exact freeFirst_of_setting_M St hs.symm hw hsa hWA cM cMT cF1 cFR cF2
    (chart_hpaired_free hS hχ hch hper hwid hM hM1 hw St hs) hsrcSums

/-- **The minus read: `eq:free-first` on the half-turn**, the plus read of the half-turned profiles
with the half-turned chart. -/
theorem freeFirst_of_border_data_turn_M {r p w M' s : ℕ} {f : Lambda} {P₁ P₂ : Profile (r + 1)}
    (hS : P₁.schur = P₂.schur) {χ : Chart} (hχ : χ.IsProperLegal) (hch : χ.IsChartOf P₁.cells)
    (hper : χ.period = p) (hwid : χ.ω.width = w) (hM : span χ.D = M' + 1) (hM1 : 1 ≤ M')
    (hw : w < p) (St : Setting p w s f P₁.rotate P₂.rotate) (hs : s = p + w)
    (hfree : ¬ ∃ a l, LargeComp P₂.rotate p w a l ∧ a ≤ 1 ∧ 1 ≤ a + l)
    (cF2 : IsCut (Prof.properPaddedInverse P₂.rotate) (p + (w + 1)))
    (hsrcSums : SourceHeadSumsM St
      (boardW (Prof.span P₂.rotate) (Prof.properPaddedInverse P₂.rotate) jtSeries)
      (Operators.blk (projOp (Prof.span P₂.rotate) (Prof.properPaddedInverse P₂.rotate) jtSeries)
          (Prof.span P₂.rotate - w) (Prof.span P₂.rotate - w) (w + 1) +
        Operators.blk (projOp (Prof.span P₂.rotate)
          (antiT (Prof.properPaddedInverse P₂.rotate)) jtSeries)
          (Prof.span P₂.rotate - w) (Prof.span P₂.rotate - w) (w + 1))) :
    ∀ x, rhoRow w (boardW (Prof.span P₂.rotate) (Prof.properPaddedInverse P₂.rotate)
        jtSeries) ⬝ᵥ x = 0 →
      Operators.blk (projOp (Prof.span P₂.rotate) (Prof.properPaddedInverse P₂.rotate) jtSeries)
          p p (w + 1) *ᵥ x =
        Operators.blk (projOp (Prof.span P₂.rotate) (Prof.properPaddedInverse P₂.rotate) jtSeries)
          (Prof.span P₂.rotate - w) (Prof.span P₂.rotate - w) (w + 1) *ᵥ x := by
  have hch' : χ.rotate.IsChartOf P₁.rotate.cells := by
    obtain ⟨t, ht⟩ := SkewRibbonPeriod.Chart.isChartOf_rotate hχ hch
    exact ⟨(((r + 1 : ℕ) : ℤ), P₁.xi 0 + ((r + 1 : ℕ) : ℤ) - 1) + t, by
      rw [Profile.cells_rotate, ht, translate_translate_eq]⟩
  have hspD : span (SkewGluing.rotate χ.D) = M' + 1 := by rw [span_rotate]; exact hM
  exact freeFirst_of_border_data_M (χ := χ.rotate) (M' := M')
    (by rw [Profile.schur_rotate, Profile.schur_rotate]; exact hS) hχ.rotate hch' hper
    ((MarkedInner.width_rotate χ.ω).trans hwid) hspD hM1 hw St hs hfree cF2 hsrcSums

/-- **The minus read on the board `antiT (properPaddedInverse P₂)`**, at the windows `p` and
`span P₂ - w`: the form of `hFreeT` of `prop_admission_cell_free`.  The end cut of the free head of
the half-turn is the cut of the board of the mate at `span P₂ + 1 - (p + w + 1)`. -/
theorem freeFirst_of_border_data_antiT_M {r p w M' s : ℕ} {f : Lambda} {P₁ P₂ : Profile (r + 1)}
    (hS : P₁.schur = P₂.schur) {χ : Chart} (hχ : χ.IsProperLegal) (hch : χ.IsChartOf P₁.cells)
    (hper : χ.period = p) (hwid : χ.ω.width = w) (hM : span χ.D = M' + 1) (hM1 : 1 ≤ M')
    (hw : w < p) (St : Setting p w s f P₁.rotate P₂.rotate) (hs : s = p + w)
    (hfree : ¬ ∃ a l, LargeComp P₂.rotate p w a l ∧ a ≤ 1 ∧ 1 ≤ a + l)
    (cF2 : IsCut (antiT (Prof.properPaddedInverse P₂)) (p + (w + 1)))
    (hsrcSums : SourceHeadSumsM St
      (boardW (Prof.span P₂.rotate) (Prof.properPaddedInverse P₂.rotate) jtSeries)
      (Operators.blk (projOp (Prof.span P₂.rotate) (Prof.properPaddedInverse P₂.rotate) jtSeries)
          (Prof.span P₂.rotate - w) (Prof.span P₂.rotate - w) (w + 1) +
        Operators.blk (projOp (Prof.span P₂.rotate)
          (antiT (Prof.properPaddedInverse P₂.rotate)) jtSeries)
          (Prof.span P₂.rotate - w) (Prof.span P₂.rotate - w) (w + 1))) :
    ∀ x, rhoRow w (boardW (Prof.span P₂) (Prof.properPaddedInverse P₂) jtSeries) ⬝ᵥ x = 0 →
      Operators.blk (projOp (Prof.span P₂) (antiT (Prof.properPaddedInverse P₂)) jtSeries) p p
          (w + 1) *ᵥ x =
        Operators.blk (projOp (Prof.span P₂) (antiT (Prof.properPaddedInverse P₂)) jtSeries)
          (Prof.span P₂ - w) (Prof.span P₂ - w) (w + 1) *ᵥ x := by
  have hrot : ∀ a, Operators.blk (projOp (Prof.span P₂.rotate) (Prof.properPaddedInverse P₂.rotate)
      jtSeries) a a (w + 1) = Operators.blk (projOp (Prof.span P₂)
        (antiT (Prof.properPaddedInverse P₂)) jtSeries) a a (w + 1) := by
    intro a
    have h := Strip.blk_projOp_cast (Domino.span_rotate_eq P₂) (Prof.properPaddedInverse P₂.rotate) a w
    rw [Operators.properPaddedInverse_rotate P₂] at h
    exact h.symm
  have hW2 : boardW (Prof.span P₂.rotate) (Prof.properPaddedInverse P₂.rotate) jtSeries =
      boardW (Prof.span P₂) (Prof.properPaddedInverse P₂) jtSeries := by
    rw [← boardW_cast_eq (Domino.span_rotate_eq P₂) (Prof.properPaddedInverse P₂.rotate),
      Operators.properPaddedInverse_rotate P₂, boardW_antiT_board]
  have hcR : IsCut (Prof.properPaddedInverse P₂.rotate) (p + (w + 1)) := by
    have h := Operators.properPaddedInverse_rotate P₂
    have e := Domino.span_rotate_eq P₂
    rw [← h] at cF2
    exact (Cell.isCut_cast e _ _).1 cF2
  intro x hx
  rw [← hW2] at hx
  have := freeFirst_of_border_data_turn_M hS hχ hch hper hwid hM hM1 hw St hs hfree hcR hsrcSums x hx
  rw [hrot, hrot, Domino.span_rotate_eq P₂] at this
  exact this

/-- **A mate whose head 1 is free opens the prime of a cell of span `s` at `2 p` at the earliest.** -/
theorem o2_a1_ge {r p w : ℕ} {P₁ P₂ : Profile (r + 1)} {χ : Chart}
    (hχ : χ.IsProperLegal) (hch : χ.IsChartOf P₁.cells)
    (hper : χ.period = p) (hwid : χ.ω.width = w)
    (hP : (jtMatrix (P₁.xi ∘ Fin.succ) (P₁.zeta ∘ Fin.castSucc)).det =
      (jtMatrix (P₂.xi ∘ Fin.succ) (P₂.zeta ∘ Fin.castSucc)).det)
    (hfree : ¬ ∃ a l, LargeComp P₂ p w a l ∧ a ≤ 1 ∧ 1 ≤ a + l)
    {A B : ℕ} (hpc : IsPosComp (profRows P₂, profCols P₂) A B) (hlarge : p ≤ B - A)
    (S : Setting p w (B - A) (compProfile hpc).schur P₁ P₂) : 2 * p ≤ S.O₂.a 1 := by
  obtain ⟨hspF, -, hM2, hp2, hwp⟩ := IsProperLegalOfPitch.span_data ⟨hχ, hper⟩ hch
  rw [hwid] at hwp
  have hp0 : 0 < p := by omega
  obtain ⟨u, hu⟩ := hch
  have hr : 0 < S.O₂.r := S.O₂.r_pos
  obtain ⟨c, hc⟩ := hsw_of_chart (χ := χ) ⟨hχ, hper⟩ hu hP hpc hlarge hwid
  obtain ⟨t, ht1, hst⟩ : ∃ t, 1 ≤ t ∧ B - A = t * p + w := by
    have h1 : (p : ℤ) ≤ ((B - A : ℕ) : ℤ) := by exact_mod_cast hlarge
    have hc1 : 1 ≤ c := by
      by_contra hlt
      have : c ≤ 0 := by omega
      have h2 : (0 : ℤ) ≤ p := by positivity
      have : (w : ℤ) < p := by exact_mod_cast hwp
      nlinarith
    refine ⟨c.toNat, by omega, ?_⟩
    have hct : ((c.toNat : ℕ) : ℤ) = c := Int.toNat_of_nonneg (by omega)
    have : ((B - A : ℕ) : ℤ) = ((c.toNat * p + w : ℕ) : ℤ) := by
      push_cast; rw [hct]; linarith
    exact_mod_cast this
  obtain ⟨j, hj⟩ := S.opens_on_grid S.matchingC (k := 1) (by omega)
  have hcomp := S.O₂.flags.comp 0 hr
  have he : S.O₂.e 0 = S.O₂.a 1 + (B - A) := S.O₂.e_eq 0 hr
  have hlc : LargeComp P₂ p w j t := by
    refine ⟨S.O₂.a 1, S.O₂.e 0, hcomp, by omega, hj, ?_⟩
    rw [he, hj]; rw [hst]; ring
  have h2 := largeComp_opening_ge_two rfl hfree hlc
  rw [hj]; exact Nat.mul_le_mul_right p h2

/-- **`hFreeP` in the cell setting, no height condition on the outer.** -/
theorem hFreeP_of_border_data_all {r kK p w M' : ℕ} {P₁ P₂ : Profile (r + 1)} (K : Profile kK)
    (hS : P₁.schur = P₂.schur) {χ : Chart} (hχ : χ.IsProperLegal) (hch : χ.IsChartOf P₁.cells)
    (hper : χ.period = p) (hwid : χ.ω.width = w) (hM : span χ.D = M' + 1)
    (hsK : Prof.span K = p + w)
    (hini : ∀ j, j < p → wordX P₂.cells j = wordX K.cells j ∧ wordY P₂.cells j = wordY K.cells j)
    (hterm : ∀ c, c < p → wordX P₂.cells (Prof.span P₂ - c) = wordX K.cells (p + w - c) ∧
      wordY P₂.cells (Prof.span P₂ - c) = wordY K.cells (p + w - c))
    (hcells : ∀ A B, IsPosComp (profRows P₂, profCols P₂) A B → p ≤ B - A → B = A + (p + w))
    (hKwin : ∀ g, IsPosComp (profRows P₂, profCols P₂) g (g + (p + w)) →
      (∀ x, 1 ≤ x → x ≤ p + w → (g + x ∈ profCols P₂ ↔ x ∈ profCols K)) ∧
        (∀ x, x < p + w → (g + x ∈ profRows P₂ ↔ x ∈ profRows K))) :
    ((¬ ∃ l, LargeComp P₂ p w 1 l) ∧ ∃ a l, LargeComp P₂ p w a l ∧ a + l = (M' + 1) - 1) →
      ∀ x, rhoRow w (boardW (Prof.span P₂) (Prof.properPaddedInverse P₂) jtSeries) ⬝ᵥ x = 0 →
        Operators.blk (projOp (Prof.span P₂) (Prof.properPaddedInverse P₂) jtSeries) p p
            (w + 1) *ᵥ x =
          Operators.blk (projOp (Prof.span P₂) (Prof.properPaddedInverse P₂) jtSeries)
            (Prof.span P₂ - w) (Prof.span P₂ - w) (w + 1) *ᵥ x := by
  rintro ⟨hn1, a, l, hl, hal⟩
  obtain ⟨hspF, -, hM2, hp2, hwp⟩ := IsProperLegalOfPitch.span_data ⟨hχ, hper⟩ hch
  have hspF' := hspF
  rw [hM, hwid] at hspF'
  have hsp : Prof.span P₁ = (M' + 1) * p + w := (Prof.span_cells (P := P₁)).symm.trans hspF'
  rw [hM] at hM2
  rw [hwid] at hwp
  have hp0 : 0 < p := by omega
  have hM1 : 1 ≤ M' := by omega
  have hch0 := hch
  obtain ⟨u, hu⟩ := hch
  obtain ⟨-, hpc⟩ := largeComp_cell hp0 hcells hl
  have hP := Cell.properDet_eq_of_schur_eq hS (xi_zero_eq_schur hS)
  have hlg : p ≤ a * p + (p + w) - a * p := by omega
  obtain ⟨S, hA, -, hO₁⟩ := setting_of_component_of_chart_src ⟨hχ, hper⟩ hu hwid hS hP hpc hlg
  have hnc : ¬ CoverHead P₂ p w 1 := by
    rintro ⟨a', l', hl', h1, h2⟩
    have := hl'.pos
    exact hn1 ⟨l', by obtain rfl : a' = 1 := by omega
                      exact hl'⟩
  have hfree : ¬ ∃ a l, LargeComp P₂ p w a l ∧ a ≤ 1 ∧ 1 ≤ a + l := fun ⟨a', l', hl', h1, h2⟩ =>
    hnc ⟨a', l', hl', h1, by omega⟩
  have cF2 := (freeHeadCuts_of_cells K hS hχ hch0 hper hwid hM hsK hini hterm hcells hKwin 1
    (by omega) hnc).2
  rw [one_mul] at cF2
  have hD : IsConnectedSkew χ.D := hχ.1
  have hguard : S.O₁.a 1 = S.O₂.a 1 → heightB χ.D 1 = 1 := by
    intro heq
    by_contra hne
    have hpos : 0 < heightB χ.D 1 := (closedWord_wordX_wordY hD).height_pos 1 (by rw [hM]; omega)
    exact guard_of_complete hχ hch0 hper hwid hM (by omega) hP hfree hpc hlg S hA hO₁
      (fun B₁ hB₁ h2 => by
        obtain ⟨e1, e2⟩ := hfn_of_cells K hS hcells hKwin hpc hlg hB₁ (by omega)
        exact ⟨by omega, e2⟩) heq
  have hnext : heightB χ.D (M' - 1) ≠ 1 → Prof.span P₁ - S.O₁.a S.O₁.r ≠ S.O₂.mate.e 0 := by
    intro hne
    have hpos : 0 < heightB χ.D (M' - 1) :=
      (closedWord_wordX_wordY hD).height_pos (M' - 1) (by rw [hM]; omega)
    have hH2 : 2 ≤ heightB χ.D (M' - 1) := by omega
    obtain ⟨A', hA', hA'p⟩ := source_comp_at_last hχ hch0 hper hwid hM hM1 hH2
    obtain ⟨e1, e2⟩ := hfn_of_cells K hS hcells hKwin hpc hlg hA' (by omega)
    obtain ⟨i, hi1, hi2⟩ := last_occ_of_function S hsp (by omega) hO₁ (A' := A') hA' (by omega) e2
    have h2 := o2_a1_ge hχ hch0 hper hwid hP hfree hpc hlg S
    have he : S.O₂.e 0 = S.O₂.a 1 + (a * p + (p + w) - a * p) := S.O₂.e_eq 0 S.O₂.r_pos
    have hlt := hA'.1
    have e0 : S.O₂.mate.e 0 = S.O₂.e 0 := rfl
    have hr : S.O₁.a S.O₁.r = A' := by rw [← hi1]; exact hi2
    have hMp : (M' + 1) * p = M' * p + p := by ring
    rw [hr, e0, he]
    omega
  exact freeFirst_of_border_data_M hS hχ hch0 hper hwid hM hM1 hwp S (by omega) hfree cF2
    (sourceHeadSumsM_of_chart_source hS hχ hch0 hper hwid hM hM1 hwp S (by omega) hguard hnext)

/-- **`hFreeT` in the cell setting, no height condition on the outer**: `hFreeP_of_border_data_all`
for the half-turned data (`rot_hcells`, `rot_hKwin`), read on the board `antiT (properPaddedInverse P₂)`. -/
theorem hFreeT_of_border_data_all {r kK p w M' : ℕ} {P₁ P₂ : Profile (r + 1)} (K : Profile kK)
    (hS : P₁.schur = P₂.schur) {χ : Chart} (hχ : χ.IsProperLegal) (hch : χ.IsChartOf P₁.cells)
    (hper : χ.period = p) (hwid : χ.ω.width = w) (hM : span χ.D = M' + 1)
    (hsK : Prof.span K = p + w)
    (hini : ∀ j, j < p → wordX P₂.cells j = wordX K.cells j ∧ wordY P₂.cells j = wordY K.cells j)
    (hterm : ∀ c, c < p → wordX P₂.cells (Prof.span P₂ - c) = wordX K.cells (p + w - c) ∧
      wordY P₂.cells (Prof.span P₂ - c) = wordY K.cells (p + w - c))
    (hcells : ∀ A B, IsPosComp (profRows P₂, profCols P₂) A B → p ≤ B - A → B = A + (p + w))
    (hKwin : ∀ g, IsPosComp (profRows P₂, profCols P₂) g (g + (p + w)) →
      (∀ x, 1 ≤ x → x ≤ p + w → (g + x ∈ profCols P₂ ↔ x ∈ profCols K)) ∧
        (∀ x, x < p + w → (g + x ∈ profRows P₂ ↔ x ∈ profRows K))) :
    ((∃ l, LargeComp P₂ p w 1 l) ∧ ¬ ∃ a l, LargeComp P₂ p w a l ∧ a + l = (M' + 1) - 1) →
      ∀ x, rhoRow w (boardW (Prof.span P₂) (Prof.properPaddedInverse P₂) jtSeries) ⬝ᵥ x = 0 →
        Operators.blk (projOp (Prof.span P₂) (antiT (Prof.properPaddedInverse P₂)) jtSeries) p p
            (w + 1) *ᵥ x =
          Operators.blk (projOp (Prof.span P₂) (antiT (Prof.properPaddedInverse P₂)) jtSeries)
            (Prof.span P₂ - w) (Prof.span P₂ - w) (w + 1) *ᵥ x := by
  rintro ⟨⟨l, hl⟩, hno⟩
  obtain ⟨hspF, -, hM2, hp2, hwp⟩ := IsProperLegalOfPitch.span_data ⟨hχ, hper⟩ hch
  rw [hM, hwid] at hspF
  have hsp1 : Prof.span P₁ = (M' + 1) * p + w := (Prof.span_cells (P := P₁)).symm.trans hspF
  have hspan : Prof.span P₂ = Prof.span P₁ := by
    have h1 := span_eq_of_cellSchur_eq P₁.isConnectedSkew_cells P₂.isConnectedSkew_cells
      (by rw [cellSchur_cells, cellSchur_cells]; exact hS)
    rw [Prof.span_cells (P := P₁), Prof.span_cells (P := P₂)] at h1
    exact h1.symm
  have hsp : Prof.span P₂ = (M' + 1) * p + w := hspan.trans hsp1
  have hpM : p ≤ (M' + 1) * p := Nat.le_mul_of_pos_left p (by omega)
  have hch' : χ.rotate.IsChartOf P₁.rotate.cells := by
    obtain ⟨t, ht⟩ := SkewRibbonPeriod.Chart.isChartOf_rotate hχ hch
    exact ⟨(((r + 1 : ℕ) : ℤ), P₁.xi 0 + ((r + 1 : ℕ) : ℤ) - 1) + t, by
      rw [Profile.cells_rotate, ht, translate_translate_eq]⟩
  have hspD : span (SkewGluing.rotate χ.D) = M' + 1 := by rw [span_rotate]; exact hM
  have hsKR : Prof.span K.rotate = p + w := (Domino.span_rotate_eq (P := K)).trans hsK
  have hwK : w ≤ Prof.span K := by omega
  have hiniR : ∀ j, j < p → wordX P₂.rotate.cells j = wordX K.rotate.cells j ∧
      wordY P₂.rotate.cells j = wordY K.rotate.cells j := by
    intro j hj
    obtain ⟨h1, h2⟩ := hterm j hj
    have hjP : j ≤ Prof.span P₂ := by omega
    have hjK : j ≤ Prof.span K := by omega
    rw [wordX_rot P₂ hjP, wordX_rot K hjK, wordY_rot P₂ hjP, wordY_rot K hjK, hsK]
    exact ⟨h2, h1⟩
  have htermR : ∀ c, c < p → wordX P₂.rotate.cells (Prof.span P₂.rotate - c) =
      wordX K.rotate.cells (p + w - c) ∧
      wordY P₂.rotate.cells (Prof.span P₂.rotate - c) = wordY K.rotate.cells (p + w - c) := by
    intro c hc
    obtain ⟨h1, h2⟩ := hini c hc
    have hcP : c ≤ Prof.span P₂ := by omega
    have e1 : Prof.span P₂ - (Prof.span P₂ - c) = c := by omega
    have hcK : p + w - c ≤ Prof.span K := by omega
    rw [Domino.span_rotate_eq, wordX_rot P₂ (by omega), wordY_rot P₂ (by omega),
      wordX_rot K hcK, wordY_rot K hcK, e1, hsK, show p + w - (p + w - c) = c by omega]
    exact ⟨h2, h1⟩
  have hSR : P₁.rotate.schur = P₂.rotate.schur := by
    rw [Profile.schur_rotate, Profile.schur_rotate]; exact hS
  have hpat : ((¬ ∃ l, LargeComp P₂.rotate p w 1 l) ∧
      ∃ a l, LargeComp P₂.rotate p w a l ∧ a + l = (M' + 1) - 1) := by
    refine ⟨?_, ?_⟩
    · rintro ⟨l', hl'⟩
      obtain ⟨hle, hL'⟩ := largeComp_rotate hsp hl'
      exact hno ⟨M' + 1 - 1 - l', l', hL', by omega⟩
    · obtain ⟨hle, hL'⟩ := largeComp_rotate_conv hsp hl
      exact ⟨M' + 1 - 1 - l, l, hL', by omega⟩
  have key := hFreeP_of_border_data_all (P₁ := P₁.rotate) (P₂ := P₂.rotate) (χ := χ.rotate)
    (M' := M') K.rotate hSR hχ.rotate hch' hper ((MarkedInner.width_rotate χ.ω).trans hwid) hspD
    hsKR hiniR htermR (rot_hcells P₂ hcells) (rot_hKwin P₂ K hsK hKwin) hpat
  have hrot : ∀ a, Operators.blk (projOp (Prof.span P₂.rotate) (Prof.properPaddedInverse P₂.rotate)
      jtSeries) a a (w + 1) = Operators.blk (projOp (Prof.span P₂)
        (antiT (Prof.properPaddedInverse P₂)) jtSeries) a a (w + 1) := by
    intro a
    have h := Strip.blk_projOp_cast (Domino.span_rotate_eq P₂) (Prof.properPaddedInverse P₂.rotate) a w
    rw [Operators.properPaddedInverse_rotate P₂] at h
    exact h.symm
  have hW2 : boardW (Prof.span P₂.rotate) (Prof.properPaddedInverse P₂.rotate) jtSeries =
      boardW (Prof.span P₂) (Prof.properPaddedInverse P₂) jtSeries := by
    rw [← boardW_cast_eq (Domino.span_rotate_eq P₂) (Prof.properPaddedInverse P₂.rotate),
      Operators.properPaddedInverse_rotate P₂, boardW_antiT_board]
  intro x hx
  rw [← hW2] at hx
  have := key x hx
  rw [hrot, hrot, Domino.span_rotate_eq P₂] at this
  exact this

end SkewRestorationClock.Cell
