/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Cell/CrossFree.lean (full module, restored from the slim version for the cell admission closure)
import SkewRestorationClock.Cell.CrossCell
import SkewRestorationClock.Cell.FreeStopSetting
import SkewRestorationClock.Grid.FreeCutsCalibrated
import SkewRestorationClock.Probes.MixedCut

/-!
# Free heads have their two cuts: a chart source, any Schur mate, every large component a cell

Formalizes `shields-2026-skew-restoration-clock.tex`, «The whole cell and the first internal head»
(`lem:cell-blocks`: "Free heads have their two actual cuts"; proof: "The bounded crossing assertion
of `lem:paired` with `d = p` gives the free cuts") and «The two readings of the Jacobi--Trudi
determinant» (`lem:paired`).

The argument is that of the paper at the boundary `i p` of a free head `i`: the paired sum of the
two mate readings equals that of the source (`paired_sum_vanishes`), which vanishes at the crossing
entries of reach below `p` because a nongrid row of the source has no entry beyond its band
(`sourceCrossZero_headStart`); the entries of a large component of the mate at such boundaries
vanish (`cellCross_plain`, `cellCross_turn`); a nonzero crossing entry of reach at least `p` lies in
a large component, which is grid aligned (`largeOnGrid_of_chart`) and so covers the head.  The end
`i p + w + 1` of the head is the start `(M - i) p` of the turned board, so only boundaries at a head
start occur and the grid row of a cell, whose entries at the head end are not covered by the row
bounds, never enters.

* `isCut_end_of_forward_zero`: the end cut of a head from the vanishing of the forward crossing
  entries at the mirror head.
* `freeHeadCuts_of_cells`: `FreeHeadCuts` of the proper board of the mate over the heads outside the
  large intervals, from the setting of `lem:windows` (every large component a translate of `K`).
* `noSmallCrossing_of_cells`: the same as `NoSmallCrossing`.

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Ribbon SkewRestorationClock.Grid
  SkewRestorationClock.Words SkewRestorationClock.Strip SkewRestorationClock.Domino
  SkewRestorationClock.Windows SkewRestorationClock.Probes PowerSeries Matrix

/-- **The end cut of a head from the forward crossing zeros at the mirror head.**  `i + j = M`; the
turned board has the start cut at `j p` when no turned interval strictly covers `j` (`hsmallT`), the
forward crossing entries of reach below `p` at `j p` vanish (`hzero`) and the source has none. -/
theorem isCut_end_of_forward_zero {m : ℕ}
    {LF LH : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
    {CF IF CH IH : Finset (Fin (m + 1))}
    (hF : IsPaddedInverse (mulMat m jtSeries) LF CF IF)
    (hH : IsPaddedInverse (mulMat m jtSeries) LH CH IH)
    (h0F : 0 ∉ CF) (h0H : 0 ∉ CH) (hlastF : Fin.last m ∉ IF) (hlastH : Fin.last m ∉ IH)
    (hχ : coeff m (valueV m LF jtSeries) = coeff m (valueV m LH jtSeries))
    {p w M i j : ℕ} (hm : m = M * p + w) (hij : i + j = M)
    (hsmallT : ∀ a b : Fin (m + 1), (a : ℕ) < j * p → j * p ≤ (b : ℕ) →
      projOp m (antiT LH) jtSeries a b ≠ 0 → (b : ℕ) - (a : ℕ) < p)
    (hzero : ∀ a b : Fin (m + 1), (a : ℕ) < j * p → j * p ≤ (b : ℕ) → (b : ℕ) - (a : ℕ) < p →
      projOp m LH jtSeries a b = 0)
    (hsrc : SourceCrossZero (projOp m LF jtSeries) (projOp m (antiT LF) jtSeries) (j * p) p) :
    IsCut LH (i * p + (w + 1)) := by
  obtain ⟨hF', h0F', hlastF'⟩ := board_antiT hF h0F hlastF
  obtain ⟨hH', h0H', hlastH'⟩ := board_antiT hH h0H hlastH
  have hχ' : coeff m (valueV m (antiT LF) jtSeries) = coeff m (valueV m (antiT LH) jtSeries) := by
    rw [chi_antiT, chi_antiT]; exact hχ
  have hcut : IsCut (antiT LH) (j * p) := by
    refine isCut_start_of_turned_zero hF' hH' h0F' h0H' hlastF' hlastH' hχ' (j * p) p hsmallT ?_ ?_
    · intro a b ha hb hr
      rw [antiT_antiT]
      exact hzero a b ha hb hr
    · intro a b ha hb hr
      rw [antiT_antiT]
      exact ⟨(hsrc a b ha hb hr).2, (hsrc a b ha hb hr).1⟩
  have hd : i * p + (w + 1) ≤ m + 1 := by
    have : i * p ≤ M * p := Nat.mul_le_mul_right p (by omega)
    omega
  have e : m + 1 - (i * p + (w + 1)) = j * p := by
    have : (i + j) * p = i * p + j * p := by ring
    rw [hij] at this
    omega
  have := Ribbon.isCut_antiT_of (antiT LH) hd (by rw [e]; exact hcut)
  rwa [antiT_antiT] at this

/-- **Free heads have both cuts**, for a chart source, any Schur mate, and the setting of
`lem:windows` in which every large component of the mate is a translate of `K` (a cell).  The
heads outside the large intervals of the proper flags of the mate are cut at `i p` and
`i p + w + 1`. -/
theorem freeHeadCuts_of_cells {r kk p w M : ℕ} {P₁ P₂ : Profile (r + 1)} (K : Profile kk)
    (hS : P₁.schur = P₂.schur) {χ : Chart} (hχ : χ.IsProperLegal) (hch : χ.IsChartOf P₁.cells)
    (hper : χ.period = p) (hwid : χ.ω.width = w) (hM : span χ.D = M)
    (hsK : Prof.span K = p + w)
    (hini : ∀ j, j < p → wordX P₂.cells j = wordX K.cells j ∧ wordY P₂.cells j = wordY K.cells j)
    (hterm : ∀ c, c < p → wordX P₂.cells (Prof.span P₂ - c) = wordX K.cells (p + w - c) ∧
      wordY P₂.cells (Prof.span P₂ - c) = wordY K.cells (p + w - c))
    (hcells : ∀ A B, IsPosComp (profRows P₂, profCols P₂) A B → p ≤ B - A → B = A + (p + w))
    (hKwin : ∀ g, IsPosComp (profRows P₂, profCols P₂) g (g + (p + w)) →
      (∀ x, 1 ≤ x → x ≤ p + w → (g + x ∈ profCols P₂ ↔ x ∈ profCols K)) ∧
        (∀ x, x < p + w → (g + x ∈ profRows P₂ ↔ x ∈ profRows K))) :
    FreeHeadCuts (Prof.properPaddedInverse P₂) p w M (CoverHead P₂ p w) := by
  classical
  obtain ⟨hspF, -, hM2, hp2, hwp⟩ := IsProperLegalOfPitch.span_data ⟨hχ, hper⟩ hch
  rw [hM, hwid] at hspF
  rw [hM] at hM2
  rw [hwid] at hwp
  have hp0 : 0 < p := by omega
  have hspP₁ : Prof.span P₁ = M * p + w := (Prof.span_cells (P := P₁)).symm.trans hspF
  have hspan : Prof.span P₂ = Prof.span P₁ := span_eq_of_schur_eq' P₂ P₁ hS.symm
  have hspP₂ : Prof.span P₂ = M * p + w := hspan.trans hspP₁
  have hm0 : 0 < Prof.span P₂ := by
    have : 1 * p ≤ M * p := Nat.mul_le_mul_right p (by omega)
    omega
  have hmsp : 2 * p + w ≤ Prof.span P₂ := by
    have := Nat.mul_le_mul_right p hM2
    omega
  -- grid alignment of the large components
  have hgrid : LargeOnGrid P₂ p w := by
    obtain ⟨u, hu⟩ := hch
    have hxi : P₁.xi 0 = P₂.xi 0 := by
      have h1 := span_eq_of_cellSchur_eq P₁.isConnectedSkew_cells P₂.isConnectedSkew_cells
        (by rw [cellSchur_cells, cellSchur_cells]; exact hS)
      rw [Prof.span_cells (P := P₁), Prof.span_cells (P := P₂)] at h1
      have a1 := P₁.xi_pos 0
      have a2 := P₂.xi_pos 0
      have : (P₁.xi 0).toNat = (P₂.xi 0).toNat := h1
      omega
    have hP := Cell.properDet_eq_of_schur_eq hS hxi
    exact largeOnGrid_of_chart ⟨hχ, hper⟩ hu hwid hS hP
  -- the source and the mate
  obtain ⟨LF, CF, IF, hF, h0F, hlastF, hχ', hsrc⟩ :=
    source_start_facts hS hχ hch hper hwid hM (Prof.span P₂) (hspP₁.trans hspP₂.symm) rfl hm0
  obtain ⟨⟨eH, heH⟩, ⟨eH', heH'⟩⟩ := exists_sorted_pairings P₂
  have hH := Prof.isPaddedInverse_properPaddedInverse (P := P₂)
  have h0H := Prof.properPadded_zero_notMem P₂
  have hlastH := Prof.properPadded_last_notMem P₂
  have hlayP : LargeExtremes (projOp (Prof.span P₂) (Prof.properPaddedInverse P₂) jtSeries)
      (LargeComp P₂ p w) p w := by
    intro a₀ b₀ hne hreach
    have hab : (a₀ : ℕ) < b₀ := by omega
    obtain ⟨A, B, hAB, h1, h2⟩ := posComp_of_projOp_ne_zero P₂ a₀ b₀ hab hne
    obtain ⟨a, l, rfl, rfl⟩ := hgrid A B hAB (by omega)
    exact ⟨a, l, ⟨a * p, (a + l) * p + w, hAB, by omega, rfl, rfl⟩, h1, h2⟩
  have hlayM : LargeExtremes
      (projOp (Prof.span P₂) (antiT (Prof.properPaddedInverse P₂)) jtSeries)
      (compLarge P₂.rotate p w) p w :=
    largeExtremes_projOp_antiT_of_onGrid P₂ hp0 hspP₂ hgrid
  -- the cuts and flags of the setting
  obtain ⟨⟨cw, cwT⟩, ⟨cp, cpT⟩⟩ := mate_cuts_wp (⟨hχ, hper⟩ : IsProperLegalOfPitch χ p) hch hwid P₁
    P₂ 0 (SkewGluing.translate_zero).symm hS hspan.symm hm0
  have hcomp : ∀ a l, LargeComp P₂ p w a l → l = 1 ∧
      IsPosComp (profRows P₂, profCols P₂) (a * p) (a * p + (p + w)) :=
    fun a l h => largeComp_cell hp0 hcells h
  have hlt : ∀ a, LargeComp P₂ p w a 1 → a * p + (p + w) ≤ Prof.span P₂ := by
    intro a h
    obtain ⟨A, B, hc, -, hA, hB⟩ := h
    have := rows_lt_span P₂ (posComp_b hc).1
    have e : (a + 1) * p = a * p + p := by ring
    omega
  -- the crossing zeros of a cell, in the plain and in the turned read
  have cellP : ∀ a, LargeComp P₂ p w a 1 → ∀ q, (q = a * p ∨ q = a * p + p) →
      ∀ x y : Fin (Prof.span P₂ + 1), (x : ℕ) < q → q ≤ (y : ℕ) → (y : ℕ) - (x : ℕ) < p →
        projOp (Prof.span P₂) (Prof.properPaddedInverse P₂) jtSeries x y = 0 := by
    intro a h q hq x y hx hy hr
    obtain ⟨-, hpc⟩ := hcomp a 1 h
    have hlta := hlt a h
    obtain ⟨hKc, hKr⟩ := hKwin _ hpc
    obtain ⟨HC, HI, HCT, HIT⟩ := comp_flags_of_setting P₂ K hsK hmsp hwp hini hterm hKc hKr
    exact cellCross_plain P₂ (by omega) hlta hpc rfl hwp cw cp cpT HC HI HCT HIT hq x y hx hy hr
  have cellT : ∀ a, LargeComp P₂ p w a 1 → ∀ q,
      (q = Prof.span P₂ - (a * p + (p + w)) ∨ q = Prof.span P₂ - (a * p + (p + w)) + p) →
      ∀ x y : Fin (Prof.span P₂ + 1), (x : ℕ) < q → q ≤ (y : ℕ) → (y : ℕ) - (x : ℕ) < p →
        projOp (Prof.span P₂) (antiT (Prof.properPaddedInverse P₂)) jtSeries x y = 0 := by
    intro a h q hq x y hx hy hr
    obtain ⟨-, hpc⟩ := hcomp a 1 h
    have hlta := hlt a h
    obtain ⟨hKc, hKr⟩ := hKwin _ hpc
    obtain ⟨HC, HI, HCT, HIT⟩ := comp_flags_of_setting P₂ K hsK hmsp hwp hini hterm hKc hKr
    exact cellCross_turn P₂ (by omega) hlta hpc rfl hwp cwT cp cpT HC HI HCT HIT hq x y hx hy hr
  intro i hi hnc
  have hn₁ : ¬ ∃ a l, LargeComp P₂ p w a l ∧ a < i ∧ i ≤ a + l :=
    fun ⟨a1, l1, hl1, h1, h2⟩ => hnc ⟨a1, l1, hl1, by omega, h2⟩
  have hsmall₁ := hsmall_start_strict hp0 hwp hlayP hn₁
  -- the reflected head
  have hturnj : ¬ ∃ a1 l1, compLarge P₂.rotate p w a1 l1 ∧ a1 < M - i ∧ M - i ≤ a1 + l1 := by
    rintro ⟨a1, l1, hc1, h1, h2⟩
    have hlc : LargeComp P₂.rotate p w a1 l1 := by
      refine ⟨a1 * p, (a1 + l1) * p + w, hc1, ?_, rfl, rfl⟩
      have : p ≤ l1 * p := Nat.le_mul_of_pos_left p (by omega)
      have e : (a1 + l1) * p = a1 * p + l1 * p := Nat.add_mul _ _ _
      omega
    obtain ⟨hle, hlf⟩ := largeComp_rotate hspP₂ hlc
    exact hnc ⟨M - a1 - l1, l1, hlf, by omega, by omega⟩
  refine ⟨?_, ?_⟩
  · -- the start cut
    by_cases hturn : ∃ a' l, LargeComp P₂.rotate p w a' l ∧ a' < i ∧ i ≤ a' + l
    · obtain ⟨a', l, hl, h1, h2⟩ := hturn
      obtain ⟨hle, hlf⟩ := largeComp_rotate hspP₂ hl
      obtain ⟨rfl, -⟩ := hcomp _ _ hlf
      obtain ⟨k, hk⟩ : ∃ k, M = a' + 1 + k := ⟨M - a' - 1, by omega⟩
      have hMk : M - a' - 1 = k := by omega
      rw [hMk] at hlf
      have hMp : M * p = a' * p + p + k * p := by rw [hk]; ring
      have hip : i * p = a' * p + p := by
        have : i = a' + 1 := by omega
        rw [this]; ring
      refine isCut_start_of_turned_zero hF hH h0F h0H hlastF hlastH hχ' (i * p) p hsmall₁ ?_
        (hsrc i hi)
      intro x y hx hy hr
      exact cellT k hlf (i * p) (Or.inr (by omega)) x y hx hy hr
    · exact start_cut_of_chart hS hχ hch hper hwid hM hgrid hi hn₁ hturn
  · -- the end cut
    by_cases hcovj : ∃ a0 l, LargeComp P₂ p w a0 l ∧ a0 < M - i ∧ M - i ≤ a0 + l
    · obtain ⟨a0, l, hl, h1, h2⟩ := hcovj
      obtain ⟨rfl, -⟩ := hcomp _ _ hl
      refine isCut_end_of_forward_zero hF hH h0F h0H hlastF hlastH hχ' hspP₂ (i := i)
        (j := M - i) (by omega) (hsmall_start_strict hp0 hwp hlayM hturnj) ?_
        (hsrc (M - i) (by omega))
      intro x y hx hy hr
      have hj : (M - i) * p = a0 * p + p := by
        have : M - i = a0 + 1 := by omega
        rw [this]; ring
      exact cellP a0 hl ((M - i) * p) (Or.inr hj) x y hx hy hr
    · exact isCut_end_of_layouts hF hH h0F h0H hlastF hlastH hχ' eH eH' heH' hp0 hwp
        (LargeComp P₂ p w) (compLarge P₂.rotate p w) hlayP hlayM hspP₂ (i := i) (j := M - i)
        (by omega) hturnj (fun h => hcovj h) (hsrc (M - i) (by omega))

/-- **`NoSmallCrossing` of the mate in the setting of `lem:windows`**: no positive component of
span below `p` contains a grid position `i p` or `i p + w + 1` in `(A, B]`. -/
theorem noSmallCrossing_of_cells {r kk p w M : ℕ} {P₁ P₂ : Profile (r + 1)} (K : Profile kk)
    (hS : P₁.schur = P₂.schur) {χ : Chart} (hχ : χ.IsProperLegal) (hch : χ.IsChartOf P₁.cells)
    (hper : χ.period = p) (hwid : χ.ω.width = w) (hM : span χ.D = M)
    (hsK : Prof.span K = p + w)
    (hini : ∀ j, j < p → wordX P₂.cells j = wordX K.cells j ∧ wordY P₂.cells j = wordY K.cells j)
    (hterm : ∀ c, c < p → wordX P₂.cells (Prof.span P₂ - c) = wordX K.cells (p + w - c) ∧
      wordY P₂.cells (Prof.span P₂ - c) = wordY K.cells (p + w - c))
    (hcells : ∀ A B, IsPosComp (profRows P₂, profCols P₂) A B → p ≤ B - A → B = A + (p + w))
    (hKwin : ∀ g, IsPosComp (profRows P₂, profCols P₂) g (g + (p + w)) →
      (∀ x, 1 ≤ x → x ≤ p + w → (g + x ∈ profCols P₂ ↔ x ∈ profCols K)) ∧
        (∀ x, x < p + w → (g + x ∈ profRows P₂ ↔ x ∈ profRows K))) :
    NoSmallCrossing P₂ p w := by
  obtain ⟨hspF, -, hM2, hp2, hwp⟩ := IsProperLegalOfPitch.span_data ⟨hχ, hper⟩ hch
  rw [hM, hwid] at hspF
  rw [hwid] at hwp
  have hspP₁ : Prof.span P₁ = M * p + w := (Prof.span_cells (P := P₁)).symm.trans hspF
  have hspP₂ : Prof.span P₂ = M * p + w :=
    (span_eq_of_schur_eq' P₂ P₁ hS.symm).trans hspP₁
  exact noSmallCrossing_of_freeHeadCuts hwp hspP₂
    (freeHeadCuts_of_cells K hS hχ hch hper hwid hM hsK hini hterm hcells hKwin)

end SkewRestorationClock.Cell
