/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Cell/FreeStopSettingNW.lean (full module, restored from the slim version for the cell admission closure)
import SkewRestorationClock.Cell.StopStartNW
import SkewRestorationClock.Cell.FreeStopChartStartRef
import SkewRestorationClock.Cell.FreeStopSetting
import SkewRestorationClock.Cell.UniqFirstInputs
import SkewRestorationClock.Cell.FreeStopPaperCovFirst
import SkewRestorationClock.Cell.FreeStopPaperCovNW
import SkewRestorationClock.Cell.FreeStopSettingFirst

/-!
# `lem:free-stop` on a chart source and any Schur mate, with the setting of `sec:cell`

Formalizes `shields-2026-skew-restoration-clock.tex`, «Admitting a mark on a single copy»
(`sec:cell`, `lem:free-stop`).  The setting is that of `lem_two_starts_paper`: a proper legal chart
of a source, a Schur mate, the diagram `K` of `lem:windows` (span `p + w`) whose first and last
`p`-diagonal windows are those of the mate, every large component of the mate a translate of `K`.

* `CoverHead P p w i`: the head `i` lies in a large interval of the flags of `P`; free otherwise.
* `cover_plain_start`, `cover_turn_end`: at the earliest start `k` (no start of a large interval
  below `k` in either read) a covered head `k` of a read is the first head of its interval, so it
  starts a cell: the classification of the heads at the earliest start.
* `mate_cuts_wp`: the cuts of the proper board of the mate at `w + 1` and `p`, both reads, by cut
  transfer from the source.
* `cellStartY_plain_of_setting`, `cellStartY_turn_of_setting`: a cell component of the mate, a
  translate of `K`, starts a cell in the plain read at its first position and in the turned read at
  the reflected position, `K`'s window words giving the four component flags.
* `lem_free_stop_on_chart_source_first`: the conclusion `[z^c] X_1 e_w = 0`, `c = w - d`, from the setting, the free heads
  before the stop, `eq:free-first` and the nonspanning first head in both reads, a greatest
  signature occurring once, and the paired end equality.

The comparison of the first and last words of the source and of the mate, and the identification of their initial blocks (`HiniBlocks`), are not used: the stop and the heads are computed from the paired sums (`stopAt_of_starts_nw`, `hsrc_hm_at_window_nw`, `lem_free_stop_chart_start_ref`) and the initial-triple sum (`initial_triple_sum_all`) stands in for the identification.

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Ribbon SkewRestorationClock.Grid
  SkewRestorationClock.Words SkewRestorationClock.Strip SkewRestorationClock.Domino
  SkewRestorationClock.Windows SkewRestorationClock.Compensation PowerSeries Matrix

/-- **`lem:free-stop`** (`sec:cell`): on a proper legal chart source and any Schur mate in the
setting of `lem:windows` (every large component of the mate a translate of `K`, whose first and last
`p`-diagonal windows are those of the mate), with the earliest start at the head `k ≥ 2`, a greatest
signature occurring once before the stop, `eq:free-first` and the nonspanning first head in both
reads, and the paired end equality, `[z^c] X_1 e_w = 0`, `c = w - d`. -/
theorem lem_free_stop_on_chart_source_nw {r kk p w M k d c : ℕ} {P₁ P₂ : Profile (r + 1)} (K : Profile kk)
    (hS : P₁.schur = P₂.schur) {χ : Chart} (hχ : χ.IsProperLegal) (hch : χ.IsChartOf P₁.cells)
    (hper : χ.period = p) (hwid : χ.ω.width = w) (hM : span χ.D = M)
    (hspan : Prof.span P₂ = Prof.span P₁)
    (hcd : c + d = w) (hc : 1 ≤ c) (hk2 : 2 ≤ k) (hkM : k < M)
    (hsK : Prof.span K = p + w)
    (hini : ∀ j, j < p → wordX P₂.cells j = wordX K.cells j ∧ wordY P₂.cells j = wordY K.cells j)
    (hterm : ∀ c, c < p → wordX P₂.cells (Prof.span P₂ - c) = wordX K.cells (p + w - c) ∧
      wordY P₂.cells (Prof.span P₂ - c) = wordY K.cells (p + w - c))
    (hcells : ∀ A B, IsPosComp (profRows P₂, profCols P₂) A B → p ≤ B - A → B = A + (p + w))
    (hKwin : ∀ g, IsPosComp (profRows P₂, profCols P₂) g (g + (p + w)) →
      (∀ x, 1 ≤ x → x ≤ p + w → (g + x ∈ profCols P₂ ↔ x ∈ profCols K)) ∧
        (∀ x, x < p + w → (g + x ∈ profRows P₂ ↔ x ∈ profRows K)))
    (hfc : FreeHeadCuts (castBoard P₂ hspan) p w M (CoverHead P₂ p w))
    (hearlyP : ∀ a l, LargeComp P₂ p w a l → k ≤ a)
    (hearlyT : ∀ a l, LargeComp P₂ p w a l → k ≤ M - (a + l))
    (hattain : (∃ l, LargeComp P₂ p w k l) ∨ ∃ a l, LargeComp P₂ p w a l ∧ a + l = M - k)
    (hp : ∀ x, rhoRow w (boardW (Prof.span P₁) (castBoard P₂ hspan) jtSeries) ⬝ᵥ x = 0 →
      InKe w (((Operators.blk (projOp (Prof.span P₁) (castBoard P₂ hspan) jtSeries) 0 0 (w + 1) -
          Operators.blk (projOp (Prof.span P₁) (castBoard P₂ hspan) jtSeries) (M * p) (M * p)
            (w + 1)) -
        adj (gram w (boardW (Prof.span P₁) (castBoard P₂ hspan) jtSeries))
          (Operators.blk (projOp (Prof.span P₁) (castBoard P₂ hspan) jtSeries) 0 0 (w + 1) -
            Operators.blk (projOp (Prof.span P₁) (castBoard P₂ hspan) jtSeries) (M * p) (M * p)
              (w + 1))) *ᵥ x))
    (hlo : ∀ j, 1 ≤ j → j < k → LargestOnceAt (Prof.properPaddedInverse P₁)
      (antiT (Prof.properPaddedInverse P₁)) (j * p) w d)
    (hnsP : Operators.blk (projOp (Prof.span P₁) (castBoard P₂ hspan) jtSeries) (1 * p) (1 * p)
        (w + 1) 0 (Fin.last w) = 0)
    (hnsM : Operators.blk (projOp (Prof.span P₁) (antiT (castBoard P₂ hspan)) jtSeries) (1 * p)
        (1 * p) (w + 1) 0 (Fin.last w) = 0)
    (hfreeP : ∀ x, rhoRow w (boardW (Prof.span P₁) (castBoard P₂ hspan) jtSeries) ⬝ᵥ x = 0 →
      Operators.blk (projOp (Prof.span P₁) (castBoard P₂ hspan) jtSeries) (1 * p) (1 * p) (w + 1) *ᵥ
        x = Operators.blk (projOp (Prof.span P₁) (castBoard P₂ hspan) jtSeries) (M * p) (M * p)
          (w + 1) *ᵥ x)
    (hfreeM : ∀ x, rhoRow w (boardW (Prof.span P₁) (castBoard P₂ hspan) jtSeries) ⬝ᵥ x = 0 →
      Operators.blk (projOp (Prof.span P₁) (antiT (castBoard P₂ hspan)) jtSeries) (1 * p) (1 * p)
          (w + 1) *ᵥ x =
        Operators.blk (projOp (Prof.span P₁) (antiT (castBoard P₂ hspan)) jtSeries) (M * p) (M * p)
          (w + 1) *ᵥ x) :
    (devOf (Operators.blk (projOp (Prof.span P₁) (castBoard P₂ hspan) jtSeries) 0 0 (w + 1))
      (Operators.blk (projOp (Prof.span P₁) (castBoard P₂ hspan) jtSeries) (1 * p) (1 * p)
        (w + 1)) *ᵥ mono w w) ⟨c, by omega⟩ = 0 := by
  classical
  obtain ⟨hspF, -, hM2, hp2, hwp⟩ := IsProperLegalOfPitch.span_data ⟨hχ, hper⟩ hch
  rw [hM, hwid] at hspF
  rw [hM] at hM2
  rw [hwid] at hwp
  have hp0 : 0 < p := by omega
  have hsp : Prof.span P₁ = M * p + w := (Prof.span_cells (P := P₁)).symm.trans hspF
  have hsp₂ : Prof.span P₂ = M * p + w := hspan.trans hsp
  have hmsp : 2 * p + w ≤ Prof.span P₂ := by
    have := Nat.mul_le_mul_right p hM2
    omega
  obtain ⟨⟨cw, cwT⟩, ⟨cp, cpT⟩⟩ := mate_cuts_wp (⟨hχ, hper⟩ : IsProperLegalOfPitch χ p) hch hwid P₁ P₂
    0 (SkewGluing.translate_zero).symm hS hspan.symm (by omega)
  -- a cell component starts a cell in each read
  have hcomp : ∀ a l, LargeComp P₂ p w a l → l = 1 ∧
      IsPosComp (profRows P₂, profCols P₂) (a * p) (a * p + (p + w)) :=
    fun a l h => largeComp_cell hp0 hcells h
  have startP : ∀ a, LargeComp P₂ p w a 1 → CellStartY p w (a * p) (castBoard P₂ hspan) := by
    intro a h
    obtain ⟨-, hpc⟩ := hcomp a 1 h
    have hlt : a * p + (p + w) ≤ Prof.span P₂ := by
      obtain ⟨A, B, hc, -, hA, hB⟩ := h
      have := rows_lt_span P₂ (posComp_b hc).1
      have e : (a + 1) * p = a * p + p := by ring
      omega
    obtain ⟨hKc, hKr⟩ := hKwin _ hpc
    obtain ⟨HC, HI, HCT, HIT⟩ := comp_flags_of_setting P₂ K hsK hmsp hwp hini hterm hKc hKr
    exact cellStartY_cast_plain P₂ hspan (cellStartY_of_posComp P₂ (by omega) hlt hpc rfl hwp cw cp
      cpT HC HI HCT HIT)
  have startT : ∀ a, LargeComp P₂ p w a 1 → a + 1 = M - k →
      CellStartY p w (k * p) (antiT (castBoard P₂ hspan)) := by
    intro a h hak
    obtain ⟨-, hpc⟩ := hcomp a 1 h
    have hlt : a * p + (p + w) ≤ Prof.span P₂ := by
      obtain ⟨A, B, hc, -, hA, hB⟩ := h
      have := rows_lt_span P₂ (posComp_b hc).1
      have e : (a + 1) * p = a * p + p := by ring
      omega
    obtain ⟨hKc, hKr⟩ := hKwin _ hpc
    obtain ⟨HC, HI, HCT, HIT⟩ := comp_flags_of_setting P₂ K hsK hmsp hwp hini hterm hKc hKr
    have ht := cellStartY_turn_of_posComp P₂ (by omega) hlt hpc rfl hwp cwT cp cpT HC HI HCT HIT
    have e : Prof.span P₂ - (a * p + (p + w)) = k * p := by
      have : (a + 1) * p = (M - k) * p := by rw [hak]
      have h2 : (M - k) * p = M * p - k * p := Nat.sub_mul _ _ _
      have h3 := Nat.mul_le_mul_right p (show k ≤ M by omega)
      rw [Nat.add_mul, Nat.one_mul] at this
      omega
    rw [e] at ht
    exact cellStartY_cast_turn P₂ hspan ht
  have hreadP : IsCut (castBoard P₂ hspan) (k * p + (w + 1)) ∨
      CellStartY p w (k * p) (castBoard P₂ hspan) := by
    by_cases hcov : CoverHead P₂ p w k
    · obtain ⟨l, hl⟩ := cover_plain_start hearlyP hcov
      obtain ⟨rfl, -⟩ := hcomp k l hl
      exact Or.inr (startP k hl)
    · exact Or.inl (hfc k (by omega) hcov).2
  have hreadT : IsCut (antiT (castBoard P₂ hspan)) (k * p + (w + 1)) ∨
      CellStartY p w (k * p) (antiT (castBoard P₂ hspan)) := by
    by_cases hcov : CoverHead P₂ p w (M - k)
    · obtain ⟨a, l, hl, hal⟩ := cover_turn_end (by omega) hearlyT hcov
      obtain ⟨rfl, -⟩ := hcomp a l hl
      exact Or.inr (startT a hl hal)
    · refine Or.inl (isCut_antiT_of _ ?_)
      have h1 := (hfc (M - k) (by omega) hcov).1
      have h3 := Nat.mul_le_mul_right p (show k ≤ M by omega)
      rw [show Prof.span P₁ + 1 - (k * p + (w + 1)) = (M - k) * p by
        rw [hsp, Nat.sub_mul]; omega]
      exact h1
  have hstart : CellStartY p w (k * p) (castBoard P₂ hspan) ∨
      CellStartY p w (k * p) (antiT (castBoard P₂ hspan)) := by
    rcases hattain with ⟨l, hl⟩ | ⟨a, l, hl, hal⟩
    · obtain ⟨rfl, -⟩ := hcomp k l hl
      exact Or.inl (startP k hl)
    · obtain ⟨rfl, -⟩ := hcomp a l hl
      exact Or.inr (startT a hl hal)
  exact lem_free_stop_paper_cov_nw (b := M * p) hS hχ hch hper hwid hM hspan hfc hcd hc hk2 hp0 hkM
    (free_before_start hearlyP hearlyT) not_cover_zero (not_cover_top hsp₂) hsp (by omega) hp hlo
    hnsP hnsM hfreeP hfreeM hreadP hreadT hstart


end SkewRestorationClock.Cell
