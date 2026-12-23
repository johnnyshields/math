/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Cell/FreeStopSetting.lean (full module, restored from the slim version for the cell admission closure)
import SkewRestorationClock.Cell.FreeStopPaperCov
import SkewRestorationClock.Cell.TwoStartsPaper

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
* `lem_free_stop_on_chart_source`: the conclusion `[z^c] X_1 e_w = 0`, `c = w - d`, from the setting, the free heads
  before the stop, `eq:free-first` and the nonspanning first head in both reads, a greatest
  signature occurring once, and the paired end equality.

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Ribbon SkewRestorationClock.Grid
  SkewRestorationClock.Words SkewRestorationClock.Strip SkewRestorationClock.Domino
  SkewRestorationClock.Windows SkewRestorationClock.Compensation PowerSeries Matrix

/-- **The head `i` lies in a large interval of the flags of `P`.** -/
def CoverHead {n : ℕ} (P : Profile n) (p w i : ℕ) : Prop :=
  ∃ a l, LargeComp P p w a l ∧ a ≤ i ∧ i ≤ a + l

/-- **A covered head `k` of the plain read, with no start below `k`, starts its interval.** -/
theorem cover_plain_start {n : ℕ} {P : Profile n} {p w k : ℕ}
    (hearly : ∀ a l, LargeComp P p w a l → k ≤ a) (h : CoverHead P p w k) :
    ∃ l, LargeComp P p w k l := by
  obtain ⟨a, l, hc, h1, h2⟩ := h
  have := hearly a l hc
  exact ⟨l, by have : a = k := by omega
               subst this; exact hc⟩

/-- **A covered head `M - k` of the plain read, with no turned start below `k`, ends its interval:
the turned read starts it at `k`.** -/
theorem cover_turn_end {n : ℕ} {P : Profile n} {p w M k : ℕ} (hk1 : 1 ≤ k)
    (hearly : ∀ a l, LargeComp P p w a l → k ≤ M - (a + l)) (h : CoverHead P p w (M - k)) :
    ∃ a l, LargeComp P p w a l ∧ a + l = M - k := by
  obtain ⟨a, l, hc, h1, h2⟩ := h
  have := hearly a l hc
  exact ⟨a, l, hc, by omega⟩

/-- **The heads before the earliest start are free in both reads.** -/
theorem free_before_start {n : ℕ} {P : Profile n} {p w M k : ℕ}
    (hearlyP : ∀ a l, LargeComp P p w a l → k ≤ a)
    (hearlyT : ∀ a l, LargeComp P p w a l → k ≤ M - (a + l)) :
    ∀ i, 1 ≤ i → i < k → ¬ CoverHead P p w i ∧ ¬ CoverHead P p w (M - i) := by
  intro i h1 h2
  refine ⟨fun ⟨a, l, hc, ha, hb⟩ => ?_, fun ⟨a, l, hc, ha, hb⟩ => ?_⟩
  · have := hearlyP a l hc; omega
  · have := hearlyT a l hc; omega

/-- **The heads `0` and `M` are free.** -/
theorem not_cover_zero {n : ℕ} {P : Profile n} {p w : ℕ} : ¬ CoverHead P p w 0 := by
  rintro ⟨a, l, hc, h1, -⟩
  have := hc.pos
  omega

theorem not_cover_top {n : ℕ} {P : Profile n} {p w M : ℕ} (hsp : Prof.span P = M * p + w) :
    ¬ CoverHead P p w M := by
  rintro ⟨a, l, ⟨A, B, hc, -, hA, hB⟩, h1, h2⟩
  have hBs : B < Prof.span P := rows_lt_span P (posComp_b hc).1
  have : M * p ≤ (a + l) * p := Nat.mul_le_mul_right p h2
  omega

/-- **The cuts of the proper board of the mate at `w + 1` and at `p`, in both reads.** -/
theorem mate_cuts_wp {F : Diagram} {χ : Chart} {p w : ℕ} {r r' : ℕ}
    (hχp : IsProperLegalOfPitch χ p) (hF : χ.IsChartOf F) (hwid : χ.ω.width = w)
    (PF : Profile (r + 1)) (PH : Profile (r' + 1)) (v : ℤ × ℤ) (hFeq : F = translate v PF.cells)
    (hS : PF.schur = PH.schur) (hm : Prof.span PF = Prof.span PH) (hw0 : 0 < Prof.span PH) :
    (IsCut (Prof.properPaddedInverse PH) (w + 1) ∧
        IsCut (antiT (Prof.properPaddedInverse PH)) (w + 1)) ∧
      (IsCut (Prof.properPaddedInverse PH) p ∧ IsCut (antiT (Prof.properPaddedInverse PH)) p) := by
  obtain ⟨CF, IF, hF', h0F, hlF⟩ := isPaddedInverse_cast PF (Prof.span PH) hm
  have hHm := Prof.isPaddedInverse_properPaddedInverse PH
  have hχv : coeff (Prof.span PH) (valueV (Prof.span PH) (hm ▸ Prof.properPaddedInverse PF)
      jtSeries) = coeff (Prof.span PH) (valueV (Prof.span PH) (Prof.properPaddedInverse PH)
      jtSeries) := chi_eq_of_schur_eq PF PH hm rfl hS hw0
  obtain ⟨⟨sw, swT⟩, ⟨sp, spT⟩⟩ := chart_source_cuts_wp hχp hF PF v hFeq
  rw [hwid] at sw swT
  have tr : ∀ d, IsCut (Prof.properPaddedInverse PF) d →
      IsCut (antiT (Prof.properPaddedInverse PF)) d →
      IsCut (Prof.properPaddedInverse PH) d ∧ IsCut (antiT (Prof.properPaddedInverse PH)) d :=
    fun d a b => Ribbon.isCut_transfer hF' hHm h0F (Prof.properPadded_zero_notMem PH) hlF
      (Prof.properPadded_last_notMem PH) hχv (n17_cast_cut PF hm a) (n17_cast_cutT PF hm b)
  exact ⟨tr (w + 1) sw swT, tr p sp spT⟩

/-- **The flags of `K` at a cell component.**  The setting of `lem:windows`: the first and last
`p`-diagonal windows of the mate are those of `K` (`hini`, `hterm`), the component is a translate of
`K` (`hKc`, `hKr`). -/
theorem comp_flags_of_setting {n kk : ℕ} (P : Profile n) (K : Profile kk) {p w g : ℕ}
    (hsK : Prof.span K = p + w) (hmsp : 2 * p + w ≤ Prof.span P) (hwp : w < p)
    (hini : ∀ j, j < p → wordX P.cells j = wordX K.cells j ∧ wordY P.cells j = wordY K.cells j)
    (hterm : ∀ c, c < p → wordX P.cells (Prof.span P - c) = wordX K.cells (p + w - c) ∧
      wordY P.cells (Prof.span P - c) = wordY K.cells (p + w - c))
    (hKc : ∀ x, 1 ≤ x → x ≤ p + w → (g + x ∈ profCols P ↔ x ∈ profCols K))
    (hKr : ∀ x, x < p + w → (g + x ∈ profRows P ↔ x ∈ profRows K)) :
    (∀ c, 1 ≤ c → c < p → (c ∈ profCols P ↔ g + c ∈ profCols P)) ∧
    (∀ c, c < p → (c ∈ profRows P ↔ g + c ∈ profRows P)) ∧
    (∀ c, 1 ≤ c → c < p → (Prof.span P - c ∈ profRows P ↔ g + (p + w) - c ∈ profRows P)) ∧
    (∀ c, c < p → (Prof.span P - c ∈ profCols P ↔ g + (p + w) - c ∈ profCols P)) := by
  obtain ⟨hwinC, hwinR, hendR, hendC⟩ := window_flags_of_words P K hsK hmsp hini hterm
  exact comp_window_flags P K hwinC hwinR hendR hendC hwp hKc hKr

theorem cellStartY_cast_plain {n : ℕ} (P : Profile n) {m' : ℕ} (hm : Prof.span P = m') {p w a : ℕ}
    (h : CellStartY p w a (Prof.properPaddedInverse P)) : CellStartY p w a (castBoard P hm) := by
  subst hm; exact h

theorem cellStartY_cast_turn {n : ℕ} (P : Profile n) {m' : ℕ} (hm : Prof.span P = m') {p w a : ℕ}
    (h : CellStartY p w a (antiT (Prof.properPaddedInverse P))) :
    CellStartY p w a (antiT (castBoard P hm)) := by
  subst hm; exact h

/-- **A large component is a cell.** -/
theorem largeComp_cell {n : ℕ} {P : Profile n} {p w a l : ℕ} (hp : 0 < p)
    (hcells : ∀ A B, IsPosComp (profRows P, profCols P) A B → p ≤ B - A → B = A + (p + w))
    (h : LargeComp P p w a l) : l = 1 ∧ IsPosComp (profRows P, profCols P) (a * p) (a * p + (p + w)) := by
  obtain ⟨A, B, hc, hl, hA, hB⟩ := h
  have hB' := hcells A B hc hl
  have e : (a + l) * p = a * p + p := by omega
  have e1 : l * p = 1 * p := by rw [Nat.add_mul] at e; omega
  refine ⟨Nat.eq_of_mul_eq_mul_right hp e1, ?_⟩
  rw [← hA, ← hB']; exact hc

/-- **`lem:free-stop`** (`sec:cell`): on a proper legal chart source and any Schur mate in the
setting of `lem:windows` (every large component of the mate a translate of `K`, whose first and last
`p`-diagonal windows are those of the mate), with the earliest start at the head `k ≥ 2`, a greatest
signature occurring once before the stop, `eq:free-first` and the nonspanning first head in both
reads, and the paired end equality, `[z^c] X_1 e_w = 0`, `c = w - d`. -/
theorem lem_free_stop_on_chart_source {r kk p w M k d c : ℕ} {P₁ P₂ : Profile (r + 1)} (K : Profile kk)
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
    (hwF : ∀ j, j ≤ w → wordX P₁.cells j = wordX P₂.cells j ∧ wordY P₁.cells j = wordY P₂.cells j)
    (hwL : ∀ j, j ≤ w → wordX P₁.cells (Prof.span P₁ - j) = wordX P₂.cells (Prof.span P₂ - j) ∧
      wordY P₁.cells (Prof.span P₁ - j) = wordY P₂.cells (Prof.span P₂ - j))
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
  exact lem_free_stop_paper_cov (b := M * p) hS hχ hch hper hwid hM hspan hfc hcd hc hk2 hp0 hkM
    (free_before_start hearlyP hearlyT) not_cover_zero (not_cover_top hsp₂) hsp (by omega) hp hlo
    hwF hwL hnsP hnsM hfreeP hfreeM hreadP hreadT hstart

end SkewRestorationClock.Cell
