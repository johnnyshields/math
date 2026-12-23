/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Cell/AdmissionStarts.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Cell.AdmissionCases
import SkewRestorationClock.Windows.BordersWinSettingRotate
import SkewRestorationClock.Cell.Pair20MateGram

/-!
# `prop:admission`: the case split by the number of cell-starting first heads

Formalizes `shields-2026-skew-restoration-clock.tex`, «Admitting a mark on a single copy»
(`prop:admission`, l. 705-707: "When all large components are cell components, their common inner
`K` admits a legal mark of pitch `p`") and the paragraph of `lem:cell-blocks` (l. 625-627): "If
precisely one first head starts a cell, its positive rows are initial by `eq:cell-blocks`. [...]
`lem:two-starts`: If both first heads start cells, `π Δ_+|_{R_0} = 0`"; the proof of
`prop:admission` (l. 709): "By the one-start argument and `lem:two-starts`, only the two free first
heads remain."

*A first head starts a cell in the read `σ`* (`StartsCell`): the flags of the mate in that read
(rows and columns of the proper selection of the profile, of its half-turn for the turned read) have
a positive component `[p, 2 p + w]` (opening on the grid at the first internal window `p`, span
`p + w`).

* `posComp_start_pos`: a positive component of the flags of a board without the column `0` opens at
  a position `≥ 1`.
* `large_covering_head_one`: a large component (opening on the grid, span `l p + w`, `1 ≤ l`) that
  covers the first head opens at the first head; so a first head that does not start a cell is free,
  and under "all large components are cell components" (`l = 1`) `StartsCell` is the
  statement "the first head is covered".
* `admission_of_start_cases`: `admission_of_cases` with `hcases` replaced by the case analysis.  The
  three sub-inputs are the conclusions of the paper's analysis of each case: precisely one start
  (`OneStartCase`), two starts (`TwoStartsCase`), no start (`TerminalInInitial`, the first-head
  argument).

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Windows
  SkewRestorationClock.Ribbon SkewRestorationClock.Words

/-- A positive component of the flags of a board without the column `0` opens at a position `≥ 1`. -/
theorem posComp_start_pos {F : Flags} {a b : ℕ} (h : IsPosComp F a b) (h0 : 0 ∉ F.2) : 1 ≤ a := by
  by_contra hlt
  have ha : a = 0 := by omega
  subst ha
  obtain ⟨hab, -, hpos, -⟩ := h
  have h1 := hpos 0 le_rfl hab
  rw [hAt_succ] at h1
  simp [hAt, step, h0] at h1
  split_ifs at h1 <;> omega

/-- **A large component covering the first head opens at the first head.**  A positive component of
the flags `[a' p, (a' + l) p + w]` with `1 ≤ l` and `a' ≤ 1 ≤ a' + l` has `a' = 1`. -/
theorem large_covering_head_one {F : Flags} {p w a' l b : ℕ} (h0 : 0 ∉ F.2)
    (h : IsPosComp F (a' * p) b) (hl : 1 ≤ l) (_hb : b = (a' + l) * p + w) (ha' : a' ≤ 1) :
    a' = 1 := by
  have h1 := posComp_start_pos h h0
  rcases Nat.eq_zero_or_pos a' with rfl | hpos
  · simp at h1
  · omega

/-- **The first internal head starts a cell in the read `σ`.** -/
def StartsCell {n : ℕ} (P : Profile n) (p w : ℕ) (σ : ℤˣ) : Prop :=
  if σ = 1 then IsPosComp (profRows P, profCols P) p (2 * p + w)
  else IsPosComp (profRows P.rotate, profCols P.rotate) p (2 * p + w)

/-- **`prop:admission`, assembled by the number of cell-starting first heads.**  The case hypothesis
of `admission_of_cases` is replaced by the three implications from the start status of the two first
heads of the mate `P`. -/
theorem admission_of_start_cases {n r : ℕ} (P : Profile n) (Q : Profile (r + 1)) {p w : ℕ}
    (hp : 2 ≤ p) (hw : w < p) (hconn : IsConnectedSkew Q.cells) (hspan : Prof.span Q = p + w)
    (hHw : heightB Q.cells w = 1) (hHp : heightB Q.cells (p - 1) = 1)
    (E : EndHeads LambdaField w (boardW (Prof.span Q) (Prof.properPaddedInverse Q) jtSeries))
    (hA : E.A 1 = headA (Prof.span Q) w (Prof.properPaddedInverse Q) jtSeries)
    (hT : E.T 1 = headT (Prof.span Q) w p (Prof.properPaddedInverse Q) jtSeries)
    (hone : ∀ σ : ℤˣ, StartsCell P p w σ → ¬ StartsCell P p w (-σ) → OneStartCase E)
    (htwo : StartsCell P p w 1 → StartsCell P p w (-1) → TwoStartsCase E)
    (hnone : ¬ StartsCell P p w 1 → ¬ StartsCell P p w (-1) → TerminalInInitial p w Q.cells) :
    AdmitsLegalMark p w Q.cells := by
  refine admission_of_cases Q hp hw hconn hspan hHw hHp E hA hT ?_
  by_cases h1 : StartsCell P p w 1 <;> by_cases h2 : StartsCell P p w (-1)
  · exact Or.inr (Or.inl (htwo h1 h2))
  · exact Or.inl (hone 1 h1 (by simpa using h2))
  · exact Or.inl (hone (-1) h2 (by simpa using h1))
  · exact Or.inr (Or.inr (hnone h1 h2))

/-- **The start status at the mate of the `N = 20` pair** (`p = 3`, `w = 2`): the plain read has its
first cell at `[6, 11]`, so the first head is free; the turned read has `[3, 8]` (the half-turn of
`[12, 17]`): one start. -/
theorem pairMate_start_status :
    ¬ StartsCell pairMate 3 2 1 ∧ StartsCell pairMate 3 2 (-1) := by
  have hsp : Prof.span pairMate = 20 := pairMate_span
  refine ⟨?_, ?_⟩
  · simp only [StartsCell, if_true]
    rw [pairMate_rows, pairMate_cols, isPosComp_iff_bdd]
    decide +kernel
  · have h : ¬ ((-1 : ℤˣ) = 1) := by decide
    simp only [StartsCell, if_neg h]
    rw [profRows_rotate, profCols_rotate, hsp, pairMate_rows, pairMate_cols, isPosComp_iff_bdd]
    decide +kernel

end SkewRestorationClock.Cell
