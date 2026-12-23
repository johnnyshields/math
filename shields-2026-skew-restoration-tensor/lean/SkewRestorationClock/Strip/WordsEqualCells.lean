/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Strip/WordsEqualCells.lean (closure of lem_windows_chart_source for the nonribbon chain)
import SkewRestorationClock.Strip.WordsCells
import SkewRestorationClock.Windows.BordersMatch
import SkewRestorationClock.Windows.BordersWinLowEnds
import SkewRestorationClock.Windows.BordersWinMateEnds
import SkewRestorationClock.Grid.BorderEnds

/-!
# Two interior cells of a source row strip have the same board

Formalizes `shields-2026-skew-restoration-clock.tex`, «The whole cell and the first internal head»
(`lem:cell-blocks`, `eq:free-first`): "the two source cells are translates".

For a profile `PF` with cells `ω ∘ R` (`R` a row outer of span `N`) and an occurrence list `O` of a
prime of span `s = p + w`, two consecutive occurrences `k`, `k + 1` whose starts are
`a p` and `a' p`, with `1 ≤ a, a'`, `a + 1 < N`, `a' + 1 < N`, have the same child board
(`equalSourceCells`): the selected columns and rows of the two windows agree
(`equalSourceCells_sel`), because the words of the strip agree there (`strip_cell_words_eq`) and
the openings `a (j + 1)` and closings `e j` removed from the flags (`OccFlags.Qc`, `OccFlags.Qr`)
repeat from one window to the other (`occ_window_flags`: an opening only at the start of its
window, a closing only at its end, since the occurrence windows are disjoint).

Sorry-free.
-/

namespace SkewRestorationClock.Strip

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators
  SkewRestorationClock.Windows SkewRestorationClock.Grid

variable {ω : MarkedInner} {s' t' p : ℕ}

/-- The window `[lo, hi)` of a set, in membership form. -/
theorem mem_window_iff {S : Finset ℕ} {lo hi y : ℕ} :
    y ∈ window S lo hi ↔ y ∈ S ∧ lo ≤ y ∧ y < hi := by
  simp only [window, above, Finset.mem_filter]
  tauto

/-- **The openings in the window of an occurrence.**  For `k < r`, a position `a (k + 1) + x`,
`x ≤ s`, is an opening exactly when `x = 0`; and a closing exactly when `x = s`. -/
theorem occ_window_flags {n : ℕ} {PF : Profile n} {f : Lambda} {s : ℕ} (O : ProfileOcc PF f s)
    {k : ℕ} (hk : k < O.r) {x : ℕ} (hx : x ≤ s) :
    (O.a (k + 1) + x ∈ (Finset.range O.r).image (fun j => O.a (j + 1)) ↔ x = 0) ∧
      (O.a (k + 1) + x ∈ (Finset.range O.r).image O.e ↔ x = s) := by
  have ek : O.e k = O.a (k + 1) + s := O.e_eq k hk
  constructor
  · constructor
    · intro h
      obtain ⟨j, hj, hjx⟩ := Finset.mem_image.1 h
      have hj' := Finset.mem_range.1 hj
      rcases lt_trichotomy j k with hjk | rfl | hjk
      · have := O.flags.a_lt (i := j + 1) (j := k + 1) (by omega) (by omega)
        omega
      · omega
      · have h1 := O.flags.e_lt_a (i := k) (by omega)
        have h2 := O.flags.a_le (i := k + 2) (j := j + 1) (by omega) (by omega)
        omega
    · rintro rfl
      exact Finset.mem_image.2 ⟨k, Finset.mem_range.2 hk, by simp⟩
  · constructor
    · intro h
      obtain ⟨j, hj, hjx⟩ := Finset.mem_image.1 h
      have hj' := Finset.mem_range.1 hj
      rcases lt_trichotomy j k with hjk | rfl | hjk
      · have h1 := O.flags.e_lt_a (i := j) (by omega)
        have h2 := O.flags.a_le (i := j + 2) (j := k + 1) (by omega) (by omega)
        omega
      · omega
      · have := O.flags.e_lt (i := k) (j := j) hjk (by omega)
        omega
    · rintro rfl
      exact Finset.mem_image.2 ⟨k, Finset.mem_range.2 hk, by omega⟩

/-- **The selections of two consecutive interior occurrence windows of a row strip agree.** -/
theorem equalSourceCells_sel {n : ℕ} {PF : Profile n} {R : Diagram} {N : ℕ}
    (hω : ω.IsLegal) (hp : ω.period = p) (hf : 2 ≤ p) (hph : ω.HasPhases s' t')
    (hR : IsConnectedSkew R) (hspR : span R = N)
    (hRrow : ∀ i, 1 ≤ i → i ≤ N → wordY R i = 0) (hPF : PF.cells = ω.compose R)
    {f : Lambda} {s : ℕ} (hs : s = p + ω.width) (O : ProfileOcc PF f s) {k : ℕ} (hk : k + 1 < O.r)
    {a a' : ℕ} (h1 : O.a (k + 1) = a * p) (h2 : O.a (k + 2) = a' * p) (ha : 1 ≤ a)
    (haN : a + 1 < N) (ha' : 1 ≤ a') (haN' : a' + 1 < N)
    {LYl LYr : Matrix (Fin (s + 1)) (Fin (s + 1)) LambdaField}
    {CYl IYl CYr IYr : Finset (Fin (s + 1))}
    (hl : IsChildBoard O.mate k LYl CYl IYl) (hr : IsChildBoard O.mate (k + 1) LYr CYr IYr) :
    CYl = CYr ∧ IYl = IYr := by
  have hw := width_lt_of_legal hω hp
  have hsp : span PF.cells = N * p + ω.width := by
    rw [hPF, span_compose_nat hω hp hR, hspR]
  have hc : span PF.cells = Prof.span PF := Prof.span_cells
  have hspP : Prof.span PF = N * p + ω.width := by rw [← hc]; exact hsp
  have hpos : 0 < p := by omega
  have e1 := O.e_eq k (by omega)
  have e2 : O.e (k + 1) = O.a (k + 2) + s := O.e_eq (k + 1) hk
  have hm1 : (O.mate).a (k + 1) = O.a (k + 1) := rfl
  have hm2 : (O.mate).e k = O.e k := rfl
  have hQc : O.mate.Qc = OccFlags.Qc (profCols PF) O.r O.a := rfl
  have hQr : O.mate.Qr = OccFlags.Qr (profRows PF) O.r O.e := rfl
  have hb1 : (a + 1) * p ≤ (N - 1) * p := Nat.mul_le_mul_right p (by omega)
  have hb2 : (a' + 1) * p ≤ (N - 1) * p := Nat.mul_le_mul_right p (by omega)
  have hNp : (N - 1) * p + p = N * p := by
    obtain ⟨k', rfl⟩ : ∃ k', N = k' + 1 := ⟨N - 1, by omega⟩
    simp; ring
  have hcol : ∀ y, 1 ≤ y → (y ∈ profCols PF ↔ wordY (ω.compose R) y = 1) := by
    intro y hy
    have := wordY_cells_of_colAt PF hy
    rw [hPF] at this
    rw [this, Windows.mem_profCols_iff]
    show ColAt PF y ↔ _
    split_ifs with h <;> simp [h]
  have hrow : ∀ y, 1 ≤ y → y < Prof.span PF → (y ∈ profRows PF ↔ wordX (ω.compose R) y = 1) := by
    intro y hy hy2
    have := wordX_cells_of_rowAt PF hy hy2
    rw [hPF] at this
    rw [this, Windows.mem_profRows_iff]
    show RowAt PF y ↔ _
    split_ifs with h <;> simp [h]
  have hwords : ∀ x, x ≤ p + ω.width → _ := fun x hx =>
    strip_cell_words_eq hω hp hf hph hR hspR hRrow ha haN ha' haN' (x := x) hx
  have hOpen : ∀ x, x ≤ s → (O.a (k + 1) + x ∈ (Finset.range O.r).image (fun j => O.a (j + 1)) ↔
      O.a (k + 2) + x ∈ (Finset.range O.r).image (fun j => O.a (j + 1))) := fun x hx =>
    ((occ_window_flags O (by omega) hx).1.trans (occ_window_flags O hk hx).1.symm)
  have hClose : ∀ x, x ≤ s → (O.a (k + 1) + x ∈ (Finset.range O.r).image O.e ↔
      O.a (k + 2) + x ∈ (Finset.range O.r).image O.e) := fun x hx =>
    ((occ_window_flags O (by omega) hx).2.trans (occ_window_flags O hk hx).2.symm)
  have hxs : ∀ x : Fin (s + 1), (x : ℕ) ≤ p + ω.width := fun x => by have := x.2; omega
  have hm3 : (O.mate).a (k + 1 + 1) = O.a (k + 2) := rfl
  have hm4 : (O.mate).e (k + 1) = O.e (k + 1) := rfl
  have hyl : ∀ j, 1 ≤ j → j + 1 < N → ∀ x, x ≤ p + ω.width →
      1 ≤ j * p + x ∧ j * p + x < N * p + ω.width := by
    intro j hj hjN x hx
    have e1 : (j + 1) * p ≤ (N - 1) * p := Nat.mul_le_mul_right p (by omega)
    have e2 : (j + 1) * p = j * p + p := by ring
    have e3 : p ≤ j * p := Nat.le_mul_of_pos_left p (by omega)
    omega
  have y1 := hyl a ha haN
  have y2 := hyl a' ha' haN'
  have L1 : ∀ x : ℕ, O.a (k + 1) ≤ O.a (k + 1) + x := fun x => Nat.le_add_right _ _
  have R1 : ∀ x : ℕ, O.a (k + 2) ≤ O.a (k + 2) + x := fun x => Nat.le_add_right _ _
  constructor
  · ext x
    have hx := x.2
    have L2 : O.a (k + 1) + x < O.e k + 1 := by omega
    have R2 : O.a (k + 2) + x < O.e (k + 1) + 1 := by omega
    rw [hl.2.1 x.1 x.2, hr.2.1 x.1 x.2, hm1, hm2, hm3, hm4, mem_window_iff, mem_window_iff, hQc,
      OccFlags.Qc, Finset.mem_sdiff, Finset.mem_sdiff]
    simp only [L1, L2, R1, R2, and_true]
    have hw := (hwords x (hxs x)).2
    rw [← h1, ← h2] at hw
    rw [hcol _ (by rw [h1]; exact (y1 x (hxs x)).1), hcol _ (by rw [h2]; exact (y2 x (hxs x)).1),
      hw, hOpen x (Nat.lt_succ_iff.1 hx)]
  · ext x
    have hx := x.2
    have L2 : O.a (k + 1) + x < O.e k + 1 := by omega
    have R2 : O.a (k + 2) + x < O.e (k + 1) + 1 := by omega
    rw [hl.2.2 x.1 x.2, hr.2.2 x.1 x.2, hm1, hm2, hm3, hm4, mem_window_iff, mem_window_iff, hQr,
      OccFlags.Qr, Finset.mem_sdiff, Finset.mem_sdiff]
    simp only [L1, L2, R1, R2, and_true]
    have hw := (hwords x (hxs x)).1
    rw [← h1, ← h2] at hw
    rw [hrow _ (by rw [h1]; exact (y1 x (hxs x)).1) (by rw [hspP, h1]; exact (y1 x (hxs x)).2),
      hrow _ (by rw [h2]; exact (y2 x (hxs x)).1) (by rw [hspP, h2]; exact (y2 x (hxs x)).2),
      hw, hClose x (Nat.lt_succ_iff.1 hx)]

/-- **Two consecutive interior cells of a source row strip have the same child board.** -/
theorem equalSourceCells {n : ℕ} {PF : Profile n} {R : Diagram} {N : ℕ}
    (hω : ω.IsLegal) (hp : ω.period = p) (hf : 2 ≤ p) (hph : ω.HasPhases s' t')
    (hR : IsConnectedSkew R) (hspR : span R = N)
    (hRrow : ∀ i, 1 ≤ i → i ≤ N → wordY R i = 0) (hPF : PF.cells = ω.compose R)
    {f : Lambda} {s : ℕ} (hs : s = p + ω.width) (O : ProfileOcc PF f s) {k : ℕ} (hk : k + 1 < O.r)
    {a a' : ℕ} (h1 : O.a (k + 1) = a * p) (h2 : O.a (k + 2) = a' * p) (ha : 1 ≤ a)
    (haN : a + 1 < N) (ha' : 1 ≤ a') (haN' : a' + 1 < N)
    {LYl LYr : Matrix (Fin (s + 1)) (Fin (s + 1)) LambdaField}
    {CYl IYl CYr IYr : Finset (Fin (s + 1))}
    (hl : IsChildBoard O.mate k LYl CYl IYl) (hr : IsChildBoard O.mate (k + 1) LYr CYr IYr) :
    LYl = LYr := by
  obtain ⟨hC, hI⟩ := equalSourceCells_sel hω hp hf hph hR hspR hRrow hPF hs O hk h1 h2 ha haN ha'
    haN' hl hr
  subst hC hI
  exact hl.1.unique hr.1

/-- The occurrence starts `a 1, …, a r` of `O` are grid positions `a p` of the strip interior. -/
def OccOnGrid {n : ℕ} {PF : Profile n} {f : Lambda} {s : ℕ} (O : ProfileOcc PF f s) (p N : ℕ) :
    Prop :=
  ∀ j, 1 ≤ j → j ≤ O.r → ∃ a, 1 ≤ a ∧ a + 1 < N ∧ O.a j = a * p

/-- **`equalSourceCells` from the grid positions of all occurrence starts.** -/
theorem equalSourceCells_of_onGrid {n : ℕ} {PF : Profile n} {R : Diagram} {N : ℕ}
    (hω : ω.IsLegal) (hp : ω.period = p) (hf : 2 ≤ p) (hph : ω.HasPhases s' t')
    (hR : IsConnectedSkew R) (hspR : span R = N)
    (hRrow : ∀ i, 1 ≤ i → i ≤ N → wordY R i = 0) (hPF : PF.cells = ω.compose R)
    {f : Lambda} {s : ℕ} (hs : s = p + ω.width) (O : ProfileOcc PF f s) (hg : OccOnGrid O p N)
    {k : ℕ} (hk : k + 1 < O.r)
    {LYl LYr : Matrix (Fin (s + 1)) (Fin (s + 1)) LambdaField}
    {CYl IYl CYr IYr : Finset (Fin (s + 1))}
    (hl : IsChildBoard O.mate k LYl CYl IYl) (hr : IsChildBoard O.mate (k + 1) LYr CYr IYr) :
    LYl = LYr := by
  obtain ⟨a, ha, haN, h1⟩ := hg (k + 1) (by omega) (by omega)
  obtain ⟨a', ha', haN', h2⟩ := hg (k + 2) (by omega) (by omega)
  exact equalSourceCells hω hp hf hph hR hspR hRrow hPF hs O hk h1 h2 ha haN ha' haN' hl hr

end SkewRestorationClock.Strip
