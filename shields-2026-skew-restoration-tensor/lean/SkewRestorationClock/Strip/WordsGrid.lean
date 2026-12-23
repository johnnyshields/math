/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Strip/WordsGrid.lean (closure of lem_windows_chart_source for the nonribbon chain)
import SkewRestorationClock.Strip.WordsNoOcc

/-!
# The cells of a composite source sit on the pitch grid

Formalizes `shields-2026-skew-restoration-clock.tex`, «The whole cell and the first internal head»
(`lem:cell-blocks`, `eq:free-first`) and «Compensated inputs and the last column» (`lem:strip`:
`heightB (ω ∘ A) (j p + w) = heightB A j`).

Let `B = ω ∘ A` with `A` connected of span `M`.  A position `k` with `heightB B k = 1` is a base
point.  `GridBase` says that the base points `p ≤ k < M p` have phase `w` or `p - 1` modulo `p`.
Under `GridBase`, a positive component `[a, a + p + w]` of the proper flags of a profile with cells
`B` starts at `a = i p` with `1 ≤ i` and `i + 1 < M` (`posComp_start_on_grid`, the case `t = 1` of
`posComp_start_on_grid_len`: span `t p + w`, `i + t < M`), and so does every
occurrence of a prime of span `p + w` (`occOnGrid_of_gridBase`).

`equalSourceCells_sel_of_words` is `equalSourceCells_sel` with the equality of the words on the two
windows as the hypothesis; `compose_cell_words_eq` derives it for a composite from the equality of
the outer bits at the two cells, and `equalSourceCells_composite` assembles the two cells of a
composite source.

Sorry-free.
-/

namespace SkewRestorationClock.Strip

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators
  SkewRestorationClock.Windows SkewRestorationClock.Ribbon SkewRestorationClock.Grid

variable {ω : MarkedInner} {s' t' p : ℕ}

/-- `0` is not a row of the proper flags of a profile. -/
theorem profRows_zero_notMem {n : ℕ} (P : Profile n) : 0 ∉ profRows P := by
  intro h
  obtain ⟨j, hj⟩ := (Windows.mem_profRows_iff P 0).1 h
  have := P.xi_pos j.succ
  have h2 : ((Prof.properRow P j : Fin _) : ℕ) = ((P.xi j.succ).toNat) := rfl
  omega

/-- Membership in the proper columns is the word `Y` (positions `≥ 1`). -/
theorem mem_profCols_iff_word {n : ℕ} (P : Profile n) {y : ℕ} (hy : 1 ≤ y) :
    y ∈ profCols P ↔ wordY P.cells y = 1 := by
  have := Windows.wordY_cells_of_colAt P hy
  rw [this, Windows.mem_profCols_iff]
  show ColAt P y ↔ _
  split_ifs with h <;> simp [h]

/-- Membership in the proper rows is the word `X` (positions in `[1, span)`). -/
theorem mem_profRows_iff_word {n : ℕ} (P : Profile n) {y : ℕ} (hy : 1 ≤ y) (hy2 : y < Prof.span P) :
    y ∈ profRows P ↔ wordX P.cells y = 1 := by
  have := Windows.wordX_cells_of_rowAt P hy hy2
  rw [this, Windows.mem_profRows_iff]
  show RowAt P y ↔ _
  split_ifs with h <;> simp [h]

/-- The base points of `B = ω ∘ A` with `p ≤ k < M p` have phase `w` or `p - 1`. -/
def GridBase (B : Diagram) (p w M : ℕ) : Prop :=
  ∀ k, p ≤ k → k < M * p → heightB B k = 1 → k % p = w ∨ k % p = p - 1

/-- The cells of the profile are a translate of the diagram `B` (the profile of a connected
diagram is its cell diagram up to a translate). -/
theorem span_cells_of_translate {n : ℕ} {PF : Profile n} {B : Diagram}
    (hv : ∃ v, B = translate v PF.cells) : span B = Prof.span PF := by
  obtain ⟨v, rfl⟩ := hv
  rw [SkewGluing.span_translate]; exact Prof.span_cells

theorem heightB_cells_of_translate {n : ℕ} {PF : Profile n} {B : Diagram}
    (hv : ∃ v, B = translate v PF.cells) {k : ℕ} (hk : k ≤ Prof.span PF) :
    heightB PF.cells k = heightB B k := by
  obtain ⟨v, rfl⟩ := hv
  have hc : span PF.cells = Prof.span PF := Prof.span_cells
  exact (heightB_translate PF.isConnectedSkew_cells v (by omega)).symm

theorem word_cells_of_translate {n : ℕ} {PF : Profile n} {B : Diagram}
    (hv : ∃ v, B = translate v PF.cells) {k : ℕ} (hk : k ≤ Prof.span PF) :
    wordX PF.cells k = wordX B k ∧ wordY PF.cells k = wordY B k := by
  obtain ⟨v, rfl⟩ := hv
  have hc : span PF.cells = Prof.span PF := Prof.span_cells
  exact ⟨(wordX_translate PF.isConnectedSkew_cells v (by omega)).symm,
    (wordY_translate PF.isConnectedSkew_cells v (by omega)).symm⟩

/-- **A positive component of span `t p + w` of a composite starts on the grid** (`t ≥ 1`):
`t = 1` is `posComp_start_on_grid`. -/
theorem posComp_start_on_grid_len {n t : ℕ} {PF : Profile n} {A : Diagram} {M : ℕ}
    (hω : ω.IsLegal) (hp : ω.period = p) (hf : 2 ≤ p) (hA : IsConnectedSkew A)
    (hspA : span A = M) (hPF : ∃ v, ω.compose A = translate v PF.cells) (h0c : 0 ∉ profCols PF)
    (hNB : GridBase (ω.compose A) p ω.width M) (ht : 1 ≤ t) {a : ℕ} (ha1 : 1 ≤ a)
    (hb : a + (t * p + ω.width) < Prof.span PF)
    (hc : IsPosComp (profRows PF, profCols PF) a (a + (t * p + ω.width))) :
    ∃ i, a = i * p ∧ 1 ≤ i ∧ i + t < M := by
  have hw := width_lt_of_legal hω hp
  have htp : p ≤ t * p := Nat.le_mul_of_pos_left p ht
  have hpM := Words.span_pos hA
  have hsp : Prof.span PF = M * p + ω.width := by
    rw [← span_cells_of_translate hPF, span_compose_nat hω hp hA, hspA]
  have hdiff : ∀ k, k < Prof.span PF →
      hAt (profRows PF, profCols PF) (k + 1) = heightB (ω.compose A) k - 1 := fun k hk => by
    rw [hAt_eq_heightB PF h0c (profRows_zero_notMem PF) hk,
      heightB_cells_of_translate hPF hk.le]
  have F1 : ∀ j, j < M → heightB (ω.compose A) (j * p + ω.width) = heightB A j := fun j hj =>
    heightB_compose_head hω hp hf hA (by omega)
  have F2 : ∀ j, j < M → heightB (ω.compose A) ((j + 1) * p - 1) = heightB A j := fun j hj =>
    heightB_compose_private hω hp hf hA (by omega)
  have F3 : heightB A 0 = 1 := by
    simp [heightB, wordHeight, wordY_zero, wordX_zero]
  obtain ⟨-, h0a, hpos, hend⟩ := hc
  have hint : ∀ q, a ≤ q → q < a + (t * p + ω.width) → 2 ≤ heightB (ω.compose A) q := by
    intro q hq1 hq2
    have := hpos q hq1 hq2
    rw [hdiff q (by omega)] at this
    omega
  have hbase : heightB (ω.compose A) (a - 1) = 1 := by
    have := hdiff (a - 1) (by omega)
    rw [show a - 1 + 1 = a by omega, h0a] at this
    omega
  have hfin : ∀ i, a = i * p → ∃ i, a = i * p ∧ 1 ≤ i ∧ i + t < M := by
    intro i hi
    refine ⟨i, hi, ?_, ?_⟩
    · rcases Nat.eq_zero_or_pos i with rfl | h
      · simp at hi; omega
      · exact h
    · have h1 : (i + t) * p < M * p := by
        have : (i + t) * p = i * p + t * p := by ring
        omega
      exact Nat.lt_of_mul_lt_mul_right h1
  rcases lt_or_ge a p with hlt | hge
  · exfalso
    have h1 := F2 0 (by omega)
    rw [F3, show (0 + 1) * p - 1 = p - 1 by simp] at h1
    have := hint (p - 1) (by omega) (by omega)
    omega
  · rcases hge.eq_or_lt with rfl | hgt
    · exact hfin 1 (by ring)
    · -- `k = a - 1 ≥ p` is a base point
      set k := a - 1 with hk
      have hkp : p ≤ k := by omega
      have hkM : k < M * p := by
        have : M * p + ω.width = Prof.span PF := hsp.symm
        omega
      rcases hNB k hkp hkM hbase with hph | hph
      · by_cases hpw : ω.width = p - 1
        · have hph' : k % p = p - 1 := by omega
          have hd := Nat.div_add_mod k p
          exact hfin (k / p + 1) (by
            have : p * (k / p) + k % p = k := hd
            have e : (k / p + 1) * p = p * (k / p) + p := by ring
            omega)
        · exfalso
          have hd := Nat.div_add_mod k p
          have hj : k / p < M := by
            by_contra hcon
            have : M * p ≤ k / p * p := Nat.mul_le_mul_right p (by omega)
            have : p * (k / p) + k % p = k := hd
            have e : k / p * p = p * (k / p) := mul_comm _ _
            omega
          have e1 : p * (k / p) + k % p = k := hd
          have h1 := F1 (k / p) hj
          have h2 := F2 (k / p) hj
          have e2 : (k / p + 1) * p = p * (k / p) + p := by ring
          have e3 : k / p * p = p * (k / p) := mul_comm _ _
          have hk1 : heightB (ω.compose A) (k / p * p + ω.width) = 1 := by
            rw [show k / p * p + ω.width = k by omega]; exact hbase
          rw [hk1] at h1
          have := hint ((k / p + 1) * p - 1) (by omega) (by omega)
          rw [h2, ← h1] at this
          omega
      · have hd := Nat.div_add_mod k p
        exact hfin (k / p + 1) (by
          have e : (k / p + 1) * p = p * (k / p) + p := by ring
          omega)


/-- **A positive component of span `p + w` of a composite starts on the grid** (`t = 1` of
`posComp_start_on_grid_len`). -/
theorem posComp_start_on_grid {n : ℕ} {PF : Profile n} {A : Diagram} {M : ℕ}
    (hω : ω.IsLegal) (hp : ω.period = p) (hf : 2 ≤ p) (hA : IsConnectedSkew A)
    (hspA : span A = M) (hPF : ∃ v, ω.compose A = translate v PF.cells) (h0c : 0 ∉ profCols PF)
    (hNB : GridBase (ω.compose A) p ω.width M) {a : ℕ} (ha1 : 1 ≤ a)
    (hb : a + (p + ω.width) < Prof.span PF)
    (hc : IsPosComp (profRows PF, profCols PF) a (a + (p + ω.width))) :
    ∃ i, a = i * p ∧ 1 ≤ i ∧ i + 1 < M := by
  have := posComp_start_on_grid_len (t := 1) hω hp hf hA hspA hPF h0c hNB le_rfl ha1
    (by simpa [one_mul] using hb) (by simpa [one_mul] using hc)
  exact this

/-- **The occurrence starts of a composite source are grid positions.** -/
theorem occOnGrid_of_gridBase {n : ℕ} {PF : Profile n} {A : Diagram} {M : ℕ}
    (hω : ω.IsLegal) (hp : ω.period = p) (hf : 2 ≤ p) (hA : IsConnectedSkew A)
    (hspA : span A = M) (hPF : ∃ v, ω.compose A = translate v PF.cells)
    (hNB : GridBase (ω.compose A) p ω.width M) {f : Lambda} {s : ℕ} (hs : s = p + ω.width)
    (O : ProfileOcc PF f s) : OccOnGrid O p M := by
  intro j hj1 hjr
  obtain ⟨i, hi⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  have hi' : i < O.r := by omega
  have hc := O.flags.comp i hi'
  have ei := O.e_eq i hi'
  have hlt : O.e i < O.e O.r := O.flags.e_lt hi' le_rfl
  have hel : O.e O.r = Prof.span PF := O.flags.e_last
  have h0c : 0 ∉ profCols PF := fun h => by
    have := O.flags.cols_pos 0 h; omega
  have hmem := (O.flags.a_mem hi').1
  have hapos := O.flags.cols_pos _ hmem
  have hc' : IsPosComp (profRows PF, profCols PF) (O.a (i + 1)) (O.a (i + 1) + (p + ω.width)) := by
    rw [← hs, ← ei]; exact hc
  obtain ⟨a, ha, ha1, ha2⟩ := posComp_start_on_grid hω hp hf hA hspA hPF h0c hNB hapos
    (by omega) hc'
  exact ⟨a, ha1, ha2, by rw [hi]; exact ha⟩

/-- **The selections of two consecutive occurrence windows agree when the words do.** -/
theorem equalSourceCells_sel_of_words {n : ℕ} {PF : Profile n} {f : Lambda} {s : ℕ}
    (O : ProfileOcc PF f s) {k : ℕ} (hk : k + 1 < O.r)
    (hwords : ∀ x, x ≤ s → wordX PF.cells (O.a (k + 1) + x) = wordX PF.cells (O.a (k + 2) + x) ∧
      wordY PF.cells (O.a (k + 1) + x) = wordY PF.cells (O.a (k + 2) + x))
    {LYl LYr : Matrix (Fin (s + 1)) (Fin (s + 1)) LambdaField}
    {CYl IYl CYr IYr : Finset (Fin (s + 1))}
    (hl : IsChildBoard O.mate k LYl CYl IYl) (hr : IsChildBoard O.mate (k + 1) LYr CYr IYr) :
    CYl = CYr ∧ IYl = IYr := by
  have e1 : O.e k = O.a (k + 1) + s := O.e_eq k (by omega)
  have e2 : O.e (k + 1) = O.a (k + 2) + s := O.e_eq (k + 1) hk
  have hel : O.e O.r = Prof.span PF := O.flags.e_last
  have hl1 : O.e k < O.e O.r := O.flags.e_lt (by omega) le_rfl
  have hl2 : O.e (k + 1) < O.e O.r := O.flags.e_lt hk le_rfl
  have hp1 := O.flags.cols_pos _ (O.flags.a_mem (i := k) (by omega)).1
  have hp2 : 0 < O.a (k + 2) := O.flags.cols_pos _ (O.flags.a_mem (i := k + 1) hk).1
  have hm1 : (O.mate).a (k + 1) = O.a (k + 1) := rfl
  have hm2 : (O.mate).e k = O.e k := rfl
  have hm3 : (O.mate).a (k + 1 + 1) = O.a (k + 2) := rfl
  have hm4 : (O.mate).e (k + 1) = O.e (k + 1) := rfl
  have hQc : O.mate.Qc = OccFlags.Qc (profCols PF) O.r O.a := rfl
  have hQr : O.mate.Qr = OccFlags.Qr (profRows PF) O.r O.e := rfl
  have hOpen : ∀ x, x ≤ s → (O.a (k + 1) + x ∈ (Finset.range O.r).image (fun j => O.a (j + 1)) ↔
      O.a (k + 2) + x ∈ (Finset.range O.r).image (fun j => O.a (j + 1))) := fun x hx =>
    ((occ_window_flags O (by omega) hx).1.trans (occ_window_flags O hk hx).1.symm)
  have hClose : ∀ x, x ≤ s → (O.a (k + 1) + x ∈ (Finset.range O.r).image O.e ↔
      O.a (k + 2) + x ∈ (Finset.range O.r).image O.e) := fun x hx =>
    ((occ_window_flags O (by omega) hx).2.trans (occ_window_flags O hk hx).2.symm)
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
    rw [mem_profCols_iff_word PF (by omega), mem_profCols_iff_word PF (by omega),
      (hwords x (Nat.lt_succ_iff.1 hx)).2, hOpen x (Nat.lt_succ_iff.1 hx)]
  · ext x
    have hx := x.2
    have L2 : O.a (k + 1) + x < O.e k + 1 := by omega
    have R2 : O.a (k + 2) + x < O.e (k + 1) + 1 := by omega
    rw [hl.2.2 x.1 x.2, hr.2.2 x.1 x.2, hm1, hm2, hm3, hm4, mem_window_iff, mem_window_iff, hQr,
      OccFlags.Qr, Finset.mem_sdiff, Finset.mem_sdiff]
    simp only [L1, L2, R1, R2, and_true]
    rw [mem_profRows_iff_word PF (by omega) (by omega),
      mem_profRows_iff_word PF (by omega) (by omega), (hwords x (Nat.lt_succ_iff.1 hx)).1,
      hClose x (Nat.lt_succ_iff.1 hx)]

/-- The words at `j p + r`, `r ≤ w`, of the blocks `j`, `j'` of a composite agree when the outer
bits agree. -/
theorem compose_head_words_eq (hω : ω.IsLegal) (hp : ω.period = p) (hf : 2 ≤ p)
    (hph : ω.HasPhases s' t') {A : Diagram} (hA : IsConnectedSkew A) {j j' : ℕ}
    (hj : j ≤ span A) (hj' : j' ≤ span A)
    (hX : wordX A j = wordX A j') (hY : wordY A j = wordY A j') {r : ℕ} (hr : r ≤ ω.width) :
    wordX (ω.compose A) (j * p + r) = wordX (ω.compose A) (j' * p + r) ∧
      wordY (ω.compose A) (j * p + r) = wordY (ω.compose A) (j' * p + r) := by
  have hsp := span_compose_nat hω hp hA
  have hw := width_lt_of_legal hω hp
  have hh : headLists (wordX (ω.compose A)) (wordY (ω.compose A)) p ω.width j =
      headLists (wordX (ω.compose A)) (wordY (ω.compose A)) p ω.width j' := by
    rw [compose_head_eq hω hp hf hph hA hj, compose_head_eq hω hp hf hph hA hj', hX, hY]
  simp only [headLists, Prod.mk.injEq] at hh
  obtain ⟨hx, hy⟩ := hh
  have hxm := Finset.ext_iff.1 hx r
  have hym := Finset.ext_iff.1 hy r
  simp only [Finset.mem_filter, Finset.mem_range] at hxm hym
  have hrw : r < ω.width + 1 := by omega
  have hxm' : wordX (ω.compose A) (j * p + r) = 1 ↔ wordX (ω.compose A) (j' * p + r) = 1 := by
    simpa [hrw] using hxm
  have hym' : wordY (ω.compose A) (j * p + r) = 1 ↔ wordY (ω.compose A) (j' * p + r) = 1 := by
    simpa [hrw] using hym
  have hb : ∀ i, i ≤ span A → i * p + r ≤ span (ω.compose A) := by
    intro i hi
    have : i * p ≤ span A * p := Nat.mul_le_mul_right p hi
    omega
  have b1 := compose_word_binary hω hA (k := j * p + r) (hb j hj)
  have b2 := compose_word_binary hω hA (k := j' * p + r) (hb j' hj')
  refine ⟨?_, ?_⟩
  · rcases b1.1 with h1 | h1 <;> rcases b2.1 with h2 | h2 <;> rw [h1, h2] at hxm' <;> simp_all
  · rcases b1.2 with h1 | h1 <;> rcases b2.2 with h2 | h2 <;> rw [h1, h2] at hym' <;> simp_all

/-- **The cells of a composite carry equal words when the outer bits at the two cells agree.** -/
theorem compose_cell_words_eq (hω : ω.IsLegal) (hp : ω.period = p) (hf : 2 ≤ p)
    (hph : ω.HasPhases s' t') {A : Diagram} (hA : IsConnectedSkew A) {a a' : ℕ}
    (ha : a + 1 ≤ span A) (ha' : a' + 1 ≤ span A)
    (hX : wordX A a = wordX A a') (hY : wordY A a = wordY A a')
    (hX1 : wordX A (a + 1) = wordX A (a' + 1)) (hY1 : wordY A (a + 1) = wordY A (a' + 1))
    {x : ℕ} (hx : x ≤ p + ω.width) :
    wordX (ω.compose A) (a * p + x) = wordX (ω.compose A) (a' * p + x) ∧
      wordY (ω.compose A) (a * p + x) = wordY (ω.compose A) (a' * p + x) := by
  have hsp := span_compose_nat hω hp hA
  have hw := width_lt_of_legal hω hp
  by_cases hxp : x < p
  · by_cases hxw : x ≤ ω.width
    · exact compose_head_words_eq hω hp hf hph hA (by omega) (by omega) hX hY hxw
    · have hle : ∀ j, j + 1 ≤ span A → j * p + x ≤ span (ω.compose A) := fun j hj => by
        have : (j + 1) * p ≤ span A * p := Nat.mul_le_mul_right p hj
        nlinarith
      obtain ⟨c1, c2⟩ := compose_private_const hω hp hf hph hA (j := a) (by omega) hxp (hle a ha)
      obtain ⟨d1, d2⟩ := compose_private_const hω hp hf hph hA (j := a') (by omega) hxp
        (hle a' ha')
      exact ⟨c1.trans d1.symm, c2.trans d2.symm⟩
  · obtain ⟨r, hr⟩ : ∃ r, x = p + r := ⟨x - p, by omega⟩
    have e1 : a * p + x = (a + 1) * p + r := by rw [hr]; ring
    have e2 : a' * p + x = (a' + 1) * p + r := by rw [hr]; ring
    rw [e1, e2]
    exact compose_head_words_eq hω hp hf hph hA ha ha' hX1 hY1 (by omega)

/-- **Two consecutive cells of a composite source have the same child board.**  The occurrence
starts are the grid positions of `occOnGrid_of_gridBase`; `hports` says that the outer bits of `A`
at the two cells (at `i`, `i + 1` and at `i'`, `i' + 1`) agree. -/
theorem equalSourceCells_composite {n : ℕ} {PF : Profile n} {A : Diagram} {M : ℕ}
    (hω : ω.IsLegal) (hp : ω.period = p) (hf : 2 ≤ p) (hph : ω.HasPhases s' t')
    (hA : IsConnectedSkew A) (hspA : span A = M) (hPF : ∃ v, ω.compose A = translate v PF.cells)
    (hNB : GridBase (ω.compose A) p ω.width M) {f : Lambda} {s : ℕ} (hs : s = p + ω.width)
    (O : ProfileOcc PF f s) {k : ℕ} (hk : k + 1 < O.r)
    (hports : ∀ i i', O.a (k + 1) = i * p → O.a (k + 2) = i' * p →
      (wordX A i = wordX A i' ∧ wordY A i = wordY A i') ∧
        (wordX A (i + 1) = wordX A (i' + 1) ∧ wordY A (i + 1) = wordY A (i' + 1)))
    {LYl LYr : Matrix (Fin (s + 1)) (Fin (s + 1)) LambdaField}
    {CYl IYl CYr IYr : Finset (Fin (s + 1))}
    (hl : IsChildBoard O.mate k LYl CYl IYl) (hr : IsChildBoard O.mate (k + 1) LYr CYr IYr) :
    LYl = LYr := by
  have hg := occOnGrid_of_gridBase hω hp hf hA hspA hPF hNB hs O
  obtain ⟨i, hi1, hi2, h1⟩ := hg (k + 1) (by omega) (by omega)
  obtain ⟨i', hi1', hi2', h2⟩ := hg (k + 2) (by omega) (by omega)
  obtain ⟨⟨pX, pY⟩, ⟨pX1, pY1⟩⟩ := hports i i' h1 h2
  have hwords : ∀ x, x ≤ s → wordX PF.cells (O.a (k + 1) + x) = wordX PF.cells (O.a (k + 2) + x) ∧
      wordY PF.cells (O.a (k + 1) + x) = wordY PF.cells (O.a (k + 2) + x) := fun x hx => by
    have hsp := span_compose_nat hω hp hA
    have hspP := span_cells_of_translate hPF
    have b1 : O.a (k + 1) + x ≤ Prof.span PF := by
      have : (i + 1) * p ≤ M * p := Nat.mul_le_mul_right p (by omega)
      have e : (i + 1) * p = i * p + p := by ring
      rw [← hspP, hsp, hspA]; omega
    have b2 : O.a (k + 2) + x ≤ Prof.span PF := by
      have : (i' + 1) * p ≤ M * p := Nat.mul_le_mul_right p (by omega)
      have e : (i' + 1) * p = i' * p + p := by ring
      rw [← hspP, hsp, hspA]; omega
    rw [(word_cells_of_translate hPF b1).1, (word_cells_of_translate hPF b1).2,
      (word_cells_of_translate hPF b2).1, (word_cells_of_translate hPF b2).2, h1, h2]
    exact compose_cell_words_eq hω hp hf hph hA (by omega) (by omega) pX pY pX1 pY1
      (by omega)
  obtain ⟨hC, hI⟩ := equalSourceCells_sel_of_words O hk hwords hl hr
  subst hC hI
  exact hl.1.unique hr.1

end SkewRestorationClock.Strip
