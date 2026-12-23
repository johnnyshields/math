/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Strip/WordsGridWitness.lean (closure of lem_windows_chart_source for the nonribbon chain)
import SkewRestorationClock.Strip.WordsGrid

/-!
# A composite source with two cells: the combinatorial witness

Formalizes `shields-2026-skew-restoration-clock.tex`, «The whole cell and the first internal head»
(`lem:cell-blocks`).

The chart-figure mark `ω` (`p = 3`, `w = 2`) composed with the outer `A = (3,3,2)/(1)` of span `5`
(heights `1, 2, 1, 2, 1, 0`) has the closed word of span `17` and two positive components of span
`p + w = 5`, `[3, 8]` and `[9, 14]`, at the grid positions `a = 1`, `a = 3`.

* `isPosComp_of_heights`, `heights_of_isPosComp`: a positive component of the proper flags of a
  profile is a window of closed-word heights `1, ≥ 2, …, ≥ 2, 1`.
* `witness_occFlags`: `OccFlags` of the proper flags of the profile of `ω ∘ A` with `r = 2`
  occurrences starting at `3` and `9`.
* `witness_comps`: these are the only positive components of span `5`.
* `witness_equalSourceCells`: for every `ProfileOcc` of a prime of span `5` on this profile, two
  consecutive occurrences have the same child board; `GridBase` and the equality of the outer bits
  at the two cells are discharged.

The algebraic fields of `ProfileOcc` (`occ_eq`, `q_ne`, `inner_ne`) are not exhibited.

Sorry-free.
-/

namespace SkewRestorationClock.Strip

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators
  SkewRestorationClock.Windows SkewRestorationClock.Ribbon SkewRestorationClock.Grid

/-- **A window of heights `1, ≥ 2, …, ≥ 2, 1` is a positive component.** -/
theorem isPosComp_of_heights {n : ℕ} (PF : Profile n) {B : Diagram}
    (hv : ∃ v, B = translate v PF.cells) {a b : ℕ} (ha : 1 ≤ a) (hab : a < b)
    (hb : b < Prof.span PF) (h0 : heightB B (a - 1) = 1)
    (hpos : ∀ j, a ≤ j → j < b → 2 ≤ heightB B j) (hend : heightB B b = 1) :
    IsPosComp (profRows PF, profCols PF) a b := by
  have h0c : 0 ∉ profCols PF := fun h => by have := Windows.cols_pos PF h; omega
  have hd : ∀ k, k < Prof.span PF →
      hAt (profRows PF, profCols PF) (k + 1) = heightB B k - 1 := fun k hk => by
    rw [hAt_eq_heightB PF h0c (profRows_zero_notMem PF) hk, heightB_cells_of_translate hv hk.le]
  refine ⟨hab, ?_, fun j hj1 hj2 => ?_, ?_⟩
  · have := hd (a - 1) (by omega)
    rw [show a - 1 + 1 = a by omega] at this
    omega
  · have := hd j (by omega)
    have := hpos j hj1 hj2
    omega
  · have := hd b hb
    omega

/-- **A positive component is a window of heights `1, ≥ 2, …, ≥ 2, 1`.** -/
theorem heights_of_isPosComp {n : ℕ} (PF : Profile n) {B : Diagram}
    (hv : ∃ v, B = translate v PF.cells) {a b : ℕ} (ha : 1 ≤ a) (hb : b < Prof.span PF)
    (hc : IsPosComp (profRows PF, profCols PF) a b) :
    heightB B (a - 1) = 1 ∧ (∀ j, a ≤ j → j < b → 2 ≤ heightB B j) ∧ heightB B b = 1 := by
  have h0c : 0 ∉ profCols PF := fun h => by have := Windows.cols_pos PF h; omega
  have hd : ∀ k, k < Prof.span PF →
      hAt (profRows PF, profCols PF) (k + 1) = heightB B k - 1 := fun k hk => by
    rw [hAt_eq_heightB PF h0c (profRows_zero_notMem PF) hk, heightB_cells_of_translate hv hk.le]
  obtain ⟨hab, h0a, hpos, hend⟩ := hc
  refine ⟨?_, fun j hj1 hj2 => ?_, ?_⟩
  · have := hd (a - 1) (by omega)
    rw [show a - 1 + 1 = a by omega, h0a] at this
    omega
  · have := hpos j hj1 hj2
    rw [hd j (by omega)] at this
    omega
  · have := hd b hb
    rw [hend] at this
    omega

/-- The outer of the witness. -/
def witnessOuter : Diagram := skewOf [3, 3, 2] [1]

/-- The composite of the witness. -/
def witnessB : Diagram := chartFigureInner.compose witnessOuter

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 400000 in
theorem witness_facts :
    span witnessOuter = 5 ∧ span witnessB = 17 ∧
    (∀ k < 15, 3 ≤ k → heightB witnessB k = 1 → k % 3 = 2) ∧
    (∀ a < 12, 1 ≤ a → heightB witnessB (a - 1) = 1 → heightB witnessB (a + 5) = 1 →
      (∃ j < a + 5, a ≤ j ∧ heightB witnessB j < 2) ∨ a = 3 ∨ a = 9) ∧
    (wordX witnessOuter 1 = wordX witnessOuter 3 ∧ wordY witnessOuter 1 = wordY witnessOuter 3 ∧
      wordX witnessOuter 2 = wordX witnessOuter 4 ∧
        wordY witnessOuter 2 = wordY witnessOuter 4) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

theorem witness_legal : chartFigureInner.IsLegal := by decide +kernel
theorem witness_connected : IsConnectedSkew witnessOuter := by decide +kernel

theorem witness_comps :
    heightB witnessB 2 = 1 ∧ (∀ j, 3 ≤ j → j < 8 → 2 ≤ heightB witnessB j) ∧
      heightB witnessB 8 = 1 ∧ (∀ j, 9 ≤ j → j < 14 → 2 ≤ heightB witnessB j) ∧
      heightB witnessB 14 = 1 := by
  decide +kernel

theorem witness_period : chartFigureInner.period = ((3 : ℕ) : ℤ) := by decide +kernel
theorem witness_width : chartFigureInner.width = 2 := by decide +kernel

theorem witness_cells : ∃ v, witnessB = translate v (cellProfile witnessB).2.cells :=
  (witness_legal.isConnectedSkew_compose witness_connected).exists_translate_cells

theorem witness_span : Prof.span (cellProfile witnessB).2 = 17 := by
  rw [← span_cells_of_translate witness_cells]; exact witness_facts.2.1

/-- The occurrence starts `a 1 = 3`, `a 2 = 9` of the witness. -/
def witnessA (i : ℕ) : ℕ := if i = 0 then 0 else if i = 1 then 3 else 9

/-- The occurrence ends `e 0 = 8`, `e 1 = 14`, `e 2 = 17 = span`. -/
def witnessE (i : ℕ) : ℕ := if i = 0 then 8 else if i = 1 then 14 else 17

/-- **`OccFlags` of the witness.**  The proper flags of `ω ∘ A` have two occurrences of a prime of
span `5`, with starts `3`, `9` and ends `8`, `14`. -/
theorem witness_occFlags :
    OccFlags (profRows (cellProfile witnessB).2) (profCols (cellProfile witnessB).2)
      (Prof.span (cellProfile witnessB).2) 2 witnessA witnessE := by
  have hs := witness_span
  obtain ⟨c1, c2, c3, c4, c5⟩ := witness_comps
  refine occFlags_of_profile _ (r := 2) (fun i hi => ?_) (fun i hi => ?_) rfl
    (by simp [hs, witnessE])
  · interval_cases i
    · show IsPosComp _ 3 8
      exact isPosComp_of_heights _ witness_cells (by omega) (by omega) (by omega) c1 c2 c3
    · show IsPosComp _ 9 14
      exact isPosComp_of_heights _ witness_cells (by omega) (by omega) (by omega) c3 c4 c5
  · have : i = 0 := by omega
    subst this
    show 3 < 9
    omega

/-- **A `ProfileOcc` on the witness from its algebraic fields.**  Given a prime `f` with the three
algebraic fields of `ProfileOcc` for the occurrences `witnessA`, `witnessE` (the two window minors
are unit multiples of `f`; the minors of the eliminated flags are not divisible by `f`), the
structure exists, with `r = 2`; `witness_equalSourceCells` then applies to its two cells. -/
theorem witness_profileOcc_of_alg {f : Lambda}
    (hocc : ∀ i, i < 2 → ∃ ε : ℤˣ,
      bd toep (window (profRows (cellProfile witnessB).2) (witnessA (i + 1)) (witnessE i + 1))
        (window (profCols (cellProfile witnessB).2) (witnessA (i + 1)) (witnessE i + 1)) =
        ((ε : ℤ) : Lambda) * f)
    (hq : bd toep (OccFlags.Qr (profRows (cellProfile witnessB).2) 2 witnessE)
      (OccFlags.Qc (profCols (cellProfile witnessB).2) 2 witnessA) ∉ Ideal.span {f})
    (hin : ∀ i, i ≤ 2 → innerMinor toep (OccFlags.Qr (profRows (cellProfile witnessB).2) 2 witnessE)
      (OccFlags.Qc (profCols (cellProfile witnessB).2) 2 witnessA) witnessA witnessE i ∉
      Ideal.span {f}) :
    ∃ O : ProfileOcc (cellProfile witnessB).2 f 5, O.r = 2 := by
  refine ⟨⟨2, witnessA, witnessE, witness_occFlags, by norm_num, fun i hi => ?_, hocc, hq, hin⟩,
    rfl⟩
  interval_cases i <;> decide

/-- Every occurrence of a prime of span `5` on the profile of the witness starts at `3` or `9`. -/
theorem witness_starts {n : ℕ} {PF : Profile n} (hv : ∃ v, witnessB = translate v PF.cells)
    {f : Lambda} (O : ProfileOcc PF f 5) {j : ℕ} (hj1 : 1 ≤ j) (hj : j ≤ O.r) :
    O.a j = 3 ∨ O.a j = 9 := by
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  have hi : i < O.r := by omega
  have hc := O.flags.comp i hi
  have ei : O.e i = O.a (i + 1) + 5 := O.e_eq i hi
  have hlt : O.e i < O.e O.r := O.flags.e_lt hi le_rfl
  have hel : O.e O.r = Prof.span PF := O.flags.e_last
  have hapos := O.flags.cols_pos _ (O.flags.a_mem hi).1
  have hspan : Prof.span PF = 17 := by rw [← span_cells_of_translate hv]; exact witness_facts.2.1
  obtain ⟨h0, hpos, hend⟩ := heights_of_isPosComp PF hv hapos (by omega) hc
  rw [ei] at hpos hend
  have := witness_facts.2.2.2.1 (O.a (i + 1)) (by omega) hapos h0 hend
  rcases this with ⟨jj, hjj1, hjj2, hjj3⟩ | h
  · have := hpos jj hjj2 (by omega)
    omega
  · exact h

/-- **`equalSourceCells` on the witness.**  For every `ProfileOcc` of a prime of span `5` on the
profile of `ω ∘ A`, two consecutive occurrences have the same child board; the hypotheses
`GridBase` and the equality of the outer bits at the two cells are discharged. -/
theorem witness_equalSourceCells {f : Lambda} (O : ProfileOcc (cellProfile witnessB).2 f 5)
    {k : ℕ} (hk : k + 1 < O.r)
    {LYl LYr : Matrix (Fin (5 + 1)) (Fin (5 + 1)) LambdaField}
    {CYl IYl CYr IYr : Finset (Fin (5 + 1))}
    (hl : IsChildBoard O.mate k LYl CYl IYl) (hr : IsChildBoard O.mate (k + 1) LYr CYr IYr) :
    LYl = LYr := by
  have hω := witness_legal
  obtain ⟨s0, t0, hph⟩ := MarkedInner.IsLegal.exists_hasPhases hω
  obtain ⟨⟨hs0, -, ht0, -⟩, -⟩ := MarkedInner.HasPhases.facts hω hph
  obtain ⟨s1, rfl⟩ := Int.eq_ofNat_of_zero_le hs0
  obtain ⟨t1, rfl⟩ := Int.eq_ofNat_of_zero_le ht0
  have hwid := witness_width
  have hNB : GridBase witnessB 3 chartFigureInner.width 5 := by
    intro k hk1 hk2 hk3
    rw [hwid]
    exact Or.inl (witness_facts.2.2.1 k (by omega) hk1 hk3)
  have hports := witness_facts.2.2.2.2
  refine equalSourceCells_composite (A := witnessOuter) hω witness_period (by norm_num) hph
    witness_connected witness_facts.1 witness_cells hNB (by rw [hwid]) O hk (fun i i' h1 h2 => ?_)
    hl hr
  have s1 := witness_starts witness_cells O (j := k + 1) (by omega) (by omega)
  have s2 := witness_starts witness_cells O (j := k + 2) (by omega) (by omega)
  have lt := O.flags.a_inc k hk
  have hi : i = 1 := by rcases s1 with h | h <;> omega
  have hi' : i' = 3 := by rcases s1 with h | h <;> rcases s2 with h' | h' <;> omega
  subst hi hi'
  exact ⟨⟨hports.1, hports.2.1⟩, hports.2.2.1, hports.2.2.2⟩

end SkewRestorationClock.Strip
