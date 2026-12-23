/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Windows.BordersWinHeadLayoutG
import SkewRestorationClock.Windows.BordersWinNativeComposite
import SkewRestorationClock.Ribbon.CapTable
import SkewRestorationClock.Probes.NonribbonHeads
import SkewRestorationClock.Cell.HeadLayoutP
import SkewRestorationClock.Grid.ThinCuts

/-!
# Every internal head of a composition board lies between its caps

Formalizes `shields-2026-skew-restoration-clock.tex`, «Whole components and the two end windows»
(`lem:windows`) and the cap table of «The end inclusions for ribbon outers» (`eq:cap-table`).

For a board `P` with `ω.compose A = translate v P.cells` the head `j` of its words is the head of
the block `0` with the two variable slots reset to the outer bits `(x_j, y_j) ∈ {0, 1}²`
(`compose_head_eq`).  The initial head has the bits `(0, 1)` and the terminal head `(1, 0)`, and
the rows (columns) of `slotHead` increase (decrease) from the bits `(0, 1)` to `(1, 0)`
(`slotHead_rows_mono`, `slotHead_cols_mono`).  `flagFreeG_of_composite` turns this into the four
selection conditions `FlagFreeG` at every head `1 ≤ j < span A`, and
`firstHeadBetween_of_composite` into `Cell.FirstHeadBetween` for every profile of the board.  No
property of the outer other than connectedness, and no property of the mark other than legality,
is used.

Sorry-free.
-/

namespace SkewRestorationClock.Ribbon

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators
  SkewRestorationClock.Windows SkewRestorationClock.Cell SkewRestorationClock.Strip

theorem slotHead_rows_mono (cs : AttachCase) (s t : ℕ) (R C : Finset ℕ) {x y : ℤ}
    (hx : x = 0 ∨ x = 1) (hy : y = 0 ∨ y = 1) :
    (slotHead cs s t R C 0 1).1 ⊆ (slotHead cs s t R C x y).1 ∧
      (slotHead cs s t R C x y).1 ⊆ (slotHead cs s t R C 1 0).1 := by
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
    cases cs <;> refine ⟨fun r hr => ?_, fun r hr => ?_⟩ <;>
    simp only [slotHead, rowSlots, colSlots, rowSlotVal, colSlotVal, Finset.mem_union,
      Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty] at hr ⊢ <;>
    grind

theorem slotHead_cols_mono (cs : AttachCase) (s t : ℕ) (R C : Finset ℕ) {x y : ℤ}
    (hx : x = 0 ∨ x = 1) (hy : y = 0 ∨ y = 1) :
    (slotHead cs s t R C 1 0).2 ⊆ (slotHead cs s t R C x y).2 ∧
      (slotHead cs s t R C x y).2 ⊆ (slotHead cs s t R C 0 1).2 := by
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
    cases cs <;> refine ⟨fun r hr => ?_, fun r hr => ?_⟩ <;>
    simp only [slotHead, rowSlots, colSlots, rowSlotVal, colSlotVal, Finset.mem_union,
      Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty] at hr ⊢ <;>
    grind

variable {n : ℕ} {ω : MarkedInner} {p : ℕ}

/-- **`FlagFreeG` at every internal head of a composition board.** -/
theorem flagFreeG_of_composite (P : Profile n) (hω : ω.IsLegal) (hp : ω.period = p)
    (hf : 2 ≤ p) {A : Diagram} (hA : IsConnectedSkew A)
    (hv : ∃ v, ω.compose A = translate v P.cells) {j : ℕ} (hj1 : 1 ≤ j) (hjM : j < span A) :
    FlagFreeG p ω.width (span A) (profRows P) (profCols P) j := by
  obtain ⟨v, hv'⟩ := hv
  obtain ⟨s, t, hph⟩ := hω.exists_hasPhases
  obtain ⟨⟨hs0, -, ht0, -⟩, -⟩ := MarkedInner.HasPhases.facts hω hph
  lift s to ℕ using hs0
  lift t to ℕ using ht0
  have hw := width_lt_of_legal hω hp
  have hspP : Prof.span P = span A * p + ω.width :=
    prof_span_of_composite hω hp hA (eq_translate_symm hv')
  have hcP : IsConnectedSkew P.cells := Profile.isConnectedSkew_cells P
  set R0 := (headLists (wordX (ω.compose A)) (wordY (ω.compose A)) p ω.width 0).1
  set C0 := (headLists (wordX (ω.compose A)) (wordY (ω.compose A)) p ω.width 0).2
  have hH : ∀ k, k ≤ span A → headLists (wordX P.cells) (wordY P.cells) p ω.width k =
      slotHead ω.case s t R0 C0 (wordX A k) (wordY A k) := fun k hk =>
    (headLists_cells_eq P hω hp hA hv' hk).trans (compose_head_eq hω hp hf hph hA hk)
  have hbin := fun k => word_binary hA k
  have mono_r := fun k => slotHead_rows_mono ω.case s t R0 C0 (hbin k).1 (hbin k).2
  have mono_c := fun k => slotHead_cols_mono ω.case s t R0 C0 (hbin k).1 (hbin k).2
  have e0 : wordX A 0 = 0 ∧ wordY A 0 = 1 := by
    simp [wordX, wordY]
  have eM : wordX A (span A) = 1 ∧ wordY A (span A) = 0 := by
    have hspn : 0 < span A := by omega
    simp [wordX, wordY, hspn.ne']
  have hr : ∀ k, k ≤ Prof.span P → ((wordX P.cells k = 1 ∧ k ≠ Prof.span P) ↔ k ∈ profRows P) :=
    fun k hk => by
      exact row_iff_flags P hk
  have hc : ∀ k, k ≤ Prof.span P → ((wordY P.cells k = 1 ∧ k ≠ 0) ↔ k ∈ profCols P) :=
    fun k hk => col_iff_flags P (k := k) hk
  -- membership in the head lists
  have memr : ∀ k r, k ≤ span A → (r ∈ (headLists (wordX P.cells) (wordY P.cells) p ω.width k).1 ↔
      r ≤ ω.width ∧ wordX P.cells (k * p + r) = 1) := fun k r _ => by
    unfold headLists; simp only [Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨by omega, h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨by omega, h2⟩
  have memc : ∀ k r, k ≤ span A → (r ∈ (headLists (wordX P.cells) (wordY P.cells) p ω.width k).2 ↔
      r ≤ ω.width ∧ wordY P.cells (k * p + r) = 1) := fun k r _ => by
    unfold headLists; simp only [Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨by omega, h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨by omega, h2⟩
  have hjp : j * p + ω.width < Prof.span P := by
    have := Nat.mul_le_mul_right p (show j + 1 ≤ span A by omega)
    rw [Nat.add_mul, one_mul] at this; omega
  have hj0 : 1 ≤ j * p := Nat.mul_pos (by omega) (by omega)
  have hMp : span A * p + ω.width = Prof.span P := hspP.symm
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x hx hxR
    have h1 := (hr x (by omega)).2 hxR
    have h2 : x ∈ (headLists (wordX P.cells) (wordY P.cells) p ω.width 0).1 :=
      (memr 0 x (Nat.zero_le _)).2 ⟨by omega, by simpa using h1.1⟩
    rw [hH 0 (Nat.zero_le _), e0.1, e0.2] at h2
    have h3 := (mono_r j).1 (by simpa [R0, C0, e0.1, e0.2] using h2)
    rw [← hH j hjM.le] at h3
    have h4 := ((memr j x hjM.le).1 h3).2
    exact (hr (j * p + x) (by omega)).1 ⟨h4, by omega⟩
  · intro x hx hxC
    have h1 := (hc (j * p + x) (by omega)).2 hxC
    have h2 : x ∈ (headLists (wordX P.cells) (wordY P.cells) p ω.width j).2 :=
      (memc j x hjM.le).2 ⟨by omega, h1.1⟩
    rw [hH j hjM.le] at h2
    have h3 := (mono_c j).2 h2
    rw [← e0.1, ← e0.2, ← hH 0 (Nat.zero_le _)] at h3
    have h4 := ((memc 0 x (Nat.zero_le _)).1 h3).2
    by_cases hx0 : x = 0
    · exact Or.inl hx0
    · right
      exact (hc x (by omega)).1 ⟨by simpa using h4, hx0⟩ |> fun h => h
  · intro i hi hiC
    have h1 := (hc (span A * p + i) (by omega)).2 hiC
    have h2 : i ∈ (headLists (wordX P.cells) (wordY P.cells) p ω.width (span A)).2 :=
      (memc (span A) i le_rfl).2 ⟨by omega, h1.1⟩
    rw [hH (span A) le_rfl, eM.1, eM.2] at h2
    have h3 := (mono_c j).1 (by simpa [R0, C0, eM.1, eM.2] using h2)
    rw [← hH j hjM.le] at h3
    have h4 := ((memc j i hjM.le).1 h3).2
    exact (hc (j * p + i) (by omega)).1 ⟨h4, by omega⟩
  · intro i hi hiR hjR
    apply hiR
    have h1 := (hr (j * p + i) (by omega)).2 hjR
    have h2 : i ∈ (headLists (wordX P.cells) (wordY P.cells) p ω.width j).1 :=
      (memr j i hjM.le).2 ⟨by omega, h1.1⟩
    rw [hH j hjM.le] at h2
    have h3 := (mono_r j).2 h2
    rw [← eM.1, ← eM.2, ← hH (span A) le_rfl] at h3
    have h4 := ((memr (span A) i le_rfl).1 h3).2
    exact (hr (span A * p + i) (by omega)).1 ⟨h4, by omega⟩

/-- **`Cell.FirstHeadBetween` at every internal head of a composition board**, for every profile
of the board. -/
theorem firstHeadBetween_of_composite (Q : Profile n) (hω : ω.IsLegal) (hp : ω.period = p)
    (hf : 2 ≤ p) {A : Diagram} (hA : IsConnectedSkew A)
    (hv : ∃ v, ω.compose A = translate v Q.cells) {j : ℕ} (hj1 : 1 ≤ j) (hjM : j < span A)
    {r : ℕ} (PH : Profile (r + 1)) (u : ℤ × ℤ) (hH : Q.cells = translate u PH.cells)
    (hw0 : 0 + (ω.width + 1) ≤ Prof.span PH + 1) (hws : j * p + (ω.width + 1) ≤ Prof.span PH + 1)
    (hbm : span A * p + ω.width = Prof.span PH) :
    Cell.FirstHeadBetween (Finset.univ.image (Prof.properCol PH))
      (Finset.univ.image (Prof.properRow PH)) (j * p) (span A * p) ω.width hbm hw0 hws := by
  obtain ⟨v, hv'⟩ := hv
  have hspQ : Prof.span Q = span A * p + ω.width :=
    prof_span_of_composite hω hp hA (eq_translate_symm hv')
  exact firstHeadBetween_of_flagsG (width_lt_of_legal hω hp) Q hspQ hj1 hjM
    (flagFreeG_of_composite Q hω hp hf hA ⟨v, hv'⟩ hj1 hjM) PH u hH hw0 hws hbm

/-- **`Cell.FirstHeadBetween` at every internal head of the half-turn of a composition board.** -/
theorem firstHeadBetween_of_composite_rotate (Q : Profile n) (hω : ω.IsLegal)
    (hp : ω.period = p) (hf : 2 ≤ p) {A : Diagram} (hA : IsConnectedSkew A)
    (hv : ∃ v, SkewGluing.rotate (ω.compose A) = translate v Q.cells) {j : ℕ} (hj1 : 1 ≤ j)
    (hjM : j < span A) {r : ℕ} (PH : Profile (r + 1)) (u : ℤ × ℤ)
    (hH : Q.cells = translate u PH.cells) (hw0 : 0 + (ω.width + 1) ≤ Prof.span PH + 1)
    (hws : j * p + (ω.width + 1) ≤ Prof.span PH + 1)
    (hbm : span A * p + ω.width = Prof.span PH) :
    Cell.FirstHeadBetween (Finset.univ.image (Prof.properCol PH))
      (Finset.univ.image (Prof.properRow PH)) (j * p) (span A * p) ω.width hbm hw0 hws := by
  have hne : A.Nonempty := hA.2.1
  have hrot : ω.rotate.compose (SkewGluing.rotate A) = SkewGluing.rotate (ω.compose A) :=
    MarkedInner.rotate_compose hne ω
  have hspan : span (SkewGluing.rotate A) = span A := span_rotate
  have hwr : ω.rotate.width = ω.width := MarkedInner.width_rotate ω
  have key := firstHeadBetween_of_composite (ω := ω.rotate) (p := p) Q
    (MarkedInner.isLegal_rotate hω)
    (by rw [MarkedInner.period_rotate]; exact hp) hf (isConnectedSkew_rotate hA)
    (by rw [hrot]; exact hv) (j := j) hj1 (by rw [hspan]; exact hjM) PH u hH
    (by rw [hwr]; exact hw0) (by rw [hwr]; exact hws) (by rw [hspan, hwr]; exact hbm)
  exact fhb_conv rfl (by rw [hspan]) hwr.symm key

/-- **`HeadLayoutPAt` with `large` empty at every composition board over every proper legal
chart**: every internal head is free and lies between its caps.  The matched-component clause is
vacuous. -/
theorem headLayoutPAt_of_composite (m : ℕ) (χ : Chart) {p : ℕ} (hχ : IsProperLegalOfPitch χ p)
    {r : ℕ} (PH : Profile (r + 1)) (hv : ∃ v, χ.ω.compose χ.D = translate v PH.cells) :
    HeadLayoutPAt m χ p PH := by
  refine ⟨fun _ _ => False, fun a l h => h.elim, ?_⟩
  intro j hj1 hjM _ hw0 hws hbm
  obtain ⟨-, -, -, hp2, -⟩ := hχ.span_data ⟨0, SkewGluing.translate_zero.symm⟩
  exact firstHeadBetween_of_composite PH hχ.1.2.2.2 hχ.2 hp2 hχ.1.1 hv hj1 hjM PH 0
    SkewGluing.translate_zero.symm hw0 hws hbm

/-- The same for the half-turn of the parent. -/
theorem headLayoutPAt_of_composite_rotate (m : ℕ) (χ : Chart) {p : ℕ}
    (hχ : IsProperLegalOfPitch χ p) {r : ℕ} (PH : Profile (r + 1))
    (hv : ∃ v, SkewGluing.rotate (χ.ω.compose χ.D) = translate v PH.cells) :
    HeadLayoutPAt m χ p PH := by
  refine ⟨fun _ _ => False, fun a l h => h.elim, ?_⟩
  intro j hj1 hjM _ hw0 hws hbm
  obtain ⟨-, -, -, hp2, -⟩ := hχ.span_data ⟨0, SkewGluing.translate_zero.symm⟩
  exact firstHeadBetween_of_composite_rotate PH hχ.1.2.2.2 hχ.2 hp2 hχ.1.1 hv hj1 hjM PH 0
    SkewGluing.translate_zero.symm hw0 hws hbm

/-- **Instance**: the thin composite `rowFive ∘ thinOuter` over its own chart (`p = 4`, `w = 1`,
outer span `5`, a nonribbon outer), for every `n`. -/
theorem thinParent_headLayoutPAt (m : ℕ) :
    HeadLayoutPAt m (Chart.mk Grid.thinOuter Grid.rowFive) 4 Grid.thinParentProfile :=
  headLayoutPAt_of_composite m (Chart.mk Grid.thinOuter Grid.rowFive)
    ⟨⟨Grid.thinOuter_connected, by decide +kernel, by decide +kernel, Grid.rowFive_legal⟩,
      Grid.rowFive_period⟩
    Grid.thinParentProfile ⟨(0, -12), Grid.thinParent_eq⟩

/-- **`HeadLayoutPAt` for every mate in the prescribed fiber of the chart** (`thm:fiber`): `H` is
`B ∘_ω E` or the half-turn of such a board, for any connected outer `B` of the span of the outer of
the chart.  `large` is empty. -/
theorem headLayoutPAt_of_fiber (m : ℕ) (χ : Chart) {p : ℕ} (hχ : IsProperLegalOfPitch χ p)
    {r : ℕ} (PH : Profile (r + 1)) (B : Diagram) (hB : IsConnectedSkew B)
    (hBs : span B = span χ.D)
    (hv : (∃ v, χ.ω.compose B = translate v PH.cells) ∨
      (∃ v, SkewGluing.rotate (χ.ω.compose B) = translate v PH.cells)) :
    HeadLayoutPAt m χ p PH := by
  refine ⟨fun _ _ => False, fun a l h => h.elim, ?_⟩
  intro j hj1 hjM _ hw0 hws hbm
  obtain ⟨-, -, -, hp2, -⟩ := hχ.span_data ⟨0, SkewGluing.translate_zero.symm⟩
  have hjM' : j < span B := by rw [hBs]; exact hjM
  have hbm' : span B * p + χ.ω.width = Prof.span PH := by rw [hBs]; exact hbm
  rcases hv with hv | hv
  · exact fhb_conv rfl (by rw [hBs]) rfl
      (firstHeadBetween_of_composite PH hχ.1.2.2.2 hχ.2 hp2 hB hv hj1 hjM' PH 0
        SkewGluing.translate_zero.symm hw0 hws hbm')
  · exact fhb_conv rfl (by rw [hBs]) rfl
      (firstHeadBetween_of_composite_rotate PH hχ.1.2.2.2 hχ.2 hp2 hB hv hj1 hjM' PH 0
        SkewGluing.translate_zero.symm hw0 hws hbm')

end SkewRestorationClock.Ribbon
