/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Compensation/Comp2PairFree.lean (spanning ribbon head inclusions: clock import closure)
import SkewRestorationClock.Compensation.Comp2PairCovered
import SkewRestorationClock.Probes.FreeBetween

/-!
# The free head of the `N = 20` mate

`lem:native-pair`, `prop:admission`: the mate `pairMate` (`p = 3`, `w = 2`, `M = 6`, span `20`) has
one head in no large interval, the head `j = 1`; the free clause of `NonribbonHeadLayout` asks
`Cell.FirstHeadBetween` of the proper board of every profile of that mate at the windows `j p = 3`
and `M p = 18`.

`Cell.FirstHeadBetween` reads only the selections of the board, that is, the words of the mate at
the positions `0, …, 20`; at a concrete mate it is a finite check on the flags.

* `pairMate_firstHeadBetween_one`: `Cell.FirstHeadBetween` of the proper board of every profile
  `PH` with `pairMate.cells = translate v PH.cells`, at the head `1`, with no hypothesis.
* `pair_headLayout_at`, `pair_headLayout_chart`: the head layout of the mate, covered and free
  halves together, with the statement of the body of `NonribbonHeadLayout` at
  `H = pairMate.cells`, `p = 3`, `M = 6`, `w = 2`.

Sorry-free.
-/

namespace SkewRestorationClock.Ribbon

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators
  SkewRestorationClock.Windows SkewRestorationClock.Cell

/-- The rows of the mate: the words of `pairMate.cells` at the positions `0, …, 20`. -/
theorem pairMate_row_iff {k : ℕ} (hk : k ≤ 20) :
    (wordX pairMate.cells k = 1 ∧ k ≠ 20) ↔ k ∈ profRows pairMate := by
  rcases Nat.eq_zero_or_pos k with rfl | h0
  · simp [wordX_zero, pairMate_rows]
  · by_cases h20 : k = 20
    · subst h20; simp [pairMate_rows]
    · rw [pairMate_wordX_eq h0 (by omega)]
      split_ifs with h <;> simp [h, h20]

/-- The columns of the mate: the words of `pairMate.cells` at the positions `0, …, 20`. -/
theorem pairMate_col_iff {k : ℕ} (hk : k ≤ 20) :
    (wordY pairMate.cells k = 1 ∧ k ≠ 0) ↔ k ∈ profCols pairMate := by
  rcases Nat.eq_zero_or_pos k with rfl | h0
  · simp [pairMate_cols]
  · by_cases h20 : k = 20
    · subst h20
      have : wordY pairMate.cells 20 = 0 := by
        have := wordY_cells_span pairMate
        rwa [pairMate_span] at this
      simp [this, pairMate_cols]
    · rw [pairMate_wordY_eq h0]
      split_ifs with h <;> simp [h, h0.ne']

/-- **The free head `1` of the mate lies between its caps**, for every profile of the mate: no
hypothesis. -/
theorem pairMate_firstHeadBetween_one {r : ℕ} (PH : Profile (r + 1)) (v : ℤ × ℤ)
    (hH : pairMate.cells = translate v PH.cells)
    (hw0 : 0 + (2 + 1) ≤ Prof.span PH + 1) (hws : 1 * 3 + (2 + 1) ≤ Prof.span PH + 1)
    (hbm : 6 * 3 + 2 = Prof.span PH) :
    Cell.FirstHeadBetween (Finset.univ.image (Prof.properCol PH))
      (Finset.univ.image (Prof.properRow PH)) (1 * 3) (6 * 3) 2 hbm hw0 hws := by
  have hsp : Prof.span PH = 20 := by omega
  have hc := Profile.isConnectedSkew_cells PH
  have key : ∀ k, k ≤ 20 → wordX PH.cells k = wordX pairMate.cells k ∧
      wordY PH.cells k = wordY pairMate.cells k := fun k hk => by
    rw [hH]
    have hs : k ≤ span PH.cells := by rw [Prof.span_cells]; unfold Prof.span at hsp; omega
    exact ⟨(wordX_translate hc v hs).symm, (wordY_translate hc v hs).symm⟩
  have hR : ∀ k, k ≤ 20 → ((wordX PH.cells k = 1 ∧ k ≠ Prof.span PH) ↔ k ∈ profRows pairMate) :=
    fun k hk => by rw [hsp, (key k hk).1]; exact pairMate_row_iff hk
  have hC : ∀ k, k ≤ 20 → ((wordY PH.cells k = 1 ∧ k ≠ 0) ↔ k ∈ profCols pairMate) :=
    fun k hk => by rw [(key k hk).2]; exact pairMate_col_iff hk
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · intro x hx
    rw [mem_winSel_rows] at hx ⊢
    have h1 := (hR (0 + x) (by omega)).1 hx
    have hx3 := x.isLt
    refine (hR (1 * 3 + x) (by omega)).2 ?_
    obtain ⟨xv, hxv⟩ := x
    interval_cases xv <;> simp [pairMate_rows] at h1 ⊢
  · intro x hx
    rw [mem_winSel_cols] at hx
    have h1 := (hC (1 * 3 + x) (by omega)).1 hx
    have hx3 := x.isLt
    rw [Finset.mem_insert, mem_winSel_cols]
    obtain ⟨xv, hxv⟩ := x
    interval_cases xv
    · left; rfl
    · simp [pairMate_cols] at h1
    · simp [pairMate_cols] at h1
  · intro i hi hmem
    rw [Domino.mem_properCol_iff] at hmem ⊢
    have h1 := (hC (6 * 3 + i) (by omega)).1 (by simpa using hmem)
    refine ⟨?_, by simp⟩
    have := (hC (1 * 3 + i) (by omega)).2 ?_
    · simpa using this.1
    · interval_cases i <;> simp [pairMate_cols] at h1 ⊢
  · intro i hi hmem
    rw [Domino.mem_properRow_iff] at hmem ⊢
    intro h
    apply hmem
    have h2 := (hR (1 * 3 + i) (by omega)).1
      ⟨by simpa using h.1, fun e => h.2 (by apply Fin.ext; simp; omega)⟩
    refine ⟨?_, by simp [Fin.ext_iff]; omega⟩
    have := (hR (6 * 3 + i) (by omega)).2 ?_
    · simpa using this.1
    · interval_cases i <;> simp [pairMate_rows] at h2 ⊢

/-- **The head layout of the mate**, covered and free halves, for the numbers `M = 6`, `w = 2`,
`p = 3` of the mate: the family of intervals `large a l ↔ (a = 2 ∨ a = 4) ∧ l = 1`, every head of an
interval covered, and the one head in no interval (`j = 1`) between its caps. -/
theorem pair_headLayout_at {M w p : ℕ} (hM : M = 6) (hw : w = 2) (hp : p = 3) :
    ∃ large : ℕ → ℕ → Prop,
      (∀ a l, large a l → ∀ j, a ≤ j → j ≤ a + l → CoveredHeadAt' pairMate.cells p w j) ∧
      ∀ j, 1 ≤ j → j < M → (∀ a l, large a l → ¬ (a ≤ j ∧ j ≤ a + l)) →
        ∀ {r : ℕ} (PH : Profile (r + 1)) (v : ℤ × ℤ), pairMate.cells = translate v PH.cells →
          ∀ (hw0 : 0 + (w + 1) ≤ Prof.span PH + 1) (hws : j * p + (w + 1) ≤ Prof.span PH + 1)
            (hbm : M * p + w = Prof.span PH),
            Cell.FirstHeadBetween (Finset.univ.image (Prof.properCol PH))
              (Finset.univ.image (Prof.properRow PH)) (j * p) (M * p) w hbm hw0 hws := by
  subst hM hw hp
  refine ⟨fun a l => (a = 2 ∨ a = 4) ∧ l = 1, ?_, ?_⟩
  · rintro a l ⟨ha | ha, rfl⟩ j h1 h2 <;> subst ha
    · exact pairMate_coveredHeadAt_two h1 h2
    · exact pairMate_coveredHeadAt_four h1 h2
  · intro j hj1 hj6 hfree r PH v hH hw0 hws hbm
    have hj : j = 1 := by
      by_contra hne
      have h2 : 2 ≤ j := by omega
      by_cases hj3 : j ≤ 3
      · exact hfree 2 1 ⟨Or.inl rfl, rfl⟩ ⟨h2, by omega⟩
      · exact hfree 4 1 ⟨Or.inr rfl, rfl⟩ ⟨by omega, by omega⟩
    subst hj
    exact pairMate_firstHeadBetween_one PH v hH hw0 hws hbm

/-- **The body of `NonribbonHeadLayout` at the mate `pairMate.cells`**, for every chart of
pitch `3`, width `2` and `span χ.D = 6`: no hypothesis beyond these three numbers. -/
theorem pair_headLayout_chart (χ : Chart) (p : ℕ) (hp : p = 3) (hD : span χ.D = 6)
    (hw : χ.ω.width = 2) :
    ∃ large : ℕ → ℕ → Prop,
      (∀ a l, large a l → ∀ j, a ≤ j → j ≤ a + l → CoveredHeadAt' pairMate.cells p χ.ω.width j) ∧
      ∀ j, 1 ≤ j → j < span χ.D → (∀ a l, large a l → ¬ (a ≤ j ∧ j ≤ a + l)) →
        ∀ {r : ℕ} (PH : Profile (r + 1)) (v : ℤ × ℤ), pairMate.cells = translate v PH.cells →
          ∀ (hw0 : 0 + (χ.ω.width + 1) ≤ Prof.span PH + 1)
            (hws : j * p + (χ.ω.width + 1) ≤ Prof.span PH + 1)
            (hbm : span χ.D * p + χ.ω.width = Prof.span PH),
            Cell.FirstHeadBetween (Finset.univ.image (Prof.properCol PH))
              (Finset.univ.image (Prof.properRow PH)) (j * p) (span χ.D * p) χ.ω.width hbm hw0
              hws :=
  pair_headLayout_at hD hw hp

end SkewRestorationClock.Ribbon
