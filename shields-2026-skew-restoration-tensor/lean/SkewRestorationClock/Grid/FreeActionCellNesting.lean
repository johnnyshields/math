/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Grid/FreeActionCellNesting.lean (full module, restored from the slim version for the cell admission closure)
import SkewRestorationClock.Grid.FreeActionNestWords
import SkewRestorationClock.Strip.WordsPorts

/-!
# The words of a one-cell composite and of the row strip, for the cases `VV` and `VH`

Formalizes `shields-2026-skew-restoration-clock.tex`, «Composition from the closed boundary words»
(`eq:ports`, `eq:cap-table`) and «Compensated inputs and the last column» (`lem:free-action`,
`a = t = 1`).

For a legal mark `ω` of case `VV` or `VH` (`ω.case = .b` or `.d`), a one-cell outer `A` and a row strip
`R` of span `N ≥ 2`, the words of `ω ∘ R` and `ω ∘ A` agree on `[1, p + w]` except that the strip has the
column `p + s` (`s` the phase): the first window is that of the inner, and the head of block `1` is
`slotHead` of the same block-`0` lists at the outer bits `(0, 0)` against `(1, 0)`
(`cell_words_cols`, `cell_words_rows`).  Hence the nesting of `cellChild` (`cell_nesting`).  For the
cases `HH`, `HV` the port reads `X_s = x`: the cell has an extra row and the selections are not nested.

Sorry-free.
-/

namespace SkewRestorationClock.Grid

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators SkewRestorationClock.Ribbon
  SkewRestorationClock.Strip SkewRestorationClock.Windows

variable {ω : MarkedInner}

/-- The head lists of the strip at the bits `(0, 0)` against those of the cell at `(1, 0)`: the rows
agree, the columns differ by the phase `s`, for `VV` and `VH`. -/
theorem slotHead_cell_strip (cs : AttachCase) (s t : ℕ) (hcs : cs = .b ∨ (cs = .d ∧ s ≠ t)) (R C : Finset ℕ) :
    (slotHead cs s t R C 0 0).1 = (slotHead cs s t R C 1 0).1 ∧
    (∀ r, r ∈ (slotHead cs s t R C 0 0).2 ↔ (r = s ∨ r ∈ (slotHead cs s t R C 1 0).2)) ∧
    s ∉ (slotHead cs s t R C 1 0).2 := by
  rcases hcs with rfl | ⟨rfl, hst⟩
  · refine ⟨?_, fun r => ?_, ?_⟩
    · ext r; simp [slotHead, rowSlots, rowSlotVal]
    · simp only [slotHead, colSlots, colSlotVal, Finset.mem_union, Finset.mem_filter,
        Finset.mem_singleton]
      by_cases hr : r = s <;> simp [hr]
    · simp [slotHead, colSlots, colSlotVal]
  · refine ⟨?_, fun r => ?_, ?_⟩
    · ext r; simp [slotHead, rowSlots, rowSlotVal]
    · simp only [slotHead, colSlots, colSlotVal, Finset.mem_union, Finset.mem_filter,
        Finset.mem_insert, Finset.mem_singleton]
      by_cases hr : r = s <;> by_cases hrt : r = t <;> simp [hr, hrt, hst, hst.symm]
    · simp [slotHead, colSlots, colSlotVal]

set_option maxHeartbeats 1000000 in
/-- **The word facts of the nesting for a one-cell outer and a row strip.** -/
theorem cell_word_facts {p s t N : ℕ} (hω : ω.IsLegal) (hp : ω.period = p) (hf : 2 ≤ p)
    (hph : ω.HasPhases s t) (hcase : ω.case = .b ∨ (ω.case = .d ∧ s ≠ t)) {A R : Diagram}
    (hA : IsConnectedSkew A) (hR : IsConnectedSkew R) (hspA : span A = 1) (hspR : span R = N)
    (hN : 2 ≤ N) (hRY1 : wordY R 1 = 0) (hRX1 : wordX R 1 = 0) :
    (∀ k, 1 ≤ k → k ≤ p + ω.width →
      (wordY (ω.compose R) k = 1 ↔ (k = p + s ∨ wordY (ω.compose A) k = 1))) ∧
    (∀ k, 1 ≤ k → k ≤ p + ω.width →
      ((k < N * p + ω.width ∧ wordX (ω.compose R) k = 1) ↔
        (k = p + ω.width ∨ (k < p + ω.width ∧ wordX (ω.compose A) k = 1)))) ∧
    wordY (ω.compose A) (p + s) ≠ 1 := by
  obtain ⟨hs, ht, hst⟩ := phases_le hω hph
  have hw := width_lt_of_legal hω hp
  have hsA := span_compose_nat hω hp hA
  have hsR := span_compose_nat hω hp hR
  rw [hspA] at hsA
  rw [hspR] at hsR
  have hCA := hω.isConnectedSkew_compose hA
  have hCR := hω.isConnectedSkew_compose hR
  have hHA := compose_head_eq hω hp hf hph hA (j := 1) (by omega)
  have hHR := compose_head_eq hω hp hf hph hR (j := 1) (by omega)
  have hzero := headLists_zero_compose_eq hω hp hf hph hA hR
  rw [← hzero] at hHR
  have hbA : wordX A 1 = 1 := by rw [← hspA]; exact wordX_span hA
  have hbY : wordY A 1 = 0 := by rw [← hspA]; exact wordY_span hA
  rw [hbA, hbY] at hHA
  rw [hRX1, hRY1] at hHR
  have hcs : ω.case = .b ∨ (ω.case = .d ∧ s ≠ t) := hcase
  obtain ⟨hrows, hcols, hsn⟩ := slotHead_cell_strip ω.case s t hcs
    (headLists (wordX (ω.compose A)) (wordY (ω.compose A)) p ω.width 0).1
    (headLists (wordX (ω.compose A)) (wordY (ω.compose A)) p ω.width 0).2
  -- membership in head lists
  have memX : ∀ (B : Diagram) (r : ℕ), r ≤ ω.width →
      (r ∈ (headLists (wordX B) (wordY B) p ω.width 1).1 ↔ wordX B (1 * p + r) = 1) := by
    intro B r hr; simp [headLists, Finset.mem_filter, Finset.mem_range, Nat.lt_succ_of_le hr]
  have memY : ∀ (B : Diagram) (r : ℕ), r ≤ ω.width →
      (r ∈ (headLists (wordX B) (wordY B) p ω.width 1).2 ↔ wordY B (1 * p + r) = 1) := by
    intro B r hr; simp [headLists, Finset.mem_filter, Finset.mem_range, Nat.lt_succ_of_le hr]
  -- words at a position of the head
  have hXeq : ∀ r, r ≤ ω.width →
      (wordX (ω.compose R) (1 * p + r) = 1 ↔ wordX (ω.compose A) (1 * p + r) = 1) := by
    intro r hr
    rw [← memX _ r hr, ← memX _ r hr, hHA, hHR, hrows]
  have hYeq : ∀ r, r ≤ ω.width →
      (wordY (ω.compose R) (1 * p + r) = 1 ↔
        (r = s ∨ wordY (ω.compose A) (1 * p + r) = 1)) := by
    intro r hr
    rw [← memY _ r hr, ← memY _ r hr, hHA, hHR]
    exact hcols r
  refine ⟨fun k hk1 hk2 => ?_, fun k hk1 hk2 => ?_, ?_⟩
  · by_cases hkp : k < p
    · have h1 := compose_first_words hω hp hA hk1 hkp
      have h2 := compose_first_words hω hp hR hk1 hkp
      rw [h1.2, h2.2]
      constructor
      · intro h; exact Or.inr h
      · rintro (h | h)
        · omega
        · exact h
    · obtain ⟨r, rfl⟩ : ∃ r, k = 1 * p + r := ⟨k - p, by omega⟩
      have hr : r ≤ ω.width := by omega
      rw [hYeq r hr]
      constructor
      · rintro (h | h)
        · exact Or.inl (by omega)
        · exact Or.inr h
      · rintro (h | h)
        · exact Or.inl (by omega)
        · exact Or.inr h
  · by_cases hkp : k < p
    · have h1 := compose_first_words hω hp hA hk1 hkp
      have h2 := compose_first_words hω hp hR hk1 hkp
      rw [h1.1, h2.1]
      have hk3 : k < N * p + ω.width := by
        have : 2 * p ≤ N * p := Nat.mul_le_mul_right p hN
        omega
      constructor
      · rintro ⟨-, h⟩; exact Or.inr ⟨by omega, h⟩
      · rintro (h | ⟨-, h⟩)
        · omega
        · exact ⟨hk3, h⟩
    · obtain ⟨r, rfl⟩ : ∃ r, k = 1 * p + r := ⟨k - p, by omega⟩
      have hr : r ≤ ω.width := by omega
      have hk3 : 1 * p + r < N * p + ω.width := by
        have : 2 * p ≤ N * p := Nat.mul_le_mul_right p hN
        omega
      rw [hXeq r hr]
      by_cases hrw : r = ω.width
      · subst hrw
        have htop : wordX (ω.compose A) (1 * p + ω.width) = 1 := by
          have := wordX_span hCA
          rw [hsA] at this
          exact this
        constructor
        · intro _; exact Or.inl (by omega)
        · intro _; exact ⟨hk3, htop⟩
      · constructor
        · rintro ⟨-, h⟩; exact Or.inr ⟨by omega, h⟩
        · rintro (h | ⟨-, h⟩)
          · omega
          · exact ⟨hk3, h⟩
  · intro h
    have h' : wordY (ω.compose A) (1 * p + s) = 1 := by rw [one_mul]; exact h
    have hmem := (memY _ s hs).2 h'
    rw [hHA] at hmem
    exact hsn hmem

set_option maxHeartbeats 1000000 in
/-- **The nesting of `cellChild` for every legal mark of case `VV` or `VH`, every one-cell outer and
every row strip of span at least `2`.** -/
theorem cell_nesting {p s t N : ℕ} (hω : ω.IsLegal) (hp : ω.period = p) (hf : 2 ≤ p)
    (hph : ω.HasPhases s t) (hcase : ω.case = .b ∨ (ω.case = .d ∧ s ≠ t)) {A R : Diagram}
    (hA : IsConnectedSkew A) (hR : IsConnectedSkew R) (hspA : span A = 1) (hspR : span R = N)
    (hN : 2 ≤ N) (hRY1 : wordY R 1 = 0) (hRX1 : wordX R 1 = 0) :
    ∃ (hSm : Prof.span (cellProfile (ω.compose A)).2 ≤ Prof.span (cellProfile (ω.compose R)).2)
      (cs r : Fin (Prof.span (cellProfile (ω.compose R)).2 + 1)),
      r.val = Prof.span (cellProfile (ω.compose A)).2 ∧
      cs ∉ (Finset.univ.image (Prof.properCol (cellProfile (ω.compose A)).2)).map (castE hSm) ∧
      r ∉ (Finset.univ.image (Prof.properRow (cellProfile (ω.compose A)).2)).map (castE hSm) ∧
      (Finset.univ.image (Prof.properCol (cellProfile (ω.compose R)).2)).filter
        (fun c => c.val ≤ Prof.span (cellProfile (ω.compose A)).2) =
      insert cs ((Finset.univ.image (Prof.properCol (cellProfile (ω.compose A)).2)).map
        (castE hSm)) ∧
      (Finset.univ.image (Prof.properRow (cellProfile (ω.compose R)).2)).filter
        (fun i => i.val ≤ Prof.span (cellProfile (ω.compose A)).2) =
      insert r ((Finset.univ.image (Prof.properRow (cellProfile (ω.compose A)).2)).map
        (castE hSm)) := by
  obtain ⟨hs, ht, hst⟩ := phases_le hω hph
  have hCA := hω.isConnectedSkew_compose hA
  have hCR := hω.isConnectedSkew_compose hR
  have h5 : Prof.span (cellProfile (ω.compose A)).2 = p + ω.width := by
    rw [span_bd hCA, span_compose_nat hω hp hA, hspA, one_mul]
  have h8 : Prof.span (cellProfile (ω.compose R)).2 = N * p + ω.width := by
    rw [span_bd hCR, span_compose_nat hω hp hR, hspR]
  obtain ⟨hY, hX, hcsA⟩ := cell_word_facts hω hp hf hph hcase hA hR hspA hspR hN hRY1 hRX1
  have hNp : 2 * p ≤ N * p := Nat.mul_le_mul_right p hN
  have hSm : Prof.span (cellProfile (ω.compose A)).2 ≤ Prof.span (cellProfile (ω.compose R)).2 := by
    omega
  refine ⟨hSm, ⟨p + s, by omega⟩, ⟨p + ω.width, by omega⟩, by simpa using h5.symm, ?_⟩
  exact nesting_of_words (BA := ω.compose A) (BR := ω.compose R) hCA hCR hSm ⟨p + s, by omega⟩
    ⟨p + ω.width, by omega⟩ (by simp; omega) (by simp; omega) (by simpa using h5.symm)
    (by simpa using hcsA) (by rw [h5]; exact hY) (by rw [h5, h8]; exact hX)

end SkewRestorationClock.Grid
