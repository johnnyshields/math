/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Strip/WordsCells.lean (closure of lem_windows_chart_source for the nonribbon chain)
import SkewRestorationClock.Strip.WordsPrivate
import SkewRestorationClock.Strip.WordsLowP
import SkewRestorationClock.Strip.WordsWindows
import SkewRestorationClock.Grid.PrivateBitsChain

/-!
# The cells of a row strip carry equal words

Formalizes `shields-2026-skew-restoration-clock.tex`, «Compensated inputs and the last column»
(`lem:strip`: the internal heads of the strip are one neutral choice) and «The whole cell and the
first internal head» (`lem:cell-blocks`: the source cells are translates).

For the composite `ω ∘ R` of a legal mark and a row outer of span `N`, the window
`[a p, a p + p + w]`, `1 ≤ a`, `a + 1 < N`, carries the same words for every such `a`
(`strip_cell_words_eq`): the two heads at `a p` and `(a + 1) p` are the neutral head
(`headLists_row_neutral`), and the private phases between them are those of the inner
(`compose_private_const`, `compose_first_words`).  Hence the selections of the proper board of the
strip on these windows agree (`strip_cell_winSel_eq`).

Sorry-free.
-/

namespace SkewRestorationClock.Strip

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators
  SkewRestorationClock.Domino SkewRestorationClock.Ribbon SkewRestorationClock.Grid

variable {ω : MarkedInner} {s t p : ℕ}

/-- **The internal heads of a row strip are equal** (`eq:ports` with the outer bits `0`). -/
theorem headLists_row_neutral (hω : ω.IsLegal) (hp : ω.period = p) (hf : 2 ≤ p)
    (hph : ω.HasPhases s t) {R : Diagram} (hR : IsConnectedSkew R) {N : ℕ} (hspR : span R = N)
    (hRrow : ∀ i, 1 ≤ i → i ≤ N → wordY R i = 0) {i i' : ℕ} (hi : 1 ≤ i) (hiN : i < N)
    (hi' : 1 ≤ i') (hiN' : i' < N) :
    headLists (wordX (ω.compose R)) (wordY (ω.compose R)) p ω.width i =
      headLists (wordX (ω.compose R)) (wordY (ω.compose R)) p ω.width i' := by
  have hh : ∀ j, 1 ≤ j → j < N →
      headLists (wordX (ω.compose R)) (wordY (ω.compose R)) p ω.width j =
        slotHead ω.case s t
          (headLists (wordX (ω.compose R)) (wordY (ω.compose R)) p ω.width 0).1
          (headLists (wordX (ω.compose R)) (wordY (ω.compose R)) p ω.width 0).2 0 0 := by
    intro j hj hjN
    rw [compose_head_eq hω hp hf hph hR (by omega), wordX_row_eq_zero hR hspR hRrow hj hjN,
      hRrow j hj hjN.le]
  rw [hh i hi hiN, hh i' hi' hiN']

/-- Words of a composite are `0` or `1` up to the span. -/
theorem compose_word_binary (hω : ω.IsLegal) {A : Diagram} (hA : IsConnectedSkew A) {k : ℕ}
    (hk : k ≤ span (ω.compose A)) :
    (wordX (ω.compose A) k = 0 ∨ wordX (ω.compose A) k = 1) ∧
      (wordY (ω.compose A) k = 0 ∨ wordY (ω.compose A) k = 1) :=
  (closedWord_wordX_wordY (hω.isConnectedSkew_compose hA)).binary_le hk

/-- The words at `i p + r`, `r ≤ w`, of the internal blocks `i` of a row strip are those of the
block `1`. -/
theorem strip_head_words_eq (hω : ω.IsLegal) (hp : ω.period = p) (hf : 2 ≤ p)
    (hph : ω.HasPhases s t) {R : Diagram} (hR : IsConnectedSkew R) {N : ℕ} (hspR : span R = N)
    (hRrow : ∀ i, 1 ≤ i → i ≤ N → wordY R i = 0) {i : ℕ} (hi : 1 ≤ i) (hiN : i < N) {r : ℕ}
    (hr : r ≤ ω.width) :
    wordX (ω.compose R) (i * p + r) = wordX (ω.compose R) (1 * p + r) ∧
      wordY (ω.compose R) (i * p + r) = wordY (ω.compose R) (1 * p + r) := by
  have hN : 2 ≤ N := by
    have := Words.span_pos hR; omega
  have hsp := span_compose_nat hω hp hR
  rw [hspR] at hsp
  have hw := width_lt_of_legal hω hp
  have hh := headLists_row_neutral hω hp hf hph hR hspR hRrow hi hiN (i' := 1) le_rfl (by omega)
  simp only [headLists, Prod.mk.injEq] at hh
  obtain ⟨hX, hY⟩ := hh
  have hxm := Finset.ext_iff.1 hX r
  have hym := Finset.ext_iff.1 hY r
  simp only [Finset.mem_filter, Finset.mem_range] at hxm hym
  have b1 := compose_word_binary hω hR (k := i * p + r)
    (by have : (i + 1) * p ≤ N * p := Nat.mul_le_mul_right p hiN; nlinarith)
  have b2 := compose_word_binary hω hR (k := 1 * p + r)
    (by have : 2 * p ≤ N * p := Nat.mul_le_mul_right p hN; nlinarith)
  have hrw : r < ω.width + 1 := by omega
  have hxm'' : wordX (ω.compose R) (i * p + r) = 1 ↔ wordX (ω.compose R) (1 * p + r) = 1 := by
    simpa [hrw] using hxm
  have hym'' : wordY (ω.compose R) (i * p + r) = 1 ↔ wordY (ω.compose R) (1 * p + r) = 1 := by
    simpa [hrw] using hym
  refine ⟨?_, ?_⟩
  · rcases b1.1 with h1 | h1 <;> rcases b2.1 with h2 | h2 <;> rw [h1, h2] at hxm'' <;>
      simp_all
  · rcases b1.2 with h1 | h1 <;> rcases b2.2 with h2 | h2 <;> rw [h1, h2] at hym'' <;>
      simp_all

/-- **The cells of a row strip carry equal words**: for `1 ≤ a`, `1 ≤ a'`, `a + 1 < N`,
`a' + 1 < N` and `x ≤ p + w`, the words at `a p + x` and `a' p + x` agree. -/
theorem strip_cell_words_eq (hω : ω.IsLegal) (hp : ω.period = p) (hf : 2 ≤ p)
    (hph : ω.HasPhases s t) {R : Diagram} (hR : IsConnectedSkew R) {N : ℕ} (hspR : span R = N)
    (hRrow : ∀ i, 1 ≤ i → i ≤ N → wordY R i = 0) {a a' : ℕ} (ha : 1 ≤ a) (haN : a + 1 < N)
    (ha' : 1 ≤ a') (haN' : a' + 1 < N) {x : ℕ} (hx : x ≤ p + ω.width) :
    wordX (ω.compose R) (a * p + x) = wordX (ω.compose R) (a' * p + x) ∧
      wordY (ω.compose R) (a * p + x) = wordY (ω.compose R) (a' * p + x) := by
  have hsp := span_compose_nat hω hp hR
  rw [hspR] at hsp
  have hw := width_lt_of_legal hω hp
  -- reduce to the block 1
  suffices key : ∀ b, 1 ≤ b → b + 1 < N →
      wordX (ω.compose R) (b * p + x) = wordX (ω.compose R) (1 * p + x) ∧
        wordY (ω.compose R) (b * p + x) = wordY (ω.compose R) (1 * p + x) by
    obtain ⟨k1, k2⟩ := key a ha haN
    obtain ⟨l1, l2⟩ := key a' ha' haN'
    exact ⟨k1.trans l1.symm, k2.trans l2.symm⟩
  intro b hb hbN
  by_cases hxp : x < p
  · by_cases hxw : x ≤ ω.width
    · exact strip_head_words_eq hω hp hf hph hR hspR hRrow hb (by omega) hxw
    · have hle : ∀ j, j + 1 < N → j * p + x ≤ span (ω.compose R) := fun j hj => by
        have : (j + 1) * p ≤ N * p := Nat.mul_le_mul_right p (by omega)
        nlinarith
      obtain ⟨c1, c2⟩ := compose_private_const hω hp hf hph hR (j := b) (by omega) hxp (hle b hbN)
      obtain ⟨d1, d2⟩ := compose_private_const hω hp hf hph hR (j := 1) (by omega) hxp
        (hle 1 (by omega))
      exact ⟨c1.trans d1.symm, c2.trans d2.symm⟩
  · obtain ⟨r, hr⟩ : ∃ r, x = p + r := ⟨x - p, by omega⟩
    have e1 : b * p + x = (b + 1) * p + r := by rw [hr]; ring
    have e2 : 1 * p + x = (1 + 1) * p + r := by rw [hr]; ring
    rw [e1, e2]
    have := strip_head_words_eq hω hp hf hph hR hspR hRrow (i := b + 1) (by omega) hbN
      (r := r) (by omega)
    have h2 := strip_head_words_eq hω hp hf hph hR hspR hRrow (i := 1 + 1) (by omega)
      (by omega) (r := r) (by omega)
    exact ⟨this.1.trans h2.1.symm, this.2.trans h2.2.symm⟩

/-- **The window selections of the proper board of a row strip agree on its cells**: for
`1 ≤ a`, `1 ≤ a'`, `a + 1 < N`, `a' + 1 < N`, the selected columns and the selected rows of the
window `[a p, a p + p + w]` are those of `[a' p, a' p + p + w]`. -/
theorem strip_cell_winSel_eq (hω : ω.IsLegal) (hp : ω.period = p) (hf : 2 ≤ p)
    (hph : ω.HasPhases s t) {R : Diagram} (hR : IsConnectedSkew R) {N : ℕ} (hspR : span R = N)
    (hRrow : ∀ i, 1 ≤ i → i ≤ N → wordY R i = 0) {a a' : ℕ} (ha : 1 ≤ a) (haN : a + 1 < N)
    (ha' : 1 ≤ a') (haN' : a' + 1 < N)
    (hw : a * p + (p + ω.width + 1) ≤ Prof.span (cellProfile (ω.compose R)).2 + 1)
    (hw' : a' * p + (p + ω.width + 1) ≤ Prof.span (cellProfile (ω.compose R)).2 + 1) :
    winSel (a * p) (p + ω.width) hw
        (Finset.univ.image (Prof.properCol (cellProfile (ω.compose R)).2)) =
      winSel (a' * p) (p + ω.width) hw'
        (Finset.univ.image (Prof.properCol (cellProfile (ω.compose R)).2)) ∧
    winSel (a * p) (p + ω.width) hw
        (Finset.univ.image (Prof.properRow (cellProfile (ω.compose R)).2)) =
      winSel (a' * p) (p + ω.width) hw'
        (Finset.univ.image (Prof.properRow (cellProfile (ω.compose R)).2)) := by
  have hB := hω.isConnectedSkew_compose hR
  have hsp := strip_span hω hp hR
  rw [hspR] at hsp
  have hx : wordX (cellProfile (ω.compose R)).2.cells = wordX (ω.compose R) :=
    funext fun k => (wordX_cellProfile hB k).symm
  have hy : wordY (cellProfile (ω.compose R)).2.cells = wordY (ω.compose R) :=
    funext fun k => (wordY_cellProfile hB k).symm
  have hpos : 0 < p := by omega
  have h1 : (a + 1) * p ≤ (N - 1) * p := Nat.mul_le_mul_right p (by omega)
  have h1' : (a' + 1) * p ≤ (N - 1) * p := Nat.mul_le_mul_right p (by omega)
  have hNp : (N - 1) * p + p = N * p := by
    obtain ⟨k, rfl⟩ : ∃ k, N = k + 1 := ⟨N - 1, by omega⟩
    simp; ring
  constructor
  · ext j
    simp only [winSel, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [word_iff_mem_properCol _ hw j (by nlinarith), word_iff_mem_properCol _ hw' j (by nlinarith),
      hy]
    have := (strip_cell_words_eq hω hp hf hph hR hspR hRrow ha haN ha' haN' (x := j)
      (by have := j.2; omega)).2
    rw [this]
  · ext j
    simp only [winSel, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [word_iff_mem_properRow _ hw j (by have := j.2; nlinarith),
      word_iff_mem_properRow _ hw' j (by have := j.2; nlinarith), hx]
    have := (strip_cell_words_eq hω hp hf hph hR hspR hRrow ha haN ha' haN' (x := j)
      (by have := j.2; omega)).1
    rw [this]

end SkewRestorationClock.Strip
