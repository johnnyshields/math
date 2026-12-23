/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Strip/WordsCellBlocks.lean (dependency closure of the cell admission)
import SkewRestorationClock.Strip.WordsCellCuts
import SkewRestorationClock.Strip.WordsWindows
import SkewRestorationClock.Strip.NeutralHead

/-!
# Equal blocks of a composite at windows with equal words and base-height ends

Formalizes `shields-2026-skew-restoration-clock.tex`, «The whole cell and the first internal head»
(`lem:cell-blocks`) and «Compensated inputs and the last column» (`lem:strip`, `eq:cap-table`).

For `B = ω ∘ A` with `A` connected of span `M`, two windows `[a p, a p + len]` and
`[a' p, a' p + len]` of its proper board whose words agree and whose two ends are cuts carry
the same block of the projection `projOp m (bdL B)`.

* `neutralHead_translate_compose` (`len = w`): the heads at the windows `a p`, `a' p` agree when
  `heightB A (a - 1) = heightB A a = 1` (and likewise for `a'`) and the outer bits at `a`, `a'`
  agree; this is `neutralHead_translate` for an arbitrary outer.
* `cellBlock_translate_compose` (`len = p + w`): the blocks of size `p + w + 1` at two cells
  `[c p, (c + 1) p + w]`, `[c' p, (c' + 1) p + w]` agree when
  `heightB A (c - 1) = heightB A (c + 1) = 1`
  (cut at both ends of the cell, `isCut_compose_private`, `isCut_compose_head`), likewise for `c'`,
  and the outer bits at `c, c + 1` are those at `c', c' + 1`.

Sorry-free.
-/

namespace SkewRestorationClock.Strip

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators
  SkewRestorationClock.Windows SkewRestorationClock.Ribbon SkewRestorationClock.Grid
  SkewRestorationClock.Domino

variable {ω : MarkedInner} {s' t' p : ℕ}

/-- **Windows of the proper board of a composite with equal words have equal selections.** -/
theorem compose_winSel_eq {A : Diagram} (hω : ω.IsLegal) (hA : IsConnectedSkew A)
    {a a' len : ℕ} (ha : 1 ≤ a) (ha' : 1 ≤ a')
    (hw : a + (len + 1) ≤ Prof.span (cellProfile (ω.compose A)).2 + 1)
    (hw' : a' + (len + 1) ≤ Prof.span (cellProfile (ω.compose A)).2 + 1)
    (hs : a + len < Prof.span (cellProfile (ω.compose A)).2)
    (hs' : a' + len < Prof.span (cellProfile (ω.compose A)).2)
    (hwords : ∀ x, x ≤ len → wordX (ω.compose A) (a + x) = wordX (ω.compose A) (a' + x) ∧
      wordY (ω.compose A) (a + x) = wordY (ω.compose A) (a' + x)) :
    winSel a len hw (Finset.univ.image (Prof.properCol (cellProfile (ω.compose A)).2)) =
      winSel a' len hw' (Finset.univ.image (Prof.properCol (cellProfile (ω.compose A)).2)) ∧
    winSel a len hw (Finset.univ.image (Prof.properRow (cellProfile (ω.compose A)).2)) =
      winSel a' len hw' (Finset.univ.image (Prof.properRow (cellProfile (ω.compose A)).2)) := by
  have hB := hω.isConnectedSkew_compose hA
  have hx : wordX (cellProfile (ω.compose A)).2.cells = wordX (ω.compose A) :=
    funext fun k => (wordX_cellProfile hB k).symm
  have hy : wordY (cellProfile (ω.compose A)).2.cells = wordY (ω.compose A) :=
    funext fun k => (wordY_cellProfile hB k).symm
  constructor
  · ext j
    simp only [winSel, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [word_iff_mem_properCol _ hw j (by omega), word_iff_mem_properCol _ hw' j (by omega), hy]
    rw [(hwords j (by have := j.2; omega)).2]
  · ext j
    simp only [winSel, Finset.mem_filter, Finset.mem_univ, true_and]
    have := j.2
    rw [word_iff_mem_properRow _ hw j (by omega), word_iff_mem_properRow _ hw' j (by omega), hx]
    rw [(hwords j (by omega)).1]

/-- **`neutralHead_translate` for an arbitrary outer.**  The heads at the windows `a p`, `a' p`
agree when both ends of each window are cuts (base heights `heightB A (a - 1) = heightB A a = 1`)
and the outer bits agree. -/
theorem neutralHead_translate_compose (hω : ω.IsLegal) (hp : ω.period = p) (hf : 2 ≤ p)
    (hph : ω.HasPhases s' t') {A : Diagram} (hA : IsConnectedSkew A) {M : ℕ} (hspA : span A = M)
    {a a' : ℕ} (ha1 : 1 ≤ a) (haM : a < M) (ha1' : 1 ≤ a') (haM' : a' < M)
    (hb1 : heightB A (a - 1) = 1) (hb2 : heightB A a = 1)
    (hb1' : heightB A (a' - 1) = 1) (hb2' : heightB A a' = 1)
    (hX : wordX A a = wordX A a') (hY : wordY A a = wordY A a') :
    neutralHead ω A p a = neutralHead ω A p a' := by
  have hsp := strip_span hω hp hA
  rw [hspA] at hsp
  have hw0 := width_lt_of_legal hω hp
  have hp0 : 0 < p := by omega
  have e1 : a * p ≤ M * p := Nat.mul_le_mul_right p haM.le
  have e1' : a' * p ≤ M * p := Nat.mul_le_mul_right p haM'.le
  have e2 : (a + 1) * p ≤ M * p := Nat.mul_le_mul_right p haM
  have e2' : (a' + 1) * p ≤ M * p := Nat.mul_le_mul_right p haM'
  have f1 : (a + 1) * p = a * p + p := by ring
  have f1' : (a' + 1) * p = a' * p + p := by ring
  have hw : a * p + (ω.width + 1) ≤ Prof.span (cellProfile (ω.compose A)).2 + 1 := by omega
  have hw' : a' * p + (ω.width + 1) ≤ Prof.span (cellProfile (ω.compose A)).2 + 1 := by omega
  have hpa : 1 ≤ a * p := Nat.mul_pos (by omega) hp0
  have hpa' : 1 ≤ a' * p := Nat.mul_pos (by omega) hp0
  obtain ⟨hL, h0, -⟩ := bdL_facts (ω.compose A)
  have k1 : IsCut (bdL (ω.compose A)) (a * p) := by
    have := isCut_compose_private hω hp hf hA (j := a - 1) (by omega) hb1
    rwa [Nat.sub_add_cancel ha1] at this
  have k2 : IsCut (bdL (ω.compose A)) (a * p + (ω.width + 1)) := by
    have := isCut_compose_head hω hp hf hA (j := a) (by omega) hb2
    rwa [Nat.add_assoc] at this
  have k1' : IsCut (bdL (ω.compose A)) (a' * p) := by
    have := isCut_compose_private hω hp hf hA (j := a' - 1) (by omega) hb1'
    rwa [Nat.sub_add_cancel ha1'] at this
  have k2' : IsCut (bdL (ω.compose A)) (a' * p + (ω.width + 1)) := by
    have := isCut_compose_head hω hp hf hA (j := a') (by omega) hb2'
    rwa [Nat.add_assoc] at this
  obtain ⟨hC, hI⟩ := compose_winSel_eq hω hA (len := ω.width) hpa hpa' hw hw' (by omega)
    (by omega) (fun x hx => compose_head_words_eq hω hp hf hph hA (by omega) (by omega) hX hY hx)
  exact neutral_eq_of_windows hL h0 hw hw' k1 k2 k1' k2' hC hI

/-- **The blocks of two cells agree.**  The block of size `p + w + 1` of the projection of the
board of `ω ∘ A` at the cells `[c p, (c + 1) p + w]` and `[c' p, (c' + 1) p + w]` agree, when both
cells are cut at their ends (`heightB A (c - 1) = heightB A (c + 1) = 1`, same for `c'`) and the
outer bits at `c, c + 1` are those at `c', c' + 1`. -/
theorem cellBlock_translate_compose (hω : ω.IsLegal) (hp : ω.period = p) (hf : 2 ≤ p)
    (hph : ω.HasPhases s' t') {A : Diagram} (hA : IsConnectedSkew A) {M : ℕ} (hspA : span A = M)
    {c c' : ℕ} (hc1 : 1 ≤ c) (hcM : c + 1 < M) (hc1' : 1 ≤ c') (hcM' : c' + 1 < M)
    (hb1 : heightB A (c - 1) = 1) (hb2 : heightB A (c + 1) = 1)
    (hb1' : heightB A (c' - 1) = 1) (hb2' : heightB A (c' + 1) = 1)
    (hX : wordX A c = wordX A c') (hY : wordY A c = wordY A c')
    (hX1 : wordX A (c + 1) = wordX A (c' + 1)) (hY1 : wordY A (c + 1) = wordY A (c' + 1)) :
    Operators.blk (projOp (Prof.span (cellProfile (ω.compose A)).2) (bdL (ω.compose A)) jtSeries)
        (c * p) (c * p) (p + ω.width + 1) =
      Operators.blk (projOp (Prof.span (cellProfile (ω.compose A)).2) (bdL (ω.compose A)) jtSeries)
        (c' * p) (c' * p) (p + ω.width + 1) := by
  have hsp := strip_span hω hp hA
  rw [hspA] at hsp
  have hw0 := width_lt_of_legal hω hp
  have hp0 : 0 < p := by omega
  have e2 : (c + 2) * p ≤ M * p := Nat.mul_le_mul_right p (by omega)
  have e2' : (c' + 2) * p ≤ M * p := Nat.mul_le_mul_right p (by omega)
  have f1 : (c + 2) * p = c * p + 2 * p := by ring
  have f1' : (c' + 2) * p = c' * p + 2 * p := by ring
  have g1 : (c + 1) * p = c * p + p := by ring
  have g1' : (c' + 1) * p = c' * p + p := by ring
  have hw : c * p + (p + ω.width + 1) ≤ Prof.span (cellProfile (ω.compose A)).2 + 1 := by omega
  have hw' : c' * p + (p + ω.width + 1) ≤ Prof.span (cellProfile (ω.compose A)).2 + 1 := by omega
  have hpa : 1 ≤ c * p := Nat.mul_pos (by omega) hp0
  have hpa' : 1 ≤ c' * p := Nat.mul_pos (by omega) hp0
  obtain ⟨hL, h0, -⟩ := bdL_facts (ω.compose A)
  have k1 : IsCut (bdL (ω.compose A)) (c * p) := by
    have := isCut_compose_private hω hp hf hA (j := c - 1) (by omega) hb1
    rwa [Nat.sub_add_cancel hc1] at this
  have k2 : IsCut (bdL (ω.compose A)) (c * p + (p + ω.width + 1)) := by
    have := isCut_compose_head hω hp hf hA (j := c + 1) (by omega) hb2
    rwa [g1, show (c * p + p + ω.width + 1) = c * p + (p + ω.width + 1) by ring] at this
  have k1' : IsCut (bdL (ω.compose A)) (c' * p) := by
    have := isCut_compose_private hω hp hf hA (j := c' - 1) (by omega) hb1'
    rwa [Nat.sub_add_cancel hc1'] at this
  have k2' : IsCut (bdL (ω.compose A)) (c' * p + (p + ω.width + 1)) := by
    have := isCut_compose_head hω hp hf hA (j := c' + 1) (by omega) hb2'
    rwa [g1', show (c' * p + p + ω.width + 1) = c' * p + (p + ω.width + 1) by ring] at this
  obtain ⟨hC, hI⟩ := compose_winSel_eq hω hA (len := p + ω.width) hpa hpa' hw hw' (by omega)
    (by omega) (fun x hx => compose_cell_words_eq hω hp hf hph hA (by omega) (by omega)
      hX hY hX1 hY1 hx)
  exact neutral_eq_of_windows (w := p + ω.width) hL h0 hw hw' k1 k2 k1' k2' hC hI

/-- **The two heads of a cell are translates.**  The heads at the cell start `c p` and at the cell
end `(c + 1) p` agree, entry by entry, with those of the cell `c'` (the sub-blocks at the offsets `0`
and `p` of the equal blocks of `cellBlock_translate_compose`).  The start head and the end head of one
cell differ in general (outer bits `(0, 1)` and `(1, 0)`). -/
theorem neutralHead_cell_translate (hω : ω.IsLegal) (hp : ω.period = p) (hf : 2 ≤ p)
    (hph : ω.HasPhases s' t') {A : Diagram} (hA : IsConnectedSkew A) {M : ℕ} (hspA : span A = M)
    {c c' : ℕ} (hc1 : 1 ≤ c) (hcM : c + 1 < M) (hc1' : 1 ≤ c') (hcM' : c' + 1 < M)
    (hb1 : heightB A (c - 1) = 1) (hb2 : heightB A (c + 1) = 1)
    (hb1' : heightB A (c' - 1) = 1) (hb2' : heightB A (c' + 1) = 1)
    (hX : wordX A c = wordX A c') (hY : wordY A c = wordY A c')
    (hX1 : wordX A (c + 1) = wordX A (c' + 1)) (hY1 : wordY A (c + 1) = wordY A (c' + 1)) :
    neutralHead ω A p c = neutralHead ω A p c' ∧
      neutralHead ω A p (c + 1) = neutralHead ω A p (c' + 1) := by
  have E := cellBlock_translate_compose hω hp hf hph hA hspA hc1 hcM hc1' hcM' hb1 hb2 hb1' hb2'
    hX hY hX1 hY1
  have hw := width_lt_of_legal hω hp
  constructor
  · ext i j
    have := congrFun (congrFun E ⟨i, by omega⟩) ⟨j, by omega⟩
    simpa [neutralHead, Operators.blk] using this
  · ext i j
    have := congrFun (congrFun E ⟨p + i, by omega⟩) ⟨p + j, by omega⟩
    have e1 : (c + 1) * p = c * p + p := by ring
    have e2 : (c' + 1) * p = c' * p + p := by ring
    simp only [neutralHead, Operators.blk, Matrix.of_apply, e1, e2] at this ⊢
    simpa [Nat.add_assoc] using this

end SkewRestorationClock.Strip
