/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Windows/BordersWinInnerEnds.lean (spanning ribbon head inclusions)
import SkewRestorationClock.Windows.BordersWinMateEnds
import SkewRestorationClock.Words.Chart

/-!
# The ends of the mate from the inner of a chart

Formalizes `shields-2026-skew-restoration-clock.tex`, «Whole components and the two end windows»
(`lem:windows`): "In particular the inners of all the noncell charts and the cell components
themselves are a single literal diagram `K` up to translation."

`InnerWords p M w B K` says that the closed words of `K` are those of `B` on `[0, p - 1]` and
`[M p, M p + w]` (`innerSel`): `K` is the inner of `B`.  For two diagrams with the same `K`, the
end selections agree (`endSelAgree_of_innerWords`).  For the row strip `ω ∘ R` the statement
`InnerWords` for `K = ω.E` is `chart_inner_words`; for the mate it is the input
(`InnerWords p M w PH.cells ω.E`).

Sorry-free.
-/

namespace SkewRestorationClock.Windows

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Ribbon SkewRestorationClock.Words
  SkewRestorationClock.Domino SkewRestorationClock.Strip

open scoped Classical

/-- **`K` is the inner of `B`**: the closed words of `K` on `[0, p + w]` are those of `B` on
`[0, p - 1]` and `[M p, M p + w]`. -/
def InnerWords (p M w : ℕ) (B K : Diagram) : Prop :=
  ∀ k, k ≤ p + w → wordX K k = innerSel p M (wordX B) k ∧ wordY K k = innerSel p M (wordY B) k

theorem InnerWords.first {p M w : ℕ} {B K : Diagram} (h : InnerWords p M w B K) {k : ℕ} (hk : k < p)
    (hw : k ≤ p + w) : wordX B k = wordX K k ∧ wordY B k = wordY K k := by
  have := h k hw
  rw [innerSel_lt hk, innerSel_lt hk] at this
  exact ⟨this.1.symm, this.2.symm⟩

theorem InnerWords.last {p M w : ℕ} {B K : Diagram} (h : InnerWords p M w B K) (hM : 1 ≤ M) {k : ℕ}
    (hk : k ≤ w) :
    wordX B (M * p + w - k) = wordX K (p + w - k) ∧ wordY B (M * p + w - k) = wordY K (p + w - k) := by
  have := h (p + w - k) (by omega)
  have hpk : ¬ p + w - k < p := by omega
  rw [innerSel_ge (by omega), innerSel_ge (by omega)] at this
  have e : (M - 1) * p + (p + w - k) = M * p + w - k := by
    obtain ⟨m, rfl⟩ : ∃ m, M = m + 1 := ⟨M - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    rw [Nat.add_mul, one_mul]; omega
  rw [e] at this
  exact ⟨this.1.symm, this.2.symm⟩

theorem iff_of_ite_eq {a b : Prop} (h : (if a then (1 : ℤ) else 0) = if b then 1 else 0) :
    a ↔ b := by
  by_cases ha : a <;> by_cases hb : b <;> simp_all

/-- **Two profiles with the same inner `K` have the same end selections.** -/
theorem endSelAgree_of_innerWords {n n' : ℕ} {PH : Profile n} {Q : Profile n'} {p M M' w : ℕ}
    {K : Diagram} (hwp : w < p) (hM : 1 ≤ M) (hM' : 1 ≤ M') (hsP : Prof.span PH = M * p + w)
    (hsQ : Prof.span Q = M' * p + w) (hwP : w < Prof.span PH) (hwQ : w < Prof.span Q)
    (hP : InnerWords p M w PH.cells K) (hQ : InnerWords p M' w Q.cells K) :
    EndSelAgree PH Q w where
  col k h1 h2 := by
    have a := hP.first (k := k) (by omega) (by omega)
    have b := hQ.first (k := k) (by omega) (by omega)
    have hy : wordY PH.cells k = wordY Q.cells k := a.2.trans b.2.symm
    rw [wordY_cells_of_colAt PH h1, wordY_cells_of_colAt Q h1] at hy
    exact iff_of_ite_eq hy
  row k h1 h2 := by
    have a := hP.first (k := k) (by omega) (by omega)
    have b := hQ.first (k := k) (by omega) (by omega)
    have hx : wordX PH.cells k = wordX Q.cells k := a.1.trans b.1.symm
    rw [wordX_cells_of_rowAt PH h1 (by omega), wordX_cells_of_rowAt Q h1 (by omega)] at hx
    exact iff_of_ite_eq hx
  colR k h1 h2 := by
    have a := hP.last hM (k := k) h2
    have b := hQ.last hM' (k := k) h2
    rw [← hsP] at a
    rw [← hsQ] at b
    have hx : wordX PH.cells (Prof.span PH - k) = wordX Q.cells (Prof.span Q - k) :=
      a.1.trans b.1.symm
    rw [wordX_cells_of_rowAt PH (by omega) (by omega),
      wordX_cells_of_rowAt Q (by omega) (by omega)] at hx
    exact (rowAt_span_sub (by omega)).symm.trans ((iff_of_ite_eq hx).trans (rowAt_span_sub (by omega)))
  rowR k h1 h2 := by
    have a := hP.last hM (k := k) h2
    have b := hQ.last hM' (k := k) h2
    rw [← hsP] at a
    rw [← hsQ] at b
    have hy : wordY PH.cells (Prof.span PH - k) = wordY Q.cells (Prof.span Q - k) :=
      a.2.trans b.2.symm
    rw [wordY_cells_of_colAt PH (by omega), wordY_cells_of_colAt Q (by omega)] at hy
    exact (colAt_span_sub (by omega)).symm.trans ((iff_of_ite_eq hy).trans (colAt_span_sub (by omega)))

/-- **The inner of the row strip `ω ∘ R` is `ω.E`** (`chart_inner_words`), for the profile of the
composite. -/
theorem innerWords_composite {ω : MarkedInner} {R : Diagram} {p N : ℕ} (hω : ω.IsLegal)
    (hp : ω.period = p) (hp2 : 2 ≤ p) (hR : IsConnectedSkew R)
    (hχ : (Chart.mk R ω).IsProperLegal) (hN : 2 ≤ N) (hwp : ω.width < p)
    (hspR : span R = N) :
    InnerWords p N ω.width (cellProfile (ω.compose R)).2.cells ω.E := by
  have hC := hω.isConnectedSkew_compose hR
  have hsp : span (ω.compose R) = N * p + ω.width := by
    rw [Strip.span_compose_nat hω hp hR, hspR]
  have hch : (Chart.mk R ω).IsChartOf (ω.compose R) := ⟨(0, 0), by
    ext x
    simp [Chart.parent, SkewGluing.mem_translate, Prod.mk_zero_zero]⟩
  have h := chart_inner_words (χ := Chart.mk R ω) (p := p) (M := N) (w := ω.width) hC hχ hch
    (by simpa [Chart.period] using hp) rfl hp2 hN hwp hsp
  intro k hk
  have := h k hk
  have ex : wordX (cellProfile (ω.compose R)).2.cells = wordX (ω.compose R) :=
    funext fun k => (wordX_cellProfile hC k).symm
  have ey : wordY (cellProfile (ω.compose R)).2.cells = wordY (ω.compose R) :=
    funext fun k => (wordY_cellProfile hC k).symm
  rw [ex, ey]
  exact this

/-- **The end selections of the mate from its inner.**  If the closed words of the mate `PH.cells`
(span `M p + w`, `M ≥ 1`) have the inner `ω.E` (`InnerWords`), then the end selections of the
mate are those of the proper board of the row strip `ω ∘ R`. -/
theorem endSelAgree_of_mateInner {n : ℕ} {PH : Profile n} {ω : MarkedInner} {R : Diagram}
    {p N M : ℕ} (hω : ω.IsLegal) (hp : ω.period = p) (hp2 : 2 ≤ p) (hR : IsConnectedSkew R)
    (hχ : (Chart.mk R ω).IsProperLegal) (hN : 2 ≤ N) (hwp : ω.width < p) (hspR : span R = N)
    (hM : 1 ≤ M) (hsP : Prof.span PH = M * p + ω.width)
    (hP : InnerWords p M ω.width PH.cells ω.E) :
    EndSelAgree PH (cellProfile (ω.compose R)).2 ω.width := by
  have hC := hω.isConnectedSkew_compose hR
  have hsQ : Prof.span (cellProfile (ω.compose R)).2 = N * p + ω.width := by
    rw [Domino.span_cellProfile hC, Strip.span_compose_nat hω hp hR, hspR]
  have hMp : p ≤ M * p := Nat.le_mul_of_pos_left p hM
  have hNp : p ≤ N * p := Nat.le_mul_of_pos_left p (by omega)
  exact endSelAgree_of_innerWords hwp hM (by omega) hsP hsQ (by omega) (by omega) hP
    (innerWords_composite hω hp hp2 hR hχ hN hwp hspR)

/-- **The first and last windows of the mate, selection and cuts**, from its inner: `LowEnds`,
`H_PH(w) = 1` and `H_PH(span - w - 1) = 1` (`= M p - 1` for `span = M p + w`). -/
theorem mateEnds_of_inner {n : ℕ} {PH : Profile n} {ω : MarkedInner} {R : Diagram}
    {p N M : ℕ} (hω : ω.IsLegal) (hp : ω.period = p) (hp2 : 2 ≤ p) (hR : IsConnectedSkew R)
    (hχ : (Chart.mk R ω).IsProperLegal) (hN : 2 ≤ N) (hwp : ω.width < p) (hspR : span R = N)
    (hM : 1 ≤ M) (hsP : Prof.span PH = M * p + ω.width)
    (hP : InnerWords p M ω.width PH.cells ω.E) :
    LowEnds (Finset.univ.image (Prof.properCol PH)) (Finset.univ.image (Prof.properRow PH)) ω p R ∧
      heightB PH.cells ω.width = 1 ∧ heightB PH.cells (M * p - 1) = 1 := by
  have hC := hω.isConnectedSkew_compose hR
  have hsQ : Prof.span (cellProfile (ω.compose R)).2 = N * p + ω.width := by
    rw [Domino.span_cellProfile hC, Strip.span_compose_nat hω hp hR, hspR]
  have hMp : p ≤ M * p := Nat.le_mul_of_pos_left p hM
  have hNp : p ≤ N * p := Nat.le_mul_of_pos_left p (by omega)
  have h := endSelAgree_of_mateInner hω hp hp2 hR hχ hN hwp hspR hM hsP hP
  have hwP : ω.width < Prof.span PH := by omega
  have hwQ : ω.width < Prof.span (cellProfile (ω.compose R)).2 := by omega
  refine ⟨lowEnds_of_endSel hω hp hR hwP hwQ h, heightB_first_of_endSel hω hp hp2 hR hwP hwQ h, ?_⟩
  have := heightB_last_of_endSel hω hp hp2 hR hwP hwQ h
  rwa [show Prof.span PH - ω.width - 1 = M * p - 1 by omega] at this

end SkewRestorationClock.Windows
