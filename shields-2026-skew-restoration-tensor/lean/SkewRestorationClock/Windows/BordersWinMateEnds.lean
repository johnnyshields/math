/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Windows/BordersWinMateEnds.lean (closure of lem_windows_chart_source for the nonribbon chain)
import SkewRestorationClock.Windows.BordersWinLowEndsSel
import SkewRestorationClock.Windows.BordersWinUAgreeCell
import SkewRestorationClock.Windows.BordersWinWordsComp
import SkewRestorationClock.Strip.Formula
import SkewRestorationClock.Strip.Bounds

/-!
# The first and last windows of the mate: selection and cuts

Formalizes `shields-2026-skew-restoration-clock.tex`, «Whole components and the two end windows»
(`lem:windows`): "The cuts before `p` from each end hold in the parent", and the selection of the
mate in its first and last `w + 1` positions.

`EndSelAgree PH Q w` says that the selected columns and rows of the proper boards of `PH` and `Q`
agree in the positions `1, …, w` and, through the half-turns, in the positions `span - w, …, span - 1`.
These are the words of the two diagrams in the first and last windows.  From it and the
composite `Q = ω ∘ R`:

* `endSelAgree_of_uAgree`, `Setting.endSelAgree_cell`: `EndSelAgree` from the agreement of the
  inputs below `p` and, for an occurrence of a `Setting`, from the chain (`uAgreeBelow_cell`);
* `lowEnds_of_endSel`: `Strip.LowEnds` of the selection of the proper board of `PH`;
* `heightB_first_of_endSel`: `H_PH(w) = 1`, the cut of the board at `w + 1`;
* `heightB_last_of_endSel`: `H_PH(span - w - 1) = 1`, the cut of the board at `span - w`.

Sorry-free.
-/

namespace SkewRestorationClock.Windows

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Ribbon SkewRestorationClock.Words
  SkewRestorationClock.Domino SkewRestorationClock.Strip Finset PowerSeries

open scoped Classical

variable {n n' : ℕ}

/-- **The first and last `w + 1` positions of the selections of two profiles agree.** -/
structure EndSelAgree (PH : Profile n) (Q : Profile n') (w : ℕ) : Prop where
  col : ∀ k, 1 ≤ k → k ≤ w → (ColAt PH k ↔ ColAt Q k)
  row : ∀ k, 1 ≤ k → k ≤ w → (RowAt PH k ↔ RowAt Q k)
  colR : ∀ k, 1 ≤ k → k ≤ w → (ColAt PH.rotate k ↔ ColAt Q.rotate k)
  rowR : ∀ k, 1 ≤ k → k ≤ w → (RowAt PH.rotate k ↔ RowAt Q.rotate k)

theorem wordY_cells_of_colAt (P : Profile n) {k : ℕ} (hk1 : 1 ≤ k) :
    wordY P.cells k = if ColAt P k then 1 else 0 := by
  rw [Prof.wordY_cells]
  have : (∃ i : Fin (n + 1), P.zeta i = (k : ℤ)) ↔ ColAt P k := by
    rw [exists_zeta_iff_mem P k (by omega), mem_profCols_iff]
    rfl
  simp only [this]

theorem wordX_cells_of_rowAt (P : Profile n) {k : ℕ} (hk1 : 1 ≤ k) (hk : k < Prof.span P) :
    wordX P.cells k = if RowAt P k then 1 else 0 := by
  rw [Prof.wordX_cells]
  have : (∃ i : Fin (n + 1), P.xi i = (k : ℤ)) ↔ RowAt P k := by
    rw [exists_xi_iff_mem P k (by omega), mem_profRows_iff]
    constructor
    · rintro (h | h)
      · exact h
      · omega
    · intro h; exact Or.inl h
  simp only [this]

theorem wordY_cells_span (P : Profile n) : wordY P.cells (Prof.span P) = 0 := by
  have hs : 0 < Prof.span P := by have := P.xi_pos 0; unfold Prof.span; omega
  have hc : span P.cells = Prof.span P := Prof.span_cells
  unfold wordY
  rw [hc, if_neg (by omega), if_neg (lt_irrefl _)]

theorem wordX_cells_span (P : Profile n) : wordX P.cells (Prof.span P) = 1 := by
  have hs : 0 < Prof.span P := by have := P.xi_pos 0; unfold Prof.span; omega
  have hc : span P.cells = Prof.span P := Prof.span_cells
  unfold wordX
  rw [hc, if_neg (by omega), if_neg (lt_irrefl _), if_pos rfl]

/-- The words of two profiles agree in the first window. -/
theorem EndSelAgree.words_first {PH : Profile n} {Q : Profile n'} {w : ℕ} (h : EndSelAgree PH Q w)
    (hwP : w < Prof.span PH) (hwQ : w < Prof.span Q) {k : ℕ} (hk : k ≤ w) :
    wordX PH.cells k = wordX Q.cells k ∧ wordY PH.cells k = wordY Q.cells k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk1
  · exact ⟨by rw [wordX_zero, wordX_zero], by rw [wordY_zero, wordY_zero]⟩
  · rw [wordX_cells_of_rowAt PH hk1 (by omega), wordX_cells_of_rowAt Q hk1 (by omega),
      wordY_cells_of_colAt PH hk1, wordY_cells_of_colAt Q hk1]
    exact ⟨if_congr (h.row k hk1 hk) rfl rfl, if_congr (h.col k hk1 hk) rfl rfl⟩

/-- The words of two profiles agree in the last window. -/
theorem EndSelAgree.words_last {PH : Profile n} {Q : Profile n'} {w : ℕ} (h : EndSelAgree PH Q w)
    (hwP : w < Prof.span PH) (hwQ : w < Prof.span Q) {k : ℕ} (hk : k ≤ w) :
    wordX PH.cells (Prof.span PH - k) = wordX Q.cells (Prof.span Q - k) ∧
      wordY PH.cells (Prof.span PH - k) = wordY Q.cells (Prof.span Q - k) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk1
  · simp only [Nat.sub_zero]
    rw [wordX_cells_span, wordX_cells_span, wordY_cells_span, wordY_cells_span]
    exact ⟨rfl, rfl⟩
  · rw [wordX_cells_of_rowAt PH (by omega) (by omega), wordX_cells_of_rowAt Q (by omega) (by omega),
      wordY_cells_of_colAt PH (by omega), wordY_cells_of_colAt Q (by omega),
      rowAt_span_sub (by omega), rowAt_span_sub (by omega), colAt_span_sub (by omega),
      colAt_span_sub (by omega)]
    exact ⟨if_congr (h.colR k hk1 hk) rfl rfl, if_congr (h.rowR k hk1 hk) rfl rfl⟩

/-- `H(N - k)` from `H(N)` and the words at the last positions. -/
theorem wordHeight_tail (X Y : ℕ → ℤ) (N : ℕ) : ∀ k, k ≤ N →
    wordHeight X Y (N - k) = wordHeight X Y N - ∑ i ∈ range k, (Y (N - i) - X (N - i)) := by
  intro k
  induction k with
  | zero => intro _; simp
  | succ k ih =>
    intro hk
    have h1 := ih (by omega)
    have h2 : wordHeight X Y (N - k) = wordHeight X Y (N - (k + 1)) + (Y (N - k) - X (N - k)) := by
      have : N - k = (N - (k + 1)) + 1 := by omega
      rw [this, wordHeight_succ, ← this]
    rw [Finset.sum_range_succ]
    linarith

/-- **The height at `span - w - 1` of two diagrams with equal last windows.** -/
theorem heightB_tail_eq {B B' : Diagram} (hB : IsConnectedSkew B) (hB' : IsConnectedSkew B')
    {w : ℕ} (hwB : w < span B) (hwB' : w < span B')
    (h : ∀ k, k ≤ w → wordX B (span B - k) = wordX B' (span B' - k) ∧
      wordY B (span B - k) = wordY B' (span B' - k)) :
    heightB B (span B - w - 1) = heightB B' (span B' - w - 1) := by
  have e1 := wordHeight_tail (wordX B) (wordY B) (span B) (w + 1) (by omega)
  have e2 := wordHeight_tail (wordX B') (wordY B') (span B') (w + 1) (by omega)
  have s1 : heightB B (span B) = 0 := heightB_span hB
  have s2 : heightB B' (span B') = 0 := heightB_span hB'
  unfold heightB at s1 s2 ⊢
  have hs : ∑ i ∈ range (w + 1), (wordY B (span B - i) - wordX B (span B - i)) =
      ∑ i ∈ range (w + 1), (wordY B' (span B' - i) - wordX B' (span B' - i)) :=
    Finset.sum_congr rfl fun i hi => by
      have := h i (by have := Finset.mem_range.1 hi; omega)
      rw [this.1, this.2]
  rw [show span B - w - 1 = span B - (w + 1) by omega, show span B' - w - 1 = span B' - (w + 1) by omega,
    e1, e2, s1, s2, hs]

/-- **The height at `w` of two diagrams with equal first windows.** -/
theorem heightB_first_eq {B B' : Diagram} {w : ℕ}
    (h : ∀ k, k ≤ w → wordX B k = wordX B' k ∧ wordY B k = wordY B' k) :
    heightB B w = heightB B' w := by
  unfold heightB wordHeight
  exact Finset.sum_congr rfl fun i hi => by
    have := h i (by have := Finset.mem_range.1 hi; omega)
    rw [this.1, this.2]

theorem EndSelAgree.trans {n'' : ℕ} {A : Profile n} {B : Profile n'} {C : Profile n''} {w : ℕ}
    (h₁ : EndSelAgree A B w) (h₂ : EndSelAgree B C w) : EndSelAgree A C w where
  col k a b := (h₁.col k a b).trans (h₂.col k a b)
  row k a b := (h₁.row k a b).trans (h₂.row k a b)
  colR k a b := (h₁.colR k a b).trans (h₂.colR k a b)
  rowR k a b := (h₁.rowR k a b).trans (h₂.rowR k a b)

theorem EndSelAgree.symm {A : Profile n} {B : Profile n'} {w : ℕ} (h : EndSelAgree A B w) :
    EndSelAgree B A w where
  col k a b := (h.col k a b).symm
  row k a b := (h.row k a b).symm
  colR k a b := (h.colR k a b).symm
  rowR k a b := (h.rowR k a b).symm

/-- **The end selections agree when the inputs agree below `p`**, `w < p`. -/
theorem endSelAgree_of_uAgree {A : Profile n} {B : Profile n'} {p w : ℕ} (hwp : w < p)
    (hwA : w < Prof.span A) (hwB : w < Prof.span B) (hU : UAgreeBelow p A B) :
    EndSelAgree A B w where
  col k h1 h2 := colAt_iff hU.1 h1 (by omega) (by omega) (by omega)
  row k h1 h2 := rowAt_iff hU.1 h1 (by omega) (by omega) (by omega)
  colR k h1 h2 := by
    refine colAt_iff (p := p) (fun j hj => ?_) h1 (by omega) (by rw [span_rotate_eq]; omega)
      (by rw [span_rotate_eq]; omega)
    rw [unitU_rotate, unitU_rotate]; exact hU.2 j hj
  rowR k h1 h2 := by
    refine rowAt_iff (p := p) (fun j hj => ?_) h1 (by omega) (by rw [span_rotate_eq]; omega)
      (by rw [span_rotate_eq]; omega)
    rw [unitU_rotate, unitU_rotate]; exact hU.2 j hj

/-- **The end selections of an occurrence are those of the mate**, from the chain
(`uAgreeBelow_cell`): the first and last `w + 1` positions of the selection of the proper board of
the occurrence `i` are those of the mate. -/
theorem Setting.endSelAgree_cell {p w s : ℕ} {f : Lambda} {n₁ n₂ : ℕ} {P₁ : Profile n₁}
    {P₂ : Profile n₂} (S : Setting p w s f P₁ P₂) (hI : S.InputsC) {i : ℕ}
    (hi : i < S.O₂.r) (hwp : w < p) (hps : p ≤ s) (hpP : p ≤ Prof.span P₂) :
    EndSelAgree (compProfile (S.O₂.flags.comp i hi)) P₂ w := by
  have hsp : Prof.span (compProfile (S.O₂.flags.comp i hi)) = s := by
    rw [span_compProfile]
    have := S.O₂.e_eq i hi
    omega
  exact endSelAgree_of_uAgree hwp (by omega) (by omega) (S.uAgreeBelow_cell hI hi)

section Strip

variable {PH : Profile n} {ω : MarkedInner} {R : Diagram} {p : ℕ}

/-- **`Strip.LowEnds` for the mate from the agreement of the end selections.** -/
theorem lowEnds_of_endSel (hω : ω.IsLegal) (hp : ω.period = p) (hR : IsConnectedSkew R)
    (hwP : ω.width < Prof.span PH)
    (hwQ : ω.width < Prof.span (cellProfile (ω.compose R)).2)
    (h : EndSelAgree PH (cellProfile (ω.compose R)).2 ω.width) :
    LowEnds (Finset.univ.image (Prof.properCol PH)) (Finset.univ.image (Prof.properRow PH))
      ω p R :=
  lowEnds_of_selection PH hω hp hR hwP hwQ h.col h.row h.colR h.rowR

/-- **The first cut of the mate: `H_PH(w) = 1`.** -/
theorem heightB_first_of_endSel (hω : ω.IsLegal) (hp : ω.period = p) (hf : 2 ≤ p)
    (hR : IsConnectedSkew R) (hwP : ω.width < Prof.span PH)
    (hwQ : ω.width < Prof.span (cellProfile (ω.compose R)).2)
    (h : EndSelAgree PH (cellProfile (ω.compose R)).2 ω.width) :
    heightB PH.cells ω.width = 1 := by
  have hC := hω.isConnectedSkew_compose hR
  have hsQ : Prof.span (cellProfile (ω.compose R)).2 = span R * p + ω.width := by
    rw [Domino.span_cellProfile hC, Strip.span_compose_nat hω hp hR]
  have hN : 0 < span R := by
    by_contra h0
    have : span R = 0 := by omega
    rw [this] at hsQ; omega
  rw [heightB_first_eq (B' := (cellProfile (ω.compose R)).2.cells) (fun k hk => h.words_first hwP hwQ hk),
    heightB_cellProfile hC (by rw [Strip.span_compose_nat hω hp hR]; omega)]
  have := heightB_compose_head hω hp hf hR (j := 0) hN
  rw [zero_mul, zero_add] at this
  rw [this, heightB_zero]

/-- **The last cut of the mate: `H_PH(span - w - 1) = 1`.** -/
theorem heightB_last_of_endSel (hω : ω.IsLegal) (hp : ω.period = p) (hf : 2 ≤ p)
    (hR : IsConnectedSkew R) (hwP : ω.width < Prof.span PH)
    (hwQ : ω.width < Prof.span (cellProfile (ω.compose R)).2)
    (h : EndSelAgree PH (cellProfile (ω.compose R)).2 ω.width) :
    heightB PH.cells (Prof.span PH - ω.width - 1) = 1 := by
  have hC := hω.isConnectedSkew_compose hR
  have hsQ : Prof.span (cellProfile (ω.compose R)).2 = span R * p + ω.width := by
    rw [Domino.span_cellProfile hC, Strip.span_compose_nat hω hp hR]
  have hcP := Profile.isConnectedSkew_cells PH
  have hcQ := Profile.isConnectedSkew_cells (cellProfile (ω.compose R)).2
  have e := heightB_tail_eq (B := PH.cells) (B' := (cellProfile (ω.compose R)).2.cells) hcP hcQ
    (w := ω.width) (by rw [Prof.span_cells]; exact hwP) (by rw [Prof.span_cells]; exact hwQ)
    (by
      intro k hk
      have := h.words_last hwP hwQ hk
      have hc1 : span PH.cells = Prof.span PH := Prof.span_cells
      have hc2 : span (cellProfile (ω.compose R)).2.cells =
        Prof.span (cellProfile (ω.compose R)).2 := Prof.span_cells
      rwa [hc1, hc2])
  have hc1 : span PH.cells = Prof.span PH := Prof.span_cells
  have hc2 : span (cellProfile (ω.compose R)).2.cells = Prof.span (cellProfile (ω.compose R)).2 :=
    Prof.span_cells
  rw [hc1, hc2] at e
  rw [e, hsQ, show span R * p + ω.width - ω.width - 1 = span R * p - 1 by omega,
    heightB_cellProfile hC (by rw [Strip.span_compose_nat hω hp hR]; omega)]
  exact heightB_compose_cut hω hp hf hR

end Strip

end SkewRestorationClock.Windows
