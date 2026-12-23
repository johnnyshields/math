-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/CellCut/Saturation/Core/DegreeBound.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/CellCut/Saturation/Core/DegreeBound.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/CellCut/Saturation/Core/DegreeBound.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.CellCut.BoardMatrix
import SkewRibbonPeriod.OrdinaryDegree
import SkewRibbonPeriod.CellCut.Saturation.Core.HessenbergPerm
import SkewRibbonPeriod.CellCut.Saturation.Core.TransportCount

/-!
# The ordinary degree of a physical cut

Formalizes `shields-2026-skew-ribbon-period.tex`, section "Integral cuts with a cell-only proper
interior" (`app:cell-cut`, `thm:cell-cut`), the bound `deg_ord N_t ≤ D_t = s - c_t` of the
subsection "The original unit records and simultaneous cut signs".

The physical cut `N_t` is the sum over rows `i` of the determinants of the board matrix with row
`i` replaced by the shifted marked entries.  A nonzero permutation term of the Hessenberg board
sends the marked row `i` to a column `j ≥ i`, and sends every row in `(i, j]` one step down
(`hessenberg_chain`).  A zero-gap edge `(k + 1, k)` whose common beta lies in `[t, L + t)` has
`i < k + 1 ≤ j`, so it contributes an index-zero entry to every nonzero term; each term therefore
has ordinary degree at most `s` minus the number of such edges.

**Differs from the paper's route.**  The paper reads the bound off the marked interval-cycle
expansion; here it is read directly off the permutation expansion of the marked cofactor sum.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewJacobiNegative Finset MvPolynomial

/-- A polynomial whose monomials all have ordinary degree at most `D`. -/
def OrdDegLe (P : CompleteRing) (D : ℕ) : Prop :=
  ∀ m : ℕ+ →₀ ℕ, P.coeff m ≠ 0 → m.degree ≤ D

theorem OrdDegLe.add {P Q : CompleteRing} {D : ℕ} (hP : OrdDegLe P D) (hQ : OrdDegLe Q D) :
    OrdDegLe (P + Q) D := by
  intro m hm
  have hm : P.coeff m + Q.coeff m ≠ 0 := by simpa using hm
  by_cases h : P.coeff m = 0
  · rw [h, zero_add] at hm; exact hQ m hm
  · exact hP m h

theorem OrdDegLe.sum {ι : Type*} (S : Finset ι) {f : ι → CompleteRing} {D : ℕ}
    (h : ∀ i ∈ S, OrdDegLe (f i) D) : OrdDegLe (∑ i ∈ S, f i) D := by
  intro m hm
  rw [coeff_sum] at hm
  obtain ⟨i, hi, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm
  exact h i hi m hne

theorem OrdDegLe.zsmul_mul {P : CompleteRing} {D : ℕ} (hP : OrdDegLe P D) (z : ℤ) :
    OrdDegLe (z • P) D := by
  intro m hm
  apply hP m
  intro h0
  apply hm
  rw [coeff_smul, h0]; simp

theorem ordDegLe_of_isHomogeneous {P : CompleteRing} {n D : ℕ} (h : P.IsHomogeneous n)
    (hn : n ≤ D) : OrdDegLe P D := by
  intro m hm
  have := h hm
  have e : m.degree = ∑ i ∈ m.support, m i := rfl
  have h2 : m.degree = n := by
    rw [e]; simpa [Finsupp.weight_apply, Finsupp.sum] using this
  omega

open scoped Classical in
/-- The rows `r = k + 1` of the zero-gap edges `(k + 1, k)` whose common beta lies in the window
`[t, L + t)`. -/
noncomputable def windowRows {s : ℕ} (L : ℕ) (X Y : Fin s → ℤ) (t : ℤ) : Finset (Fin s) :=
  Finset.univ.filter fun r =>
    ∃ k : Fin s, (k : ℕ) + 1 = r ∧ X r = Y k ∧ t ≤ Y k ∧ Y k < L + t

/-- The board matrix with row `i` replaced by the shifted marked entries of the cut `t`. -/
noncomputable def markRow {s : ℕ} (L : ℕ) (X Y : Fin s → ℤ) (t : ℤ) (i : Fin s) :
    Fin s → CompleteRing :=
  fun c => if Y c < t ∧ t ≤ X i - L then complete (X i - Y c - L) else 0

/-- The physical cut is the sum over rows of the determinants with that row replaced. -/
theorem physCut_eq_sum_det {s : ℕ} (L : ℕ) (X Y : Fin s → ℤ) (t : ℤ) :
    physCut L X Y t = ∑ i, ((boardMat X Y).updateRow i (markRow L X Y t i)).det := by
  unfold physCut
  apply Finset.sum_congr rfl; intro i _
  rw [det_updateRow_eq_sum_cof]
  apply Finset.sum_congr rfl; intro j _
  unfold markRow boardCof
  split_ifs <;> simp

/-- The index `x_k - y_{σ k}` of a term, shifted by `L` at the marked row `i`. -/
def termIdx {s : ℕ} (L : ℕ) (X Y : Fin s → ℤ) (i : Fin s) (σ : Equiv.Perm (Fin s)) (k : Fin s) :
    ℤ := X k - Y (σ k) - (if k = i then (L : ℤ) else 0)

/-- Once the marked row is marked, the term is the product of `h_{termIdx}`. -/
theorem term_eq_prod_idx {s : ℕ} (L : ℕ) (X Y : Fin s → ℤ) (t : ℤ) (i : Fin s)
    (σ : Equiv.Perm (Fin s)) (hmark : Y (σ i) < t ∧ t ≤ X i - L) :
    ∏ k, ((boardMat X Y).updateRow i (markRow L X Y t i)) k (σ k) =
      ∏ k, complete (termIdx L X Y i σ k) := by
  apply Finset.prod_congr rfl; intro k _
  by_cases hki : k = i
  · subst hki
    simp only [Matrix.updateRow_self, markRow, ite_eq_left_of_eq_true _ _ (eq_true hmark),
      termIdx, ite_true]
  · simp only [Matrix.updateRow_ne hki, boardMat, Matrix.of_apply, termIdx,
      ite_eq_right_of_eq_false _ _ (eq_false hki)]
    congr 1; ring

open scoped Classical in
/-- **Shape of a nonzero term.**  A nonzero permutation term of a replaced-row determinant has
its marked row marked, every index nonnegative, and every window row `r` sent to `r - 1`
(an index-zero entry) with `r` not the marked row. -/
theorem term_shape {s : ℕ} {L : ℕ} (hL : 1 ≤ L) (X Y : Fin s → ℤ) (t : ℤ)
    (hXa : Antitone X) (hYa : Antitone Y)
    (hH : ∀ i j : Fin s, (j : ℕ) + 1 < i → X i < Y j)
    (hgap : ∀ r k : Fin s, (k : ℕ) + 1 = r → X r - Y k < L) (i : Fin s) (σ : Equiv.Perm (Fin s))
    (hz : ∏ k, ((boardMat X Y).updateRow i (markRow L X Y t i)) k (σ k) ≠ 0) :
    (Y (σ i) < t ∧ t ≤ X i - L) ∧ (∀ k, 0 ≤ termIdx L X Y i σ k) ∧
      ∀ r ∈ windowRows L X Y t, (σ r : ℕ) + 1 = r ∧ r ≠ i ∧ termIdx L X Y i σ r = 0 := by
  have hall := Finset.prod_ne_zero_iff.mp hz
  have hi := hall i (Finset.mem_univ _)
  simp only [Matrix.updateRow_self, markRow] at hi
  have hmark : Y (σ i) < t ∧ t ≤ X i - L := by
    by_contra hc; rw [ite_eq_right_of_eq_false _ _ (eq_false hc)] at hi; exact hi rfl
  rw [ite_eq_left_of_eq_true _ _ (eq_true hmark)] at hi
  have hai : 0 ≤ X i - Y (σ i) - L := by
    by_contra hc; exact hi (complete_of_neg (by omega))
  have hk : ∀ k, k ≠ i → 0 ≤ X k - Y (σ k) := by
    intro k hki
    have := hall k (Finset.mem_univ _)
    simp only [Matrix.updateRow_ne hki, boardMat, Matrix.of_apply] at this
    by_contra hc; exact this (complete_of_neg (by omega))
  have hσ : ∀ r : Fin s, (r : ℕ) ≤ σ r + 1 := by
    intro r
    by_cases hri : r = i
    · subst hri
      by_contra hc
      have h1 : ((σ r : Fin s) : ℕ) + 1 < r ∨ (σ r : ℕ) + 1 = r := by omega
      rcases h1 with h1 | h1
      · have := hH r (σ r) h1; omega
      · have := hgap r (σ r) h1; omega
    · by_contra hc
      have := hH r (σ r) (by omega)
      have := hk r hri; omega
  refine ⟨hmark, ?_, ?_⟩
  · intro k
    by_cases hki : k = i
    · subst hki; simp only [termIdx, ite_true]; exact hai
    · simp only [termIdx, ite_eq_right_of_eq_false _ _ (eq_false hki)]
      have := hk k hki; omega
  · intro r hr
    simp only [windowRows, Finset.mem_filter, Finset.mem_univ, true_and] at hr
    obtain ⟨k, hkr, hXr, htk, hkL⟩ := hr
    have hir : (i : ℕ) < r := by
      by_contra hc
      have : X i ≤ X r := hXa (by rw [Fin.le_def]; omega)
      omega
    have hrj : (r : ℕ) ≤ σ i := by
      by_contra hc
      have : Y k ≤ Y (σ i) := hYa (by rw [Fin.le_def]; omega)
      omega
    have hchain := hessenberg_chain σ hσ i (σ i) rfl r hir hrj
    have hσr : σ r = k := Fin.ext (by omega)
    have hri : r ≠ i := fun h => by rw [h] at hir; omega
    refine ⟨hchain, hri, ?_⟩
    simp only [termIdx, ite_eq_right_of_eq_false _ _ (eq_false hri), hσr]
    omega

open scoped Classical in
/-- One permutation term of a replaced-row determinant has ordinary degree at most `s` minus the
number of window rows. -/
theorem term_ordDegLe {s : ℕ} {L : ℕ} (hL : 1 ≤ L) (X Y : Fin s → ℤ) (t : ℤ)
    (hXa : Antitone X) (hYa : Antitone Y)
    (hH : ∀ i j : Fin s, (j : ℕ) + 1 < i → X i < Y j)
    (hgap : ∀ r k : Fin s, (k : ℕ) + 1 = r → X r - Y k < L) (i : Fin s) (σ : Equiv.Perm (Fin s)) :
    OrdDegLe (∏ k, ((boardMat X Y).updateRow i (markRow L X Y t i)) k (σ k))
      (s - (windowRows L X Y t).card) := by
  by_cases hz : ∏ k, ((boardMat X Y).updateRow i (markRow L X Y t i)) k (σ k) = 0
  · rw [hz]; intro m hm; simp at hm
  obtain ⟨hmark, hnn, hW⟩ := term_shape hL X Y t hXa hYa hH hgap i σ hz
  rw [term_eq_prod_idx L X Y t i σ hmark]
  have hhom : (∏ k, complete (termIdx L X Y i σ k)).IsHomogeneous
      (∑ k, if 0 < termIdx L X Y i σ k then 1 else 0) :=
    IsHomogeneous.prod _ _ _ fun k _ => complete_isHomogeneous _
  refine ordDegLe_of_isHomogeneous hhom ?_
  have hsub : (Finset.univ.filter fun k => 0 < termIdx L X Y i σ k) ⊆ (windowRows L X Y t)ᶜ := by
    intro k hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
    simp only [Finset.mem_compl]
    intro hw; have := (hW k hw).2.2; omega
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_compl, Fintype.card_fin] at hcard
  rw [← Finset.card_filter]
  omega

open scoped Classical in
/-- A top term: marked, window rows sent one step down, every other index strictly positive. -/
def IsTopTerm {s : ℕ} (L : ℕ) (X Y : Fin s → ℤ) (t : ℤ) (i : Fin s)
    (σ : Equiv.Perm (Fin s)) : Prop :=
  (Y (σ i) < t ∧ t ≤ X i - L) ∧ (∀ r ∈ windowRows L X Y t, (σ r : ℕ) + 1 = r) ∧
    ∀ k, k ∉ windowRows L X Y t → 0 < termIdx L X Y i σ k

open scoped Classical in
/-- **Equality case of the degree bound.**  A permutation term is nonzero of ordinary degree exactly
`s - c_t` if and only if it is a top term: the forced index-zero sites are used at every window
row, and every other index is strictly positive. -/
theorem term_top_iff {s : ℕ} {L : ℕ} (hL : 1 ≤ L) (X Y : Fin s → ℤ) (t : ℤ)
    (hXa : Antitone X) (hYa : Antitone Y)
    (hH : ∀ i j : Fin s, (j : ℕ) + 1 < i → X i < Y j)
    (hgap : ∀ r k : Fin s, (k : ℕ) + 1 = r → X r - Y k < L) (i : Fin s) (σ : Equiv.Perm (Fin s)) :
    (∏ k, ((boardMat X Y).updateRow i (markRow L X Y t i)) k (σ k) ≠ 0 ∧
        (∑ k, if 0 < termIdx L X Y i σ k then 1 else 0) = s - (windowRows L X Y t).card) ↔
      IsTopTerm L X Y t i σ := by
  constructor
  · rintro ⟨hz, hdeg⟩
    obtain ⟨hmark, hnn, hW⟩ := term_shape hL X Y t hXa hYa hH hgap i σ hz
    refine ⟨hmark, fun r hr => (hW r hr).1, ?_⟩
    by_contra hcon
    push Not at hcon
    obtain ⟨k, hkW, hk0⟩ := hcon
    have hk0' : termIdx L X Y i σ k = 0 := le_antisymm hk0 (hnn k)
    have hsub : (Finset.univ.filter fun k => 0 < termIdx L X Y i σ k) ⊆
        ((windowRows L X Y t) ∪ {k})ᶜ := by
      intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      simp only [Finset.mem_compl, Finset.mem_union, Finset.mem_singleton, not_or]
      refine ⟨fun hw => ?_, fun hxk => ?_⟩
      · have := (hW x hw).2.2; omega
      · rw [hxk] at hx; omega
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_compl, Fintype.card_fin, Finset.card_union_of_disjoint
      (Finset.disjoint_singleton_right.mpr hkW), Finset.card_singleton] at hcard
    rw [Finset.card_filter] at hcard
    have := Finset.card_lt_univ_of_notMem hkW
    rw [Fintype.card_fin] at this
    have h3 : (s - (windowRows L X Y t).card) ≤ s - ((windowRows L X Y t).card + 1) := by
      rw [← hdeg]; convert hcard
    omega
  · rintro ⟨hmark, hW, hpos⟩
    have hriW : ∀ r ∈ windowRows L X Y t, r ≠ i := by
      intro r hr hri
      simp only [windowRows, Finset.mem_filter, Finset.mem_univ, true_and] at hr
      obtain ⟨k, _, hXr, _, hkL⟩ := hr
      subst hri; omega
    have hzero : ∀ r ∈ windowRows L X Y t, termIdx L X Y i σ r = 0 := by
      intro r hr
      simp only [windowRows, Finset.mem_filter, Finset.mem_univ, true_and] at hr
      obtain ⟨k, hkr, hXr, _, _⟩ := hr
      have hσr : σ r = k := Fin.ext (by have := hW r (by
        simp only [windowRows, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨k, hkr, hXr, ‹_›, ‹_›⟩); omega)
      simp only [termIdx, ite_eq_right_of_eq_false _ _ (eq_false (hriW r (by
        simp only [windowRows, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨k, hkr, hXr, ‹_›, ‹_›⟩))), hσr]
      omega
    constructor
    · rw [term_eq_prod_idx L X Y t i σ hmark]
      refine Finset.prod_ne_zero_iff.mpr fun k _ => ?_
      by_cases hk : k ∈ windowRows L X Y t
      · rw [hzero k hk, complete_zero]; exact one_ne_zero
      · exact (complete_of_pos (hpos k hk)) ▸ (MvPolynomial.X_ne_zero _)
    · rw [← Finset.card_filter]
      have : (Finset.univ.filter fun k => 0 < termIdx L X Y i σ k) = (windowRows L X Y t)ᶜ := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_compl]
        constructor
        · intro h hw; have := hzero k hw; omega
        · exact hpos k
      rw [this, Finset.card_compl, Fintype.card_fin]

/-- **Degree bound for a physical cut** (`deg_ord N_t ≤ D_t = s - c_t`): the raw physical cut of an
upper Hessenberg board has every monomial of ordinary degree at most `s` minus the number of
zero-gap edges whose common beta lies in `[t, L + t)`. -/
theorem physCut_ordDegLe {s : ℕ} {L : ℕ} (hL : 1 ≤ L) (X Y : Fin s → ℤ) (t : ℤ)
    (hXa : Antitone X) (hYa : Antitone Y)
    (hH : ∀ i j : Fin s, (j : ℕ) + 1 < i → X i < Y j)
    (hgap : ∀ r k : Fin s, (k : ℕ) + 1 = r → X r - Y k < L) :
    OrdDegLe (physCut L X Y t) (s - (windowRows L X Y t).card) := by
  rw [physCut_eq_sum_det]
  refine OrdDegLe.sum _ fun i _ => ?_
  rw [← Matrix.det_transpose, Matrix.det_apply]
  refine OrdDegLe.sum _ fun σ _ => ?_
  rw [Units.smul_def]
  apply OrdDegLe.zsmul_mul
  simpa [Matrix.transpose_apply] using term_ordDegLe hL X Y t hXa hYa hH hgap i σ

open scoped Classical in
/-- The common betas `Z = X ∩ Y` of a board. -/
noncomputable def commonBetas {s : ℕ} (X Y : Fin s → ℤ) : Finset ℤ :=
  (Finset.univ.image Y).filter fun z => ∃ i, X i = z

open scoped Classical in
/-- Every common beta of a Hessenberg board is a zero-gap edge: `x_{k+1} = y_k`. -/
theorem common_beta_edge {s : ℕ} (X Y : Fin s → ℤ) (hXa : StrictAnti X) (hlt : ∀ i, Y i < X i)
    (hH : ∀ i j : Fin s, (j : ℕ) + 1 < i → X i < Y j) (a b : Fin s) (hab : X a = Y b) :
    (b : ℕ) + 1 = a := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · have := hH a b h; omega
  · have : X b ≤ X a := hXa.antitone (by rw [Fin.le_def]; omega)
    have := hlt b; omega

open scoped Classical in
/-- The number of window rows is the number of common betas in the window `[t, L + t)`. -/
theorem card_windowRows {s : ℕ} (L : ℕ) (X Y : Fin s → ℤ) (t : ℤ) (hXa : StrictAnti X)
    (hlt : ∀ i, Y i < X i)
    (hH : ∀ i j : Fin s, (j : ℕ) + 1 < i → X i < Y j) :
    (windowRows L X Y t).card = windowCount (commonBetas X Y) L t := by
  unfold windowCount
  refine Finset.card_bij (fun r _ => X r) ?_ ?_ ?_
  · intro r hr
    simp only [windowRows, Finset.mem_filter, Finset.mem_univ, true_and] at hr
    obtain ⟨k, _, hXr, htk, hkL⟩ := hr
    simp only [commonBetas, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
    refine ⟨⟨⟨k, hXr.symm⟩, r, rfl⟩, ?_, ?_⟩ <;> omega
  · intro a _ b _ h; exact hXa.injective h
  · intro z hz
    simp only [commonBetas, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and] at hz
    obtain ⟨⟨⟨b, hb⟩, a, ha⟩, h1, h2⟩ := hz
    have hedge := common_beta_edge X Y hXa hlt hH a b (by omega)
    refine ⟨a, ?_, ha⟩
    simp only [windowRows, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨b, hedge, by omega, by omega, by omega⟩

end SkewRibbonPeriod
