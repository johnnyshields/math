/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.TerminalConverse
import SkewRestorationBash.Exit.TerminalSpectrumBoards
import SkewRestorationBash.ActualWeakCap

/-!
# The boards of the terminal spectrum exist

For the physical raw matrix `H = (h_{i-c})` on `0, …, w`, every weakly feasible square board
`(I, C)` has an embedded negative inverse (`exists_boardInverse_of_feasible`).  The weak minor is
the Toeplitz minor, so shifting both lists by one gives a weak cap with positive columns, whose
determinant is nonzero (`weak_cap_raw_submatrix_det_ne_zero`); the shift changes no entry.  This
covers column `0` of the local coordinates, which the positive-column `PhysicalCoframeCap` model
excludes.  Together with `terminal_simplex_basis_of_boards` this removes the existence hypothesis
from the simplex basis for a feasible baseline (`terminal_simplex_basis_physical`).
-/

open scoped Matrix

namespace SkewRestorationBash

open Finset
open SkewCoframeRigidity.CapRecognition (WeakCap)
open SkewCoframeRigidity.Coframe (CohField)

variable {w : ℕ}

section General

variable {K : Type*} [Field K]

/-- A square board whose sorted row and column embeddings give an invertible minor of `H` has an
embedded negative inverse. -/
theorem exists_boardInverse_of_embeddings (H : Matrix (Fin (w + 1)) (Fin (w + 1)) K) {r : ℕ}
    (rows cols : Fin r ↪ Fin (w + 1)) (hdet : (H.submatrix rows cols).det ≠ 0)
    (I C : Finset (Fin (w + 1))) (hI : Set.range rows = ↑I) (hC : Set.range cols = ↑C) :
    ∃ P, IsBoardInverse H P I C := by
  classical
  set A := H.submatrix rows cols with hA
  have hu : IsUnit A.det := isUnit_iff_ne_zero.mpr hdet
  set P := embeddedNegativeInverse rows cols A⁻¹ with hPdef
  have hAB : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv _ hu
  have hBA : A⁻¹ * A = 1 := Matrix.nonsing_inv_mul _ hu
  have hrI : ∀ x, x ∈ I ↔ x ∈ Set.range rows := fun x => by
    rw [hI]; exact Iff.rfl
  have hcC : ∀ x, x ∈ C ↔ x ∈ Set.range cols := fun x => by
    rw [hC]; exact Iff.rfl
  refine ⟨P, ?_, ?_, ?_⟩
  · intro x y hxy
    refine ⟨(hcC x).mpr ?_, (hrI y).mpr ?_⟩
    · by_contra hx; exact hxy (embedded_zero_of_not_out rows cols A⁻¹ hx)
    · by_contra hy; exact hxy (embedded_zero_of_not_in rows cols A⁻¹ hy)
  · intro i hi y hy
    obtain ⟨i', rfl⟩ := (hrI i).mp hi
    obtain ⟨y', rfl⟩ := (hrI y).mp hy
    have h1 : ∑ c, H (rows i') c * P c (rows y') =
        ∑ c', H (rows i') (cols c') * P (cols c') (rows y') := by
      rw [← Finset.sum_map Finset.univ cols (fun c => H (rows i') c * P c (rows y'))]
      refine (Finset.sum_subset (Finset.subset_univ _) fun c _ hc => ?_).symm
      have hn : c ∉ Set.range cols := fun ⟨c', hc'⟩ =>
        hc (Finset.mem_map.mpr ⟨c', Finset.mem_univ _, hc'⟩)
      have hz : P c (rows y') = 0 := embedded_zero_of_not_out rows cols A⁻¹ hn
      rw [hz, mul_zero]
    rw [h1]
    simp only [hPdef, embedded_entry, mul_neg, Finset.sum_neg_distrib]
    have := congrFun (congrFun hAB i') y'
    simp only [Matrix.mul_apply, hA, Matrix.submatrix_apply, Matrix.one_apply] at this
    rw [this]
    simp [rows.injective.eq_iff]
  · intro c hc c' hc'
    obtain ⟨c1, rfl⟩ := (hcC c).mp hc
    obtain ⟨c2, rfl⟩ := (hcC c').mp hc'
    have h1 : ∑ y, P (cols c1) y * H y (cols c2) =
        ∑ y', P (cols c1) (rows y') * H (rows y') (cols c2) := by
      rw [← Finset.sum_map Finset.univ rows (fun y => P (cols c1) y * H y (cols c2))]
      refine (Finset.sum_subset (Finset.subset_univ _) fun y _ hy => ?_).symm
      have hn : y ∉ Set.range rows := fun ⟨y', hy'⟩ =>
        hy (Finset.mem_map.mpr ⟨y', Finset.mem_univ _, hy'⟩)
      have hz : P (cols c1) y = 0 := embedded_zero_of_not_in rows cols A⁻¹ hn
      rw [hz, zero_mul]
    rw [h1]
    simp only [hPdef, embedded_entry, neg_mul, Finset.sum_neg_distrib]
    have := congrFun (congrFun hBA c1) c2
    simp only [Matrix.mul_apply, hA, Matrix.submatrix_apply, Matrix.one_apply] at this
    rw [this]
    simp [cols.injective.eq_iff]

end General

section Physical

/-- The weak height of the images in `ℕ` counts the entries at most `x`. -/
theorem height_map_val (I C : Finset (Fin (w + 1))) (x : ℕ) :
    PeriodBand.height (I.map Fin.valEmbedding) (C.map Fin.valEmbedding) x =
      ((C.filter (fun a => a.val ≤ x)).card : ℤ) - (I.filter (fun a => a.val ≤ x)).card := by
  unfold PeriodBand.height
  rw [Finset.filter_map, Finset.filter_map]
  simp only [Finset.card_map]
  rfl

/-- **Weak feasibility is the sorted pairing.**  If the columns dominate the rows in every initial
count, the `k`-th smallest column is at most the `k`-th smallest row. -/
theorem sorted_le_of_height (I C : Finset (Fin (w + 1))) {r : ℕ} (hI : I.card = r)
    (hC : C.card = r)
    (hh : ∀ x, 0 ≤ PeriodBand.height (I.map Fin.valEmbedding) (C.map Fin.valEmbedding) x)
    (k : Fin r) : C.orderEmbOfFin hC k ≤ I.orderEmbOfFin hI k := by
  by_contra hlt
  push Not at hlt
  set xk := I.orderEmbOfFin hI k with hxk
  have hcount := hh xk.val
  rw [height_map_val] at hcount
  have hA : k.val + 1 ≤ (I.filter (fun a => a.val ≤ xk.val)).card := by
    have : (Finset.Iic k).card ≤ (I.filter (fun a => a.val ≤ xk.val)).card := by
      refine Finset.card_le_card_of_injOn (fun j => I.orderEmbOfFin hI j) ?_ ?_
      · intro j hj
        have hjk : j ≤ k := Finset.mem_Iic.mp hj
        refine Finset.mem_filter.mpr ⟨Finset.orderEmbOfFin_mem _ _ _, ?_⟩
        exact Fin.le_def.mp ((I.orderEmbOfFin hI).monotone hjk)
      · intro a _ b _ hab
        exact (I.orderEmbOfFin hI).injective hab
    simpa using this
  have hB : (C.filter (fun a => a.val ≤ xk.val)).card ≤ k.val := by
    have hsub : C.filter (fun a => a.val ≤ xk.val) ⊆
        (Finset.Iio k).image (fun j => C.orderEmbOfFin hC j) := by
      intro c hc
      obtain ⟨hcC, hcx⟩ := Finset.mem_filter.mp hc
      have hr : c ∈ Set.range (C.orderEmbOfFin hC) := by
        rw [Finset.range_orderEmbOfFin]; exact hcC
      obtain ⟨j, rfl⟩ := hr
      refine Finset.mem_image.mpr ⟨j, Finset.mem_Iio.mpr ?_, rfl⟩
      by_contra hjk
      push Not at hjk
      have := (C.orderEmbOfFin hC).monotone hjk
      have h2 : xk.val < (C.orderEmbOfFin hC k).val := Fin.lt_def.mp hlt
      have h3 : (C.orderEmbOfFin hC k).val ≤ (C.orderEmbOfFin hC j).val := Fin.le_def.mp this
      omega
    calc _ ≤ ((Finset.Iio k).image (fun j => C.orderEmbOfFin hC j)).card := Finset.card_le_card hsub
      _ ≤ (Finset.Iio k).card := Finset.card_image_le
      _ = k.val := by simp
  omega

/-- The sorted decreasing enumeration of a finite set as an embedding. -/
def sortedDesc (S : Finset (Fin (w + 1))) {r : ℕ} (h : S.card = r) : Fin r ↪ Fin (w + 1) :=
  ⟨fun i => S.orderEmbOfFin h i.rev, fun _ _ hij =>
    Fin.rev_injective ((S.orderEmbOfFin h).injective hij)⟩

theorem range_sortedDesc (S : Finset (Fin (w + 1))) {r : ℕ} (h : S.card = r) :
    Set.range (sortedDesc S h) = ↑S := by
  ext x
  constructor
  · rintro ⟨j, rfl⟩; exact Finset.orderEmbOfFin_mem S h _
  · intro hx
    have hr : x ∈ Set.range (S.orderEmbOfFin h) := by
      rw [Finset.range_orderEmbOfFin]; exact hx
    obtain ⟨j, rfl⟩ := hr
    exact ⟨j.rev, by change S.orderEmbOfFin h j.rev.rev = _; simp⟩

/-- **The weak minors of the physical raw matrix are invertible.** -/
theorem physical_minor_det_ne_zero (I C : Finset (Fin (w + 1))) (hcard : I.card = C.card)
    (hh : ∀ x, 0 ≤ PeriodBand.height (I.map Fin.valEmbedding) (C.map Fin.valEmbedding) x) :
    ((physicalRawMatrix (w + 1)).submatrix (sortedDesc I rfl)
      (sortedDesc C hcard.symm)).det ≠ 0 := by
  set r := I.card with hr
  let cap : WeakCap r :=
    { X := fun i => (((sortedDesc I rfl i).val : ℕ) : ℤ) + 1
      Y := fun i => (((sortedDesc C hcard.symm i).val : ℕ) : ℤ) + 1
      X_anti := by
        intro i j hij
        have : I.orderEmbOfFin rfl j.rev < I.orderEmbOfFin rfl i.rev :=
          (I.orderEmbOfFin rfl).lt_iff_lt.mpr (Fin.rev_lt_rev.mpr hij)
        have h2 := Fin.lt_def.mp this
        change (((I.orderEmbOfFin rfl j.rev).val : ℕ) : ℤ) + 1 <
          (((I.orderEmbOfFin rfl i.rev).val : ℕ) : ℤ) + 1
        omega
      Y_anti := by
        intro i j hij
        have : C.orderEmbOfFin hcard.symm j.rev < C.orderEmbOfFin hcard.symm i.rev :=
          (C.orderEmbOfFin hcard.symm).lt_iff_lt.mpr (Fin.rev_lt_rev.mpr hij)
        have h2 := Fin.lt_def.mp this
        change (((C.orderEmbOfFin hcard.symm j.rev).val : ℕ) : ℤ) + 1 <
          (((C.orderEmbOfFin hcard.symm i.rev).val : ℕ) : ℤ) + 1
        omega
      Y_pos := fun i => by
        change 0 < (((C.orderEmbOfFin hcard.symm i.rev).val : ℕ) : ℤ) + 1
        omega
      Y_le := fun i => by
        have h := Fin.le_def.mp (sorted_le_of_height I C rfl hcard.symm hh i.rev)
        change (((C.orderEmbOfFin hcard.symm i.rev).val : ℕ) : ℤ) + 1 ≤
          (((I.orderEmbOfFin rfl i.rev).val : ℕ) : ℤ) + 1
        omega }
  have hbound : ∀ i, cap.X i < (((w + 1) + 1 : ℕ) : ℤ) := by
    intro i
    have := (sortedDesc I rfl i).isLt
    change (((sortedDesc I rfl i).val : ℕ) : ℤ) + 1 < _
    push_cast
    omega
  have hdet := weak_cap_raw_submatrix_det_ne_zero cap hbound
  have heq : weakCapRawSubmatrix cap hbound =
      (physicalRawMatrix (w + 1)).submatrix (sortedDesc I rfl) (sortedDesc C hcard.symm) := by
    ext i j
    simp only [weakCapRawSubmatrix, Matrix.submatrix_apply, physical_raw_matrix_apply,
      weak_cap_row_embedding_int, weak_cap_col_embedding_int]
    congr 1
    change ((((sortedDesc I rfl i).val : ℕ) : ℤ) + 1) - ((((sortedDesc C hcard.symm j).val : ℕ) : ℤ)
      + 1) = _
    ring
  rw [← heq]; exact hdet

/-- **Every weakly feasible square board of the physical raw matrix has an embedded negative
inverse.** -/
theorem exists_boardInverse_of_feasible (I C : Finset (Fin (w + 1))) (hcard : I.card = C.card)
    (hh : ∀ x, 0 ≤ PeriodBand.height (I.map Fin.valEmbedding) (C.map Fin.valEmbedding) x) :
    ∃ P, IsBoardInverse (physicalRawMatrix (w + 1) : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField)
      P I C :=
  exists_boardInverse_of_embeddings _ (sortedDesc I rfl) (sortedDesc C hcard.symm)
    (physical_minor_det_ne_zero I C hcard hh) I C (range_sortedDesc I rfl)
    (range_sortedDesc C hcard.symm)

end Physical

section Simplex

open scoped Classical

/-- **The simplex basis for a feasible baseline of the physical raw matrix** (`a14renewal:simplex`).
For a weakly feasible square baseline `T = (I, C)` with `w ∉ I` and its terminal row, the columns
`a_L = P_L e_w` of the row replacements and additions of the terminal spectrum are linearly
independent, `w + 1` in number, and span `K^{w+1}`.  The boards, including the additions with
`c = 0`, exist by `exists_boardInverse_of_feasible`; no hypothesis on them remains. -/
theorem terminal_simplex_basis_physical
    (P : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField)
    (hP : IsBoardInverse (physicalRawMatrix (w + 1)) P (inFlags P) (outFlags P))
    (hlast : Fin.last w ∉ inFlags P) (hTsq : (inFlags P).card = (outFlags P).card)
    (hfeas : ∀ x, 0 ≤ PeriodBand.height ((inFlags P).map Fin.valEmbedding)
      ((outFlags P).map Fin.valEmbedding) x) :
    ∃ (LD : ↥(inFlags P) → Matrix (Fin (w + 1)) (Fin (w + 1)) CohField)
      (LA : ↥(outFlags P)ᶜ → Matrix (Fin (w + 1)) (Fin (w + 1)) CohField),
      LinearIndependent CohField
          (Sum.elim (fun i x => LD i x (Fin.last w)) (fun c x => LA c x (Fin.last w))) ∧
        Fintype.card (↥(inFlags P) ⊕ ↥(outFlags P)ᶜ) = w + 1 ∧
        Submodule.span CohField (Set.range
          (Sum.elim (fun i x => LD i x (Fin.last w)) (fun c x => LA c x (Fin.last w)))) = ⊤ := by
  set I := inFlags P with hI
  set C := outFlags P with hC
  have hIw : ∀ x ∈ I, x ≠ Fin.last w := fun x hx h => hlast (h ▸ hx)
  have hI' : I.map Fin.valEmbedding ⊆ Finset.range w := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hy
    have h1 := x.isLt
    have h2 : x.val ≠ w := fun h => hIw x hx (Fin.ext (by simpa using h))
    exact Finset.mem_range.mpr (by simp only [Fin.valEmbedding_apply]; omega)
  have hD : ∀ i : ↥I, ∃ L, IsBoardInverse (physicalRawMatrix (w + 1)) L
      (insert (Fin.last w) (I.erase i.1)) C := by
    intro i
    have hnot : Fin.last w ∉ I.erase i.1 := fun h => hlast (Finset.mem_of_mem_erase h)
    apply exists_boardInverse_of_feasible
    · rw [Finset.card_insert_of_notMem hnot, Finset.card_erase_of_mem i.2, ← hTsq]
      have := Finset.card_pos.mpr ⟨i.1, i.2⟩
      omega
    · intro x
      have hmem : i.1.val ∈ I.map Fin.valEmbedding := Finset.mem_map.mpr ⟨i.1, i.2, rfl⟩
      have e : (insert (Fin.last w) (I.erase i.1)).map Fin.valEmbedding =
          rowReplace w (I.map Fin.valEmbedding) i.1.val := by
        rw [rowReplace, Finset.map_insert, Finset.map_erase]
        simp
      rw [e]
      exact (hfeas x).trans (height_rowReplace hI' hmem x)
  have hA : ∀ c : ↥Cᶜ, ∃ L, IsBoardInverse (physicalRawMatrix (w + 1)) L
      (insert (Fin.last w) I) (insert c.1 C) := by
    intro c
    have hcC : c.1 ∉ C := Finset.mem_compl.mp c.2
    apply exists_boardInverse_of_feasible
    · rw [Finset.card_insert_of_notMem hlast, Finset.card_insert_of_notMem hcC, hTsq]
    · intro x
      have hc' : c.1.val ∉ C.map Fin.valEmbedding := fun h => by
        obtain ⟨y, hy, hyc⟩ := Finset.mem_map.mp h
        exact hcC (Fin.ext (by simpa using hyc) ▸ hy)
      have e : (insert (Fin.last w) I).map Fin.valEmbedding =
          insert w (I.map Fin.valEmbedding) := by
        rw [Finset.map_insert]; simp
      have e2 : (insert c.1 C).map Fin.valEmbedding =
          insert c.1.val (C.map Fin.valEmbedding) := by
        rw [Finset.map_insert]; simp
      rw [e, e2]
      exact (hfeas x).trans (height_addBoard hI' hc' (by have := c.1.isLt; omega) x)
  choose LD hLD using hD
  choose LA hLA using hA
  exact ⟨LD, LA, terminal_simplex_basis_of_boards _ P hP hlast hTsq LD hLD LA hLA⟩

end Simplex

end SkewRestorationBash
