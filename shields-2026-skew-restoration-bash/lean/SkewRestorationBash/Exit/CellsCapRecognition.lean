/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.CellsGrid0Window
import SkewRestorationBash.Exit.CellsToeplitzGale

/-!
# A cap board is recognized by its creation coefficients

A weak board `(I, C)` on the physical Toeplitz matrix `H` (`h_0 = 1`, `h_k` generic) with no retained
column at position `0` has the creation column `c`: `c_0 = 1`, supported on `{0} ∪ C`, with
`(H c)_x = 0` for `x ∈ I`.  Two things make `c` determine the board.

* `c_y ≠ 0` for every `y ∈ C`.  Were `c_y = 0`, the vector `c` would be a nonzero solution of the square
  system with rows `I` and columns `{0} ∪ (C ∖ {y})`.  Replacing `y` by `0` only lowers a column, so the
  sorted columns still lie below the sorted rows, and that minor is nonzero by the Gale criterion.
* `(H c)_x ≠ 0` for every `x ∉ I`.  Were `(H c)_x = 0`, the vector `c` would solve the square system with
  rows `I ∪ {x}` and columns `{0} ∪ C`, whose sorted columns again lie below the sorted rows.

So `C` is the support of `c` away from `0` and `I` is the zero set of `H c`.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction
open SkewCoframeRigidity.Coframe (CohField)

section Counts

/-- The number of flags of a finite set of positions at or below `t`. -/
def flagCount {w : ℕ} (T : Finset (Fin (w + 1))) (t : ℕ) : ℕ :=
  (T.filter (fun i => i.val ≤ t)).card

theorem flagCount_mono {w : ℕ} {T T' : Finset (Fin (w + 1))} (h : T ⊆ T') (t : ℕ) :
    flagCount T t ≤ flagCount T' t :=
  Finset.card_le_card (Finset.filter_subset_filter _ h)

theorem flagCount_insert_le {w : ℕ} (T : Finset (Fin (w + 1))) (a : Fin (w + 1)) (t : ℕ) :
    flagCount (insert a T) t ≤ flagCount T t + 1 := by
  classical
  unfold flagCount
  rw [Finset.filter_insert]
  split_ifs
  · exact Finset.card_insert_le _ _
  · omega

theorem flagCount_insert_zero {w : ℕ} {T : Finset (Fin (w + 1))} (h0 : (0 : Fin (w + 1)) ∉ T)
    (t : ℕ) : flagCount (insert 0 T) t = flagCount T t + 1 := by
  classical
  unfold flagCount
  have h : ((0 : Fin (w + 1)) : ℕ) ≤ t := by simp
  rw [Finset.filter_insert, ite_eq_left h]
  exact Finset.card_insert_of_notMem (by simp [h0])

/-- Replacing a flag by position `0` does not decrease any prefix count. -/
theorem flagCount_le_insert_zero_erase {w : ℕ} {T : Finset (Fin (w + 1))}
    (h0 : (0 : Fin (w + 1)) ∉ T) {y : Fin (w + 1)} (hy : y ∈ T) (t : ℕ) :
    flagCount T t ≤ flagCount (insert 0 (T.erase y)) t := by
  classical
  have h0' : (0 : Fin (w + 1)) ∉ T.erase y := fun h => h0 (Finset.mem_of_mem_erase h)
  rw [flagCount_insert_zero h0']
  have h1 := flagCount_mono (Finset.insert_erase hy).ge t
  have h2 := flagCount_insert_le (T.erase y) y t
  omega

/-- Dominance of sorted flags is the family of prefix-count inequalities. -/
theorem dominance_iff_counts {k : ℕ} {ρ σ : Fin k → ℕ} (hρ : StrictMono ρ) (hσ : StrictMono σ) :
    (∀ b, σ b ≤ ρ b) ↔ ∀ t : ℕ, (Finset.univ.filter (fun b => ρ b ≤ t)).card ≤
      (Finset.univ.filter (fun b => σ b ≤ t)).card := by
  classical
  constructor
  · intro h t
    refine Finset.card_le_card fun b hb => ?_
    rw [Finset.mem_filter] at hb ⊢
    exact ⟨hb.1, (h b).trans hb.2⟩
  · intro h b
    by_contra hb
    rw [not_le] at hb
    have h1 : Finset.Iic b ⊆ Finset.univ.filter (fun b' => ρ b' ≤ ρ b) := fun b' hb' => by
      rw [Finset.mem_Iic] at hb'
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, hρ.monotone hb'⟩
    have h2 : Finset.univ.filter (fun b' => σ b' ≤ ρ b) ⊆ Finset.Iio b := fun b' hb' => by
      rw [Finset.mem_filter] at hb'
      rw [Finset.mem_Iio]
      by_contra hge
      rw [not_lt] at hge
      have := hσ.monotone hge
      omega
    have := (Finset.card_le_card h1).trans ((h (ρ b)).trans (Finset.card_le_card h2))
    rw [Fin.card_Iic, Fin.card_Iio] at this
    omega

/-- The prefix count of a finite set, along its sorted enumeration. -/
theorem flagCount_eq_sorted {w k : ℕ} (T : Finset (Fin (w + 1))) (hT : T.card = k) (t : ℕ) :
    flagCount T t =
      (Finset.univ.filter (fun b : Fin k => ((T.orderEmbOfFin hT b : Fin (w + 1)) : ℕ) ≤ t)).card := by
  classical
  have hmap := Finset.map_orderEmbOfFin_univ T hT
  have hf : T.filter (fun x : Fin (w + 1) => (x : ℕ) ≤ t) =
      (Finset.univ.filter (fun b : Fin k => ((T.orderEmbOfFin hT b : Fin (w + 1)) : ℕ) ≤ t)).map
        (T.orderEmbOfFin hT).toEmbedding := by
    conv_lhs => rw [← hmap]
    rw [Finset.filter_map]
    rfl
  rw [flagCount, hf, Finset.card_map]

end Counts

section Solve

variable {w : ℕ}

/-- **A square system with sorted columns below sorted rows has only the zero solution.**  If `c` is
supported on `S`, is killed by every row of `R`, and `S` dominates `R` in the prefix counts, then `c`
vanishes. -/
theorem sorted_solve_zero (R S : Finset (Fin (w + 1))) (hcard : R.card = S.card)
    (hc : ∀ t, flagCount R t ≤ flagCount S t) (c : Fin (w + 1) → CohField)
    (hsupp : ∀ y, y ∉ S → c y = 0)
    (hrow : ∀ x ∈ R, (physicalRawMatrix (w + 1) *ᵥ c) x = 0) : ∀ y, c y = 0 := by
  classical
  set k := R.card with hk
  have hS : S.card = k := hcard.symm
  let ρ : Fin k → ℕ := fun i => ((R.orderEmbOfFin rfl i : Fin (w + 1)) : ℕ)
  let σ : Fin k → ℕ := fun i => ((S.orderEmbOfFin hS i : Fin (w + 1)) : ℕ)
  have hρ : StrictMono ρ := fun i j h => (R.orderEmbOfFin rfl).strictMono h
  have hσ : StrictMono σ := fun i j h => (S.orderEmbOfFin hS).strictMono h
  have hdom : ∀ b, σ b ≤ ρ b := by
    rw [dominance_iff_counts hρ hσ]
    intro t
    have h1 := flagCount_eq_sorted R rfl t
    have h2 := flagCount_eq_sorted S hS t
    have := hc t
    rw [h1, h2] at this
    exact this
  have hdet : (physToeplitz.submatrix ρ σ).det ≠ 0 := physToeplitz_minor_ne_zero ρ σ hρ hσ hdom
  let v : Fin k → CohField := fun j => c (S.orderEmbOfFin hS j)
  have key : ∀ F : Fin (w + 1) → CohField, (∀ y, y ∉ S → F y = 0) →
      ∑ y, F y = ∑ j : Fin k, F (S.orderEmbOfFin hS j) := by
    intro F hF
    have hS' : Finset.univ.map (S.orderEmbOfFin hS).toEmbedding = S :=
      Finset.map_orderEmbOfFin_univ S hS
    calc ∑ y, F y = ∑ y ∈ S, F y :=
          (Finset.sum_subset (Finset.subset_univ S) (fun y _ hy => hF y hy)).symm
      _ = ∑ y ∈ Finset.univ.map (S.orderEmbOfFin hS).toEmbedding, F y := by rw [hS']
      _ = _ := Finset.sum_map _ _ _
  have hv : (physToeplitz.submatrix ρ σ) *ᵥ v = 0 := by
    funext i
    have hr := hrow (R.orderEmbOfFin rfl i) (by simp)
    simp only [Matrix.mulVec, dotProduct] at hr
    rw [key _ (fun y hy => by rw [hsupp y hy, mul_zero])] at hr
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]
    rw [← hr]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Matrix.submatrix_apply, v, ρ, σ]
    rw [physToeplitz_apply]
  have hzero : v = 0 := by
    by_contra hne
    exact hdet (Matrix.exists_mulVec_eq_zero_iff.mp ⟨v, hne, hv⟩)
  intro y
  by_cases hy : y ∈ S
  · have : y ∈ Set.range (S.orderEmbOfFin hS) := by rw [Finset.range_orderEmbOfFin]; exact hy
    obtain ⟨j, rfl⟩ := this
    exact congrFun hzero j
  · exact hsupp y hy

end Solve

section Board

variable {w : ℕ}

/-- The retained rows of a weak board never have more prefix flags than its retained columns. -/
theorem gapBoard_flagCount_le (Z : OrdinaryGapBoard (physicalRawMatrix (w + 1))) (t : ℕ) :
    flagCount Z.rows t ≤ flagCount Z.cols t := by
  classical
  have hcard := gapBoard_card_eq Z
  set k := Z.rows.card with hk
  have hnC : Z.cols.card = k := hcard.symm
  let eR' := Z.rows.orderIsoOfFin (rfl : Z.rows.card = k)
  let eC' := Z.cols.orderIsoOfFin hnC
  let eR : Fin k ≃ Z.rows := eR'.toEquiv
  let eC : Fin k ≃ Z.cols := eC'.toEquiv
  let ρ : Fin k → ℕ := fun i => ((Z.rows.orderEmbOfFin rfl i : Fin (w + 1)) : ℕ)
  let σ : Fin k → ℕ := fun i => ((Z.cols.orderEmbOfFin hnC i : Fin (w + 1)) : ℕ)
  have hρ : StrictMono ρ := fun i j h => (Z.rows.orderEmbOfFin rfl).strictMono h
  have hσ : StrictMono σ := fun i j h => (Z.cols.orderEmbOfFin hnC).strictMono h
  have hWB : (physToeplitz.submatrix ρ σ) * (Z.inverse.submatrix eC eR) = 1 := by
    have h1 : ((physicalRawMatrix (w + 1)).submatrix
        (Function.Embedding.subtype (fun x => x ∈ Z.rows))
        (Function.Embedding.subtype (fun x => x ∈ Z.cols))) * Z.inverse = 1 := Z.raw_mul_inverse
    have e : physToeplitz.submatrix ρ σ =
        ((physicalRawMatrix (w + 1)).submatrix
          (Function.Embedding.subtype (fun x => x ∈ Z.rows))
          (Function.Embedding.subtype (fun x => x ∈ Z.cols))).submatrix eR eC := by
      ext i j
      simp only [Matrix.submatrix_apply, ρ, σ]
      rw [physToeplitz_apply]
      rfl
    rw [e, Matrix.submatrix_mul_equiv, h1, Matrix.submatrix_one_equiv]
  have hdet : (physToeplitz.submatrix ρ σ).det ≠ 0 :=
    isUnit_iff_ne_zero.mp (Matrix.isUnit_det_of_right_inverse hWB)
  have hdom := (physToeplitz_minor_ne_zero_iff hρ hσ).mp hdet
  rw [dominance_iff_counts hρ hσ] at hdom
  rw [flagCount_eq_sorted Z.rows rfl, flagCount_eq_sorted Z.cols hnC]
  exact hdom t

end Board


section Creation

variable {w : ℕ}

/-- The creation column of a weak board on the physical raw matrix. -/
noncomputable abbrev OrdinaryGapBoard.creation (Z : OrdinaryGapBoard (physicalRawMatrix (w + 1))) :
    Fin (w + 1) → CohField :=
  creationColumn Z.physicalInverse (physicalRawMatrix (w + 1)) (Pi.single 0 1)

theorem physicalRaw_zero_row (j : Fin (w + 1)) :
    physicalRawMatrix (w + 1) 0 j = if j = 0 then 1 else 0 := by
  rw [physicalRawMatrix, Shields.toeplitzLower_apply]
  by_cases hj : j = 0
  · subst hj
    simp [physicalLetters]
  · have : ¬ j.val ≤ (0 : Fin (w + 1)).val := fun h => hj (Fin.ext (by simpa using h))
    rw [ite_eq_right this, ite_eq_right hj]

variable (Z : OrdinaryGapBoard (physicalRawMatrix (w + 1)))

theorem gapBoard_creation_zero (h0 : (0 : Fin (w + 1)) ∉ Z.cols) : Z.creation 0 = 1 := by
  simp only [OrdinaryGapBoard.creation, creationColumn, Pi.add_apply, Matrix.mulVec, dotProduct]
  rw [Finset.sum_eq_zero (fun j _ => by rw [Z.output_absent h0, zero_mul])]
  simp

theorem gapBoard_creation_eq_zero {y : Fin (w + 1)} (hy : y ∉ Z.cols) (hy0 : y ≠ 0) : Z.creation y = 0 := by
  simp only [OrdinaryGapBoard.creation, creationColumn, Pi.add_apply, Matrix.mulVec, dotProduct]
  rw [Finset.sum_eq_zero (fun j _ => by rw [Z.output_absent hy, zero_mul])]
  simp [hy0]

theorem gapBoard_creation_row {x : Fin (w + 1)} (hx : x ∈ Z.rows) :
    (physicalRawMatrix (w + 1) *ᵥ Z.creation) x = 0 := by
  have h : physicalRawMatrix (w + 1) *ᵥ Z.creation =
      physicalRawMatrix (w + 1) *ᵥ (Pi.single 0 1) +
        (physicalRawMatrix (w + 1) * Z.physicalInverse) *ᵥ
          (physicalRawMatrix (w + 1) *ᵥ (Pi.single 0 1)) := by
    simp only [OrdinaryGapBoard.creation, creationColumn, Matrix.mulVec_add, Matrix.mulVec_mulVec,
      Matrix.mul_assoc]
  rw [h, Pi.add_apply]
  have : ((physicalRawMatrix (w + 1) * Z.physicalInverse) *ᵥ
      (physicalRawMatrix (w + 1) *ᵥ (Pi.single 0 1))) x =
      -(physicalRawMatrix (w + 1) *ᵥ (Pi.single 0 1)) x := by
    simp only [Matrix.mulVec, dotProduct]
    rw [Finset.sum_congr rfl (fun j _ => by rw [Z.row_equation hx j])]
    simp [Matrix.one_apply]
  rw [this, add_neg_cancel]

theorem gapBoard_creation_row_zero (h0 : (0 : Fin (w + 1)) ∉ Z.cols) :
    (physicalRawMatrix (w + 1) *ᵥ Z.creation) 0 = 1 := by
  simp only [Matrix.mulVec, dotProduct, physicalRaw_zero_row]
  simp [gapBoard_creation_zero Z h0]

/-- Every retained column carries a nonzero creation coefficient. -/
theorem gapBoard_creation_ne_zero_of_mem (h0 : (0 : Fin (w + 1)) ∉ Z.cols) {y : Fin (w + 1)} (hy : y ∈ Z.cols) :
    Z.creation y ≠ 0 := by
  classical
  intro hcy
  have hy0 : y ≠ 0 := fun h => h0 (h ▸ hy)
  have h00 : (0 : Fin (w + 1)) ∉ Z.cols.erase y := fun h => h0 (Finset.mem_of_mem_erase h)
  have hzero := sorted_solve_zero Z.rows (insert 0 (Z.cols.erase y))
    (by rw [gapBoard_card_eq Z, Finset.card_insert_of_notMem h00,
          Finset.card_erase_of_mem hy, Nat.sub_add_cancel (Finset.card_pos.mpr ⟨y, hy⟩)])
    (fun t => (gapBoard_flagCount_le Z t).trans (flagCount_le_insert_zero_erase h0 hy t))
    Z.creation
    (fun y' hy' => by
      by_cases e : y' = y
      · rw [e]; exact hcy
      · refine gapBoard_creation_eq_zero Z (fun h => hy' ?_) (fun h => hy' ?_)
        · exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨e, h⟩)
        · simp [h])
    (fun x hx => gapBoard_creation_row Z hx) 0
  rw [gapBoard_creation_zero Z h0] at hzero
  exact one_ne_zero hzero

/-- Every non-retained row has a nonzero residual on the creation column. -/
theorem gapBoard_creation_row_ne_zero_of_notMem (h0 : (0 : Fin (w + 1)) ∉ Z.cols) {x : Fin (w + 1)}
    (hx : x ∉ Z.rows) : (physicalRawMatrix (w + 1) *ᵥ Z.creation) x ≠ 0 := by
  classical
  intro hcx
  have h00 : (0 : Fin (w + 1)) ∉ Z.cols := h0
  have hzero := sorted_solve_zero (insert x Z.rows) (insert 0 Z.cols)
    (by rw [Finset.card_insert_of_notMem hx, Finset.card_insert_of_notMem h00,
          gapBoard_card_eq Z])
    (fun t => by
      have h1 := flagCount_insert_le Z.rows x t
      have h2 := flagCount_insert_zero h00 t
      have h3 := gapBoard_flagCount_le Z t
      omega)
    Z.creation
    (fun y' hy' => by
      refine gapBoard_creation_eq_zero Z (fun h => hy' (Finset.mem_insert_of_mem h)) (fun h => hy' ?_)
      simp [h])
    (fun x' hx' => by
      rcases Finset.mem_insert.mp hx' with rfl | hx'
      · exact hcx
      · exact gapBoard_creation_row Z hx') 0
  rw [gapBoard_creation_zero Z h0] at hzero
  exact one_ne_zero hzero

theorem gapBoard_mem_rows_iff_creation (h0 : (0 : Fin (w + 1)) ∉ Z.cols) (x : Fin (w + 1)) :
    x ∈ Z.rows ↔ (physicalRawMatrix (w + 1) *ᵥ Z.creation) x = 0 :=
  ⟨gapBoard_creation_row Z, fun h => by_contra fun hx => gapBoard_creation_row_ne_zero_of_notMem Z h0 hx h⟩

theorem gapBoard_mem_cols_iff_creation (h0 : (0 : Fin (w + 1)) ∉ Z.cols) (y : Fin (w + 1)) :
    y ∈ Z.cols ↔ y ≠ 0 ∧ Z.creation y ≠ 0 := by
  constructor
  · intro hy
    exact ⟨fun h => h0 (h ▸ hy), gapBoard_creation_ne_zero_of_mem Z h0 hy⟩
  · rintro ⟨hy0, hy⟩
    exact by_contra fun hn => hy (gapBoard_creation_eq_zero Z hn hy0)

/-- **Cap recognition for weak boards.**  Two weak boards on the physical raw matrix with no retained
column at position `0` and the same creation column have the same retained rows and columns. -/
theorem gapBoard_eq_of_creation {Z' : OrdinaryGapBoard (physicalRawMatrix (w + 1))}
    (h0 : (0 : Fin (w + 1)) ∉ Z.cols) (h0' : (0 : Fin (w + 1)) ∉ Z'.cols) (h : Z.creation = Z'.creation) :
    Z.rows = Z'.rows ∧ Z.cols = Z'.cols := by
  constructor
  · ext x
    rw [gapBoard_mem_rows_iff_creation Z h0, gapBoard_mem_rows_iff_creation Z' h0', h]
  · ext y
    rw [gapBoard_mem_cols_iff_creation Z h0, gapBoard_mem_cols_iff_creation Z' h0', h]

end Creation


section Whole

theorem whole_coefficients_zero {D : Diagram} {n : ℕ}
    (hT : (cellProfile D).2.xi 0 = ((n + 1 : ℕ) : ℤ)) :
    (wholePhysicalCoframeCap (cellProfile D).2 hT).coefficients 0 = 1 := by
  rw [whole_cap_coefficients_eq hT]
  exact embedded_creation_coefficient_zero (wholeProperRows (cellProfile D).2 hT)
    (wholeProperCols (cellProfile D).2 hT) (wholeProperInverse (cellProfile D).2)
    (whole_proper_cols_ne_zero (cellProfile D).2 hT)

/-- **Cap recognition for two reads with square cuts at `w + 1`.**  With a common gauge through degree
`w`, the two reads have the same proper rows and the same proper columns in `[0, w]`.  These are the
hypotheses `hrows` and `hcols` of `window0_eq_of_flags`. -/
theorem cap_recognition_flags {F H : Diagram} {n w : ℕ}
    (hFT : (cellProfile F).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hHT : (cellProfile H).2.xi 0 = ((n + 1 : ℕ) : ℤ)) (hwn : w + 1 ≤ n + 1)
    (cF : HasPhysicalSquareCutBefore F (w + 1)) (cH : HasPhysicalSquareCutBefore H (w + 1))
    (g : (PowerSeries CohField)ˣ)
    (hgF : ∀ k ≤ w, (wholePhysicalCoframeCap (cellProfile F).2 hFT).coefficients k =
      PowerSeries.coeff k (g : PowerSeries CohField))
    (hgH : ∀ k ≤ w, (wholePhysicalCoframeCap (cellProfile H).2 hHT).coefficients k =
      PowerSeries.coeff k (g : PowerSeries CohField)) :
    (∀ x : Fin (w + 1),
      (∃ iw, ((wholeProperRows (cellProfile H).2 hHT) iw).val = x.val) ↔
        ∃ iw, ((wholeProperRows (cellProfile F).2 hFT) iw).val = x.val) ∧
    (∀ x : Fin (w + 1),
      (∃ iw, ((wholeProperCols (cellProfile H).2 hHT) iw).val = x.val) ↔
        ∃ iw, ((wholeProperCols (cellProfile F).2 hFT) iw).val = x.val) := by
  obtain ⟨capF, hrF, hcF, h0F, hgcF⟩ := whole_cap_data hFT hwn cF g hgF
  obtain ⟨capH, hrH, hcH, h0H, hgcH⟩ := whole_cap_data hHT hwn cH g hgH
  have hcc : capH.creation = capF.creation := hgcH.symm.trans hgcF
  obtain ⟨hr, hc⟩ := gapBoard_eq_of_creation capH h0H h0F hcc
  refine ⟨fun x => ?_, fun x => ?_⟩
  · rw [← hrH x, ← hrF x, hr]
  · rw [← hcH x, ← hcF x, hc]

/-- **Cap recognition from the first `w + 1` coefficients.**  Two reads with square cuts at `w + 1`
whose whole creation coefficients agree through degree `w` have the same proper rows and the same
proper columns in `[0, w]`. -/
theorem cap_recognition_of_coefficients {F H : Diagram} {n w : ℕ}
    (hFT : (cellProfile F).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hHT : (cellProfile H).2.xi 0 = ((n + 1 : ℕ) : ℤ)) (hwn : w + 1 ≤ n + 1)
    (cF : HasPhysicalSquareCutBefore F (w + 1)) (cH : HasPhysicalSquareCutBefore H (w + 1))
    (hcoef : ∀ k ≤ w, (wholePhysicalCoframeCap (cellProfile H).2 hHT).coefficients k =
      (wholePhysicalCoframeCap (cellProfile F).2 hFT).coefficients k) :
    (∀ x : Fin (w + 1),
      (∃ iw, ((wholeProperRows (cellProfile H).2 hHT) iw).val = x.val) ↔
        ∃ iw, ((wholeProperRows (cellProfile F).2 hFT) iw).val = x.val) ∧
    (∀ x : Fin (w + 1),
      (∃ iw, ((wholeProperCols (cellProfile H).2 hHT) iw).val = x.val) ↔
        ∃ iw, ((wholeProperCols (cellProfile F).2 hFT) iw).val = x.val) := by
  let f : PowerSeries CohField :=
    PowerSeries.mk (wholePhysicalCoframeCap (cellProfile F).2 hFT).coefficients
  have hf : IsUnit f := by
    rw [PowerSeries.isUnit_iff_constantCoeff]
    have : PowerSeries.constantCoeff f = 1 := by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
      rw [PowerSeries.coeff_mk]
      exact whole_coefficients_zero hFT
    rw [this]
    exact isUnit_one
  refine cap_recognition_flags hFT hHT hwn cF cH hf.unit (fun k _ => ?_) (fun k hk => ?_)
  · simp [f]
  · rw [hcoef k hk]
    simp [f]

/-- **The grid-`0` windows of two reads with square cuts at `w + 1` agree when their first `w + 1`
whole creation coefficients agree.** -/
theorem window0_eq_of_coefficients {F H : Diagram} {n w p : ℕ}
    (hFT : (cellProfile F).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hHT : (cellProfile H).2.xi 0 = ((n + 1 : ℕ) : ℤ)) (hwn : w + 1 ≤ n + 1)
    (cF : HasPhysicalSquareCutBefore F (w + 1)) (cH : HasPhysicalSquareCutBefore H (w + 1))
    (g : (PowerSeries CohField)ˣ)
    (hgF : ∀ k ≤ w, (wholePhysicalCoframeCap (cellProfile F).2 hFT).coefficients k =
      PowerSeries.coeff k (g : PowerSeries CohField))
    (hgH : ∀ k ≤ w, (wholePhysicalCoframeCap (cellProfile H).2 hHT).coefficients k =
      PowerSeries.coeff k (g : PowerSeries CohField)) :
    headWin hHT p w 0 = headWin hFT p w 0 := by
  obtain ⟨hrows, hcols⟩ := cap_recognition_flags hFT hHT hwn cF cH g hgF hgH
  exact window0_eq_of_flags hFT hHT hwn cF cH g hgF hgH hrows hcols

end Whole

end SkewRestorationBash
