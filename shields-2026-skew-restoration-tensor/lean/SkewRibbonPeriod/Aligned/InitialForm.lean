-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Aligned/InitialForm.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Aligned/InitialForm.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Aligned/InitialForm.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.CellCut.Saturation.Contraction.UnitDeletion
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import SkewRibbonPeriod.Aligned.MarkedCore

/-!
# The initial ordinary-degree form of a board determinant

Supports `lem:distinct-leading` in `shields-2026-skew-ribbon-period.tex` (`app:aligned`), the
geometric core formula: the lowest ordinary-degree component of the Jacobi--Trudi determinant
`det (h_{x_i - y_j})` of a board is, up to the Laplace sign of its common betas, the determinant of
the core board with the common betas deleted.

Split the matrix as `U + N` with `U` the unit positions `x_i = y_j` (entries `h_0 = 1`) and `N` the
other entries.  A term taking the rows `S` from `U` is homogeneous of ordinary degree `s - |S|` and
vanishes unless `S` is matched; the matched sets lie in the set `Z` of unit rows, so every degree is
at least `s - |Z|`, and degree `s - |Z|` occurs only for `S = Z`.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewJacobiNegative Finset MvPolynomial

variable {s : ℕ}

/-- The unit positions `x_i = y_j` as a `0/1` matrix over the complete-generator ring. -/
noncomputable def unitMatH (X Y : Fin s → ℤ) : Matrix (Fin s) (Fin s) CompleteRing :=
  Matrix.of fun i j => if X i = Y j then 1 else 0

/-- The non-unit entries `h_{x_i - y_j}`, `x_i ≠ y_j`. -/
noncomputable def offMatH (X Y : Fin s → ℤ) : Matrix (Fin s) (Fin s) CompleteRing :=
  Matrix.of fun i j => if X i = Y j then 0 else complete (X i - Y j)

theorem boardMat_eq_unit_add_off (X Y : Fin s → ℤ) : boardMat X Y = unitMatH X Y + offMatH X Y := by
  ext i j
  simp only [boardMat, unitMatH, offMatH, Matrix.of_apply, Matrix.add_apply]
  by_cases h : X i = Y j
  · simp [h, complete_zero]
  · simp [h]

/-- The term of the row expansion taking the rows in `S` from the unit matrix. -/
noncomputable def termH (X Y : Fin s → ℤ) (S : Finset (Fin s)) : CompleteRing :=
  (Matrix.of fun i j => if i ∈ S then unitMatH X Y i j else offMatH X Y i j).det

theorem boardDet_eq_sum_termH (X Y : Fin s → ℤ) :
    boardDet X Y = ∑ S : Finset (Fin s), termH X Y S := by
  classical
  unfold boardDet termH
  rw [boardMat_eq_unit_add_off, add_comm, det_add_eq_sum_rows]

theorem isHomogeneous_offMatH (X Y : Fin s → ℤ) (i j : Fin s) :
    IsHomogeneous (offMatH X Y i j) 1 := by
  simp only [offMatH, Matrix.of_apply]
  split_ifs with h
  · exact isHomogeneous_zero ℕ+ ℚ _
  · rcases lt_trichotomy (X i - Y j) 0 with hl | hz | hg
    · rw [complete_of_neg hl]; exact isHomogeneous_zero ℕ+ ℚ _
    · exact absurd (by omega) h
    · rw [complete_of_pos hg]; exact isHomogeneous_X ℚ _

theorem isHomogeneous_unitMatH (X Y : Fin s → ℤ) (i j : Fin s) :
    IsHomogeneous (unitMatH X Y i j) 0 := by
  simp only [unitMatH, Matrix.of_apply]
  split_ifs
  · exact isHomogeneous_one ℕ+ ℚ
  · exact isHomogeneous_zero ℕ+ ℚ _

/-- **A term is homogeneous of degree `s - |S|`.** -/
theorem termH_isHomogeneous (X Y : Fin s → ℤ) (S : Finset (Fin s)) :
    IsHomogeneous (termH X Y S) (s - S.card) := by
  classical
  unfold termH
  rw [Matrix.det_apply]
  refine IsHomogeneous.sum _ _ _ fun σ _ => ?_
  rw [Units.smul_def]
  have hp : IsHomogeneous (∏ i, (Matrix.of fun i j => if i ∈ S then unitMatH X Y i j
      else offMatH X Y i j) (σ i) i) (∑ i, (if σ i ∈ S then 0 else 1)) := by
    refine IsHomogeneous.prod _ _ _ fun i _ => ?_
    simp only [Matrix.of_apply]
    split_ifs with h
    · exact isHomogeneous_unitMatH X Y _ _
    · exact isHomogeneous_offMatH X Y _ _
  have hsum : (∑ i, (if σ i ∈ S then 0 else 1)) = s - S.card := by
    rw [Equiv.sum_comp σ (fun r => if r ∈ S then 0 else 1)]
    rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, smul_eq_mul, mul_one]
    have : (Finset.univ.filter fun r => r ∉ S) = Sᶜ := by ext; simp
    rw [this, Finset.card_compl, Fintype.card_fin]
  rw [hsum] at hp
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> rw [h]
  · simpa using hp
  · simpa using hp.neg

theorem termH_unmatched (X Y : Fin s → ℤ) (S : Finset (Fin s)) (hS : ¬ Matched X Y S) :
    termH X Y S = 0 := by
  classical
  unfold Matched at hS
  push Not at hS
  obtain ⟨i, hi, hno⟩ := hS
  unfold termH
  refine Matrix.det_eq_zero_of_row_eq_zero i fun j => ?_
  simp only [Matrix.of_apply, if_pos hi, unitMatH]
  rw [if_neg]
  exact fun h => hno j h.symm

/-- **The sets of degrees.**  Every term has degree at least `s - |Z|`, where `Z` is the set of unit
rows, and the lowest degree occurs only for `S = Z`. -/
theorem homogeneousComponent_termH {X Y : Fin s → ℤ} (S : Finset (Fin s)) (d : ℕ) :
    homogeneousComponent d (termH X Y S) = if d = s - S.card then termH X Y S else 0 :=
  homogeneousComponent_of_mem (termH_isHomogeneous X Y S)

theorem homogeneousComponent_low {X Y : Fin s → ℤ} {d : ℕ} (hd : d < s - (unitRows X Y).card) :
    homogeneousComponent d (boardDet X Y) = 0 := by
  classical
  rw [boardDet_eq_sum_termH, map_sum]
  refine Finset.sum_eq_zero fun S _ => ?_
  rw [homogeneousComponent_termH]
  split_ifs with h
  · by_cases hS : Matched X Y S
    · exfalso
      have := Finset.card_le_card (subset_unitRows hS)
      omega
    · exact termH_unmatched X Y S hS
  · rfl

open Classical in
/-- The retained determinant `det (h_{x_i - y_j})` over the rows outside `S` and the columns outside
the unit columns of `S`, each in increasing order. -/
noncomputable def retDetH (X Y : Fin s → ℤ) (S : Finset (Fin s)) : CompleteRing :=
  if h : (S.image (uMap X Y))ᶜ.card = s - S.card then
    (Matrix.of fun a b : Fin (s - S.card) =>
      complete (X (Sᶜ.orderEmbOfFin (by rw [Finset.card_compl, Fintype.card_fin]) a) -
        Y ((S.image (uMap X Y))ᶜ.orderEmbOfFin h b))).det
  else 0

theorem termH_unitRows {X Y : Fin s → ℤ} (hX : StrictAnti X) (hY : StrictAnti Y) :
    termH X Y (unitRows X Y) =
      (-1) ^ (∑ i ∈ unitRows X Y, ((i : ℕ) + (uMap X Y i : ℕ))) * retDetH X Y (unitRows X Y) := by
  classical
  set Z := unitRows X Y with hZ
  have hS : Matched X Y Z := matched_unitRows X Y
  have hc := card_compl_image_uMap hX hY Z hS
  have hr : Zᶜ.card = s - Z.card := by rw [Finset.card_compl, Fintype.card_fin]
  unfold termH
  rw [det_unit_rows Z.card s Z rfl (uMap X Y)
    (Matrix.of fun i j => if i ∈ Z then unitMatH X Y i j else offMatH X Y i j) (s - Z.card)
    (Zᶜ.orderEmbOfFin hr) ((Z.image (uMap X Y))ᶜ.orderEmbOfFin hc) (uMap_strictMonoOn hX hY Z hS)
    ?_ (OrderEmbedding.strictMono _) (OrderEmbedding.strictMono _)
    (fun x => by rw [Finset.range_orderEmbOfFin]; simp)
    (fun x => by rw [Finset.range_orderEmbOfFin]; simp)]
  · rw [retDetH, dif_pos hc]
    congr 1
    congr 1
    ext a b
    simp only [Matrix.submatrix_apply, Matrix.of_apply]
    have hnot : Zᶜ.orderEmbOfFin hr a ∉ Z := by
      exact Finset.mem_compl.mp (Finset.orderEmbOfFin_mem Zᶜ hr a)
    rw [if_neg hnot]
    have hne : X (Zᶜ.orderEmbOfFin hr a) ≠ Y ((Z.image (uMap X Y))ᶜ.orderEmbOfFin hc b) := by
      intro heq
      apply hnot
      change _ ∈ unitRows X Y
      unfold unitRows
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨_, heq.symm⟩
    simp [offMatH, hne]
  · intro i hi j
    simp only [Matrix.of_apply, if_pos hi, unitMatH]
    have hy := Y_uMap (hS i hi)
    by_cases h : j = uMap X Y i
    · rw [if_pos h, if_pos]; rw [h, hy]
    · rw [if_neg h, if_neg]
      intro heq
      apply h
      apply hY.injective
      rw [hy, heq]

/-- **The initial form of a board determinant** (`lem:distinct-leading`, geometric core formula):
the component of ordinary degree `s - |Z|` is `±` the determinant of the core board, and lower
components vanish. -/
theorem homogeneousComponent_core {X Y : Fin s → ℤ} (hX : StrictAnti X) (hY : StrictAnti Y) :
    homogeneousComponent (s - (unitRows X Y).card) (boardDet X Y) =
      (-1) ^ (∑ i ∈ unitRows X Y, ((i : ℕ) + (uMap X Y i : ℕ))) *
        retDetH X Y (unitRows X Y) := by
  classical
  rw [boardDet_eq_sum_termH, map_sum, Finset.sum_eq_single (unitRows X Y)]
  · rw [homogeneousComponent_termH, if_pos rfl, termH_unitRows hX hY]
  · intro S _ hne
    rw [homogeneousComponent_termH]
    split_ifs with h
    · by_cases hS : Matched X Y S
      · exfalso
        have hsub := subset_unitRows hS
        have hcle := Finset.card_le_card hsub
        have hZs : (unitRows X Y).card ≤ s := by simpa using Finset.card_le_univ (unitRows X Y)
        have : S.card = (unitRows X Y).card := by omega
        exact hne (Finset.eq_of_subset_of_card_le hsub (by omega))
      · exact termH_unmatched X Y S hS
    · rfl
  · intro h; exact absurd (Finset.mem_univ _) h

theorem ordLow_eq_of_components {g : SkewGluing.Lambda} {d0 : ℕ} (hlow : ∀ d < d0, homogeneousComponent d g = 0)
    (hne : homogeneousComponent d0 g ≠ 0) : ordLow g = d0 := by
  unfold ordLow
  apply le_antisymm
  · exact Nat.sInf_le hne
  · have hmem : sInf {d | homogeneousComponent d g ≠ 0} ∈ {d | homogeneousComponent d g ≠ 0} :=
      Nat.sInf_mem ⟨d0, hne⟩
    by_contra hlt
    push Not at hlt
    exact hmem (hlow _ hlt)

/-- **Initial form of a board determinant** (`lem:distinct-leading`, geometric core formula): if
the core determinant is nonzero, the lowest ordinary degree of `det (h_{x_i - y_j})` is `s - |Z|`
and its initial form is `±` the core determinant. -/
theorem ordLow_inOrd_core {X Y : Fin s → ℤ} (hX : StrictAnti X) (hY : StrictAnti Y)
    (hne : retDetH X Y (unitRows X Y) ≠ 0) :
    ordLow (boardDet X Y) = s - (unitRows X Y).card ∧
      inOrd (boardDet X Y) = (-1) ^ (∑ i ∈ unitRows X Y, ((i : ℕ) + (uMap X Y i : ℕ))) *
        retDetH X Y (unitRows X Y) := by
  have hcore := homogeneousComponent_core hX hY
  have hn : homogeneousComponent (s - (unitRows X Y).card) (boardDet X Y) ≠ 0 := by
    rw [hcore]
    exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) hne
  have ho := ordLow_eq_of_components (fun d hd => homogeneousComponent_low hd) hn
  refine ⟨ho, ?_⟩
  unfold inOrd
  rw [ho, hcore]

end SkewRibbonPeriod
