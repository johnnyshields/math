/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.NativeExtSeries
import SkewRestorationBash.Exit.NativeGridUnitCoeff

/-!
# The square cuts of an exterior at the grid seats

The bands of an exterior are balanced, so the rows and columns of the profile of the exterior
below the grid seat `j p` are equal in number, and the profile has the square cut before `j p`
(`ext_square_cut`).  When the band `j` is a genuine unit (`H₀`: a row and the grid column at the
seat) the cut before `j p + 1` is square as well (`ext_unit_cut`).

Sorry-free.
-/

namespace SkewRestorationBash

namespace Recurrence

open SkewGluing SkewRibbonPeriod SkewRibbonPeriod.Response BandUnion PeriodBand HeadCoeff

/-- The `t`-th smallest element of a finite set is at most `e` iff `t` is below the number of
elements at most `e`. -/
theorem kth_le_iff (S : Finset ℕ) (n : ℕ) (hS : S.card = n) (e : ℕ) (t : Fin n) :
    S.orderEmbOfFin hS t ≤ e ↔ t.val < (S.filter (· ≤ e)).card := by
  constructor
  · intro ht
    by_contra hcon
    have := Kth.lt_kth_of_card_le S n hS e t (not_lt.mp hcon)
    omega
  · exact Kth.kth_le_of_lt_card S n hS e t

/-- The `t`-th row and the `t`-th column of two flag lists lie on the same side of a seat at which
the numbers of rows and columns up to the seat agree. -/
theorem flag_cut_iff (R C : Finset ℕ) (n : ℕ) (hR : R.card = n) (hC : C.card = n) (e : ℕ)
    (h : (R.filter (· ≤ e)).card = (C.filter (· ≤ e)).card) (t : Fin n) :
    R.orderEmbOfFin hR t ≤ e ↔ C.orderEmbOfFin hC t ≤ e := by
  rw [kth_le_iff R n hR e t, kth_le_iff C n hC e t, h]

variable {p k : ℕ} {I C : Finset ℕ} {lab : ℕ → Band}

/-- The numbers of rows and columns of the exterior up to the seat `j p - 1` agree. -/
theorem ext_card_below (h : ExtOK p I C lab k) {j : ℕ} (hj : 0 < j) (hjk : j ≤ k) :
    ((unionAt p k (rowsB I lab k)).filter (· ≤ j * p - 1)).card =
      ((unionAt p k (colsB C lab k)).filter (· ≤ j * p - 1)).card := by
  have hjk' : j - 1 < k := by omega
  have hy : p - 1 < p := by have := h.hp; omega
  have hseat : j * p - 1 = (j - 1) * p + (p - 1) := by
    have := h.hp
    obtain ⟨j', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
    simp only [Nat.succ_sub_one, Nat.succ_mul]
    omega
  rw [hseat, filter_card_unionAt (rowsB_subset h) k hjk' hy,
    filter_card_unionAt (colsB_subset h) k hjk' hy]
  have e1 : ((rowsB I lab k (j - 1)).filter (· ≤ p - 1)).card = (rowsB I lab k (j - 1)).card :=
    congrArg Finset.card (Finset.filter_true_of_mem fun x hx => by
      have := Finset.mem_range.mp (rowsB_subset h _ hx); omega)
  have e2 : ((colsB C lab k (j - 1)).filter (· ≤ p - 1)).card = (colsB C lab k (j - 1)).card :=
    congrArg Finset.card (Finset.filter_true_of_mem fun x hx => by
      have := Finset.mem_range.mp (colsB_subset h _ hx); omega)
  rw [e1, e2, colsB_card_all h]
  congr 1
  exact Finset.sum_congr rfl fun m _ => (colsB_card_all h m).symm

/-- **The square cut before the grid seat `j p`.** -/
theorem ext_square_cut (h : ExtOK p I C lab k) (hk : 0 < k) {j : ℕ} (hj : 0 < j) (hjk : j ≤ k) :
    ∀ i : Fin (unionAt p k (rowsB I lab k)).card,
      (extProfile h hk).xi i.succ < ((j * p : ℕ) : ℤ) ↔
        (extProfile h hk).zeta i.castSucc < ((j * p : ℕ) : ℤ) := by
  intro i
  have hpj : 0 < j * p := Nat.mul_pos hj h.hp
  unfold extProfile
  rw [(flagProfile_lists _ _ _ _ _ _ _ _ _ _ _).1, (flagProfile_lists _ _ _ _ _ _ _ _ _ _ _).2]
  simp only [flagBetaPair, Fin.val_succ, Nat.succ_ne_zero, dite_false, Fin.val_castSucc]
  have hne : ¬ (i.val = (unionAt p k (rowsB I lab k)).card) := by have := i.isLt; omega
  simp only [hne, dite_false]
  have e : (⟨(unionAt p k (rowsB I lab k)).card - (i.val + 1), by have := i.isLt; omega⟩ :
      Fin (unionAt p k (rowsB I lab k)).card) =
      ⟨(unionAt p k (rowsB I lab k)).card - 1 - i.val, by have := i.isLt; omega⟩ :=
    Fin.ext (by simp only; omega)
  rw [e]
  have hcard := flag_cut_iff (unionAt p k (rowsB I lab k)) (unionAt p k (colsB C lab k)) _ rfl
    (card_unionAt_eq (rowsB_subset h) (colsB_subset h) (colsB_card_all h) k) (j * p - 1)
    (ext_card_below h hj hjk)
    ⟨(unionAt p k (rowsB I lab k)).card - 1 - i.val, by have := i.isLt; omega⟩
  constructor
  · intro hx
    have : (((unionAt p k (rowsB I lab k)).orderEmbOfFin rfl
        ⟨(unionAt p k (rowsB I lab k)).card - 1 - i.val, by have := i.isLt; omega⟩ : ℕ) : ℤ)
        < ((j * p : ℕ) : ℤ) := hx
    have h2 := hcard.mp (by omega)
    omega
  · intro hx
    have h3 := hcard.mpr (by
      have : ((unionAt p k (colsB C lab k)).orderEmbOfFin
          (card_unionAt_eq (rowsB_subset h) (colsB_subset h) (colsB_card_all h) k)
          ⟨(unionAt p k (rowsB I lab k)).card - 1 - i.val, by have := i.isLt; omega⟩ : ℕ) <
            j * p := by exact_mod_cast hx
      omega)
    omega



/-- The numbers of rows and columns up to the seat `j p` agree when the band `j` is a genuine unit. -/
theorem ext_card_unit (h : ExtOK p I C lab k) {j : ℕ} (hj : 0 < j) (hjk : j < k)
    (hu : lab j = Band.add 0) :
    ((unionAt p k (rowsB I lab k)).filter (· ≤ j * p)).card =
      ((unionAt p k (colsB C lab k)).filter (· ≤ j * p)).card := by
  have hp := h.hp
  have h0I : 0 ∉ I := fun hx => by have := Finset.mem_Icc.mp (h.hI hx); omega
  have h0C : 0 ∉ C := fun hx => by have := Finset.mem_Icc.mp (h.hC hx); omega
  have e := fun (S : ℕ → Finset ℕ) (hS : ∀ m, S m ⊆ Finset.range p) =>
    filter_card_unionAt hS k (m := j) (y := 0) hjk hp
  have hrows : ((rowsB I lab k j).filter (· ≤ 0)).card = 1 := by
    have : rowsB I lab k j = insert 0 I := by
      unfold rowsB; rw [if_pos hjk]; simp [bandOf, Nat.pos_iff_ne_zero.mp hj, hu, Band.rows]
    rw [this]
    have : (insert 0 I).filter (· ≤ 0) = {0} := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hx | hx, hle⟩
        · exact hx
        · exact absurd (Finset.mem_Icc.mp (h.hI hx)).1 (by omega)
      · rintro rfl; exact ⟨Or.inl rfl, le_rfl⟩
    rw [this]; simp
  have hcols : ((colsB C lab k j).filter (· ≤ 0)).card = 1 := by
    have : colsB C lab k j = insert 0 C := by
      unfold colsB; rw [if_pos hjk]; simp [bandOf, Nat.pos_iff_ne_zero.mp hj, hu, Band.cols]
    rw [this]
    have : (insert 0 C).filter (· ≤ 0) = {0} := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hx | hx, hle⟩
        · exact hx
        · exact absurd (Finset.mem_Icc.mp (h.hC hx)).1 (by omega)
      · rintro rfl; exact ⟨Or.inl rfl, le_rfl⟩
    rw [this]; simp
  have := e (rowsB I lab k) (rowsB_subset h)
  have h2 := e (colsB C lab k) (colsB_subset h)
  simp only [Nat.add_zero] at this h2
  rw [this, h2, hrows, hcols]
  congr 1
  exact Finset.sum_congr rfl fun m _ => (colsB_card_all h m).symm

/-- **The square cut before `j p + 1` at a genuine unit.** -/
theorem ext_unit_cut (h : ExtOK p I C lab k) (hk : 0 < k) {j : ℕ} (hj : 0 < j) (hjk : j < k)
    (hu : lab j = Band.add 0) :
    ∀ i : Fin (unionAt p k (rowsB I lab k)).card,
      (extProfile h hk).xi i.succ < ((j * p : ℕ) : ℤ) + 1 ↔
        (extProfile h hk).zeta i.castSucc < ((j * p : ℕ) : ℤ) + 1 := by
  intro i
  unfold extProfile
  rw [(flagProfile_lists _ _ _ _ _ _ _ _ _ _ _).1, (flagProfile_lists _ _ _ _ _ _ _ _ _ _ _).2]
  simp only [flagBetaPair, Fin.val_succ, Nat.succ_ne_zero, dite_false, Fin.val_castSucc]
  have hne : ¬ (i.val = (unionAt p k (rowsB I lab k)).card) := by have := i.isLt; omega
  simp only [hne, dite_false]
  have e : (⟨(unionAt p k (rowsB I lab k)).card - (i.val + 1), by have := i.isLt; omega⟩ :
      Fin (unionAt p k (rowsB I lab k)).card) =
      ⟨(unionAt p k (rowsB I lab k)).card - 1 - i.val, by have := i.isLt; omega⟩ :=
    Fin.ext (by simp only; omega)
  rw [e]
  have hcard := flag_cut_iff (unionAt p k (rowsB I lab k)) (unionAt p k (colsB C lab k)) _ rfl
    (card_unionAt_eq (rowsB_subset h) (colsB_subset h) (colsB_card_all h) k) (j * p)
    (ext_card_unit h hj hjk hu)
    ⟨(unionAt p k (rowsB I lab k)).card - 1 - i.val, by have := i.isLt; omega⟩
  constructor
  · intro hx
    have : (((unionAt p k (rowsB I lab k)).orderEmbOfFin rfl
        ⟨(unionAt p k (rowsB I lab k)).card - 1 - i.val, by have := i.isLt; omega⟩ : ℕ) : ℤ)
        < ((j * p : ℕ) : ℤ) + 1 := hx
    have h2 := hcard.mp (by omega)
    omega
  · intro hx
    have h3 := hcard.mpr (by
      have : ((unionAt p k (colsB C lab k)).orderEmbOfFin
          (card_unionAt_eq (rowsB_subset h) (colsB_subset h) (colsB_card_all h) k)
          ⟨(unionAt p k (rowsB I lab k)).card - 1 - i.val, by have := i.isLt; omega⟩ : ℕ) <
            j * p + 1 := by exact_mod_cast hx
      omega)
    omega



/-- **A genuine unit at the grid seat of an exterior:** the series coefficient is `-χ_K`, minus the
Schur complement of the lower part at the seat. -/
theorem extCoframe_unit (h : ExtOK p I C lab k) (hk : 0 < k)
    (hnv : Nonvanishing p I C (baseCoframe h hk)) {j : ℕ} (hj : 0 < j) (hjk : j < k)
    (hu : lab j = Band.add 0) :
    ∃ (pr n : ℕ) (hn : pr + (1 + n) = (unionAt p k (rowsB I lab k)).card),
      gridU p iotaLetters (baseCoframe h hk) lab j =
        -(iota (hh ((j * p : ℕ) : ℤ)) -
          ∑ i : Fin n, iota (hh (((j * p : ℕ) : ℤ) -
              (extProfile h hk).zeta (Fin.cast hn (Fin.natAdd pr (Fin.natAdd 1 i))).castSucc)) *
            srcU (fun i' : Fin n =>
                (extProfile h hk).xi (Fin.cast hn (Fin.natAdd pr (Fin.natAdd 1 i'))).succ)
              (fun i' : Fin n =>
                (extProfile h hk).zeta (Fin.cast hn (Fin.natAdd pr (Fin.natAdd 1 i'))).castSucc)
              i) := by
  have hpj : 0 < j * p := Nat.mul_pos hj h.hp
  have hex : ∃ i : Fin (unionAt p k (rowsB I lab k)).card,
      (extProfile h hk).xi i.succ = ((j * p : ℕ) : ℤ) := by
    refine (flagProfile_row_mem _ _ _ _ _ _ _ _ _ _ _ (j * p)).mpr ?_
    refine mem_unionAt_iff.mpr ⟨j, hjk, 0, ?_, by omega⟩
    unfold rowsB
    rw [if_pos hjk]
    simp [bandOf, Nat.pos_iff_ne_zero.mp hj, hu, Band.rows]
  obtain ⟨pr, n, hn, hcoef⟩ := forward_coeff_at_unit (extProfile h hk) ⟨j * p, hpj⟩
    (ext_square_cut h hk hj hjk.le) (ext_unit_cut h hk hj hjk hu) hex
  refine ⟨pr, n, hn, ?_⟩
  rw [← extCoframe_grid_coeff h hk hnv hjk]
  exact hcoef

end Recurrence

end SkewRestorationBash
