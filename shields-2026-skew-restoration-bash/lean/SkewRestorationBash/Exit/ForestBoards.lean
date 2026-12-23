/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.UnitShift
import SkewRestorationBash.Exit.SingleHeadCoeff
import SkewRestorationBash.Exit.SingleBoardDD

/-!
# Boards of a weak forest and of a block

The connected completion `K` of a weak forest at a top label `c` is `forestBoard`; its increasing
row sequence is the forest's rows read upward, followed by `c`, and its increasing column sequence
is `0` followed by the forest's columns read upward.  A block of a forest, normalized by its
lowest column, is a head board `B`.  The trailing part of a forest, a block above a lower forest,
is the splice of `B` on `K`, in the form used by the head-coefficient formula.
-/

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction SkewCofactorIndependence SkewCoframeRigidity Hprod PeriodBand
  SkewRibbonPeriod SkewRibbonPeriod.Response Bridge

section Boards

variable {m : ℕ} {I C : Fin m → ℤ}

theorem forestBoard_row_zero (hI : StrictAnti I) (hC : StrictAnti C) (hle : ∀ i, C i ≤ I i)
    (hpos : ∀ j, 0 < C j) {c : ℤ} (hc : ∀ i, I i < c) (hc0 : 0 < c) :
    (forestBoard I C hI hC hle hpos hc hc0).row 0 = c := by
  change (if h : (0 : Fin (m + 1)).val = 0 then c else I ⟨(0 : Fin (m + 1)).val - 1, by omega⟩) = c
  simp

theorem forestBoard_row_succ (hI : StrictAnti I) (hC : StrictAnti C) (hle : ∀ i, C i ≤ I i)
    (hpos : ∀ j, 0 < C j) {c : ℤ} (hc : ∀ i, I i < c) (hc0 : 0 < c) (i : Fin m) :
    (forestBoard I C hI hC hle hpos hc hc0).row i.succ = I i := by
  change (if h : (i.succ).val = 0 then c else I ⟨(i.succ).val - 1, by omega⟩) = I i
  rw [dif_neg (by simp)]
  simp

theorem forestBoard_col_castSucc (hI : StrictAnti I) (hC : StrictAnti C) (hle : ∀ i, C i ≤ I i)
    (hpos : ∀ j, 0 < C j) {c : ℤ} (hc : ∀ i, I i < c) (hc0 : 0 < c) (i : Fin m) :
    (forestBoard I C hI hC hle hpos hc hc0).col i.castSucc = C i := by
  change (if h : (i.castSucc).val < m then C ⟨(i.castSucc).val, h⟩ else 0) = C i
  rw [dif_pos (by simp)]
  simp

theorem forestBoard_col_last (hI : StrictAnti I) (hC : StrictAnti C) (hle : ∀ i, C i ≤ I i)
    (hpos : ∀ j, 0 < C j) {c : ℤ} (hc : ∀ i, I i < c) (hc0 : 0 < c) :
    (forestBoard I C hI hC hle hpos hc hc0).col (Fin.last m) = 0 := by
  change (if h : (Fin.last m).val < m then C ⟨(Fin.last m).val, h⟩ else 0) = 0
  rw [dif_neg (by simp)]

theorem forestBoard_norm (hI : StrictAnti I) (hC : StrictAnti C) (hle : ∀ i, C i ≤ I i)
    (hpos : ∀ j, 0 < C j) {c : ℤ} (hc : ∀ i, I i < c) (hc0 : 0 < c) :
    IsNorm (forestBoard I C hI hC hle hpos hc hc0) :=
  forestBoard_col_last hI hC hle hpos hc hc0

theorem forestBoard_connected (hI : StrictAnti I) (hC : StrictAnti C) (hle : ∀ i, C i ≤ I i)
    (hpos : ∀ j, 0 < C j) {c : ℤ} (hc : ∀ i, I i < c) (hc0 : 0 < c) :
    (forestBoard I C hI hC hle hpos hc hc0).Connected := by
  refine ⟨Nat.succ_pos _, fun i hi => ?_⟩
  change (if h : i.val < m then C ⟨i.val, h⟩ else 0) ≤
    (if h : (i.val + 1) = 0 then c else I ⟨i.val + 1 - 1, by omega⟩)
  rw [dif_pos (by omega), dif_neg (by omega)]
  exact hle _

end Boards


section Seq

variable {m : ℕ} {I C : Fin m → ℤ}

theorem rowSeq_forestBoard_lt (hI : StrictAnti I) (hC : StrictAnti C) (hle : ∀ i, C i ≤ I i)
    (hpos : ∀ j, 0 < C j) {c : ℤ} (hc : ∀ i, I i < c) (hc0 : 0 < c) {t : ℕ} (ht : t < m) :
    rowSeq (forestBoard I C hI hC hle hpos hc hc0) t = I (Fin.rev ⟨t, ht⟩) := by
  rw [rowSeq_apply _ t (by omega)]
  have : (⟨m - t, by omega⟩ : Fin (m + 1)) = Fin.succ (Fin.rev ⟨t, ht⟩) :=
    Fin.ext (by simp [Fin.val_rev]; omega)
  rw [this, forestBoard_row_succ]

theorem rowSeq_forestBoard_top (hI : StrictAnti I) (hC : StrictAnti C) (hle : ∀ i, C i ≤ I i)
    (hpos : ∀ j, 0 < C j) {c : ℤ} (hc : ∀ i, I i < c) (hc0 : 0 < c) :
    rowSeq (forestBoard I C hI hC hle hpos hc hc0) m = c := by
  rw [rowSeq_apply _ m (by omega)]
  have : (⟨m - m, by omega⟩ : Fin (m + 1)) = 0 := Fin.ext (by simp)
  rw [this, forestBoard_row_zero]

theorem colSeq_forestBoard_succ (hI : StrictAnti I) (hC : StrictAnti C) (hle : ∀ i, C i ≤ I i)
    (hpos : ∀ j, 0 < C j) {c : ℤ} (hc : ∀ i, I i < c) (hc0 : 0 < c) {t : ℕ} (ht : t < m) :
    colSeq (forestBoard I C hI hC hle hpos hc hc0) (t + 1) = C (Fin.rev ⟨t, ht⟩) := by
  rw [colSeq_apply _ (t + 1) (by omega)]
  have : (⟨m - (t + 1), by omega⟩ : Fin (m + 1)) = Fin.castSucc (Fin.rev ⟨t, ht⟩) :=
    Fin.ext (by simp [Fin.val_rev])
  rw [this, forestBoard_col_castSucc]

end Seq

/-- The head board of a block: the block's rows and columns, normalized by its lowest column. -/
def blockBoard {b : ℕ} (Ib Cb : Fin (b + 1) → ℤ) (hI : StrictAnti Ib) (hC : StrictAnti Cb)
    (c : ℤ) (hs : ∀ j, Cb j < Ib j) (hc : Cb (Fin.last b) = c) : BetaDiagram (b + 1) where
  row j := Ib j - c
  col j := Cb j - c
  row_strictAnti := fun a b' h => by have := hI h; change Ib b' - c < Ib a - c; omega
  col_strictAnti := fun a b' h => by have := hC h; change Cb b' - c < Cb a - c; omega
  row_nonempty := fun j => by have := hs j; change Cb j - c < Ib j - c; omega

section Block

variable {b : ℕ} {Ib Cb : Fin (b + 1) → ℤ}

theorem blockBoard_norm (hI : StrictAnti Ib) (hC : StrictAnti Cb) {c : ℤ} (hs : ∀ j, Cb j < Ib j)
    (hc : Cb (Fin.last b) = c) : IsNorm (blockBoard Ib Cb hI hC c hs hc) := by
  change Cb (Fin.last b) - c = 0
  omega

theorem blockBoard_connected (hI : StrictAnti Ib) (hC : StrictAnti Cb) {c : ℤ}
    (hs : ∀ j, Cb j < Ib j) (hc : Cb (Fin.last b) = c)
    (hl : ∀ j : Fin (b + 1), ∀ hj : j.val + 1 < b + 1, Cb j ≤ Ib ⟨j.val + 1, hj⟩) :
    (blockBoard Ib Cb hI hC c hs hc).Connected := by
  refine ⟨Nat.succ_pos _, fun i hi => ?_⟩
  change Cb i - c ≤ Ib ⟨i.val + 1, hi⟩ - c
  have := hl i hi
  omega

theorem rowSeq_blockBoard {c : ℤ} (hI : StrictAnti Ib) (hC : StrictAnti Cb)
    (hs : ∀ j, Cb j < Ib j) (hc : Cb (Fin.last b) = c) {t : ℕ} (ht : t < b + 1) :
    rowSeq (blockBoard Ib Cb hI hC c hs hc) t = Ib (Fin.rev ⟨t, ht⟩) - c := by
  rw [rowSeq_apply _ t ht]
  change Ib ⟨b - t, by omega⟩ - c = _
  congr 2
  exact Fin.ext (by simp [Fin.val_rev])

theorem colSeq_blockBoard {c : ℤ} (hI : StrictAnti Ib) (hC : StrictAnti Cb)
    (hs : ∀ j, Cb j < Ib j) (hc : Cb (Fin.last b) = c) {t : ℕ} (ht : t < b + 1) :
    colSeq (blockBoard Ib Cb hI hC c hs hc) t = Cb (Fin.rev ⟨t, ht⟩) - c := by
  rw [colSeq_apply _ t ht]
  change Cb ⟨b - t, by omega⟩ - c = _
  congr 2
  exact Fin.ext (by simp [Fin.val_rev])

end Block

end SkewRestorationBash
