/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.ForestBoards

/-!
# The coefficient of a forest's lower coframe at the start of a block

A weak forest of `p + (m + (b + 1))` entries, read in decreasing order, is a leading part of `p`
entries, a block of `b + 1` entries, and a lower part of `m` entries, with cuts between them.  The
lower part completes to a connected board `K` at the top label `c`, the lowest column of the block,
and the block normalized by `c` is a head board `B`.  The coefficient of the lower coframe at `c`
is `-(-1)^m s_{K⋆B} / (κ_K s_B)`, which is `Ψ_K(B)` of the paper.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction SkewCofactorIndependence SkewCoframeRigidity Hprod PeriodBand
  SkewRibbonPeriod SkewRibbonPeriod.Response Bridge

/-- A weak forest read as leading `p` entries, a block of `b + 1` entries, and a lower part of `m`
entries, with the cuts above and below the block and the block linked and positive. -/
structure Split {p m b : ℕ} (I C : Fin (p + (m + (b + 1))) → ℤ) : Prop where
  anti_I : StrictAnti I
  anti_C : StrictAnti C
  le : ∀ i, C i ≤ I i
  pos : ∀ j, 0 < C j
  sep_top : ∀ i j : Fin (p + (m + (b + 1))), (j : ℕ) < p → p ≤ (i : ℕ) → I i < C j
  sep_bot : ∀ i j : Fin (p + (m + (b + 1))), (j : ℕ) < p + (b + 1) → p + (b + 1) ≤ (i : ℕ) →
    I i < C j
  linked : ∀ j : Fin (b + 1), ∀ hj : j.val < b,
    C ⟨p + j, (by omega)⟩ ≤ I ⟨p + j + 1, (by omega)⟩
  strict : ∀ j : Fin (b + 1), C ⟨p + j, by have := j.isLt; omega⟩ < I ⟨p + j, by have := j.isLt; omega⟩

section Split

variable {p m b : ℕ} (I C : Fin (p + (m + (b + 1))) → ℤ)

/-- The block's entries of a list. -/
def blockList (f : Fin (p + (m + (b + 1))) → ℤ) : Fin (b + 1) → ℤ :=
  fun j => f ⟨p + j, by have := j.isLt; omega⟩

/-- The lower part's entries of a list. -/
def lowerList (f : Fin (p + (m + (b + 1))) → ℤ) : Fin m → ℤ :=
  fun j => f ⟨p + (b + 1) + j, by have := j.isLt; omega⟩

/-- The lowest column of the block. -/
def blockStart (f : Fin (p + (m + (b + 1))) → ℤ) : ℤ := f ⟨p + b, by omega⟩

variable {I C}

theorem Split.lower_anti_I (h : Split I C) : StrictAnti (lowerList I) := fun a a' hab =>
  h.anti_I (Fin.mk_lt_mk.mpr (by have := Fin.lt_def.mp hab; omega))

theorem Split.lower_anti_C (h : Split I C) : StrictAnti (lowerList C) := fun a a' hab =>
  h.anti_C (Fin.mk_lt_mk.mpr (by have := Fin.lt_def.mp hab; omega))

theorem Split.lower_le (h : Split I C) (j : Fin m) : lowerList C j ≤ lowerList I j := h.le _

theorem Split.lower_pos (h : Split I C) (j : Fin m) : 0 < lowerList C j := h.pos _

theorem Split.block_anti_I (h : Split I C) : StrictAnti (blockList I) := fun a a' hab =>
  h.anti_I (Fin.mk_lt_mk.mpr (by have := Fin.lt_def.mp hab; omega))

theorem Split.block_anti_C (h : Split I C) : StrictAnti (blockList C) := fun a a' hab =>
  h.anti_C (Fin.mk_lt_mk.mpr (by have := Fin.lt_def.mp hab; omega))

theorem Split.block_strict (h : Split I C) (j : Fin (b + 1)) : blockList C j < blockList I j :=
  h.strict j

theorem Split.block_last (h : Split I C) : blockList C (Fin.last b) = blockStart C := by
  simp only [blockList, blockStart, Fin.val_last]

theorem Split.lower_lt_start (h : Split I C) (j : Fin m) : lowerList I j < blockStart C :=
  h.sep_bot _ ⟨p + b, by omega⟩ (by simp only; omega) (by simp only [lowerList]; omega)

theorem Split.start_pos (h : Split I C) : 0 < blockStart C := h.pos _

/-- The connected completion of the lower part at the start of the block. -/
noncomputable def Split.K (h : Split I C) : BetaDiagram (m + 1) :=
  forestBoard (lowerList I) (lowerList C) h.lower_anti_I h.lower_anti_C h.lower_le h.lower_pos
    h.lower_lt_start h.start_pos

/-- The head board of the block. -/
noncomputable def Split.B (h : Split I C) : BetaDiagram (b + 1) :=
  blockBoard (blockList I) (blockList C) h.block_anti_I h.block_anti_C (blockStart C)
    h.block_strict h.block_last

theorem Split.K_norm (h : Split I C) : IsNorm h.K :=
  forestBoard_norm _ _ _ _ _ _

theorem Split.K_connected (h : Split I C) : h.K.Connected :=
  forestBoard_connected _ _ _ _ _ _

theorem Split.B_norm (h : Split I C) : IsNorm h.B := blockBoard_norm _ _ _ _

theorem Split.B_connected (h : Split I C) : h.B.Connected :=
  blockBoard_connected _ _ _ _ fun j hj => by
    have := h.linked j (by omega)
    simp only [blockList]
    exact this

theorem Split.K_row_zero (h : Split I C) : h.K.row 0 = blockStart C := forestBoard_row_zero _ _ _ _ _ _

theorem Split.trailing_rows (h : Split I C) :
    (fun i : Fin (m + (b + 1)) => I (Fin.natAdd p i)) =
      fun i => (Fin.append (fun i : Fin m => rowSeq h.K i)
        (fun i : Fin (b + 1) => h.K.row 0 + rowSeq h.B i)) (Fin.rev i) := by
  funext i
  obtain ⟨i', rfl⟩ : ∃ i', i = Fin.rev i' := ⟨Fin.rev i, (Fin.rev_rev i).symm⟩
  rw [Fin.rev_rev]
  refine Fin.addCases (fun a => ?_) (fun j => ?_) i'
  · rw [Fin.append_left]
    have e := rowSeq_forestBoard_lt h.lower_anti_I h.lower_anti_C h.lower_le h.lower_pos
      h.lower_lt_start h.start_pos a.isLt
    change I _ = rowSeq (forestBoard _ _ _ _ _ _ _ _) a
    rw [show (a : ℕ) = (⟨a.val, a.isLt⟩ : Fin m).val from rfl, e]
    change _ = I ⟨p + (b + 1) + (Fin.rev ⟨a.val, a.isLt⟩ : Fin m).val, _⟩
    congr 1
    ext
    simp only [Fin.natAdd, Fin.val_rev, Fin.val_castAdd]
    omega
  · rw [Fin.append_right, h.K_row_zero]
    have e := rowSeq_blockBoard h.block_anti_I h.block_anti_C h.block_strict h.block_last j.isLt
    change I _ = blockStart C + rowSeq (blockBoard _ _ _ _ _ _ _) j
    rw [show (j : ℕ) = (⟨j.val, j.isLt⟩ : Fin (b + 1)).val from rfl, e]
    change _ = blockStart C + (I ⟨p + (Fin.rev ⟨j.val, j.isLt⟩ : Fin (b + 1)).val, _⟩ - blockStart C)
    rw [add_sub_cancel]
    congr 1
    ext
    simp only [Fin.natAdd, Fin.val_rev, Fin.val_natAdd]
    omega

theorem Split.trailing_cols (h : Split I C) :
    (fun i : Fin (m + (b + 1)) => C (Fin.natAdd p i)) =
      fun i => (Fin.append (fun i : Fin m => colSeq h.K (i + 1))
        (fun j : Fin (b + 1) => h.K.row 0 + colSeq h.B j)) (Fin.rev i) := by
  funext i
  obtain ⟨i', rfl⟩ : ∃ i', i = Fin.rev i' := ⟨Fin.rev i, (Fin.rev_rev i).symm⟩
  rw [Fin.rev_rev]
  refine Fin.addCases (fun a => ?_) (fun j => ?_) i'
  · rw [Fin.append_left]
    have e := colSeq_forestBoard_succ h.lower_anti_I h.lower_anti_C h.lower_le h.lower_pos
      h.lower_lt_start h.start_pos a.isLt
    change C _ = colSeq (forestBoard _ _ _ _ _ _ _ _) (a + 1)
    rw [show (a : ℕ) = (⟨a.val, a.isLt⟩ : Fin m).val from rfl, e]
    change _ = C ⟨p + (b + 1) + (Fin.rev ⟨a.val, a.isLt⟩ : Fin m).val, _⟩
    congr 1
    ext
    simp only [Fin.natAdd, Fin.val_rev, Fin.val_castAdd]
    omega
  · rw [Fin.append_right, h.K_row_zero]
    have e := colSeq_blockBoard h.block_anti_I h.block_anti_C h.block_strict h.block_last j.isLt
    change C _ = blockStart C + colSeq (blockBoard _ _ _ _ _ _ _) j
    rw [show (j : ℕ) = (⟨j.val, j.isLt⟩ : Fin (b + 1)).val from rfl, e]
    change _ = blockStart C + (C ⟨p + (Fin.rev ⟨j.val, j.isLt⟩ : Fin (b + 1)).val, _⟩ - blockStart C)
    rw [add_sub_cancel]
    congr 1
    ext
    simp only [Fin.natAdd, Fin.val_rev, Fin.val_natAdd]
    omega

theorem Split.kappa_ne_zero (h : Split I C) :
    (rawMatrix hh (fun i : Fin m => rowSeq h.K i) (fun i : Fin m => colSeq h.K (i + 1))).det ≠ 0 := by
  have e : rawMatrix hh (fun i : Fin m => rowSeq h.K i) (fun i : Fin m => colSeq h.K (i + 1)) =
      (jtMatrix (lowerList I) (lowerList C)).submatrix Fin.rev Fin.rev := by
    refine Matrix.ext fun i j => ?_
    simp only [rawMatrix, jtMatrix, Matrix.of_apply, Matrix.submatrix_apply]
    have e1 := rowSeq_forestBoard_lt h.lower_anti_I h.lower_anti_C h.lower_le h.lower_pos
      h.lower_lt_start h.start_pos i.isLt
    have e2 := colSeq_forestBoard_succ h.lower_anti_I h.lower_anti_C h.lower_le h.lower_pos
      h.lower_lt_start h.start_pos j.isLt
    change hh (rowSeq (forestBoard _ _ _ _ _ _ _ _) i - colSeq (forestBoard _ _ _ _ _ _ _ _) (j + 1))
      = _
    rw [e1, e2]
  have h1 : ((jtMatrix (lowerList I) (lowerList C)).submatrix Fin.rev Fin.rev).det =
      (jtMatrix (lowerList I) (lowerList C)).det :=
    Matrix.det_submatrix_equiv_self Fin.revPerm _
  rw [e, h1]
  exact jt_det_ne_zero h.lower_anti_I h.lower_anti_C h.lower_le

/-- **The coefficient of the lower coframe at the start of a block** is `Ψ_K(B)`: it is
`-(-1)^m s_{K⋆B} / (κ_K s_B)`, with `K` the connected completion of the lower part and `B` the
block, normalized by its lowest column. -/
theorem Split.coeff (h : Split I C) :
    (srcR I C).coeff (blockStart C).toNat =
      -((-1) ^ m * iota (splice h.B h.K h.B_norm h.K_norm).schur /
        (iota (rawMatrix hh (fun i : Fin m => rowSeq h.K i)
          (fun i : Fin m => colSeq h.K (i + 1))).det * iota h.B.schur)) := by
  have hκ := jt_det_ne_zero h.anti_I h.anti_C h.le
  have hκ₂ : (jtMatrix (fun i : Fin (m + (b + 1)) => I (Fin.natAdd p i))
      fun i : Fin (m + (b + 1)) => C (Fin.natAdd p i)).det ≠ 0 :=
    jt_det_ne_zero
      (h.anti_I.comp_strictMono (fun a a' hab => by
        simp only [Fin.lt_def, Fin.val_natAdd]; have := Fin.lt_def.mp hab; omega))
      (h.anti_C.comp_strictMono (fun a a' hab => by
        simp only [Fin.lt_def, Fin.val_natAdd]; have := Fin.lt_def.mp hab; omega))
      (fun i => h.le _)
  have hz : ∀ (i : Fin (m + (b + 1))) (j : Fin p),
      I (Fin.natAdd p i) - C (Fin.castAdd (m + (b + 1)) j) < 0 := fun i j => by
    have := h.sep_top (Fin.natAdd p i) (Fin.castAdd (m + (b + 1)) j) (by simp) (by simp)
    omega
  have := HeadCoeff.forward_coeff_head h.B h.K h.B_norm h.K_norm h.kappa_ne_zero I C h.anti_C.injective h.pos
    hκ hκ₂ hz h.trailing_rows h.trailing_cols
  have hidx : (Fin.natAdd p (Fin.rev (Fin.natAdd m (0 : Fin (b + 1)))) :
      Fin (p + (m + (b + 1)))) = ⟨p + b, by omega⟩ :=
    Fin.ext (by simp [Fin.val_rev]; omega)
  rw [hidx] at this
  exact this

end Split


/-- A weak forest read as leading `p` entries, a genuine unit (a row and a column at the same
label), and a lower part of `m` entries, with the cuts above and below the unit. -/
structure USplit {p m : ℕ} (I C : Fin (p + (m + (0 + 1))) → ℤ) : Prop where
  anti_I : StrictAnti I
  anti_C : StrictAnti C
  le : ∀ i, C i ≤ I i
  pos : ∀ j, 0 < C j
  sep_top : ∀ i j : Fin (p + (m + (0 + 1))), (j : ℕ) < p → p ≤ (i : ℕ) → I i < C j
  sep_bot : ∀ i j : Fin (p + (m + (0 + 1))), (j : ℕ) < p + 1 → p + 1 ≤ (i : ℕ) → I i < C j
  unit : I ⟨p, by omega⟩ = C ⟨p, by omega⟩

section USplit

variable {p m : ℕ} {I C : Fin (p + (m + (0 + 1))) → ℤ}

theorem USplit.lower_anti_I (h : USplit I C) : StrictAnti (lowerList I) := fun a a' hab =>
  h.anti_I (Fin.mk_lt_mk.mpr (by have := Fin.lt_def.mp hab; omega))

theorem USplit.lower_anti_C (h : USplit I C) : StrictAnti (lowerList C) := fun a a' hab =>
  h.anti_C (Fin.mk_lt_mk.mpr (by have := Fin.lt_def.mp hab; omega))

theorem USplit.lower_lt_start (h : USplit I C) (j : Fin m) : lowerList I j < blockStart C :=
  h.sep_bot _ ⟨p + 0, by omega⟩ (by simp only; omega) (by simp only [lowerList]; omega)

theorem USplit.start_pos (h : USplit I C) : 0 < blockStart C := h.pos _

theorem USplit.kappa_ne_zero (h : USplit I C) :
    (jtMatrix (lowerList I) (lowerList C)).det ≠ 0 :=
  jt_det_ne_zero h.lower_anti_I h.lower_anti_C (fun j => h.le _)

/-- **The coefficient at a genuine unit** is `-χ_K`, minus the bordered Schur complement of the
lower part at the unit's label. -/
theorem USplit.coeff (h : USplit I C) :
    (srcR I C).coeff (blockStart C).toNat = -srcF (lowerList I) (lowerList C) (blockStart C) := by
  have hκ := jt_det_ne_zero h.anti_I h.anti_C h.le
  have hκ₂ : (jtMatrix (fun i : Fin (m + (0 + 1)) => I (Fin.natAdd p i))
      fun i : Fin (m + (0 + 1)) => C (Fin.natAdd p i)).det ≠ 0 :=
    jt_det_ne_zero
      (h.anti_I.comp_strictMono (fun a a' hab => by
        simp only [Fin.lt_def, Fin.val_natAdd]; have := Fin.lt_def.mp hab; omega))
      (h.anti_C.comp_strictMono (fun a a' hab => by
        simp only [Fin.lt_def, Fin.val_natAdd]; have := Fin.lt_def.mp hab; omega))
      (fun i => h.le _)
  have hz : ∀ (i : Fin (m + (0 + 1))) (j : Fin p),
      I (Fin.natAdd p i) - C (Fin.castAdd (m + (0 + 1)) j) < 0 := fun i j => by
    have := h.sep_top (Fin.natAdd p i) (Fin.castAdd (m + (0 + 1)) j) (by simp) (by simp)
    omega
  have hcol := srcR_coeff_col I C h.anti_C.injective h.pos ⟨p, by omega⟩
  have hs := HeadCoeff.srcU_trailing I C hκ hκ₂ hz (0 : Fin (m + (0 + 1)))
  have hcons_I : (fun i : Fin (m + 1) => I (Fin.natAdd p i)) =
      Fin.cons (α := fun _ => ℤ) (blockStart C) (lowerList I) := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [Fin.cons_zero, blockStart]
      have := h.unit
      simpa [Fin.natAdd] using this
    · simp only [Fin.cons_succ, lowerList]
      congr 1
      ext
      simp only [Fin.natAdd, Fin.val_succ]
      omega
  have hcons_C : (fun i : Fin (m + 1) => C (Fin.natAdd p i)) =
      Fin.cons (α := fun _ => ℤ) (blockStart C) (lowerList C) := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [Fin.cons_zero, blockStart]
      simp [Fin.natAdd]
    · simp only [Fin.cons_succ, lowerList]
      congr 1
      ext
      simp only [Fin.natAdd, Fin.val_succ]
      omega
  have e : (Fin.natAdd p (0 : Fin (m + (0 + 1))) : Fin (p + (m + (0 + 1)))) = ⟨p, by omega⟩ :=
    Fin.ext (by simp)
  rw [e] at hs
  have hs' : srcU I C ⟨p, by omega⟩ =
      srcU (Fin.cons (α := fun _ => ℤ) (blockStart C) (lowerList I))
        (Fin.cons (α := fun _ => ℤ) (blockStart C) (lowerList C)) 0 := by
    rw [hs]
    have := hcons_I
    have := hcons_C
    simp only [hcons_I, hcons_C]
  have hunit := srcU_cons_unit (x := blockStart C) h.lower_anti_I h.lower_anti_C
    (fun j => h.le _) h.lower_lt_start
  have e0 : blockStart C = C ⟨p, by omega⟩ := rfl
  have hc2 : (srcR I C).coeff (blockStart C).toNat = -srcU I C ⟨p, by omega⟩ := hcol
  rw [hc2, hs', hunit]
  simp

end USplit

end SkewRestorationBash
