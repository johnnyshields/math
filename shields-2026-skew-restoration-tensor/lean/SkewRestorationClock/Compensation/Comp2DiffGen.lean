/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Compensation/Comp2DiffGen.lean (full module, restored from the slim version for the cell admission closure)
import SkewRestorationClock.Compensation.Comp2DiffBase

/-!
# The difference of the two head blocks at the window `[3, 5]` of a proper board

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`lem:unique-end`).

For a profile `P` of span `M` whose proper padded inverse `L` has the cuts `3`, `6`, `M - 2` and
whose turn has the cuts `3`, `6`, with the corner `L[3, 5]` zero in both reads, the difference
`D = B_+ - B_-` of the head blocks at the window `[3, 5]` has

* `D[0, 1] = -L[M - 4, M - 3]`,
* `D[0, 2] = 0`,
* `D[1, 2] = L[4, 5]`,

and the two surviving entries are nonzero (`L[c, r] h_1 = 1`).  `DiffHyps P` collects the finite
facts about `P` that give this (`diff_entries`); `diff_hrd`, `diff_hD0`, `diff_hD1` are the three
arguments of the unique-end inclusion for the board transported along `span P = m'`.

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Windows
  SkewRestorationClock.Ribbon SkewRestorationClock.Strip Matrix PowerSeries

/-- The finite facts about a profile that determine `D = B_+ - B_-` at the window `[3, 5]`. -/
structure DiffHyps {n : ℕ} (P : Profile n) : Prop where
  hM : 6 ≤ Prof.span P
  c3 : IsCut (Prof.properPaddedInverse P) 3
  c6 : IsCut (Prof.properPaddedInverse P) 6
  t3 : IsCut (antiT (Prof.properPaddedInverse P)) 3
  t6 : IsCut (antiT (Prof.properPaddedInverse P)) 6
  cM2 : IsCut (Prof.properPaddedInverse P) (Prof.span P - 2)
  cor : Operators.blk (Prof.properPaddedInverse P) 3 3 (2 + 1) 0 (Fin.last 2) = 0
  corT : Operators.blk (antiT (Prof.properPaddedInverse P)) 3 3 (2 + 1) 0 (Fin.last 2) = 0
  h4 : 4 ∉ profRows P
  hM4 : Prof.span P - 4 ∉ profRows P
  c4 : 4 ∈ profCols P
  r5 : 5 ∈ profRows P
  low1 : ∀ i ∈ profRows P, i ≠ 5 → i < 4 ∨ 6 ≤ i
  cM4 : Prof.span P - 4 ∈ profCols P
  rM3 : Prof.span P - 3 ∈ profRows P
  low2 : ∀ i ∈ profRows P, i ≠ Prof.span P - 3 → i < Prof.span P - 4 ∨ Prof.span P - 2 ≤ i

section Gen

variable {n : ℕ} (P : Profile n)

theorem zero_notMem_cols : 0 ∉ profCols P := fun h =>
  Prof.properPadded_zero_notMem P ((memC_prof P 0).2 (by simpa using h))

theorem span_notMem_rows : Prof.span P ∉ profRows P := fun h => by
  have := rows_lt_span P h; omega

/-- The constant term of the unit of the proper board is `1`. -/
theorem unit_const_one :
    coeff 0 (unitU (Prof.span P) (Prof.properPaddedInverse P) jtSeries) = 1 := by
  have e : ∑ j : Fin (Prof.span P + 1),
      Prof.properPaddedInverse P ⟨0, Nat.succ_pos _⟩ j * coeff (j : ℕ) jtSeries = 0 := by
    refine Finset.sum_eq_zero fun j _ => ?_
    have := ext_row_zero_prof P (k := 0) j (zero_notMem_cols P)
    simp only [Operators.ext] at this
    rw [dif_pos ⟨Nat.succ_pos _, j.2⟩] at this
    rw [this, zero_mul]
  unfold unitU
  rw [map_sub, coeff_one, coeff_ofVec_of_lt _ (Nat.succ_pos _)]
  simp [Matrix.mulVec, dotProduct]
  simpa using e

/-- The constant term of the unit of the turned proper board is `1`. -/
theorem unit_const_one_turn :
    coeff 0 (unitU (Prof.span P) (antiT (Prof.properPaddedInverse P)) jtSeries) = 1 := by
  have e : ∑ j : Fin (Prof.span P + 1),
      antiT (Prof.properPaddedInverse P) ⟨0, Nat.succ_pos _⟩ j * coeff (j : ℕ) jtSeries = 0 := by
    refine Finset.sum_eq_zero fun j _ => ?_
    have h := ext_col_zero_prof P (k := Prof.span P - (j : ℕ)) (l := Prof.span P)
      (span_notMem_rows P)
    rw [antiT_apply]
    have : Prof.properPaddedInverse P j.rev (Fin.rev ⟨0, Nat.succ_pos _⟩) = 0 := by
      simp only [Operators.ext] at h
      have hj := j.2
      rw [dif_pos ⟨by omega, by omega⟩] at h
      rw [← h]
      congr 1
      · ext; simp [Fin.val_rev]
    rw [this, zero_mul]
  unfold unitU
  rw [map_sub, coeff_one, coeff_ofVec_of_lt _ (Nat.succ_pos _)]
  simp [Matrix.mulVec, dotProduct]
  simpa using e

variable {P}

theorem DiffHyps.diag45 (H : DiffHyps P) :
    Operators.ext (Prof.properPaddedInverse P) 4 5 * coeff 1 jtSeries = 1 := by
  have := left_diag_prof P (c := 4) (r := 5) (cut := 6) H.c4 H.r5 (by norm_num) H.c6
    (by norm_num) H.low1
  simpa using this

theorem DiffHyps.diagM (H : DiffHyps P) :
    Operators.ext (Prof.properPaddedInverse P) (Prof.span P - 4) (Prof.span P - 3) *
      coeff 1 jtSeries = 1 := by
  have hM := H.hM
  have := left_diag_prof P (c := Prof.span P - 4) (r := Prof.span P - 3)
    (cut := Prof.span P - 2) H.cM4 H.rM3 (by omega) H.cM2 (by omega) H.low2
  have e : Prof.span P - 3 - (Prof.span P - 4) = 1 := by omega
  rwa [e] at this

theorem DiffHyps.blk01 (H : DiffHyps P) :
    Operators.blk (Prof.properPaddedInverse P) 3 3 (2 + 1) 0 1 = 0 := by
  simp only [Operators.blk, Matrix.of_apply]
  exact ext_col_zero_prof P 3 (l := 3 + 1) H.h4

theorem DiffHyps.blkT01 (H : DiffHyps P) :
    Operators.blk (antiT (Prof.properPaddedInverse P)) 3 3 (2 + 1) 0 1 =
      Operators.ext (Prof.properPaddedInverse P) (Prof.span P - 4) (Prof.span P - 3) := by
  have hM := H.hM
  simp only [Operators.blk, Matrix.of_apply]
  exact ext_antiT (Prof.properPaddedInverse P) (a := 3) (b := 4) (by omega) (by omega)

theorem DiffHyps.blkT12 (H : DiffHyps P) :
    Operators.blk (antiT (Prof.properPaddedInverse P)) 3 3 (2 + 1) 1 2 = 0 := by
  have hM := H.hM
  simp only [Operators.blk, Matrix.of_apply]
  have := ext_antiT (Prof.properPaddedInverse P) (a := 4) (b := 5) (by omega) (by omega)
  show Operators.ext _ (3 + 1) (3 + 2) = 0
  rw [show 3 + 1 = 4 from rfl, show 3 + 2 = 5 from rfl, this]
  exact ext_col_zero_prof P _ (l := Prof.span P - 4) H.hM4

/-- **The entries of `D = B_+ - B_-` at the window `[3, 5]`.** -/
theorem diff_entries (H : DiffHyps P) :
    (Operators.blk (projOp (Prof.span P) (Prof.properPaddedInverse P) jtSeries) 3 3 (2 + 1) -
      Operators.blk (projOp (Prof.span P) (antiT (Prof.properPaddedInverse P)) jtSeries)
        3 3 (2 + 1)) 0 1 =
      -Operators.ext (Prof.properPaddedInverse P) (Prof.span P - 4) (Prof.span P - 3) ∧
    (Operators.blk (projOp (Prof.span P) (Prof.properPaddedInverse P) jtSeries) 3 3 (2 + 1) -
      Operators.blk (projOp (Prof.span P) (antiT (Prof.properPaddedInverse P)) jtSeries)
        3 3 (2 + 1)) 0 2 = 0 ∧
    (Operators.blk (projOp (Prof.span P) (Prof.properPaddedInverse P) jtSeries) 3 3 (2 + 1) -
      Operators.blk (projOp (Prof.span P) (antiT (Prof.properPaddedInverse P)) jtSeries)
        3 3 (2 + 1)) 1 2 = Operators.ext (Prof.properPaddedInverse P) 4 5 := by
  have hM := H.hM
  obtain ⟨a1, a2, a3⟩ := projBlk_entries (Prof.properPaddedInverse P) (by omega) H.c3 H.c6
    (unit_const_one P)
  obtain ⟨t1, t2, t3⟩ := projBlk_entries (antiT (Prof.properPaddedInverse P)) (by omega) H.t3 H.t6
    (unit_const_one_turn P)
  have c02 : Operators.blk (Prof.properPaddedInverse P) 3 3 (2 + 1) 0 2 = 0 := H.cor
  have d02 : Operators.blk (antiT (Prof.properPaddedInverse P)) 3 3 (2 + 1) 0 2 = 0 := H.corT
  have b12 : Operators.blk (Prof.properPaddedInverse P) 3 3 (2 + 1) 1 2 =
      Operators.ext (Prof.properPaddedInverse P) 4 5 := by
    simp only [Operators.blk, Matrix.of_apply]; rfl
  simp only [H.blk01, c02, b12] at a1 a2 a3
  simp only [H.blkT01, d02, H.blkT12] at t1 t2 t3
  refine ⟨?_, ?_, ?_⟩ <;> simp [a1, a2, a3, t1, t2, t3]

theorem DiffHyps.diffNe01 (H : DiffHyps P) :
    Operators.ext (Prof.properPaddedInverse P) (Prof.span P - 4) (Prof.span P - 3) ≠ 0 :=
  left_ne_zero_of_mul_eq_one H.diagM

theorem DiffHyps.diffNe12 (H : DiffHyps P) :
    Operators.ext (Prof.properPaddedInverse P) 4 5 ≠ 0 :=
  left_ne_zero_of_mul_eq_one H.diag45

end Gen

/-- A head block of the transported board is the head block of the board itself. -/
theorem blk_projOp_cast {n : ℕ} (P : Profile n) {m' : ℕ} (hm' : Prof.span P = m') (a l : ℕ) :
    Operators.blk (projOp m' (castBoard P hm') jtSeries) a a l =
      Operators.blk (projOp (Prof.span P) (Prof.properPaddedInverse P) jtSeries) a a l := by
  subst hm'; rfl

theorem blk_projOp_cast_turn {n : ℕ} (P : Profile n) {m' : ℕ} (hm' : Prof.span P = m')
    (a l : ℕ) :
    Operators.blk (projOp m' (antiT (castBoard P hm')) jtSeries) a a l =
      Operators.blk (projOp (Prof.span P) (antiT (Prof.properPaddedInverse P)) jtSeries) a a l := by
  subst hm'; rfl

theorem blk_castBoard {n : ℕ} (P : Profile n) {m' : ℕ} (hm' : Prof.span P = m') (a a' l : ℕ) :
    Operators.blk (castBoard P hm') a a' l = Operators.blk (Prof.properPaddedInverse P) a a' l := by
  subst hm'; rfl

theorem blk_antiT_castBoard {n : ℕ} (P : Profile n) {m' : ℕ} (hm' : Prof.span P = m')
    (a a' l : ℕ) :
    Operators.blk (antiT (castBoard P hm')) a a' l =
      Operators.blk (antiT (Prof.properPaddedInverse P)) a a' l := by
  subst hm'; rfl

/-- **`hrd`**: `D[0, 1] ≠ 0` for the board transported along `span P = m'`. -/
theorem diff_hrd {n : ℕ} {P : Profile n} (H : DiffHyps P) {m' : ℕ} (hm' : Prof.span P = m') :
    (Operators.blk (projOp m' (castBoard P hm') jtSeries) 3 3 (2 + 1) 0 -
      Operators.blk (projOp m' (antiT (castBoard P hm')) jtSeries) 3 3 (2 + 1) 0)
        ⟨1, by omega⟩ ≠ 0 := by
  rw [blk_projOp_cast P hm', blk_projOp_cast_turn P hm']
  have h := (diff_entries H).1
  simp only [Matrix.sub_apply] at h
  rw [Pi.sub_apply]
  intro hz
  exact H.diffNe01 (neg_eq_zero.1 (h.symm.trans hz))

/-- **`hD0`**: `D[0, 2] = 0` for the board transported along `span P = m'`. -/
theorem diff_hD0 {n : ℕ} {P : Profile n} (H : DiffHyps P) {m' : ℕ} (hm' : Prof.span P = m') :
    ∀ i : Fin (2 + 1), (i : ℕ) < 2 - 1 →
      (Operators.blk (projOp m' (castBoard P hm') jtSeries) 3 3 (2 + 1) -
        Operators.blk (projOp m' (antiT (castBoard P hm')) jtSeries) 3 3 (2 + 1))
          i (Fin.last 2) = 0 := by
  intro i hi
  rw [blk_projOp_cast P hm', blk_projOp_cast_turn P hm']
  have h0 : i = 0 := by ext; simp; omega
  subst h0
  exact (diff_entries H).2.1

/-- **`hD1`**: `D[1, 2] ≠ 0` for the board transported along `span P = m'`. -/
theorem diff_hD1 {n : ℕ} {P : Profile n} (H : DiffHyps P) {m' : ℕ} (hm' : Prof.span P = m') :
    (Operators.blk (projOp m' (castBoard P hm') jtSeries) 3 3 (2 + 1) -
      Operators.blk (projOp m' (antiT (castBoard P hm')) jtSeries) 3 3 (2 + 1))
        ⟨2 - 1, by omega⟩ (Fin.last 2) ≠ 0 := by
  rw [blk_projOp_cast P hm', blk_projOp_cast_turn P hm']
  have h := (diff_entries H).2.2
  rw [show (⟨2 - 1, by omega⟩ : Fin (2 + 1)) = 1 from rfl, show Fin.last 2 = 2 from rfl, h]
  exact H.diffNe12

end SkewRestorationClock.Cell
