/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Departures.MixedInsertion

/-!
# A coequal instance of the complementary vacancies

On the row of nine cells with `Y_+ = {1, 4, 7}` and `j = 3`, the diagrams `E + Y_+ + 3` and
`E + Y_+ + 6` are the ribbons of the compositions `(1, 2, 1, 3, 2)` and `(1, 3, 2, 1, 2)`, which
have the same skew Schur function.  So the hypotheses of `complementary_test_of_cellSchur_eq`
hold on a pair which is not literally equal.
-/

namespace SkewExistenceAyb

open Finset Matrix SkewGluing
open PowerSeries (coeff)

namespace CoequalInstance

/-- The row of nine cells. -/
def E : Diagram := fromBits 9 (fun _ => 0) (fun _ => 0)

/-- Its neutral positions. -/
def S : Finset (Fin 10) := {1, 2, 3, 4, 5, 6, 7, 8}

/-- The odd list with positive part `{1, 4, 7}`. -/
def Y (k : Fin 10) : ℤ :=
  if k = 1 ∨ k = 4 ∨ k = 7 then 1 else if k = 2 ∨ k = 5 ∨ k = 8 then -1 else 0

theorem bits : IsBitData 9 (fun _ => 0) (fun _ => 0) := by
  refine ⟨by omega, fun _ _ _ => ⟨.inl rfl, .inl rfl⟩, fun k _ => ?_, ?_⟩ <;>
    simp [heightWord]

theorem conn : IsConnectedSkew E := isConnectedSkew_fromBits bits

theorem spanE : span E = 9 := span_fromBits bits

theorem XE : boundaryX E = {9} := by decide

theorem YE : boundaryY E = {0} := by decide

theorem setting : ComplementarySetting E 9 S Y 3 where
  conn := conn
  span_eq := spanE
  pos := by omega
  pure := by rw [XE, YE]; decide
  symm k hk := by
    rw [XE, YE, mem_singleton, mem_singleton]
    omega
  neutral k := by
    rw [XE, YE]
    revert k
    decide
  signed := by unfold Y; decide
  support := by unfold Y S; decide
  nonempty := ⟨1, by decide⟩
  odd := by unfold Y; decide
  mem := by decide
  outside := by decide
  distinct := by decide

/-- The skew Schur function of an installation of five-element supports, as a determinant. -/
theorem cellSchur_installed (C : Finset ℕ) (hC : Neutral E C) (x y : Fin 5 → ℕ)
    (hx : StrictMono x) (hy : StrictMono y) (ix : univ.image x = {9} ∪ C)
    (iy : univ.image y = {0} ∪ C) :
    cellSchur (installed E C) = jtDet x y := by
  obtain ⟨T⟩ := nonempty_seats (isConnectedSkew_installed conn hC)
  have bx : boundaryX (installed E C) = {9} ∪ C := by
    ext k
    rw [mem_boundaryX_installed conn hC, XE, mem_union]
  have by' : boundaryY (installed E C) = {0} ∪ C := by
    ext k
    rw [mem_boundaryY_installed conn hC, YE, mem_union]
  have cx : ({9} ∪ C).card = 5 := by
    rw [← ix, card_image_of_injective _ hx.injective, card_univ, Fintype.card_fin]
  obtain ⟨n, tx, ty, txm, tym, tix, tiy, -, -, -, -, -, schur⟩ := T
  obtain rfl : n = 4 := by
    have h := congrArg Finset.card (tix.trans bx)
    rw [card_image_of_injective _ txm.injective, card_univ, Fintype.card_fin, cx] at h
    omega
  rw [bx] at tix
  rw [by'] at tiy
  have eq : ∀ (f g : Fin 5 → ℕ) (s : Finset ℕ), StrictMono f → StrictMono g →
      univ.image f = s → univ.image g = s → f = g := by
    intro f g s hf hg i1 i2
    refine (hf.range_inj_of_wellFoundedLT hg).1 ?_
    rw [← Set.image_univ, ← Set.image_univ, ← coe_univ, ← coe_image, ← coe_image, i1, i2]
  rw [schur, eq tx x _ txm hx tix ix, eq ty y _ tym hy tiy iy]

set_option maxHeartbeats 4000000 in
-- expansion of two five-by-five Jacobi--Trudi determinants
/-- The two ribbons are coequal. -/
theorem coequal :
    cellSchur (installed E (insert (3 : Fin 10).val (level S Y 1)))
      = cellSchur (installed E (insert (3 : Fin 10).rev.val (level S Y 1))) := by
  have l1 : insert (3 : Fin 10).val (level S Y 1) = {1, 3, 4, 7} := by decide
  have l2 : insert (3 : Fin 10).rev.val (level S Y 1) = {1, 4, 6, 7} := by decide
  have neut : ∀ C : Finset ℕ, C ⊆ {1, 2, 3, 4, 5, 6, 7, 8} → Neutral E C := by
    intro C hC k hk
    have := hC hk
    rw [spanE, XE, YE]
    simp only [mem_insert, mem_singleton] at this ⊢
    omega
  rw [l1, l2,
    cellSchur_installed _ (neut _ (by decide)) ![1, 3, 4, 7, 9] ![0, 1, 3, 4, 7]
      (Fin.strictMono_iff_lt_succ.2 (by decide)) (Fin.strictMono_iff_lt_succ.2 (by decide))
      (by decide) (by decide),
    cellSchur_installed _ (neut _ (by decide)) ![1, 4, 6, 7, 9] ![0, 1, 4, 6, 7]
      (Fin.strictMono_iff_lt_succ.2 (by decide)) (Fin.strictMono_iff_lt_succ.2 (by decide))
      (by decide) (by decide)]
  unfold jtDet
  simp [det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove, hh, hPos]
  ring

/-- The conclusion on the instance: the motion exists and satisfies the test. -/
theorem test :
    ∃ y, IsMotion setting.conn 9 (signAt S Y) y
      ∧ coeff 3 (signal setting.conn 9) * coeff 6 (signal setting.conn 9 * y)
        = coeff 6 (signal setting.conn 9) * coeff 3 (signal setting.conn 9 * y) := by
  obtain ⟨y, hy⟩ := setting.exists_motion
  exact ⟨y, hy, complementary_test_of_cellSchur_eq setting y hy coequal⟩

end CoequalInstance

end SkewExistenceAyb
