/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-coframe-rigidity/lean/SkewCoframeRigidity/RowCap/Exchange.lean (the cited common cut window of the coframe paper)
import SkewCoframeRigidity.RowCap.Basic
import Shields.LinearAlgebra.Matrix.DesnanotJacobi

/-!
# Adjacent row-cap exchange

Desnanot--Jacobi factors the numerator of the adjacent residual in `sc:row-cap-prefix`.
-/

namespace SkewCoframeRigidity.RowCap

open SkewCofactorIndependence

variable {m : ℕ}

/-- The exchange minor on the top native rows and all native columns except the first. -/
noncomputable def Flags.exchangeB (J : Flags (m + 1)) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) CompleteRing :=
  board (J.x ∘ Fin.castSucc) (J.y ∘ Fin.succ)

/-- The exchange minor on all native rows, with the cap column preceding the native prefix. -/
noncomputable def Flags.exchangeW (J : Flags (m + 1)) (c : ℤ) :
    Matrix (Fin (m + 2)) (Fin (m + 2)) CompleteRing :=
  board J.x (Fin.cons (J.y 0 - c) (J.y ∘ Fin.castSucc))

private lemma det_basis_row_zero {n : ℕ} (M : Matrix (Fin (n + 1)) (Fin (n + 1)) CompleteRing)
    (k : Fin (n + 1)) (h : ∀ j, M 0 j = if j = k then 1 else 0) :
    M.det = (-1 : CompleteRing) ^ (k : ℕ) * (M.submatrix Fin.succ k.succAbove).det := by
  rw [Matrix.det_succ_row_zero, Finset.sum_eq_single k]
  · rw [h k, ite_eq_left rfl, mul_one]
  · intro j _ hj
    rw [h j, ite_eq_right hj, mul_zero, zero_mul]
  · intro hk
    exact (hk (Finset.mem_univ k)).elim

private lemma det_board_snoc {n : ℕ} (x : Fin (n + 1) → ℤ) (y : Fin n → ℤ) (a : ℤ) :
    (board x (Fin.snoc y a)).det = (-1 : CompleteRing) ^ n * (board x (Fin.cons a y)).det := by
  rw [Fin.snoc_eq_cons_rotate]
  change ((board x (Fin.cons a y)).submatrix id (finRotate (n + 1))).det = _
  rw [Matrix.det_permute']
  congr 1
  rw [sign_finRotate, Nat.add_sub_cancel]
  push_cast
  rfl

private lemma sign_sq (n : ℕ) : (-1 : CompleteRing) ^ n * (-1 : CompleteRing) ^ n = 1 := by
  rw [← pow_add]
  exact Even.neg_one_pow ⟨n, rfl⟩

private lemma snoc_succ {n : ℕ} (y : Fin (n + 1) → ℤ) (a : ℤ) :
    (fun j : Fin (n + 1) => Fin.snoc (α := fun _ => ℤ) y a j.succ) =
      Fin.snoc (y ∘ Fin.succ) a := by
  funext j
  refine Fin.lastCases ?_ (fun k => ?_) j
  · simp only [Fin.succ_last, Fin.snoc_last]
  · simp only [← Fin.castSucc_succ, Fin.snoc_castSucc, Function.comp_apply]

private lemma snoc_skip_penultimate {n : ℕ} (y : Fin (n + 1) → ℤ) (a : ℤ)
    (j : Fin (n + 1)) :
    Fin.snoc (α := fun _ => ℤ) y a ((Fin.last n).castSucc.succAbove j) =
      Fin.snoc (α := fun _ => ℤ) (y ∘ Fin.castSucc) a j := by
  refine Fin.lastCases ?_ (fun k => ?_) j
  · have h : (Fin.last n).castSucc ≠ Fin.last (n + 1) := Fin.ne_of_lt (Fin.castSucc_lt_last _)
    simp only [Fin.succAbove_ne_last_last h, Fin.snoc_last]
  · have h : k.castSucc.castSucc < (Fin.last n).castSucc :=
      Fin.castSucc_lt_castSucc_iff.mpr (Fin.castSucc_lt_last _)
    simp only [Fin.succAbove_of_castSucc_lt _ _ h, Fin.snoc_castSucc, Function.comp_apply]

private lemma capCols_eq_cons {n : ℕ} (y : Fin (n + 1) → ℤ) (c : ℤ) :
    capCols y c = Fin.cons (y 0 - c) (y ∘ Fin.succ) := by
  funext j
  refine Fin.cases ?_ (fun k => ?_) j
  · simp [capCols]
  · simp only [capCols, ite_eq_right (Fin.succ_ne_zero k), Fin.cons_succ, Function.comp_apply]

/-- The adjacent residual's numerator in `sc:row-cap-prefix` is the product of the two
increasing exchange minors, with positive sign. -/
theorem Flags.cap_prefix_exchange (J : Flags (m + 1)) (c : ℤ) :
    J.cap c * (J.prefix m (Nat.le_succ m)).whole -
      (J.prefix m (Nat.le_succ m)).cap c * J.whole = J.exchangeB.det * (J.exchangeW c).det := by
  let P := J.prefix m (Nat.le_succ m)
  let a := J.y 0 - c
  let b : Fin (m + 3) := (Fin.last (m + 1)).castSucc
  -- Put the basis row first and append the cap column to the native columns.
  let M : Matrix (Fin (m + 3)) (Fin (m + 3)) CompleteRing :=
    Matrix.of fun i j => Fin.cons (α := fun _ => CompleteRing) (if j = b then 1 else 0)
      (fun k => complete (J.x k - Fin.snoc (α := fun _ => ℤ) J.y a j)) i
  have hr (j : Fin (m + 3)) : M 0 j = if j = b then 1 else 0 := by
    simp only [M, Matrix.of_apply, Fin.cons_zero]
  have hentry (i : Fin (m + 2)) (j : Fin (m + 3)) :
      M i.succ j = complete (J.x i - Fin.snoc (α := fun _ => ℤ) J.y a j) := by
    simp only [M, Matrix.of_apply, Fin.cons_succ]
  have hnative (i j : Fin (m + 2)) : M i.succ j.castSucc = complete (J.x i - J.y j) := by
    rw [hentry, Fin.snoc_castSucc]
  have hshifted (i j : Fin (m + 2)) :
      M i.succ j.succ = complete (J.x i - Fin.snoc (α := fun _ => ℤ) (J.y ∘ Fin.succ) a j) := by
    rw [hentry, congrFun (snoc_succ J.y a) j]
  have hfull : M.det = (J.exchangeW c).det := by
    have hminor : M.submatrix Fin.succ b.succAbove = board J.x (Fin.snoc (P.y) a) := by
      apply Matrix.ext
      intro i j
      rw [Matrix.submatrix_apply, hentry]
      exact congrArg (fun y => complete (J.x i - y)) (snoc_skip_penultimate J.y a j)
    rw [det_basis_row_zero M b hr, hminor, det_board_snoc]
    change (-1 : CompleteRing) ^ (m + 1) *
      ((-1 : CompleteRing) ^ (m + 1) * (J.exchangeW c).det) = _
    rw [← mul_assoc, sign_sq, one_mul]
  have hinner : M.submatrix (fun i : Fin (m + 1) => i.castSucc.succ)
      (fun j : Fin (m + 1) => j.castSucc.succ) = J.exchangeB := by
    apply Matrix.ext
    intro i j
    exact hnative i.castSucc j.succ
  have hcap : (M.submatrix Fin.succ Fin.succ).det = (-1 : CompleteRing) ^ (m + 1) * J.cap c := by
    have hminor : M.submatrix Fin.succ Fin.succ = board J.x (Fin.snoc (J.y ∘ Fin.succ) a) := by
      apply Matrix.ext
      exact hshifted
    rw [hminor, det_board_snoc, Flags.cap, capCols_eq_cons]
  have hpwhole : (M.submatrix Fin.castSucc Fin.castSucc).det =
      (-1 : CompleteRing) ^ (m + 1) * P.whole := by
    have hrow (j : Fin (m + 2)) : (M.submatrix Fin.castSucc Fin.castSucc) 0 j =
        if j = Fin.last (m + 1) then 1 else 0 := by
      change M 0 j.castSucc = _
      rw [hr]
      simp only [b, Fin.castSucc_inj]
    have hminor : (M.submatrix Fin.castSucc Fin.castSucc).submatrix Fin.succ Fin.castSucc =
        board P.x P.y := by
      apply Matrix.ext
      intro i j
      exact hnative i.castSucc j.castSucc
    rw [det_basis_row_zero _ _ hrow, Fin.succAbove_last, Fin.val_last, hminor]
    rfl
  have hwhole : (M.submatrix Fin.succ Fin.castSucc).det = J.whole := by
    have hminor : M.submatrix Fin.succ Fin.castSucc = board J.x J.y := Matrix.ext hnative
    rw [hminor]
    rfl
  have hpcap : (M.submatrix Fin.castSucc Fin.succ).det = P.cap c := by
    let k : Fin (m + 2) := (Fin.last m).castSucc
    have hrow (j : Fin (m + 2)) : (M.submatrix Fin.castSucc Fin.succ) 0 j =
        if j = k then 1 else 0 := by
      change M 0 j.succ = _
      rw [hr]
      have hk : j.succ = b ↔ j = k := by
        change j.succ = k.succ ↔ j = k
        exact (Fin.succ_injective _).eq_iff
      simp only [hk]
    have hminor : (M.submatrix Fin.castSucc Fin.succ).submatrix Fin.succ k.succAbove =
        board P.x (Fin.snoc (P.y ∘ Fin.succ) a) := by
      apply Matrix.ext
      intro i j
      change M i.castSucc.succ (k.succAbove j).succ = _
      rw [hshifted]
      exact congrArg (fun y => complete (J.x i.castSucc - y))
        (snoc_skip_penultimate (J.y ∘ Fin.succ) a j)
    have hcap_eq : (board P.x (Fin.cons a (P.y ∘ Fin.succ))).det = P.cap c := by
      rw [Flags.cap, capCols_eq_cons]
      rfl
    rw [det_basis_row_zero _ _ hrow, hminor, det_board_snoc, hcap_eq]
    change (-1 : CompleteRing) ^ m * ((-1 : CompleteRing) ^ m * P.cap c) = _
    rw [← mul_assoc, sign_sq, one_mul]
  have h := Shields.desnanot_jacobi M
  rw [hfull, hinner, hcap, hpwhole, hwhole, hpcap, mul_mul_mul_comm, sign_sq, one_mul] at h
  simpa only [mul_comm J.whole (P.cap c), mul_comm (J.exchangeW c).det J.exchangeB.det] using h.symm

end SkewCoframeRigidity.RowCap
