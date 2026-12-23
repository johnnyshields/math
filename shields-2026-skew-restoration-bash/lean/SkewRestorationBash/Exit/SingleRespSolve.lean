/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.SingleLocalCentral
import SkewRestorationBash.Exit.SingleDodgsonGeneral
import SkewRestorationBash.SelfRotation

/-!
# The full-block system of a head in its context

For a context with proper rows `rK` and proper columns `cK` (`m` of each) and a head with full lists
`rB`, `cB` of length `b + 1`, shifted by the seam `N`, the system with rows
`(rK, N + rB)` and columns `(cK, N + cB)` is block triangular: the rows of the context vanish
against the columns of the head.  Its determinant is the proper corner of the context times the whole
of the head, and the head's initial column `N + cB 0` is the next column after the context's.  The
solution at that column is `(-1)^m s_{K⋆B} / (κ_K s_B)` by Cramer's rule, which is `-Ψ_K(B)` for a
context with `m + 1` rows.
-/

namespace SkewRestorationBash

namespace PeriodBand

open Matrix

/-- The determinant of the full-block system is the corner of the context times the whole of the
head. -/
theorem det_full_block {R : Type*} [CommRing R] (h : ℤ → R) (hneg : ∀ d < 0, h d = 0) {m b : ℕ}
    (N : ℤ) (rK cK : Fin m → ℤ) (rB cB : Fin (b + 1) → ℤ) (hr : ∀ i, rK i < N)
    (hc : ∀ j, 0 ≤ cB j) :
    (rawMatrix h (Fin.append rK fun i => N + rB i) (Fin.append cK fun j => N + cB j)).det =
      (rawMatrix h rK cK).det * (rawMatrix h rB cB).det := by
  rw [det_rawMatrix_append h rK cK (fun i => N + rB i) (fun j => N + cB j)
    (fun i j => hneg _ (by have := hr i; have := hc j; omega))]
  congr 2
  ext i j
  simp [rawMatrix]

/-- Cramer's rule for one entry of a solve over a field. -/
theorem solve_entry {K : Type*} [Field K] {n : ℕ} (A : Matrix (Fin n) (Fin n) K) (hA : A.det ≠ 0)
    (b : Fin n → K) (i : Fin n) : (A⁻¹ *ᵥ b) i = (A.updateCol i b).det / A.det := by
  rw [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_mulVec, Pi.smul_apply,
    ← Matrix.cramer_eq_adjugate_mulVec, Matrix.cramer_apply, smul_eq_mul, div_eq_inv_mul]

/-- Replacing a column of a raw matrix by the source column is changing that column's label to
`0`. -/
theorem updateCol_source {R : Type*} [CommRing R] (h : ℤ → R) (hz : h 0 = h 0) {n : ℕ}
    (r c : Fin n → ℤ) (k : Fin n) :
    (rawMatrix h r c).updateCol k (fun i => h (r i)) = rawMatrix h r (Function.update c k 0) := by
  ext i j
  by_cases hj : j = k
  · subst hj; simp [rawMatrix, Matrix.updateCol_apply]
  · simp [rawMatrix, Matrix.updateCol_apply, hj, Function.update_of_ne hj]

/-- The column labels with the head's initial column relabeled `0` are the splice column list
with the context's grid column moved to the front. -/
theorem cols_update_eq {m b : ℕ} (cK : Fin m → ℤ) (cB : Fin (b + 1) → ℤ) (N : ℤ) :
    Function.update (Fin.append cK fun j => N + cB j) (Fin.natAdd m (0 : Fin (b + 1))) 0 =
      (Fin.cons (0 : ℤ) (Fin.append cK fun j : Fin b => N + cB j.succ) : Fin (m + b + 1) → ℤ) ∘
        ⇑(Fin.cycleRange (⟨m, by omega⟩ : Fin (m + b + 1))) := by
  funext k
  refine Fin.addCases (fun a => ?_) (fun j => ?_) k
  · have hne : (Fin.castAdd (b + 1) a : Fin (m + (b + 1))) ≠ Fin.natAdd m 0 := by
      intro h; have := congrArg Fin.val h; simp at this; omega
    rw [Function.update_of_ne hne]
    simp only [Fin.append_left, Function.comp_apply]
    have hlt : (Fin.castAdd (b + 1) a : Fin (m + b + 1)) < ⟨m, by omega⟩ := by
      simp only [Fin.lt_def]; simp
    rw [Fin.cycleRange_of_lt hlt]
    have e : (Fin.castAdd (b + 1) a + 1 : Fin (m + b + 1)) = Fin.succ (Fin.castAdd b a) := by
      apply Fin.ext
      rw [Fin.val_add_one_of_lt (by simp [Fin.lt_def]; omega)]
      simp
    rw [e, Fin.cons_succ, Fin.append_left]
  · refine Fin.cases ?_ (fun j' => ?_) j
    · simp only [Function.update_self, Function.comp_apply]
      have : (⟨m, by omega⟩ : Fin (m + b + 1)) = Fin.natAdd m (0 : Fin (b + 1)) := Fin.ext (by simp)
      rw [this, Fin.cycleRange_self]
      rfl
    · have hne : (Fin.natAdd m j'.succ : Fin (m + (b + 1))) ≠ Fin.natAdd m 0 := by
        intro h; have := congrArg Fin.val h; simp at this
      rw [Function.update_of_ne hne]
      simp only [Fin.append_right, Function.comp_apply]
      have hgt : (⟨m, by omega⟩ : Fin (m + b + 1)) < Fin.natAdd m j'.succ := by
        simp [Fin.lt_def]
      rw [Fin.cycleRange_of_gt hgt]
      have e : (Fin.natAdd m j'.succ : Fin (m + b + 1)) = Fin.succ (Fin.natAdd m j') := by
        apply Fin.ext; simp; omega
      rw [e, Fin.cons_succ, Fin.append_right]

open SkewGluing SkewRibbonPeriod.Response in
/-- The solve entry at the head's initial column of the full-block system is
`(-1)^m s_{K⋆B} / (κ_K s_B)`, where `s_{K⋆B}` is the determinant on the splice lists
`(rK, N + rB)` and `(0, cK, N + cB ∘ succ)`. -/
theorem psi_solve_entry {m b : ℕ} (rK cK : Fin m → ℤ) (rB cB : Fin (b + 1) → ℤ) (N : ℤ)
    (hr : ∀ i, rK i < N) (hc : ∀ j, 0 ≤ cB j)
    (hκ : (rawMatrix hh rK cK).det ≠ 0) (hs : (rawMatrix hh rB cB).det ≠ 0) :
    (((rawMatrix hh (Fin.append rK fun i => N + rB i) (Fin.append cK fun j => N + cB j)).map
        iota)⁻¹ *ᵥ (fun i => iota (hh ((Fin.append rK fun i => N + rB i) i))))
      (Fin.natAdd m (0 : Fin (b + 1))) =
      (-1) ^ m * iota (rawMatrix hh (Fin.append rK fun i => N + rB i)
        (Fin.cons (0 : ℤ) (Fin.append cK fun j : Fin b => N + cB j.succ) :
          Fin (m + b + 1) → ℤ)).det / (iota (rawMatrix hh rK cK).det * iota (rawMatrix hh rB cB).det) := by
  classical
  have hneg : ∀ d < 0, hh d = 0 := fun d hd => hh_of_neg hd
  have hdetF := det_full_block hh hneg N rK cK rB cB hr hc
  have hdet : ((rawMatrix hh (Fin.append rK fun i => N + rB i)
      (Fin.append cK fun j => N + cB j)).map iota).det = iota (rawMatrix hh rK cK).det *
        iota (rawMatrix hh rB cB).det := by
    change (iota.mapMatrix _).det = _
    rw [← RingHom.map_det, hdetF, map_mul]
  have hA : ((rawMatrix hh (Fin.append rK fun i => N + rB i)
      (Fin.append cK fun j => N + cB j)).map iota).det ≠ 0 := by
    rw [hdet]
    exact mul_ne_zero ((map_ne_zero_iff _ (IsFractionRing.injective Lambda LamK)).mpr hκ)
      ((map_ne_zero_iff _ (IsFractionRing.injective Lambda LamK)).mpr hs)
  rw [solve_entry _ hA, hdet]
  have hupd : ((rawMatrix hh (Fin.append rK fun i => N + rB i)
      (Fin.append cK fun j => N + cB j)).map iota).updateCol (Fin.natAdd m (0 : Fin (b + 1)))
      (fun i => iota (hh ((Fin.append rK fun i => N + rB i) i))) =
      (rawMatrix hh (Fin.append rK fun i => N + rB i)
        (Function.update (Fin.append cK fun j => N + cB j) (Fin.natAdd m (0 : Fin (b + 1))) 0)).map
          iota := by
    rw [← updateCol_source hh rfl]
    ext i j
    by_cases hj : j = Fin.natAdd m (0 : Fin (b + 1))
    · subst hj; simp [Matrix.updateCol_apply]
    · simp [Matrix.updateCol_apply, hj]
  rw [hupd, cols_update_eq]
  have hsub : rawMatrix hh (Fin.append rK fun i => N + rB i)
      ((Fin.cons (0 : ℤ) (Fin.append cK fun j : Fin b => N + cB j.succ) : Fin (m + b + 1) → ℤ) ∘
        ⇑(Fin.cycleRange (⟨m, by omega⟩ : Fin (m + b + 1)))) =
      (rawMatrix hh (Fin.append rK fun i => N + rB i)
        (Fin.cons (0 : ℤ) (Fin.append cK fun j : Fin b => N + cB j.succ) :
          Fin (m + b + 1) → ℤ)).submatrix id ⇑(Fin.cycleRange (⟨m, by omega⟩ : Fin (m + b + 1))) :=
    rfl
  rw [hsub]
  change (iota.mapMatrix _).det / _ = _
  rw [← RingHom.map_det, Matrix.det_permute', Fin.sign_cycleRange]
  simp

end PeriodBand

end SkewRestorationBash
