/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.SingleLocalCentral

/-!
# The scalar join

The scalar join `A · B` keeps both seam flags: its rows are those of `A` followed by the shifted
rows of `B`, its columns those of `A` followed by the shifted columns of `B`.  The only entry of
the upper-right block that is not forced to vanish is `h_0 = 1`, at the seam row of `A` and the
seam column of `B`.  Removing that entry makes the board block triangular with determinant
`s_A s_B`, and its cofactor is the splice `A ⋆ B`, which deletes the seam row and the seam column,
with sign `-1`.
-/

namespace SkewRestorationBash

namespace PeriodBand

open Matrix

variable {R : Type*} [CommRing R]

theorem scalar_join (h : ℤ → R) (hneg : ∀ d < 0, h d = 0) (h0 : h 0 = 1) {m k : ℕ} (N : ℤ)
    (rA cA : Fin (m + 1) → ℤ) (rB cB : Fin (k + 1) → ℤ) (hrA : StrictMono rA)
    (hrN : rA (Fin.last m) = N) (hcB : StrictMono cB) (hc0 : cB 0 = 0) :
    (rawMatrix h (Fin.append rA fun i => N + rB i) (Fin.append cA fun j => N + cB j)).det =
      (rawMatrix h rA cA).det * (rawMatrix h rB cB).det -
      (rawMatrix h
        ((Fin.append rA fun i => N + rB i) ∘ (Fin.castAdd (k + 1) (Fin.last m)).succAbove)
        ((Fin.append cA fun j => N + cB j) ∘
          (Fin.natAdd (m + 1) (0 : Fin (k + 1))).succAbove)).det := by
  classical
  set rJ : Fin (m + 1 + (k + 1)) → ℤ := Fin.append rA fun i => N + rB i with hrJ
  set cJ : Fin (m + 1 + (k + 1)) → ℤ := Fin.append cA fun j => N + cB j with hcJ
  set i0 : Fin (m + 1 + (k + 1)) := Fin.castAdd (k + 1) (Fin.last m) with hi0
  set j0 : Fin (m + 1 + (k + 1)) := Fin.natAdd (m + 1) (0 : Fin (k + 1)) with hj0
  set M := rawMatrix h rJ cJ with hM
  let M0 : Matrix (Fin (m + 1 + (k + 1))) (Fin (m + 1 + (k + 1))) R :=
    Matrix.of fun i j => if i = i0 ∧ j = j0 then 0 else M i j
  have hMij : M i0 j0 = 1 := by
    simp only [hM, rawMatrix, Matrix.of_apply, hrJ, hcJ, hi0, hj0, Fin.append_left, Fin.append_right,
      hrN, hc0]
    simpa using h0
  have hupd : M = M0.updateRow i0 (M0 i0 + (1 : R) • Pi.single j0 1) := by
    ext i j
    by_cases hi : i = i0
    · subst hi
      by_cases hj : j = j0
      · subst hj
        simp [M0, hMij]
      · simp [M0, hj]
    · simp [M0, hi]
  have hdet : M.det = M0.det + M0.adjugate j0 i0 := by
    conv_lhs => rw [hupd]
    rw [Matrix.det_updateRow_add, Matrix.det_updateRow_smul, Matrix.updateRow_eq_self,
      ← Matrix.adjugate_apply]
    simp
  have hz : ∀ (i : Fin (m + 1)) (j : Fin (k + 1)), ¬ (i = Fin.last m ∧ j = 0) →
      h (rA i - (N + cB j)) = 0 := by
    intro i j hij
    apply hneg
    have hj : 0 ≤ cB j := by
      have := hcB.monotone (Fin.zero_le j)
      rwa [hc0] at this
    by_cases hi : i = Fin.last m
    · subst hi
      have hj0' : j ≠ 0 := fun hj' => hij ⟨rfl, hj'⟩
      have : cB 0 < cB j := hcB (Fin.pos_iff_ne_zero.mpr hj0')
      rw [hc0] at this
      omega
    · have : rA i < rA (Fin.last m) := hrA (lt_of_le_of_ne (Fin.le_last i) hi)
      omega
  have hblock : M0 = Matrix.reindex finSumFinEquiv finSumFinEquiv
      (Matrix.fromBlocks (rawMatrix h rA cA) 0
        (Matrix.of fun (i : Fin (k + 1)) (j : Fin (m + 1)) => h (N + rB i - cA j))
        (rawMatrix h rB cB)) := by
    ext i j
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;>
      refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · have hne : ¬ (Fin.castAdd (k + 1) i = i0 ∧ Fin.castAdd (k + 1) j = j0) := by
        rintro ⟨-, h2⟩
        have := congrArg Fin.val h2
        simp [hj0] at this
        have := j.isLt
        omega
      simp [M0, hne, hM, rawMatrix, hrJ, hcJ]
    · by_cases hc : (Fin.castAdd (k + 1) i = i0 ∧ Fin.natAdd (m + 1) j = j0)
      · have hi' : i = Fin.last m := by
          have := congrArg Fin.val hc.1
          simp [hi0] at this
          exact Fin.ext (by simpa using this)
        have hj' : j = 0 := by
          have := congrArg Fin.val hc.2
          simp [hj0] at this
          exact Fin.ext (by simpa using this)
        simp [M0, hc, hi0, hj0, finSumFinEquiv_symm_apply_castAdd, finSumFinEquiv_symm_apply_natAdd]
      · have hij : ¬ (i = Fin.last m ∧ j = 0) := by
          rintro ⟨rfl, rfl⟩
          exact hc ⟨rfl, rfl⟩
        simp [M0, hc, hM, rawMatrix, hrJ, hcJ, hz i j hij]
    · have hne : ¬ (Fin.natAdd (m + 1) i = i0 ∧ Fin.castAdd (k + 1) j = j0) := by
        rintro ⟨h1, -⟩
        have := congrArg Fin.val h1
        simp [hi0] at this
        have := i.isLt
        omega
      simp [M0, hne, hM, rawMatrix, hrJ, hcJ]
    · have hne : ¬ (Fin.natAdd (m + 1) i = i0 ∧ Fin.natAdd (m + 1) j = j0) := by
        rintro ⟨h1, -⟩
        have := congrArg Fin.val h1
        simp [hi0] at this
        have := i.isLt
        omega
      simp [M0, hne, hM, rawMatrix, hrJ, hcJ]
  have hdet0 : M0.det = (rawMatrix h rA cA).det * (rawMatrix h rB cB).det := by
    rw [hblock, Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₁₂]
  have hmin : M0.submatrix i0.succAbove j0.succAbove =
      rawMatrix h (rJ ∘ i0.succAbove) (cJ ∘ j0.succAbove) := by
    ext p q
    have hne : ¬ (i0.succAbove p = i0 ∧ j0.succAbove q = j0) := fun hh =>
      Fin.succAbove_ne i0 p hh.1
    simp [M0, hne, hM, rawMatrix]
  have hadj : M0.adjugate j0 i0 =
      -(rawMatrix h (rJ ∘ i0.succAbove) (cJ ∘ j0.succAbove)).det := by
    rw [Matrix.adjugate_fin_succ_eq_det_submatrix, hmin]
    have e : ((i0 : ℕ) + (j0 : ℕ)) = 2 * m + 1 := by
      simp [hi0, hj0]
      omega
    rw [e, pow_succ, pow_mul]
    simp
  rw [hdet, hdet0, hadj]
  ring

end PeriodBand

end SkewRestorationBash
