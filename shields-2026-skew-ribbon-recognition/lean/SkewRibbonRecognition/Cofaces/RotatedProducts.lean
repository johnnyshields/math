/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonRecognition.Cofaces.PrivateProducts

/-!
# Private products against the rotation

Formalizes `shields-2026-skew-ribbon-recognition.tex`, appendix "Cofaces, two-copy identities, and
native residues" (`app:cofaces`, `ph:private-products`), the instantiation on `J` against its
opposite field.

The opposite coframe of `J` is the coframe of the rotated profile.  The retained blocks of a
coface of the rotation, from index `b` on, are the first `n - b` blocks of `J` read backwards: the
proper rows and columns of `P.rotate` are `N - ζ` and `N - ξ` in reverse order, so its
Jacobi-Trudi block is the transpose of the initial block of `P` conjugated by the reversal
(`cellSchur_lowerCells_rotate`).  With `upperCells P c` the cells of the first `c` proper rows and
columns, the paired identities therefore read
`∏_{d ≤ k} s_{E_d} = ∏_{d ≥ l} s_{E_d}` and `∏_{d ≤ α} s_{E_d} = ∏_{d ≥ β} s_{E_d}`
(`private_products_G_rotate`, `private_products_P_rotate`), with the rank sums
`n - b = c` of the two sides.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing
open scoped Matrix

/-- The cells of the first `c` proper rows and columns of a profile: the high blocks. -/
def upperCells {n : ℕ} (P : Profile n) (c : ℕ) (hc : c ≤ n) : Diagram :=
  betaCellsG (fun i : Fin c => properRows P (Fin.castLE hc i))
    fun j => properCols P (Fin.castLE hc j)

theorem properRows_rotate_natAdd {b m : ℕ} (P : Profile (b + m)) (i : Fin m) :
    properRows P.rotate (Fin.natAdd b i) =
      P.xi 0 - properCols P (Fin.castLE (by omega) i.rev) := by
  unfold properRows properCols
  rw [Profile.xi_rotate]
  congr 2
  ext; simp; omega

theorem properCols_rotate_natAdd {b m : ℕ} (P : Profile (b + m)) (j : Fin m) :
    properCols P.rotate (Fin.natAdd b j) =
      P.xi 0 - properRows P (Fin.castLE (by omega) j.rev) := by
  unfold properRows properCols
  rw [Profile.zeta_rotate]
  congr 2
  ext; simp; omega

/-- **The retained blocks of the rotation are the high blocks.** -/
theorem cellSchur_lowerCells_rotate {b m : ℕ} (P : Profile (b + m)) :
    cellSchur (lowerCells P.rotate b) = cellSchur (upperCells P m (by omega)) := by
  have hlt : ∀ (i j : Fin m), i < j → Fin.natAdd b i < Fin.natAdd b j := fun i j hij =>
    Fin.lt_def.mpr (by have := Fin.lt_def.mp hij; rw [Fin.val_natAdd, Fin.val_natAdd]; omega)
  have hlt' : ∀ (i j : Fin m), i < j →
      (Fin.castLE (by omega) i : Fin (b + m)) < Fin.castLE (by omega) j := fun i j hij =>
    Fin.lt_def.mpr (by simpa using Fin.lt_def.mp hij)
  rw [lowerCells_eq, upperCells,
    ← det_lowerBlock_eq_cellSchurG (fun i j h => properRows_strictAnti _ (hlt i j h))
      (fun i j h => properCols_strictAnti _ (hlt i j h)) (fun j => properCols_pos _ _)
      (fun j => properCols_le_rows _ _),
    ← det_lowerBlock_eq_cellSchurG (fun i j h => properRows_strictAnti _ (hlt' i j h))
      (fun i j h => properCols_strictAnti _ (hlt' i j h)) (fun j => properCols_pos _ _)
      (fun j => properCols_le_rows _ _)]
  set A := jtMatrix (fun i : Fin m => properRows P (Fin.castLE (by omega) i))
    fun j => properCols P (Fin.castLE (by omega) j)
  have e : jtMatrix (fun i : Fin m => properRows P.rotate (Fin.natAdd b i))
      (fun j => properCols P.rotate (Fin.natAdd b j)) =
      Aᵀ.submatrix Fin.revPerm Fin.revPerm := by
    ext i j
    simp only [A, jtMatrix, Matrix.of_apply, Matrix.submatrix_apply,
      Matrix.transpose_apply, Fin.revPerm_apply, properRows_rotate_natAdd, properCols_rotate_natAdd]
    congr 1; ring_nf
  rw [e, Matrix.det_submatrix_equiv_self, Matrix.det_transpose]

/-- **`ph:private-products`, the `G`-pair against the opposite field.**  If the opposite coordinate
`G*_{k'}` (the coordinate of the rotation) is a rational multiple of `G_k`, the low blocks of `J`
retained by `G_k` and the high blocks of `J` mirroring those retained by `G*_{k'}` have equal
complete products, and the ranks agree. -/
theorem private_products_G_rotate {n : ℕ} (P : Profile n) (jk jk' : Fin n) {c : ℚ}
    (h : cofaceG P.rotate jk' = (c : FractionRing Lambda) * cofaceG P jk) :
    ∃ (b b' : ℕ) (hb' : b' ≤ n), b ≤ jk.val ∧ IsCut (properRows P) (properCols P) b ∧
      b' ≤ jk'.val ∧ IsCut (properRows P.rotate) (properCols P.rotate) b' ∧
      cellSchur (upperCells P (n - b') (by omega)) = cellSchur (lowerCells P b) ∧
      n - b' = n - b ∧ c = (-1) ^ ((n - jk'.val) + (n - jk.val)) := by
  obtain ⟨b, b', hb1, hb2, -, hb1', hb2', -, hprod, hrank, hc⟩ :=
    private_products_G P P.rotate jk jk' h
  have hb' : b' ≤ n := by have := jk'.isLt; omega
  refine ⟨b, b', hb', hb1, hb2, hb1', hb2', ?_, hrank, hc⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = b' + m := ⟨n - b', by omega⟩
  rw [← hprod, cellSchur_lowerCells_rotate]
  congr 2; simp

/-- **`ph:private-products`, the `P`-pair against the opposite field.** -/
theorem private_products_P_rotate {n : ℕ} (P : Profile n) {a a' : ℤ} (ha0 : 0 < a)
    (hne : ∀ i, P.xi i ≠ a) (haN : a < P.xi 0) (ha0' : 0 < a') (hne' : ∀ i, P.rotate.xi i ≠ a')
    (haN' : a' < P.rotate.xi 0) {c : ℚ}
    (h : cofaceP P.rotate a' = (c : FractionRing Lambda) * cofaceP P a) :
    ∃ (b b' : ℕ) (hb' : b' ≤ n), IsCut (properRows P) (properCols P) b ∧
      IsCut (properRows P.rotate) (properCols P.rotate) b' ∧
      cellSchur (upperCells P (n - b') (by omega)) = cellSchur (lowerCells P b) ∧
      n - b' = n - b := by
  obtain ⟨b, b', hb2, -, ⟨t, hbt, htn, -⟩, hb2', -, ⟨t', hbt', htn', -⟩, hprod, hrank⟩ :=
    private_products_P P P.rotate ha0 hne haN ha0' hne' haN' h
  have hb' : b' ≤ n := by omega
  refine ⟨b, b', hb', hb2, hb2', ?_, hrank⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = b' + m := ⟨n - b', by omega⟩
  rw [← hprod, cellSchur_lowerCells_rotate]
  congr 2; simp

end SkewRibbonRecognition
