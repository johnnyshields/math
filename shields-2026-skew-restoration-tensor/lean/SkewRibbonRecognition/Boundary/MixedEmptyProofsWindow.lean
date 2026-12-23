-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Boundary/MixedEmptyProofsWindow.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Boundary/MixedEmptyProofsWindow.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Boundary/MixedEmptyProofsWindow.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Boundary.MixedEmptyProofsKernel
import SkewRibbonRecognition.Boundary.CofactorRecovery
import SkewRibbonRecognition.Comparison.SpliceSubst
import SkewRibbonRecognition.Cofaces.CofaceAlgebra

/-!
# The window cofactor of a profile

Formalizes `shields-2026-skew-ribbon-recognition.tex`, appendix "An empty upper over a mixed
inner" (`app:mixed-empty`, `rt:mixed-empty`), the window equation `rt:mixed-window-cofactor`,
for an arbitrary profile.

Let `P` be a profile with `n + 1` rows and let the first `m + 1` rows lie above a threshold `T`
while the remaining rows lie at or below `T`, the first `m` columns lying above `T`.  Write
`ℓ_i` for the row cofactors at column zero (the last column) and `Win` for the `(m + 1) × m`
matrix of the first `m + 1` rows and first `m` columns.

* `window_det_ne_zero`: every row-deleted minor of `Win` is nonzero, by the interlacing
  `ζ_k ≤ ξ_k` and `ζ_k ≤ ξ_{k+1}` of the profile.
* `window_leftKernel`: the cofactors `ℓ_i` of the window rows are in the left kernel of `Win`,
  because the rows below the window vanish on the window columns.
* `window_cofactor`: `ℓ_i · c_0 = ℓ_0 · c_i` with `c_i = (-1)^i det Win_{-i}`, all of the `c_i`
  nonzero.  This is `ℓ_x = κ_x α` with `κ_x = c_i / c_0`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing Matrix

variable {n : ℕ}

section Window

variable (P : Profile n) {m : ℕ} (hm : m ≤ n)

/-- The window of the first `m + 1` rows and first `m` columns of the Jacobi--Trudi matrix. -/
noncomputable def winMat : Matrix (Fin (m + 1)) (Fin m) Lambda :=
  Matrix.of fun i j => hh (P.xi (Fin.castLE (by omega) i) - P.zeta (Fin.castLE (by omega) j))

/-- The signed row-deleted minors of the window. -/
noncomputable def winMinor (i : Fin (m + 1)) : Lambda :=
  (-1) ^ (i : ℕ) * ((winMat P hm).submatrix i.succAbove id).det

theorem winMat_submatrix (i : Fin (m + 1)) :
    (winMat P hm).submatrix i.succAbove id =
      SkewGluing.jtMatrix (fun k : Fin m => P.xi (Fin.castLE (by omega) (i.succAbove k)))
        (fun k : Fin m => P.zeta (Fin.castLE (by omega) k)) := by
  ext a b; rfl

/-- **Every row-deleted minor of the window is nonzero.** -/
theorem window_det_ne_zero (i : Fin (m + 1)) :
    ((winMat P hm).submatrix i.succAbove id).det ≠ 0 := by
  rw [winMat_submatrix]
  refine det_jtMatrix_ne_zero ?_ ?_ fun k => ?_
  · intro a b hab
    exact P.xi_strictAnti (by
      simp only [Fin.lt_def, Fin.coe_castLE]
      exact Fin.strictMono_succAbove i hab)
  · intro a b hab
    exact P.zeta_strictAnti (show (Fin.castLE (by omega) a : Fin (n + 1)).val < (Fin.castLE (by omega) b).val from hab)
  · have hk : k.val < n := by omega
    rcases Fin.castSucc_lt_or_lt_succ i k with h | h
    · rw [Fin.succAbove_of_castSucc_lt _ _ h]
      have := P.xi_sub_zeta (Fin.castLE (by omega) k)
      have := P.r_pos (Fin.castLE (by omega) k)
      simp only [Fin.castLE_castSucc] at *
      omega
    · rw [Fin.succAbove_of_lt_succ _ _ h]
      have := P.zeta_le_xi_succ ⟨k, hk⟩
      have e1 : (Fin.castSucc (⟨k, hk⟩ : Fin n)) = Fin.castLE (by omega) k := Fin.ext rfl
      have e2 : (Fin.succ (⟨k, hk⟩ : Fin n)) = Fin.castLE (by omega) k.succ := Fin.ext rfl
      rw [e1, e2] at this
      exact this

/-- The cofactor at the top... the row cofactor `ℓ_i` at column zero of the first `m + 1` rows. -/
noncomputable def winEll (i : Fin (m + 1)) : Lambda :=
  adjugate (Comparison.jtMatrix P 0) (Fin.last n) (Fin.castLE (by omega) i)

/-- **The window cofactors are in the left kernel of the window.**  The rows below the window
vanish on the window columns. -/
theorem window_leftKernel (T : ℤ)
    (hrow : ∀ i : Fin (n + 1), m + 1 ≤ i.val → P.xi i ≤ T)
    (hcol : ∀ j : Fin (n + 1), j.val < m → T < P.zeta j) :
    winEll P hm ᵥ* winMat P hm = 0 := by
  funext j
  have hjn : (Fin.castLE (by omega : m ≤ n + 1) j) ≠ Fin.last n := by
    intro h; have := congrArg Fin.val h; simp at this; omega
  have key := congrFun (congrFun (adjugate_mul (Comparison.jtMatrix P 0)) (Fin.last n))
    (Fin.castLE (by omega : m ≤ n + 1) j)
  rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply_ne (fun h => hjn h.symm),
    smul_zero] at key
  -- split the sum over rows into the window and the rest
  have hsplit : ∑ k : Fin (n + 1), adjugate (Comparison.jtMatrix P 0) (Fin.last n) k *
      Comparison.jtMatrix P 0 k (Fin.castLE (by omega) j) =
      ∑ i : Fin (m + 1), winEll P hm i * winMat P hm i j := by
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image
      (Fin.castLE (by omega : m + 1 ≤ n + 1))))]
    · rw [Finset.sum_image (fun a _ b _ h => Fin.castLE_injective _ h)]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [winEll, winMat, Comparison.jtMatrix]
    · intro k _ hk
      have : m + 1 ≤ k.val := by
        by_contra hlt
        exact hk (Finset.mem_image.mpr ⟨⟨k.val, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      have h1 := hrow k this
      have h2 := hcol (Fin.castLE (by omega) j) (by simp)
      have : Comparison.jtMatrix P 0 k (Fin.castLE (by omega) j) = 0 := by
        simp only [Comparison.jtMatrix, Matrix.of_apply]
        exact hh_of_neg (by omega)
      rw [this, mul_zero]
  simp only [vecMul, dotProduct, Pi.zero_apply]
  rw [← hsplit]; exact key

/-- **`rt:mixed-window-cofactor`.**  The window cofactors are proportional to the signed
row-deleted minors of the window. -/
theorem window_cofactor (T : ℤ)
    (hrow : ∀ i : Fin (n + 1), m + 1 ≤ i.val → P.xi i ≤ T)
    (hcol : ∀ j : Fin (n + 1), j.val < m → T < P.zeta j) (i : Fin (m + 1)) :
    winEll P hm i * winMinor P hm 0 = winEll P hm 0 * winMinor P hm i := by
  let F := FractionRing Lambda
  let φ : Lambda →+* F := algebraMap Lambda F
  have hφ : Function.Injective φ := IsFractionRing.injective Lambda F
  let WF : Matrix (Fin (m + 1)) (Fin m) F := (winMat P hm).map φ
  have hsm : ∀ i, signedMinor WF i = φ (winMinor P hm i) := by
    intro i
    simp only [signedMinor, winMinor, map_mul, map_pow, map_neg, map_one, WF]
    congr 1
    rw [RingHom.map_det]; rfl
  have h0 : (WF.submatrix Fin.succ id).det ≠ 0 := by
    have := hsm 0
    have hne := window_det_ne_zero P hm 0
    simp only [signedMinor, Fin.succAbove_zero] at this
    have h1 : (WF.submatrix Fin.succ id).det = φ ((winMat P hm).submatrix Fin.succ id).det := by
      rw [RingHom.map_det]; rfl
    rw [h1]; exact fun h => hne (hφ (by simpa using h))
  have hℓ : (fun i => φ (winEll P hm i)) ᵥ* WF = 0 := by
    funext j
    have hk := congrFun (window_leftKernel P hm T hrow hcol) j
    simp only [vecMul, dotProduct, Pi.zero_apply, WF, Matrix.map_apply] at hk ⊢
    simp only [← map_mul]
    rw [← map_sum, hk, map_zero]
  have := leftKernel_prop WF h0 _ hℓ i
  rw [hsm, hsm] at this
  exact hφ (by simpa using this)

end Window

end SkewRibbonRecognition
