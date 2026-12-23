/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.SingleRawAffine

/-!
# Reflected lists

The local baseline at the opposite end is built from the reflected lists `w - Y` and `w - X`.  Its
determinant equals the determinant of the original lists: reflecting rows and columns by
`x ↦ w - x` transposes the board and reverses both orders.
-/

namespace SkewRestorationBash

namespace PeriodBand

open Matrix

/-- Reflecting an enumerated board transposes it and reverses both orders. -/
theorem det_rawMatrix_reflect {R : Type*} [CommRing R] (h : ℤ → R) {m : ℕ} (w : ℤ)
    (r c : Fin m → ℤ) :
    (rawMatrix h (fun i => w - c (Fin.rev i)) (fun j => w - r (Fin.rev j))).det =
      (rawMatrix h r c).det := by
  have : rawMatrix h (fun i => w - c (Fin.rev i)) (fun j => w - r (Fin.rev j)) =
      ((rawMatrix h r c).submatrix Fin.rev Fin.rev).transpose := by
    ext i j
    simp [rawMatrix]
  rw [this, Matrix.det_transpose]
  exact Matrix.det_submatrix_equiv_self Fin.revPerm (rawMatrix h r c)

/-- The sorted enumeration of a reflected set is the reversed reflection of the sorted
enumeration. -/
theorem orderEmbOfFin_reflect {A : Finset ℤ} {m : ℕ} (hA : A.card = m) (w : ℤ)
    (hA' : (A.image fun x => w - x).card = m) :
    (fun i => w - A.orderEmbOfFin hA (Fin.rev i)) =
      ⇑((A.image fun x => w - x).orderEmbOfFin hA') := by
  apply Finset.orderEmbOfFin_unique hA'
  · intro i
    exact Finset.mem_image.mpr ⟨_, A.orderEmbOfFin_mem hA _, rfl⟩
  · intro i i' hii
    have : Fin.rev i' < Fin.rev i := Fin.rev_lt_rev.mpr hii
    have := (A.orderEmbOfFin hA).strictMono this
    simp only
    linarith

/-- The determinant of the reflected lists equals that of the original lists: the reflected
local baseline determinant `a₊` is the minor of `X ∖ {w}` and `Y ∖ {τ}`. -/
theorem det_reflect_sets {R : Type*} [CommRing R] (h : ℤ → R) {m : ℕ} (w : ℤ)
    (A B : Finset ℤ) (hA : A.card = m) (hB : B.card = m)
    (hA' : (A.image fun x => w - x).card = m) (hB' : (B.image fun x => w - x).card = m) :
    (rawMatrix h ((B.image fun x => w - x).orderEmbOfFin hB')
        ((A.image fun x => w - x).orderEmbOfFin hA')).det =
      (rawMatrix h (A.orderEmbOfFin hA) (B.orderEmbOfFin hB)).det := by
  rw [← orderEmbOfFin_reflect hA w hA', ← orderEmbOfFin_reflect hB w hB']
  exact det_rawMatrix_reflect h w _ _

end PeriodBand

end SkewRestorationBash
