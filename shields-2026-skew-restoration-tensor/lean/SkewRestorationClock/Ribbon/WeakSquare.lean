/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Ribbon/WeakSquare.lean (border matching and window readout)
import Mathlib

/-!
# Block structure of a weak square and the counting of colors

Formalizes `shields-2026-skew-restoration-clock.tex`, «The two readings of the Jacobi--Trudi
determinant» (`sec:clock`, `lem:paired`): "The determinant factors over the diagonal blocks, not the
inverse", "All cuts are lower block triangular for these operators", and "Factoring recovers the
paired counts of each connected whole function".

* `det_lower_blocks`: a square matrix whose entries vanish when the block index of the row is
  smaller than that of the column has determinant the product of the determinants of its diagonal
  blocks.
* `inv_lower_blocks`: the inverse has the same block-triangular shape.
* `associates_eq_of_prod`: two multisets of irreducible elements of a unique factorization monoid
  whose products are associates have the same multiset of associate classes.  With the
  irreducibility of connected whole functions this gives the equality of the color counts, a color
  being an associate class.

Sorry-free.
-/

namespace SkewRestorationClock.Ribbon

open Matrix Finset

section Blocks

variable {C : Type*} [Fintype C] [DecidableEq C] {R : Type*} [CommRing R]

/-- Determinant of a lower block triangular matrix. -/
theorem det_lower_blocks (M : Matrix C C R) (b : C → ℕ)
    (h : ∀ c c', b c < b c' → M c c' = 0) :
    M.det = ∏ k ∈ univ.image b, (M.toSquareBlock b k).det := by
  have hb : BlockTriangular M (OrderDual.toDual ∘ b) := fun i j hij => h i j hij
  rw [hb.det, ← Finset.image_image,
    Finset.prod_image (f := fun a => (M.toSquareBlock (OrderDual.toDual ∘ b) a).det)
      (g := OrderDual.toDual) (fun x _ y _ hxy => hxy)]
  rfl

/-- The inverse of an invertible lower block triangular matrix is lower block triangular. -/
theorem inv_lower_blocks {K : Type*} [Field K] (M : Matrix C C K) (b : C → ℕ)
    (h : ∀ c c', b c < b c' → M c c' = 0) (hd : M.det ≠ 0) :
    ∀ c c', b c < b c' → M⁻¹ c c' = 0 := by
  have : Invertible M := Matrix.invertibleOfIsUnitDet M (isUnit_iff_ne_zero.mpr hd)
  have hb : BlockTriangular M (OrderDual.toDual ∘ b) := fun i j hij => h i j hij
  exact fun c c' hcc => (Matrix.blockTriangular_inv_of_blockTriangular hb) hcc

end Blocks

/-- Associate classes of irreducible factors are determined by the product up to a unit. -/
theorem associates_eq_of_prod {R : Type*} [CommMonoidWithZero R] [UniqueFactorizationMonoid R]
    {S T : Multiset R} (hS : ∀ x ∈ S, Irreducible x) (hT : ∀ x ∈ T, Irreducible x)
    (h : Associated S.prod T.prod) : S.map Associates.mk = T.map Associates.mk := by
  have hr := UniqueFactorizationMonoid.factors_unique hS hT h
  rw [← Multiset.rel_eq, Multiset.rel_map]
  exact hr.mono fun a _ b _ hab => (Associates.mk_eq_mk_iff_associated).mpr hab

end SkewRestorationClock.Ribbon
