/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Domino/Columns.lean (neutral strip)
import SkewRestorationClock.Domino.Mixed
import Mathlib.Data.Matrix.Mul
import Mathlib.Algebra.Ring.Pi
import Mathlib.Tactic.Ring

/-!
# The column identity on coordinate idempotents

Formalizes `shields-2026-skew-restoration-clock.tex`, «Two-copy comparisons and prime pitch»
(`sec:domino`, «The upper diagonals», `eq:columns`).

After the Fourier transform the ring `𝒜` becomes the product of the fields `L((s))` over the `p`
coordinates, multiplication being coordinatewise, and the operators `D`, `B` become matrices
`(d_{ij})`, `(b_{ij})`.  On the coordinate idempotents `e_j`, `e_k` the mixed identity `eq:mixed`
reads

`d_{ij} b_{ik} + d_{ik} b_{ij} = d_{ij} b_{jk} + d_{ik} b_{kj} + b_{ij} d_{jk} + b_{ik} d_{kj}`

(`columns_identity`), exactly, for matrices over any commutative ring satisfying the mixed identity
(`MixedOn`).  The error terms `O(s²)` of the paper are the passage to the quotient ring modulo `s²`.

Sorry-free.
-/

namespace SkewRestorationClock.Domino

open Matrix

variable {ι L : Type*} [CommRing L] [DecidableEq ι] [Fintype ι]

/-- **`eq:mixed`, in matrix form** on the coordinatewise product ring `ι → L`:
`(D x)(B y) + (D y)(B x) = D(x B y + y B x) + B(x D y + y D x)`. -/
def MixedOn (D B : Matrix ι ι L) : Prop :=
  ∀ x y : ι → L, (D *ᵥ x) * (B *ᵥ y) + (D *ᵥ y) * (B *ᵥ x) =
    D *ᵥ (x * (B *ᵥ y) + y * (B *ᵥ x)) + B *ᵥ (x * (D *ᵥ y) + y * (D *ᵥ x))

omit [Fintype ι] in
theorem single_one_mul (j : ι) (w : ι → L) :
    (Pi.single j (1 : L) : ι → L) * w = Pi.single j (w j) := by
  funext i
  by_cases h : i = j
  · subst h; simp
  · simp [Pi.single_eq_of_ne h]

theorem mulVec_single' (M : Matrix ι ι L) (j : ι) (a : L) (i : ι) :
    (M *ᵥ Pi.single j a) i = M i j * a := by
  simp [Matrix.mulVec_single]

/-- **`eq:columns`.**  The mixed identity on the coordinate idempotents `e_j`, `e_k` gives the
column identity for the entries of `D` and `B`. -/
theorem columns_identity {D B : Matrix ι ι L} (h : MixedOn D B) (i j k : ι) :
    D i j * B i k + D i k * B i j =
      D i j * B j k + D i k * B k j + B i j * D j k + B i k * D k j := by
  have h1 := congrFun (h (Pi.single j 1) (Pi.single k 1)) i
  have e1 : (B *ᵥ (Pi.single k (1 : L) : ι → L)) j = B j k := by
    simp [mulVec_single']
  have e2 : (B *ᵥ (Pi.single j (1 : L) : ι → L)) k = B k j := by
    simp [mulVec_single']
  have e3 : (D *ᵥ (Pi.single k (1 : L) : ι → L)) j = D j k := by
    simp [mulVec_single']
  have e4 : (D *ᵥ (Pi.single j (1 : L) : ι → L)) k = D k j := by
    simp [mulVec_single']
  rw [single_one_mul, single_one_mul, e1, e2] at h1
  rw [single_one_mul, single_one_mul, e3, e4] at h1
  simp only [Pi.add_apply, Pi.mul_apply, mulVec_add] at h1
  rw [mulVec_single', mulVec_single', mulVec_single', mulVec_single'] at h1
  simp only [mulVec_single'] at h1
  linear_combination h1

end SkewRestorationClock.Domino
