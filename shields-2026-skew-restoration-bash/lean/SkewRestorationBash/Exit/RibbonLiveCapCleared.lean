/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.LiveCapAssembly

/-!
# A regular part plus a simple pole is a cleared live matrix

A window inverse that splits as a lower-field matrix plus a constant multiple of the reciprocal
pole times a lower-field tensor has the cleared residue that `HasClearedLiveMatrix` records.
-/

open scoped Matrix
open Polynomial

namespace SkewRestorationBash

variable {L K : Type*} [Field L] [Field K] {w : ℕ}

/-- The cleared residue of a regular part plus a simple pole. -/
theorem hasClearedLiveMatrix_of_pole_split (e : L[X] →+* K) (α : L)
    (hχ : e (X - C α) ≠ 0) (Bt Tt : Matrix (Fin (w + 1)) (Fin (w + 1)) L) (c : L)
    (Q : Matrix (Fin (w + 1)) (Fin (w + 1)) K)
    (hQ : Q = Bt.map (e.comp (C : L →+* L[X])) +
      ((e (X - C α))⁻¹ * (e.comp (C : L →+* L[X])) c) • Tt.map (e.comp (C : L →+* L[X]))) :
    HasClearedLiveMatrix e α Q (c • Tt) := by
  refine hasClearedLiveMatrix_of_exact e α
    (Matrix.of fun i j => (X - C α) * C (Bt i j) + C (c * Tt i j)) ?_ ?_
  · ext i j
    have h := congrFun (congrFun hQ i) j
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul,
      RingHom.comp_apply] at h
    simp only [Matrix.map_apply, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, map_add,
      map_mul, h]
    field_simp
  · ext i j
    simp [Matrix.map_apply]

end SkewRestorationBash
