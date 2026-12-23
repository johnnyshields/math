-- TODO-COPIED: skew-area-induction/lean/SkewAreaInduction/FeasibleMinors.lean (imported by the absorbed window-exit modules)
import SkewBoundaryReconstruction.MongeMinors
import SkewAreaInduction.PhysicalObservations

/-!
# Feasibility of physical Jacobi–Trudi minors

The increasing matching detects a nonzero weak determinant. It does not certify connectedness.
-/

namespace SkewAreaInduction

open SkewGluing

/-- Complete physical matching criterion in the decreasing profile convention. -/
theorem physical_minor_ne_zero_iff {r : ℕ} (X Y : Fin r → ℤ)
    (hX : StrictAnti X) (hY : StrictAnti Y) :
    (Matrix.of fun i j => hh (X i - Y j)).det ≠ 0 ↔ ∀ i, Y i ≤ X i := by
  let A : Matrix (Fin r) (Fin r) Lambda := Matrix.of fun i j => hh (X i - Y j)
  let ι : SkewBoundaryReconstruction.CompleteRing →+* Lambda :=
    MvPolynomial.map (Int.castRingHom ℚ)
  have hι : Function.Injective ι :=
    MvPolynomial.map_injective _ (Int.cast_injective (α := ℚ))
  have hentry (j : ℤ) : hh j = ι (SkewBoundaryReconstruction.complete j) := by
    rcases lt_trichotomy j 0 with hj | rfl | hj
    · rw [hh_of_neg hj, SkewBoundaryReconstruction.complete_of_neg hj, map_zero]
    · rw [hh_zero, SkewBoundaryReconstruction.complete_zero, map_one]
    · lift j to ℕ+ using (by exact_mod_cast hj) with k
      rw [hh_pnat, SkewBoundaryReconstruction.complete_nat]
      exact (MvPolynomial.map_X _ _).symm
  have he : (A.transpose).submatrix Fin.revPerm Fin.revPerm =
      ι.mapMatrix (SkewBoundaryReconstruction.staircaseMatrix (Y ∘ Fin.rev) (X ∘ Fin.rev)) := by
    apply Matrix.ext
    intro i j
    exact hentry (X j.rev - Y i.rev)
  have hdet := congrArg Matrix.det he
  rw [Matrix.det_submatrix_equiv_self, Matrix.det_transpose, ← RingHom.map_det] at hdet
  change A.det ≠ 0 ↔ _
  have hy : StrictMono (Y ∘ Fin.rev) := fun _ _ h => hY (Fin.rev_lt_rev.mpr h)
  have hx : StrictMono (X ∘ Fin.rev) := fun _ _ h => hX (Fin.rev_lt_rev.mpr h)
  rw [hdet, map_ne_zero_iff _ hι, SkewBoundaryReconstruction.monge_minor_ne_zero_iff
    SkewBoundaryReconstruction.squareWeight hy hx]
  constructor
  · intro h i
    simpa only [Function.comp_apply, Fin.rev_rev] using h i.rev
  · intro h i
    exact h i.rev

/-- When one row and one column are deleted from an actual profile, its surviving determinant
is nonzero exactly when the sorted surviving rows and columns form a weak matching. -/
theorem profile_deleted_minor_ne_zero_iff {n : ℕ} (P : Profile n) (a b : Fin (n + 1)) :
    ((Matrix.of fun i j => hh (rawIndex P i j)).submatrix a.succAbove b.succAbove).det ≠ 0 ↔
      ∀ i, P.zeta (b.succAbove i) ≤ P.xi (a.succAbove i) := by
  let X : Fin n → ℤ := P.xi ∘ a.succAbove
  let Y : Fin n → ℤ := P.zeta ∘ b.succAbove
  change (Matrix.of fun i j => hh (X i - Y j)).det ≠ 0 ↔ ∀ i, Y i ≤ X i
  have hx : StrictAnti X := by
    intro i j hij
    exact P.xi_strictAnti (Fin.succAbove_lt_succAbove_iff.mpr hij :
      a.succAbove i < a.succAbove j)
  have hy : StrictAnti Y := by
    intro i j hij
    exact P.zeta_strictAnti (Fin.succAbove_lt_succAbove_iff.mpr hij :
      b.succAbove i < b.succAbove j)
  exact physical_minor_ne_zero_iff X Y hx hy

end SkewAreaInduction
