-- TODO-COPIED: skew-area-induction/lean/SkewPeriodComparison/RationalDegree.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-period-comparison/lean/SkewPeriodComparison/RationalDegree.lean
/-
Copyright (c) 2026 John Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: John Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewPeriodComparison/RationalDegree.lean (dependency closure of the cell admission)
import Mathlib.FieldTheory.RatFunc.IntermediateField
import Mathlib.LinearAlgebra.Dimension.Free

/-!
# Degree of rational substitution

The degree multiplication step of `lem:graded-degree` uses the tower of intermediate fields
associated with substitution into the rational function field.
-/

namespace SkewPeriodComparison

variable {K : Type*} [Field K]

/-- Degree of the reduced numerator–denominator pair. -/
noncomputable def ratMapDegree (f : RatFunc K) : ℕ :=
  max f.num.natDegree f.denom.natDegree

/-- Substitution of a nonconstant rational function. -/
noncomputable def ratSubst (v : RatFunc K) (hv : ¬ ∃ a : K, v = RatFunc.C a) :
    RatFunc K →ₐ[K] RatFunc K :=
  RatFunc.liftAlgHom (Polynomial.aeval v)
    (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective
      (Polynomial.aeval v).toRingHom
      (transcendental_iff_injective.mp (v.transcendental_of_ne_C hv)))

@[simp] theorem ratSubst_X (v : RatFunc K) (hv : ¬ ∃ a : K, v = RatFunc.C a) :
    ratSubst v hv RatFunc.X = v := by
  change RatFunc.liftRingHom (Polynomial.aeval v).toRingHom _ RatFunc.X = v
  rw [RatFunc.liftRingHom_X]
  exact Polynomial.aeval_X v

/-- Rational map degrees multiply under nonconstant substitution. -/
theorem ratMapDegree_subst (Q v : RatFunc K) (hv : ¬ ∃ a : K, v = RatFunc.C a) :
    ratMapDegree (ratSubst v hv Q) = ratMapDegree Q * ratMapDegree v := by
  let E := RatFunc K
  let σ := ratSubst v hv
  let A := IntermediateField.adjoin K ({Q} : Set E)
  let S := A.map σ
  let R := σ.fieldRange
  have hSR : S ≤ R := by
    change A.map σ ≤ σ.fieldRange
    rw [AlgHom.fieldRange_eq_map]
    exact IntermediateField.map_mono σ le_top
  have hS : S = IntermediateField.adjoin K ({σ Q} : Set E) := by
    change (IntermediateField.adjoin K ({Q} : Set E)).map σ = _
    rw [IntermediateField.adjoin_map, Set.image_singleton]
  have hR : R = IntermediateField.adjoin K ({v} : Set E) := by
    change σ.fieldRange = _
    rw [AlgHom.fieldRange_eq_map, ← RatFunc.adjoin_X (K := K),
      IntermediateField.adjoin_map, Set.image_singleton]
    change IntermediateField.adjoin K ({ratSubst v hv RatFunc.X} : Set E) = _
    rw [ratSubst_X]
  have hdegS : Module.finrank S E = ratMapDegree (σ Q) := by
    rw [hS]
    exact RatFunc.finrank_eq_max_natDegree (σ Q)
  have hdegR : Module.finrank R E = ratMapDegree v := by
    rw [hR]
    exact RatFunc.finrank_eq_max_natDegree v
  let : Algebra S R := (IntermediateField.inclusion hSR).toRingHom.toAlgebra
  let : IsScalarTower S R E := IsScalarTower.of_algebraMap_eq' rfl
  have hmid : Module.finrank A E = Module.finrank S R :=
    Algebra.finrank_eq_of_equiv_equiv
      (IntermediateField.equivMap A σ).toRingEquiv
      σ.equivFieldRange.toRingEquiv
      (RingHom.ext fun x => Subtype.ext rfl)
  calc
    ratMapDegree (σ Q) = Module.finrank S E := hdegS.symm
    _ = Module.finrank S R * Module.finrank R E :=
      (Module.finrank_mul_finrank S R E).symm
    _ = ratMapDegree Q * ratMapDegree v := by
      rw [← hmid, hdegR]
      exact congrArg (· * ratMapDegree v) (RatFunc.finrank_eq_max_natDegree Q)

end SkewPeriodComparison
