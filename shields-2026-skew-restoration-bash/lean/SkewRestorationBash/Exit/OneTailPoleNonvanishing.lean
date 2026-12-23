/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.SingleLogDeriv

/-!
# A nonempty sum of simple fractions with negative residues is nonzero

Terms \(-1/(X+b_i)\) have negative simple residue at \(-b_i\), and equal poles add their
multiplicities, so a nonempty finite sum is a nonzero rational function.  This is the sense in
which the true corner poles of one sign cannot cancel.
-/

namespace SkewRestorationBash

namespace LogDeriv

open Polynomial

variable {F : Type*} [Field F] [CharZero F]

/-- The sum of the simple fractions over a nonempty finite family of poles is nonzero. -/
theorem sum_inv_ne_zero (cs : Multiset F) (h : cs ≠ 0) :
    (cs.map fun c => (algebraMap F[X] (RatFunc F) (X - C c))⁻¹).sum ≠ 0 := by
  intro h0
  apply h
  exact partial_fraction_unique cs 0 (by simpa using h0)

/-- A nonempty sum of the negatives of simple fractions is nonzero. -/
theorem sum_neg_inv_ne_zero (cs : Multiset F) (h : cs ≠ 0) :
    (cs.map fun c => -(algebraMap F[X] (RatFunc F) (X - C c))⁻¹).sum ≠ 0 := by
  rw [Multiset.sum_map_neg, neg_ne_zero]
  exact sum_inv_ne_zero cs h


section Transcendental

variable {E : Type*} [Field E] [Algebra F E]

/-- If \(t\) is transcendental over \(F\), a nonempty sum of \(-1/(t-c)\) with \(c\in F\)
is nonzero in \(E\): the independent raw \(t\) carries a pole of negative total residue. -/
theorem sum_neg_inv_ne_zero_of_transcendental {t : E} (ht : Transcendental F t)
    (cs : Multiset F) (h : cs ≠ 0) :
    (cs.map fun c => -(t - algebraMap F E c)⁻¹).sum ≠ 0 := by
  have hinj : Function.Injective (Polynomial.aeval (R := F) t).toRingHom :=
    transcendental_iff_injective.mp ht
  let φ : RatFunc F →+* E := IsFractionRing.lift (A := F[X]) (K := RatFunc F) hinj
  have hφ : ∀ c : F, φ (algebraMap F[X] (RatFunc F) (X - C c)) = t - algebraMap F E c := by
    intro c
    rw [IsFractionRing.lift_algebraMap]
    simp
  have key := sum_neg_inv_ne_zero cs h
  intro h0
  apply key
  apply φ.injective
  rw [map_zero, ← h0, map_multiset_sum, Multiset.map_map]
  congr 1
  refine Multiset.map_congr rfl fun c _ => ?_
  simp only [Function.comp, map_neg, map_inv₀, hφ]

end Transcendental

end LogDeriv

end SkewRestorationBash
