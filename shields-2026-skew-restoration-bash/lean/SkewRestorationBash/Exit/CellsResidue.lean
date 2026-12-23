/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.CentralLaurentEnergy
import SkewRestorationBash.CentralLaurentLift

/-!
# The residue of a regular matrix at `χ = ∞`

A matrix whose entries have `centralInfinity S ≤ 1` has a residue matrix over the residue field of the
valuation ring; the residue is additive and multiplicative on regular matrices, and vanishes on a
matrix whose entries decay strictly.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewCoframeRigidity.Coframe (CohField)

section Residue

variable (S : ℕ) {d : ℕ}

/-- The residue field of the valuation ring at the infinity of the selected raw. -/
abbrev ResK := IsLocalRing.ResidueField (centralInfinity S).valuationSubring

/-- The residue matrix of a regular matrix. -/
noncomputable def regRes (M : Matrix (Fin d) (Fin d) CohField)
    (hM : ∀ i j, centralInfinity S (M i j) ≤ 1) : Matrix (Fin d) (Fin d) (ResK S) :=
  (regularMatrix (centralInfinity S) M hM).map
    (IsLocalRing.residue (centralInfinity S).valuationSubring)

theorem regRes_add (A B : Matrix (Fin d) (Fin d) CohField)
    (hA : ∀ i j, centralInfinity S (A i j) ≤ 1) (hB : ∀ i j, centralInfinity S (B i j) ≤ 1)
    (hAB : ∀ i j, centralInfinity S ((A + B) i j) ≤ 1) :
    regRes S (A + B) hAB = regRes S A hA + regRes S B hB := by
  apply Matrix.ext
  intro i j
  have : (regularMatrix (centralInfinity S) (A + B) hAB) i j =
      (regularMatrix (centralInfinity S) A hA) i j + (regularMatrix (centralInfinity S) B hB) i j :=
    Subtype.ext rfl
  simp only [regRes, Matrix.map_apply, this, map_add, Matrix.add_apply]

theorem regRes_sub (A B : Matrix (Fin d) (Fin d) CohField)
    (hA : ∀ i j, centralInfinity S (A i j) ≤ 1) (hB : ∀ i j, centralInfinity S (B i j) ≤ 1)
    (hAB : ∀ i j, centralInfinity S ((A - B) i j) ≤ 1) :
    regRes S (A - B) hAB = regRes S A hA - regRes S B hB := by
  apply Matrix.ext
  intro i j
  have : (regularMatrix (centralInfinity S) (A - B) hAB) i j =
      (regularMatrix (centralInfinity S) A hA) i j - (regularMatrix (centralInfinity S) B hB) i j :=
    Subtype.ext rfl
  simp only [regRes, Matrix.map_apply, this, map_sub, Matrix.sub_apply]

theorem regRes_mul (A B : Matrix (Fin d) (Fin d) CohField)
    (hA : ∀ i j, centralInfinity S (A i j) ≤ 1) (hB : ∀ i j, centralInfinity S (B i j) ≤ 1)
    (hAB : ∀ i j, centralInfinity S ((A * B) i j) ≤ 1) :
    regRes S (A * B) hAB = regRes S A hA * regRes S B hB := by
  have : regularMatrix (centralInfinity S) (A * B) hAB =
      regularMatrix (centralInfinity S) A hA * regularMatrix (centralInfinity S) B hB := by
    apply Matrix.ext
    intro i j
    apply Subtype.ext
    simp only [regularMatrix, Matrix.of_apply, Matrix.mul_apply]
    push_cast
    rfl
  simp only [regRes, this]
  exact (IsLocalRing.residue (centralInfinity S).valuationSubring).mapMatrix.map_mul _ _

theorem regRes_zero_of_small (M : Matrix (Fin d) (Fin d) CohField)
    (hM : ∀ i j, centralInfinity S (M i j) ≤ 1) (hs : ∀ i j, centralInfinity S (M i j) < 1) :
    regRes S M hM = 0 := by
  apply Matrix.ext
  intro i j
  simp only [regRes, Matrix.map_apply, Matrix.zero_apply]
  exact (IsLocalRing.residue_eq_zero_iff _).2
    ((centralInfinity S).mem_maximalIdeal_iff.2 (hs i j))

theorem regRes_congr (A B : Matrix (Fin d) (Fin d) CohField) (h : A = B)
    (hA : ∀ i j, centralInfinity S (A i j) ≤ 1) (hB : ∀ i j, centralInfinity S (B i j) ≤ 1) :
    regRes S A hA = regRes S B hB := by
  subst h; rfl

/-- An element of the field omitting the selected raw with strictly decaying valuation at `χ = ∞` is
zero. -/
theorem omit_small_zero {x : CohField} (hx : x ∈ centralOtherRaws S)
    (hs : centralInfinity S x < 1) : x = 0 := by
  have h : centralOmittedResidue S ⟨x, hx⟩ = 0 :=
    (IsLocalRing.residue_eq_zero_iff _).2 ((centralInfinity S).mem_maximalIdeal_iff.2 hs)
  have := (centralOmittedResidue S).injective (h.trans (map_zero _).symm)
  exact congrArg Subtype.val this

end Residue

end SkewRestorationBash
