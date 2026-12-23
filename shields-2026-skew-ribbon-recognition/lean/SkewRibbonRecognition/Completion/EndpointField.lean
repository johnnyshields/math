/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonRecognition.Completion.EndpointRecovery
import Mathlib.RingTheory.Polynomial.GaussLemma

/-!
# The endpoint polynomials are irreducible over the rational moment field

Formalizes `shields-2026-skew-ribbon-recognition.tex`, "Endpoint products and the principal
ordinary comparison" (`app:endpoints`, `rt:endpoint-product`): "For at least two rows, `P_L, P_R`
are irreducible over the rational moment field."  The proof in the paper works over the moment ring
`Λ` and passes to the field by Gauss's lemma.

`PL_isPrimitive` shows that the irreducible `PL P` is primitive over `Λ` (its content is a unit,
since a nonconstant irreducible is not a constant multiple of a non-unit).  Gauss's lemma then gives
`PL_irreducible_field`, `PR_irreducible_field`, and the diagram forms
`endpointLeft_irreducible_field`, `endpointRight_irreducible_field`.  `EndpointFieldIrreducible`
states the whole assertion and `endpointFieldIrreducible_proved` proves it.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing EndpointRec Polynomial

variable {n : ℕ}

/-- The moment field: the fraction field of the ring of symmetric functions `Λ`. -/
abbrev MomentField : Type := FractionRing Lambda

theorem PL_isPrimitive (P : Profile (n + 1)) : (PL P).IsPrimitive :=
  (PL_irreducible P).isPrimitive (natDegree_PL_pos P).ne'

theorem PR_isPrimitive (P : Profile (n + 1)) : (PR P).IsPrimitive :=
  (PR_irreducible P).isPrimitive (by
    rw [PR]; exact (natDegree_PL_pos P.rotate).ne')

/-- **`rt:endpoint-product`, irreducibility of `P_L` over the rational moment field.** -/
theorem PL_irreducible_field (P : Profile (n + 1)) :
    Irreducible ((PL P).map (algebraMap Lambda MomentField)) :=
  ((PL_isPrimitive P).irreducible_iff_irreducible_map_fraction_map).mp (PL_irreducible P)

/-- **`rt:endpoint-product`, irreducibility of `P_R` over the rational moment field.** -/
theorem PR_irreducible_field (P : Profile (n + 1)) :
    Irreducible ((PR P).map (algebraMap Lambda MomentField)) :=
  ((PR_isPrimitive P).irreducible_iff_irreducible_map_fraction_map).mp (PR_irreducible P)

/-- The left endpoint polynomial of a connected diagram with at least two rows is irreducible over
the rational moment field. -/
theorem endpointLeft_irreducible_field {D : Diagram} (hD : IsConnectedSkew D)
    (hm : 1 ≤ (cellProfile D).1) :
    Irreducible ((endpointLeft D).map (algebraMap Lambda MomentField)) := by
  rw [endpointLeft_eq hD]
  rcases hcp : cellProfile D with ⟨k, P⟩
  rw [hcp] at hm; change 1 ≤ k at hm; simp only [hcp]
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
  exact PL_irreducible_field P

theorem endpointRight_irreducible_field {D : Diagram} (hD : IsConnectedSkew D)
    (hm : 1 ≤ (cellProfile D).1) :
    Irreducible ((endpointRight D).map (algebraMap Lambda MomentField)) := by
  rw [endpointRight_eq hD]
  rcases hcp : cellProfile D with ⟨k, P⟩
  rw [hcp] at hm; change 1 ≤ k at hm; simp only [hcp]
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
  exact PR_irreducible_field P

/-- **`rt:endpoint-product`**, the irreducibility assertion over the rational moment field. -/
def EndpointFieldIrreducible : Prop :=
  ∀ D : Diagram, IsConnectedSkew D → 1 ≤ (cellProfile D).1 →
    Irreducible ((endpointLeft D).map (algebraMap Lambda MomentField)) ∧
    Irreducible ((endpointRight D).map (algebraMap Lambda MomentField))

theorem endpointFieldIrreducible_proved : EndpointFieldIrreducible :=
  fun _ hD hm => ⟨endpointLeft_irreducible_field hD hm, endpointRight_irreducible_field hD hm⟩

end SkewRibbonRecognition
