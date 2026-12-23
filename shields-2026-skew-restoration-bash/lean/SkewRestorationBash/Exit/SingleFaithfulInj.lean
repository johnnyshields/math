/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.SingleFaithfulBar
import SkewRestorationBash.Exit.SingleLocalCentral

/-!
# Structure of the faithful-residue injectivity

The heads are absence, a genuine unit and a positive head `B`.  Complete condensation gives the
cleared residue of the response as a nonzero prefactor `c` times `0`, `s̄_Q` or `Θ B`.  The map is
injective on all three kinds as soon as `Θ` is injective on the allowed positive heads and `Θ B` is
neither `0` nor `s̄_Q`.  The corner splice multiplies the top-coefficient determinants.
-/

namespace SkewRestorationBash

namespace Faithful

/-- A head: absence, a genuine unit, or a positive head. -/
inductive Head (β : Type*)
  | absent
  | unit
  | pos (B : β)

variable {β F : Type*} [Field F]

/-- The cleared residue of the response of a head, in the form given by complete condensation: the
common prefactor `c` times `0`, `s̄_Q`, or `Θ B`. -/
def clearedResidue (c sQ : F) (Θ : β → F) : Head β → F
  | Head.absent => 0
  | Head.unit => c * sQ
  | Head.pos B => c * Θ B

/-- Injectivity of the cleared residue on absence, a genuine unit and the allowed positive heads. -/
theorem clearedResidue_injOn {c sQ : F} (hc : c ≠ 0) (hQ : sQ ≠ 0) (Θ : β → F)
    (allowed : β → Prop) (hΘ0 : ∀ B, allowed B → Θ B ≠ 0)
    (hΘQ : ∀ B, allowed B → Θ B ≠ sQ)
    (hΘinj : ∀ B B', allowed B → allowed B' → Θ B = Θ B' → B = B') :
    Set.InjOn (clearedResidue c sQ Θ) {h | ∀ B, h = Head.pos B → allowed B} := by
  rintro (_ | _ | B) hB (_ | _ | B') hB' h <;> simp only [clearedResidue] at h
  · rfl
  · exact absurd h (mul_ne_zero hc hQ).symm
  · exact absurd h (mul_ne_zero hc (hΘ0 B' (hB' B' rfl))).symm
  · exact absurd h (mul_ne_zero hc hQ)
  · rfl
  · exact absurd (mul_left_cancel₀ hc h) (hΘQ B' (hB' B' rfl)).symm
  · exact absurd h (mul_ne_zero hc (hΘ0 B (hB B rfl)))
  · exact absurd (mul_left_cancel₀ hc h).symm (hΘQ B (hB B rfl)).symm
  · rw [hΘinj B B' (hB B rfl) (hB' B' rfl) (mul_left_cancel₀ hc h)]

end Faithful

namespace PeriodBand

open Matrix

/-- `κ_{A⋆B} = κ_A κ_B`: the corner of a spliced board is block triangular, with the corner of `A`
and the corner of `B` shifted by the seam `N`. -/
theorem corner_splice {R : Type*} [CommRing R] (h : ℤ → R) (hneg : ∀ d < 0, h d = 0) {m₁ m₂ : ℕ}
    (N : ℤ) (r₁ c₁ : Fin m₁ → ℤ) (r₂ c₂ : Fin m₂ → ℤ)
    (hr₁ : ∀ i, r₁ i < N) (hc₂ : ∀ j, 0 < c₂ j) :
    (rawMatrix h (Fin.append r₁ fun i => N + r₂ i) (Fin.append c₁ fun j => N + c₂ j)).det =
      (rawMatrix h r₁ c₁).det * (rawMatrix h r₂ c₂).det := by
  rw [det_rawMatrix_append h r₁ c₁ (fun i => N + r₂ i) (fun j => N + c₂ j)
    (fun i j => hneg _ (by have := hr₁ i; have := hc₂ j; omega))]
  congr 2
  ext i j
  simp [rawMatrix]

end PeriodBand

end SkewRestorationBash
