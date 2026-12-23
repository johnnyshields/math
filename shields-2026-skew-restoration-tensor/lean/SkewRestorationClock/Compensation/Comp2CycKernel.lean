/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Compensation/Comp2CycKernel.lean (dependency closure of the cell admission)
import SkewRestorationClock.Operators.Projection
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# The dimension of a restricted solution space

Let `L` be a padded inverse of `M` on `(C, I)` over a field, `C ⊆ C₂` and `I₂ ⊆ I`.  The vectors
supported on `C₂` whose image under `M` vanishes on `I₂` form a space of dimension `|C₂| - |I₂|`
(`finrank_solSpace_add`): the output conditions on `I₂` are independent already on the vectors
supported on `C`, because `M[I, C]` is invertible.

Sorry-free.
-/

namespace SkewRestorationClock.Compensation

open Matrix SkewRestorationClock.Operators

section Solution

variable {K : Type*} [Field K] {n : Type*} [Fintype n] [DecidableEq n]

/-- Vectors supported on `C₂` whose image under `M` vanishes on `I₂`. -/
def solSpace (M : Matrix n n K) (C₂ I₂ : Finset n) : Submodule K (n → K) where
  carrier := {e | (∀ k, k ∉ C₂ → e k = 0) ∧ ∀ k ∈ I₂, (M *ᵥ e) k = 0}
  add_mem' := by
    rintro e e' ⟨h1, h2⟩ ⟨h1', h2'⟩
    refine ⟨fun k hk => by simp [h1 k hk, h1' k hk], fun k hk => ?_⟩
    simp [Matrix.mulVec_add, h2 k hk, h2' k hk]
  zero_mem' := ⟨fun k _ => rfl, fun k _ => by simp⟩
  smul_mem' := by
    rintro c e ⟨h1, h2⟩
    refine ⟨fun k hk => by simp [h1 k hk], fun k hk => ?_⟩
    simp [Matrix.mulVec_smul, h2 k hk]

/-- On the outputs `I` the composite `M L` acts as the identity. -/
theorem mulVec_solve_of_mem {M L : Matrix n n K} {C I : Finset n}
    (hL : IsPaddedInverse M L C I) {k : n} (hk : k ∈ I) (w : n → K) : (M *ᵥ (L *ᵥ w)) k = w k := by
  rw [Matrix.mulVec_mulVec]
  simp only [Matrix.mulVec, dotProduct]
  rw [Finset.sum_eq_single k]
  · rw [hL.mul_apply_right, hL.right k hk k hk]
    simp
  · intro i' _ hne
    by_cases hi' : i' ∈ I
    · rw [hL.mul_apply_right, hL.right k hk i' hi']
      simp [Ne.symm hne]
    · rw [hL.mul_apply_right, Finset.sum_eq_zero, zero_mul]
      intro c _; rw [hL.col_eq_zero c i' hi', mul_zero]
  · intro h; exact absurd (Finset.mem_univ k) h

/-- The solution-space map: output equations on `I₂` and the coordinates off `C₂`. -/
noncomputable def solTheta (M : Matrix n n K) (C₂ I₂ : Finset n) :
    (n → K) →ₗ[K] ((↥I₂ → K) × (↥(C₂ᶜ) → K)) :=
  LinearMap.prod
    ((LinearMap.funLeft K K (Subtype.val : ↥I₂ → n)) ∘ₗ Matrix.mulVecLin M)
    (LinearMap.funLeft K K (Subtype.val : ↥(C₂ᶜ) → n))

theorem solSpace_eq_ker (M : Matrix n n K) (C₂ I₂ : Finset n) :
    solSpace M C₂ I₂ = LinearMap.ker (solTheta M C₂ I₂) := by
  ext e
  rw [LinearMap.mem_ker]
  constructor
  · intro hm
    obtain ⟨h1, h2⟩ := hm
    refine Prod.ext (funext fun k => ?_) (funext fun k => ?_)
    · show (M *ᵥ e) k.1 = 0
      exact h2 k.1 k.2
    · show e k.1 = 0
      exact h1 k.1 (Finset.mem_compl.mp k.2)
  · intro hz
    have h1 := congrArg Prod.fst hz
    have h2 := congrArg Prod.snd hz
    refine ⟨fun k hk => ?_, fun k hk => ?_⟩
    · exact congrFun h2 ⟨k, Finset.mem_compl.mpr hk⟩
    · exact congrFun h1 ⟨k, hk⟩

theorem solTheta_surjective {M L : Matrix n n K} {C I C₂ I₂ : Finset n}
    (hL : IsPaddedInverse M L C I) (hC : C ⊆ C₂) (hI : I₂ ⊆ I) :
    Function.Surjective (solTheta M C₂ I₂) := by
  rintro ⟨f, g⟩
  classical
  set eg : n → K := fun k => if hk : k ∈ C₂ᶜ then g ⟨k, hk⟩ else 0 with heg
  set f' : n → K := fun k => if hk : k ∈ I₂ then f ⟨k, hk⟩ - (M *ᵥ eg) k else 0 with hf'
  refine ⟨eg + L *ᵥ f', ?_⟩
  refine Prod.ext (funext fun k => ?_) (funext fun k => ?_)
  · show (M *ᵥ (eg + L *ᵥ f')) k.1 = f k
    rw [Matrix.mulVec_add, Pi.add_apply, mulVec_solve_of_mem hL (hI k.2)]
    simp [hf', k.2]
  · show (eg + L *ᵥ f') k.1 = g k
    have hk : (k : n) ∈ C₂ᶜ := k.2
    have h1 : (L *ᵥ f') k.1 = 0 := by
      simp only [Matrix.mulVec, dotProduct]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [hL.row_eq_zero k.1 (fun hkC => (Finset.mem_compl.mp hk) (hC hkC)), zero_mul]
    rw [Pi.add_apply, h1, add_zero]
    simp only [heg, dif_pos hk]

/-- **The solution space has dimension `|C₂| - |I₂|`.** -/
theorem finrank_solSpace_add {M L : Matrix n n K} {C I C₂ I₂ : Finset n}
    (hL : IsPaddedInverse M L C I) (hC : C ⊆ C₂) (hI : I₂ ⊆ I) :
    Module.finrank K (solSpace M C₂ I₂) + I₂.card = C₂.card := by
  rw [solSpace_eq_ker]
  have hrn := LinearMap.finrank_range_add_finrank_ker (solTheta M C₂ I₂)
  rw [LinearMap.range_eq_top.mpr (solTheta_surjective hL hC hI), finrank_top] at hrn
  rw [Module.finrank_prod, Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card,
    Module.finrank_fintype_fun_eq_card] at hrn
  simp only [Fintype.card_coe, Finset.card_compl] at hrn
  have hle : C₂.card ≤ Fintype.card n := by simpa using Finset.card_le_univ C₂
  omega

end Solution

end SkewRestorationClock.Compensation
