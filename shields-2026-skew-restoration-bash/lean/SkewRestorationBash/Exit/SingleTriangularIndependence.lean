/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import Mathlib

/-!
# A triangular affine family is algebraically independent

Over a field `K`, let `g n = θ n · X n + q n` in `K[X]` with `θ n ≠ 0` and `q n` involving only
variables of larger index.  Then the substitution `X n ↦ g n` is surjective, hence (a surjective
endomorphism of a Noetherian ring is injective) bijective, and the family `g` is algebraically
independent over `K`.
-/

namespace SkewRestorationBash

namespace Triangular

/-- A surjective ring endomorphism of a Noetherian ring is injective. -/
theorem ring_injective_of_surjective {A : Type*} [CommRing A] [IsNoetherianRing A]
    (f : A →+* A) (hf : Function.Surjective f) : Function.Injective f := by
  let K : ℕ →o Ideal A :=
    ⟨fun n => RingHom.ker (f ^ n), monotone_nat_of_le_succ fun n x hx => by
      have hx' : (f ^ n) x = 0 := hx
      show (f ^ (n + 1)) x = 0
      rw [pow_succ', RingHom.mul_def, RingHom.comp_apply, hx', map_zero]⟩
  obtain ⟨n, hn⟩ := (monotone_stabilizes_iff_noetherian.mpr inferInstance) K
  have hsurj : Function.Surjective (f ^ n) := by
    rw [RingHom.coe_pow]
    exact hf.iterate n
  have hK : K n = K (n + 1) := hn (n + 1) (Nat.le_succ n)
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨y, rfl⟩ := hsurj x
  have hy : y ∈ K (n + 1) := by
    show (f ^ (n + 1)) y = 0
    rw [pow_succ', RingHom.mul_def, RingHom.comp_apply]
    exact hx
  rw [← hK] at hy
  exact hy

open MvPolynomial in
/-- The triangular substitution is surjective. -/
theorem triangular_surjective {K ι : Type*} [Field K] [LinearOrder ι] [Finite ι]
    (θ : ι → K) (hθ : ∀ n, θ n ≠ 0) (q : ι → MvPolynomial ι K)
    (hq : ∀ n, ∀ m ∈ (q n).vars, n < m) :
    Function.Surjective
      (aeval (fun n => C (θ n) * X n + q n) : MvPolynomial ι K →ₐ[K] MvPolynomial ι K) := by
  set φ : MvPolynomial ι K →ₐ[K] MvPolynomial ι K :=
    aeval (fun n => C (θ n) * X n + q n) with hφ
  have hX : ∀ n, (X n : MvPolynomial ι K) ∈ φ.range := by
    intro n
    induction n using WellFoundedGT.induction with
    | _ n ih =>
      have hqmem : q n ∈ φ.range := by
        have hsupp : q n ∈ MvPolynomial.supported K {m | n < m} := by
          rw [MvPolynomial.mem_supported]
          intro m hm
          exact hq n m hm
        rw [MvPolynomial.supported_eq_adjoin_X] at hsupp
        refine (Algebra.adjoin_le ?_) hsupp
        rintro _ ⟨m, hm, rfl⟩
        exact ih m hm
      have hg : (C (θ n) * X n + q n : MvPolynomial ι K) ∈ φ.range :=
        ⟨X n, by simp [hφ]⟩
      have h1 : (C (θ n) * X n : MvPolynomial ι K) ∈ φ.range := by
        have := Subalgebra.sub_mem _ hg hqmem
        simpa using this
      have hC : (C (θ n)⁻¹ : MvPolynomial ι K) ∈ φ.range :=
        φ.range.algebraMap_mem (θ n)⁻¹
      have h2 := Subalgebra.mul_mem _ hC h1
      have : (C (θ n)⁻¹ * (C (θ n) * X n) : MvPolynomial ι K) = X n := by
        rw [← mul_assoc, ← C_mul, inv_mul_cancel₀ (hθ n), C_1, one_mul]
      rwa [this] at h2
  intro P
  have hP : P ∈ (⊤ : Subalgebra K (MvPolynomial ι K)) := Algebra.mem_top
  rw [← MvPolynomial.adjoin_range_X] at hP
  have := (Algebra.adjoin_le (by rintro _ ⟨m, rfl⟩; exact hX m) : Algebra.adjoin K (Set.range X)
    ≤ φ.range) hP
  exact this

open MvPolynomial in
/-- A triangular affine family is algebraically independent. -/
theorem triangular_algebraicIndependent {K ι : Type*} [Field K] [LinearOrder ι] [Finite ι]
    (θ : ι → K) (hθ : ∀ n, θ n ≠ 0) (q : ι → MvPolynomial ι K)
    (hq : ∀ n, ∀ m ∈ (q n).vars, n < m) :
    AlgebraicIndependent K (fun n => (C (θ n) * X n + q n : MvPolynomial ι K)) := by
  rw [algebraicIndependent_iff_injective_aeval]
  have hs := triangular_surjective θ hθ q hq
  exact ring_injective_of_surjective (aeval (fun n => C (θ n) * X n + q n) :
    MvPolynomial ι K →ₐ[K] MvPolynomial ι K).toRingHom hs

end Triangular

end SkewRestorationBash
