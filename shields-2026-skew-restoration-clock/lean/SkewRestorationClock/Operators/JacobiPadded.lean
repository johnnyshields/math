/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Operators.Projection
import SkewRestorationClock.Operators.Truncated

/-!
# Jacobi's complementary-inverse identity in padded form

For `M Q = Q M = 1`, a padded inverse `L` of `M` on `(C, I)` (the inverse of `M[I, C]`, supported on
`C × I`) has the complementary padded inverse `L₂ = M - M L M` of `Q = M⁻¹` on `(Iᶜ, Cᶜ)` (the inverse
of `Q[Cᶜ, Iᶜ]`, supported on `Iᶜ × Cᶜ`), and `L = Q - Q L₂ Q`.  This is the Schur-complement form of
Jacobi's identity: the complement of the selection `(C, I)` of `M_H` is the selection `(Cᶜ, Iᶜ)`
of `M_{1/H}`.

* `complement_isPaddedInverse`: `IsPaddedInverse Q (M - M * L * M) Iᶜ Cᶜ`.
* `padded_eq_sub_complement`: `L = Q - Q * (M - M * L * M) * Q`.

Sorry-free.
-/

namespace SkewRestorationClock.Operators

open Matrix Finset

variable {K : Type*} [Field K] {n : Type*} [Fintype n] [DecidableEq n]
  {M Q L : Matrix n n K} {C I : Finset n}

theorem padded_eq_sub_complement (hMQ : M * Q = 1) (hQM : Q * M = 1) :
    L = Q - Q * (M - M * L * M) * Q := by
  have : Q * (M - M * L * M) * Q = Q - L := by
    have e1 : Q * (M * L * M) * Q = (Q * M) * L * (M * Q) := by simp only [Matrix.mul_assoc]
    rw [Matrix.mul_sub, Matrix.sub_mul, e1, hQM, hMQ, Matrix.one_mul, Matrix.mul_one,
      Matrix.one_mul]
  rw [this]; abel

theorem complement_isPaddedInverse (hMQ : M * Q = 1) (hQM : Q * M = 1)
    (h : IsPaddedInverse M L C I) :
    IsPaddedInverse Q (M - M * L * M) Iᶜ Cᶜ := by
  have hML : ∀ c l, (M * L) c l = ∑ k ∈ C, M c k * L k l := fun c l => by
    rw [Matrix.mul_apply]
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro k _ hk
    rw [h.row_eq_zero k hk l, mul_zero]
  have hLM : ∀ k i, (L * M) k i = ∑ j ∈ I, L k j * M j i := fun k i => h.mul_apply_left k i
  have hMLM : ∀ c i, (M * L * M) c i = ∑ l ∈ I, (M * L) c l * M l i := fun c i => by
    rw [Matrix.mul_apply]
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro l _ hl
    have : (M * L) c l = 0 := by
      rw [hML]
      exact Finset.sum_eq_zero fun k _ => by rw [h.col_eq_zero k l hl, mul_zero]
    rw [this, zero_mul]
  have hrowz : ∀ c ∈ I, ∀ i, (M - M * L * M) c i = 0 := by
    intro c hcI i
    rw [Matrix.sub_apply, hMLM, sub_eq_zero]
    symm
    rw [Finset.sum_eq_single c]
    · rw [hML, h.right c hcI c hcI]; simp
    · intro l hl hlc
      rw [hML, h.right c hcI l hl, if_neg (Ne.symm hlc), zero_mul]
    · intro hn; exact absurd hcI hn
  have hcolz : ∀ c, ∀ i ∈ C, (M - M * L * M) c i = 0 := by
    intro c i hiC
    rw [Matrix.sub_apply, sub_eq_zero]
    have : (M * L * M) c i = ∑ k ∈ C, M c k * (L * M) k i := by
      rw [Matrix.mul_assoc, Matrix.mul_apply]
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro k _ hk
      have : (L * M) k i = 0 := by
        rw [hLM]
        exact Finset.sum_eq_zero fun j _ => by rw [h.row_eq_zero k hk j, zero_mul]
      rw [this, mul_zero]
    rw [this]
    symm
    rw [Finset.sum_eq_single i]
    · have : (L * M) i i = 1 := by
        rw [hLM]; simpa using h.left i hiC i hiC
      rw [this, mul_one]
    · intro k hk hki
      have : (L * M) k i = 0 := by
        rw [hLM]; simpa [hki] using h.left k hk i hiC
      rw [this, mul_zero]
    · intro hn; exact absurd hiC hn
  refine ⟨fun c hc i => hrowz c (by simpa using hc) i, fun c i hi => hcolz c i (by simpa using hi),
    fun c hc c' hc' => ?_, fun i hi i' hi' => ?_⟩
  · have hc'I : c' ∉ I := by simpa using hc'
    have hq : ((M - M * L * M) * Q) c c' = if c = c' then 1 else 0 := by
      rw [Matrix.sub_mul, Matrix.mul_assoc (M * L) M Q, hMQ, Matrix.mul_one]
      rw [Matrix.sub_apply, Matrix.one_apply, hML]
      have : ∑ k ∈ C, M c k * L k c' = 0 :=
        Finset.sum_eq_zero fun k _ => by rw [h.col_eq_zero k c' hc'I, mul_zero]
      rw [this, sub_zero]
    rw [← hq, Matrix.mul_apply]
    apply Finset.sum_subset (Finset.subset_univ _)
    intro i _ hi
    rw [hcolz c i (by simpa using hi), zero_mul]
  · have hi0 : i ∉ C := by simpa using hi
    have hq : (Q * (M - M * L * M)) i i' = if i = i' then 1 else 0 := by
      rw [Matrix.mul_sub, ← Matrix.mul_assoc Q (M * L) M, ← Matrix.mul_assoc Q M L, hQM,
        Matrix.one_mul, Matrix.sub_apply, Matrix.one_apply, hLM]
      have : ∑ j ∈ I, L i j * M j i' = 0 :=
        Finset.sum_eq_zero fun j _ => by rw [h.row_eq_zero i hi0 j, zero_mul]
      rw [this, sub_zero]
    rw [← hq, Matrix.mul_apply]
    apply Finset.sum_subset (Finset.subset_univ _)
    intro c _ hc
    rw [hrowz c (by simpa using hc) i', mul_zero]


/-- **The complement of a board of `M_H` is a board of `M_{1/H}`.** -/
theorem complement_mulMat {m : ℕ} {H : PowerSeries K} (hH : PowerSeries.constantCoeff H ≠ 0)
    {L : Matrix (Fin (m + 1)) (Fin (m + 1)) K} {C I : Finset (Fin (m + 1))}
    (h : IsPaddedInverse (mulMat m H) L C I) :
    IsPaddedInverse (mulMat m H⁻¹) (mulMat m H - mulMat m H * L * mulMat m H) Iᶜ Cᶜ := by
  have hMQ : mulMat m H * mulMat m H⁻¹ = 1 := by
    rw [← mulMat_mul, PowerSeries.mul_inv_cancel H hH, mulMat_one]
  have hQM : mulMat m H⁻¹ * mulMat m H = 1 := by
    rw [← mulMat_mul, PowerSeries.inv_mul_cancel H hH, mulMat_one]
  exact complement_isPaddedInverse hMQ hQM h

/-- **The converse:** a board of `M_{1/H}` on `(Iᶜ, Cᶜ)` has the board `Q - Q L₂ Q` of `M_H` on
`(C, I)` as its complement. -/
theorem complement_complement {m : ℕ} {H : PowerSeries K} (hH : PowerSeries.constantCoeff H ≠ 0)
    {L₂ : Matrix (Fin (m + 1)) (Fin (m + 1)) K} {C' I' : Finset (Fin (m + 1))}
    (h : IsPaddedInverse (mulMat m H⁻¹) L₂ C' I') :
    IsPaddedInverse (mulMat m H) (mulMat m H⁻¹ - mulMat m H⁻¹ * L₂ * mulMat m H⁻¹) I'ᶜ C'ᶜ := by
  have hMQ : mulMat m H * mulMat m H⁻¹ = 1 := by
    rw [← mulMat_mul, PowerSeries.mul_inv_cancel H hH, mulMat_one]
  have hQM : mulMat m H⁻¹ * mulMat m H = 1 := by
    rw [← mulMat_mul, PowerSeries.inv_mul_cancel H hH, mulMat_one]
  exact complement_isPaddedInverse hQM hMQ h

end SkewRestorationClock.Operators
