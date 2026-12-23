-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Aligned/RibbonImage/Spec.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Aligned/RibbonImage/Spec.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Aligned/RibbonImage/Spec.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.CellCut.Saturation.Transport.Ribbon
import SkewRibbonPeriod.CellCut.Saturation.Transport.LiveVertices

/-!
# The coarse specialization of a ribbon polynomial

Supports `lem:ribbon-image` in `shields-2026-skew-ribbon-period.tex`, "Aligned reconstruction
before minimality" (`app:aligned`).

`coarseSpec q` sets every raw generator whose index is not a multiple of `q` to zero and renames
`h_{jq}` to `h_j`.  On the ribbon coarsening polynomial it keeps exactly the coarsenings whose
blocks are all multiples of `q`: `coarseSpec q (ribQ C N)` is zero unless `q ∣ N`, and then is the
ribbon polynomial of the divided cuts.  `scaleTwist ε` multiplies `h_j` by `ε^j`.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewJacobiNegative MvPolynomial Finset

/-- The coarse specialization: `h_k ↦ h_{k/q}` if `q ∣ k`, and `h_k ↦ 0` otherwise. -/
noncomputable def coarseSpec (q : ℕ) : CompleteRing →ₐ[ℚ] CompleteRing :=
  aeval fun k : ℕ+ => if q ∣ (k : ℕ) then complete (((k : ℕ) / q : ℕ) : ℤ) else 0

/-- The twist `h_j ↦ ε^j h_j`. -/
noncomputable def scaleTwist (ε : ℚ) : CompleteRing →ₐ[ℚ] CompleteRing :=
  aeval fun k : ℕ+ => C (ε ^ (k : ℕ)) * X k

theorem coarseSpec_complete {q : ℕ} (_hq : 0 < q) (m : ℕ) :
    coarseSpec q (complete (m : ℤ)) = if q ∣ m then complete ((m / q : ℕ) : ℤ) else 0 := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  · let k : ℕ+ := ⟨m, hm⟩
    have e : complete (m : ℤ) = X k := complete_nat k
    rw [e, coarseSpec, aeval_X]
    rfl

/-- The coarse specialization of a ribbon coarsening polynomial. -/
theorem coarseSpec_ribQ {q : ℕ} (hq : 0 < q) (C : Finset ℕ) :
    ∀ N : ℕ, coarseSpec q (ribQ C N) =
      if q ∣ N then ribQ ((C.filter (q ∣ ·)).image (· / q)) (N / q) else 0 := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [ribQ_zero]
  · rw [ribQ_succ C hN, map_sub, map_sum, coarseSpec_complete hq]
    have hterm : ∀ j ∈ (Ioo 0 N).filter (· ∈ C),
        coarseSpec q (complete ((N : ℤ) - j) * ribQ C j) =
          if q ∣ j ∧ q ∣ N - j then complete (((N - j) / q : ℕ) : ℤ) *
            ribQ ((C.filter (q ∣ ·)).image (· / q)) (j / q) else 0 := by
      intro j hj
      have hj' := Finset.mem_Ioo.mp (Finset.mem_filter.mp hj).1
      have hc : (N : ℤ) - j = ((N - j : ℕ) : ℤ) := by omega
      rw [map_mul, hc, coarseSpec_complete hq, ih j hj'.2]
      by_cases h1 : q ∣ N - j <;> by_cases h2 : q ∣ j <;> simp [h1, h2]
    rw [Finset.sum_congr rfl hterm]
    by_cases hqN : q ∣ N
    · simp only [hqN, ite_true]
      obtain ⟨N', rfl⟩ := hqN
      have hN' : 1 ≤ N' := by
        rcases Nat.eq_zero_or_pos N' with rfl | h
        · omega
        · exact h
      rw [Nat.mul_div_cancel_left _ hq, ribQ_succ _ hN']
      congr 1
      rw [← Finset.sum_filter]
      have hset : ((Ioo 0 (q * N')).filter (· ∈ C)).filter (fun j => q ∣ j ∧ q ∣ q * N' - j) =
          ((Ioo 0 N').filter (· ∈ (C.filter (q ∣ ·)).image (· / q))).image (q * ·) := by
        ext j
        constructor
        · intro hj
          obtain ⟨hj1, hqj, -⟩ := Finset.mem_filter.mp hj
          obtain ⟨hj2, hjC⟩ := Finset.mem_filter.mp hj1
          obtain ⟨h1, h2⟩ := Finset.mem_Ioo.mp hj2
          obtain ⟨k, rfl⟩ := hqj
          have hk0 : 0 < k := by
            rcases Nat.eq_zero_or_pos k with rfl | h
            · simp at h1
            · exact h
          have hkN : k < N' := (Nat.mul_lt_mul_left hq).mp h2
          exact Finset.mem_image.mpr ⟨k, Finset.mem_filter.mpr
            ⟨Finset.mem_Ioo.mpr ⟨hk0, hkN⟩, Finset.mem_image.mpr ⟨q * k,
              Finset.mem_filter.mpr ⟨hjC, ⟨k, rfl⟩⟩, Nat.mul_div_cancel_left _ hq⟩⟩, rfl⟩
        · intro hj
          obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hj
          obtain ⟨hk1, hk2⟩ := Finset.mem_filter.mp hk
          obtain ⟨hk3, hk4⟩ := Finset.mem_Ioo.mp hk1
          obtain ⟨c, hc, hck⟩ := Finset.mem_image.mp hk2
          obtain ⟨hcC, hcq⟩ := Finset.mem_filter.mp hc
          have hcc : c = q * k := by rw [← hck]; exact (Nat.mul_div_cancel' hcq).symm
          subst hcc
          refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
            ⟨Finset.mem_Ioo.mpr ⟨Nat.mul_pos hq hk3, (Nat.mul_lt_mul_left hq).mpr hk4⟩, hcC⟩,
            ⟨k, rfl⟩, ?_⟩
          rw [← Nat.mul_sub]
          exact ⟨N' - k, rfl⟩
      rw [hset, Finset.sum_image (fun a _ b _ h => Nat.eq_of_mul_eq_mul_left hq h)]
      refine Finset.sum_congr rfl fun j' hj' => ?_
      have hj'N := (Finset.mem_Ioo.mp (Finset.mem_filter.mp hj').1).2
      have hc : ((N' - j' : ℕ) : ℤ) = (N' : ℤ) - j' := by omega
      rw [Nat.mul_div_cancel_left _ hq, ← Nat.mul_sub, Nat.mul_div_cancel_left _ hq, hc]
    · simp only [hqN, ite_false]
      rw [zero_sub, neg_eq_zero]
      refine Finset.sum_eq_zero fun j hj => ?_
      have hj' := Finset.mem_Ioo.mp (Finset.mem_filter.mp hj).1
      have hn : ¬ (q ∣ j ∧ q ∣ N - j) := by
        rintro ⟨h1, h2⟩
        exact hqN (by
          have := Nat.dvd_add h1 h2
          rwa [Nat.add_sub_cancel' hj'.2.le] at this)
      simp only [hn, ite_false]

theorem scaleTwist_complete (ε : ℚ) (m : ℕ) :
    scaleTwist ε (complete (m : ℤ)) = C (ε ^ m) * complete (m : ℤ) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  · let k : ℕ+ := ⟨m, hm⟩
    have e : complete (m : ℤ) = X k := complete_nat k
    rw [e, scaleTwist, aeval_X]
    rfl

theorem scaleTwist_ribQ (ε : ℚ) (C' : Finset ℕ) :
    ∀ N : ℕ, scaleTwist ε (ribQ C' N) = C (ε ^ N) * ribQ C' N := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [ribQ_zero]
  · rw [ribQ_succ C' hN, map_sub, map_sum, scaleTwist_complete, mul_sub, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj' := Finset.mem_Ioo.mp (Finset.mem_filter.mp hj).1
    have hc : (N : ℤ) - j = ((N - j : ℕ) : ℤ) := by omega
    rw [map_mul, hc, scaleTwist_complete, ih j hj'.2]
    have : ε ^ N = ε ^ (N - j) * ε ^ j := by rw [← pow_add]; congr 1; omega
    rw [this, C_mul]
    ring

theorem scaleTwist_inv {ε : ℚ} (hε : ε ≠ 0) :
    (scaleTwist ε⁻¹).comp (scaleTwist ε) = AlgHom.id ℚ CompleteRing := by
  apply MvPolynomial.algHom_ext
  intro k
  simp only [AlgHom.comp_apply, scaleTwist, aeval_X, map_mul, aeval_C, AlgHom.id_apply,
    MvPolynomial.algebraMap_eq]
  rw [← mul_assoc, ← C_mul]
  have h : ε ^ (k : ℕ) * ε⁻¹ ^ (k : ℕ) = 1 := by
    rw [← mul_pow, mul_inv_cancel₀ hε, one_pow]
  rw [h, C_1, one_mul]

theorem scaleTwist_injective {ε : ℚ} (hε : ε ≠ 0) : Function.Injective (scaleTwist ε) := by
  intro a b h
  have := congrArg (scaleTwist ε⁻¹) h
  have e := fun x => congrArg (fun f => f x) (scaleTwist_inv hε)
  simpa using (e a).symm.trans (this.trans (e b))

/-- **The algebraic core of `lem:ribbon-image`.**  Let `Φ` be an algebra map whose coarse
specialization is the twist, `coarseSpec q (Φ h_j) = ε^j h_j`.  If `Φ P` is `s` times the ribbon
polynomial of area `N` and cuts `C`, then `q ∣ N` and `P` is `s ε^{-N/q}` times the ribbon
polynomial of the divided cuts, that is the cuts of `C` that are multiples of `q`, divided by
`q`. -/
theorem ribbon_image_core {q : ℕ} (hq : 0 < q) {ε : ℚ} (hε : ε ≠ 0)
    (Φ : CompleteRing →ₐ[ℚ] CompleteRing)
    (hΦ : ∀ j : ℕ+, coarseSpec q (Φ (X j)) = scaleTwist ε (X j))
    (C' : Finset ℕ) {N : ℕ} (hN : 1 ≤ N) {s : ℚ} (hs : s ≠ 0) {P : CompleteRing}
    (hP : Φ P = C s * ribQ C' N) :
    q ∣ N ∧ P = C (s * (ε⁻¹) ^ (N / q)) *
      ribQ ((C'.filter (q ∣ ·)).image (· / q)) (N / q) := by
  have hcomp : (coarseSpec q).comp Φ = scaleTwist ε := by
    apply MvPolynomial.algHom_ext
    intro j
    exact hΦ j
  have hCa : ∀ (f : CompleteRing →ₐ[ℚ] CompleteRing) (a : ℚ), f (C a) = C a := fun f a => by
    rw [← MvPolynomial.algebraMap_eq, f.commutes]
  have h1 : scaleTwist ε P = C s * coarseSpec q (ribQ C' N) := by
    have := congrArg (coarseSpec q) hP
    rw [map_mul, hCa] at this
    rw [← this, ← hcomp]
    rfl
  have hqN : q ∣ N := by
    by_contra hn
    rw [coarseSpec_ribQ hq] at h1
    simp only [hn, ite_false, mul_zero] at h1
    have hP0 : P = 0 := scaleTwist_injective hε (by rw [h1, map_zero])
    rw [hP0, map_zero] at hP
    have hr : ribQ C' N = 0 := by
      rcases mul_eq_zero.mp hP.symm with h | h
      · exact absurd (C_eq_zero.mp h) hs
      · exact h
    have := coeff_ribQ_top C' hN
    rw [hr] at this
    simp at this
  refine ⟨hqN, ?_⟩
  rw [coarseSpec_ribQ hq] at h1
  simp only [hqN, ite_true] at h1
  have hP' : P = scaleTwist ε⁻¹ (scaleTwist ε P) := by
    have := congrArg (fun f => f P) (scaleTwist_inv hε)
    simpa using this.symm
  rw [hP', h1, map_mul, hCa, scaleTwist_ribQ, ← mul_assoc, ← C_mul]

end SkewRibbonPeriod
