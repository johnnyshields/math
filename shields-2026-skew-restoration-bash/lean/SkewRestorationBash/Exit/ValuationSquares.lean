/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.OrdinaryBalancedPrivateResidues

/-!
# A square-sum identity has no pole at a prime where its coefficient is regular

At a selected connected prime `π` with local ring `RR`, residue map `ρ : RR → OtherField`, the
residue field is a rational function field over `ℚ`, hence formally real.  Suppose elements
`x_i` of the original rational field satisfy `∑ x_i² = cc · ∑ x_i` with `cc` regular at `π`.  Then
every `x_i` is regular at `π`.

Proof.  Take the least `m` with all `π^m x_i` regular.  If `m ≥ 1` and the residues of the `π^m x_i`
do not all vanish, the identity gives `∑ ρ(π^m x_i)² = ρ(π)^m ρ(cc) ρ(∑ π^m x_i) = 0`, so every
residue vanishes, a contradiction.

Sorry-free.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewGluing SkewCornerDescent.Matrix SkewCornerDescent.Matrix.SelectedCoordinate

/-- **The residue field of a selected prime is formally real.** -/
theorem otherField_sum_sq_eq_zero {N : ℕ+} {ι : Type*} (s : Finset ι) (a : ι → OtherField N)
    (h : ∑ i ∈ s, a i ^ 2 = 0) : ∀ i ∈ s, a i = 0 := by
  classical
  -- clear denominators
  obtain ⟨b, hint⟩ := IsLocalization.exist_integer_multiples_of_finset
    (nonZeroDivisors (OtherPolynomial N)) (s.image a)
  have hint' : ∀ i ∈ s, ∃ p : OtherPolynomial N, algebraMap _ _ p = (b : OtherPolynomial N) • a i :=
    fun i hi => by
      obtain ⟨p, hp⟩ := hint (a i) (Finset.mem_image_of_mem a hi)
      exact ⟨p, hp⟩
  choose! p hp using hint'
  have hb0 : algebraMap (OtherPolynomial N) (OtherField N) b ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 (nonZeroDivisors.ne_zero b.2)
  have hsum : algebraMap (OtherPolynomial N) (OtherField N) (∑ i ∈ s, p i ^ 2) = 0 := by
    rw [map_sum]
    have : ∑ i ∈ s, algebraMap (OtherPolynomial N) (OtherField N) (p i) ^ 2 =
        algebraMap _ _ (b : OtherPolynomial N) ^ 2 * ∑ i ∈ s, a i ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [hp i hi, Algebra.smul_def]
      ring
    simp only [map_pow]
    rw [this, h, mul_zero]
  have hpoly : ∑ i ∈ s, p i ^ 2 = 0 := (IsFractionRing.injective _ _) (by rw [hsum, map_zero])
  -- polynomial formal reality, by evaluation at rational points
  have hp0 : ∀ i ∈ s, p i = 0 := by
    intro i hi
    apply MvPolynomial.funext
    intro x
    have h1 := congrArg (MvPolynomial.eval x) hpoly
    rw [map_sum, map_zero] at h1
    simp only [map_pow] at h1
    have h2 : ∀ j ∈ s, (MvPolynomial.eval x (p j)) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg _)).mp h1
    rw [map_zero]
    exact pow_eq_zero_iff (two_ne_zero) |>.mp (h2 i hi)
  intro i hi
  have := hp i hi
  rw [hp0 i hi, map_zero] at this
  rcases smul_eq_zero.mp this.symm with h0 | h0
  · exact absurd (by simpa using h0) (nonZeroDivisors.ne_zero b.2)
  · exact h0

section Regular

variable {D : CornerGluing.Diagram} {hD : CornerGluing.IsConnectedSkew D}
  (c : SelectedCoordinate D hD)

/-- Every rational function becomes regular at the selected prime after a power of the prime. -/
theorem exists_pow_mul_regular (x : actualField) :
    ∃ (m : ℕ) (z : c.RegularRing),
      c.regularEmbedding z = originalMap (CornerGluing.cellSchur D hD.1) ^ m * x := by
  classical
  obtain ⟨f, g, hg, rfl⟩ := IsFractionRing.div_surjective (A := Lambda) x
  have hirr := CornerGluing.irreducible_cellSchur hD
  have hg0 : (g : Lambda) ≠ 0 := nonZeroDivisors.ne_zero hg
  obtain ⟨e, g', hnd, hge⟩ := WfDvdMonoid.max_power_factor hg0 hirr
  have hg'0 : g' ≠ 0 := fun h => hg0 (by rw [hge, h, mul_zero])
  refine ⟨e, IsLocalization.mk' c.RegularRing f
    (⟨g', fun hm => hnd ((c.mem_selectedIdeal _).mp hm)⟩ : c.selectedIdeal.primeCompl), ?_⟩
  rw [c.regularEmbedding_fraction]
  have hπ0 : originalMap (CornerGluing.cellSchur D hD.1) ≠ 0 :=
    (map_ne_zero_iff _ originalMap_injective).2 hirr.ne_zero
  have hg'1 : originalMap g' ≠ 0 := (map_ne_zero_iff _ originalMap_injective).2 hg'0
  have hgO : originalMap (g : Lambda) = originalMap (CornerGluing.cellSchur D hD.1) ^ e *
      originalMap g' := by
    rw [hge, map_mul, map_pow]
  have : (algebraMap Lambda actualField) f / (algebraMap Lambda actualField) (g : Lambda) =
      originalMap f / originalMap (g : Lambda) := rfl
  rw [this, hgO]
  field_simp

/-- A regular element with zero residue is divisible by the prime. -/
theorem regular_residue_zero (z : c.RegularRing) (hz : c.regularResidue z = 0) :
    ∃ z' : c.RegularRing,
      z = algebraMap Lambda c.RegularRing (CornerGluing.cellSchur D hD.1) * z' := by
  obtain ⟨⟨f, y⟩, rfl⟩ := IsLocalization.mk'_surjective c.selectedIdeal.primeCompl z
  simp only at hz ⊢
  rw [c.regularResidue_fraction] at hz
  have hf : c.residueMap f = 0 := by
    rcases div_eq_zero_iff.mp hz with h | h
    · exact h
    · exact absurd h (c.regularDenominator_residue_ne_zero y)
  obtain ⟨g, hg⟩ := (c.residueMap_eq_zero_iff f).mp hf
  refine ⟨IsLocalization.mk' c.RegularRing g y, ?_⟩
  rw [hg]
  apply IsLocalization.mk'_eq_iff_eq_mul.mpr
  rw [mul_assoc, IsLocalization.mk'_spec, map_mul]

/-- **No pole at a prime where the coefficient is regular.**  If `∑ x_i² = cc · ∑ x_i` and `cc` is
regular at the selected prime, every `x_i` is regular there. -/
theorem regular_of_square_identity {ι : Type*} (s : Finset ι) (x : ι → actualField)
    (cc : actualField) (hcc : ∃ z, c.regularEmbedding z = cc)
    (hid : ∑ i ∈ s, x i ^ 2 = cc * ∑ i ∈ s, x i) :
    ∀ i ∈ s, ∃ z, c.regularEmbedding z = x i := by
  classical
  set π := CornerGluing.cellSchur D hD.1 with hπdef
  have hπ0 : originalMap π ≠ 0 := (map_ne_zero_iff _ originalMap_injective).2
    (CornerGluing.irreducible_cellSchur hD).ne_zero
  have hembπ : c.regularEmbedding (algebraMap Lambda c.RegularRing π) = originalMap π :=
    c.regularEmbedding_polynomial π
  have hρπ : c.regularResidue (algebraMap Lambda c.RegularRing π) = 0 := by
    rw [c.regularResidue_polynomial]; exact (c.residueMap_eq_zero_iff π).mpr dvd_rfl
  obtain ⟨c', hc'⟩ := hcc
  -- the pole order is bounded
  have hbound : ∃ M : ℕ, ∀ i ∈ s, ∃ z, c.regularEmbedding z = originalMap π ^ M * x i := by
    choose! m z hz using fun i => exists_pow_mul_regular c (x i)
    refine ⟨s.sup m, fun i hi => ?_⟩
    refine ⟨algebraMap Lambda c.RegularRing π ^ (s.sup m - m i) * z i, ?_⟩
    rw [map_mul, map_pow, hembπ, hz i, ← mul_assoc, ← pow_add,
      Nat.sub_add_cancel (Finset.le_sup hi)]
  obtain ⟨M, hM⟩ := hbound
  -- descent
  have hdesc : ∀ m : ℕ, (∀ i ∈ s, ∃ z, c.regularEmbedding z = originalMap π ^ (m + 1) * x i) →
      (∀ i ∈ s, ∃ z, c.regularEmbedding z = originalMap π ^ m * x i) := by
    intro m hm
    choose! z hz using hm
    by_cases hall : ∀ i ∈ s, c.regularResidue (z i) = 0
    · intro i hi
      obtain ⟨z', hz'⟩ := regular_residue_zero c (z i) (hall i hi)
      refine ⟨z', ?_⟩
      have h := hz i hi
      rw [hz', map_mul, hembπ, pow_succ, mul_assoc] at h
      have h2 : originalMap π * c.regularEmbedding z' =
          originalMap π * (originalMap π ^ m * x i) := by rw [h]; ring
      exact mul_left_cancel₀ hπ0 h2
    · exfalso
      push Not at hall
      obtain ⟨i₀, hi₀, hne⟩ := hall
      have hsq : ∑ i ∈ s, z i ^ 2 =
          algebraMap Lambda c.RegularRing π ^ (m + 1) * c' * ∑ i ∈ s, z i := by
        apply c.regularEmbedding_injective
        simp only [map_sum, map_pow, map_mul, hembπ, hc']
        have e1 : ∑ i ∈ s, c.regularEmbedding (z i) ^ 2 =
            (originalMap π ^ (m + 1)) ^ 2 * ∑ i ∈ s, x i ^ 2 := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun i hi => by rw [hz i hi]; ring
        have e2 : ∑ i ∈ s, c.regularEmbedding (z i) = originalMap π ^ (m + 1) * ∑ i ∈ s, x i := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun i hi => hz i hi
        rw [e1, e2, hid]
        ring
      have hres := congrArg c.regularResidue hsq
      simp only [map_sum, map_pow, map_mul, hρπ, zero_pow (Nat.succ_ne_zero m), zero_mul] at hres
      exact hne ((otherField_sum_sq_eq_zero s _ hres) i₀ hi₀)
  have key : ∀ m : ℕ, (∀ i ∈ s, ∃ z, c.regularEmbedding z = originalMap π ^ m * x i) →
      (∀ i ∈ s, ∃ z, c.regularEmbedding z = x i) := by
    intro m
    induction m with
    | zero => intro h i hi; simpa using h i hi
    | succ m ih => intro h; exact ih (hdesc m h)
  exact key M hM

end Regular

end SkewRestorationBash
