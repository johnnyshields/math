/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.BalancedCapMultiplicity
import SkewRestorationBash.Exit.ValuationSquares

/-!
# The poles of the cap log-gradient

For two cap determinants `K`, `L`, the log-gradient `d_i = ∂_i log(K/L)` in the original rational
field is regular at every selected connected prime whose top raw is not `i`, once the gradients
above `i` vanish.  At a prime with top below `i` the derivative `∂_i π` vanishes; at a prime with top
above `i` the vanishing of the gradient at the top forces equal multiplicities of the prime in `K`
and `L`.

Sorry-free.
-/

open MvPolynomial

namespace SkewRestorationBash

open SkewGluing SkewCornerDescent.Matrix SkewCornerDescent.Matrix.SelectedCoordinate

/-- The logarithmic derivative of a product `π^r P'` splits. -/
theorem logderiv_split {π P' : Lambda} (hπ : π ≠ 0) (hP' : P' ≠ 0) (r : ℕ) (t : ℕ+) :
    originalMap (pderiv t (π ^ r * P')) / originalMap (π ^ r * P') =
      (r : actualField) * (originalMap (pderiv t π) / originalMap π) +
        originalMap (pderiv t P') / originalMap P' := by
  have hπ0 : originalMap π ≠ 0 := (map_ne_zero_iff _ originalMap_injective).2 hπ
  have hP0 : originalMap P' ≠ 0 := (map_ne_zero_iff _ originalMap_injective).2 hP'
  have hder : pderiv t (π ^ r * P') =
      (r : Lambda) * π ^ (r - 1) * pderiv t π * P' + π ^ r * pderiv t P' := by
    rw [pderiv_mul]
    have : pderiv t (π ^ r) = (r : Lambda) * π ^ (r - 1) * pderiv t π := by
      rw [Derivation.leibniz_pow]
      simp only [smul_eq_mul, nsmul_eq_mul]
      ring
    rw [this]
  rw [hder]
  simp only [map_add, map_mul, map_pow, map_natCast]
  rcases Nat.eq_zero_or_pos r with hr | hr
  · subst hr
    simp
  · have hπpow : originalMap π ^ r = originalMap π ^ (r - 1) * originalMap π := by
      rw [← pow_succ, Nat.sub_add_cancel hr]
    rw [hπpow]
    field_simp

/-- The logarithmic gradient of a ratio, in the original rational field. -/
noncomputable def logGradient₀ (P Q : Lambda) (t : ℕ+) : actualField :=
  originalMap (pderiv t P) / originalMap P - originalMap (pderiv t Q) / originalMap Q

section Poles

variable {D : CornerGluing.Diagram} {hD : CornerGluing.IsConnectedSkew D}
  (c : SelectedCoordinate D hD)

/-- A quotient by a polynomial prime to the selected prime is regular. -/
theorem regular_div (f g : Lambda) (hg : ¬ CornerGluing.cellSchur D hD.1 ∣ g) :
    ∃ z : c.RegularRing, c.regularEmbedding z = originalMap f / originalMap g := by
  refine ⟨IsLocalization.mk' c.RegularRing f
    (⟨g, fun hm => hg ((c.mem_selectedIdeal _).mp hm)⟩ : c.selectedIdeal.primeCompl), ?_⟩
  rw [c.regularEmbedding_fraction]

/-- **The cap log-gradient has no pole at a prime whose top is not the differentiated raw.** -/
theorem logGradient_regular {P Q : Lambda} (hP : P ≠ 0) (hQ : Q ≠ 0) (i : ℕ+) (hne : c.top ≠ i)
    (hAbove : ∀ q : ℕ+, i < q → logGradient₀ P Q q = 0) :
    ∃ z : c.RegularRing, c.regularEmbedding z = logGradient₀ P Q i := by
  classical
  set π := CornerGluing.cellSchur D hD.1 with hπdef
  have hirr := CornerGluing.irreducible_cellSchur hD
  have hπ0 : π ≠ 0 := hirr.ne_zero
  have hoπ : originalMap π ≠ 0 := (map_ne_zero_iff _ originalMap_injective).2 hπ0
  obtain ⟨rK, P', hndP, hPe⟩ := WfDvdMonoid.max_power_factor hP hirr
  obtain ⟨rL, Q', hndQ, hQe⟩ := WfDvdMonoid.max_power_factor hQ hirr
  have hP'0 : P' ≠ 0 := fun h => hP (by rw [hPe, h, mul_zero])
  have hQ'0 : Q' ≠ 0 := fun h => hQ (by rw [hQe, h, mul_zero])
  -- the splitting at any raw
  have hsplit : ∀ t : ℕ+, logGradient₀ P Q t =
      ((rK : actualField) - rL) * (originalMap (pderiv t π) / originalMap π) +
        (originalMap (pderiv t P') / originalMap P' -
          originalMap (pderiv t Q') / originalMap Q') := by
    intro t
    unfold logGradient₀
    rw [hPe, hQe, logderiv_split hπ0 hP'0, logderiv_split hπ0 hQ'0]
    ring
  have hbr : ∀ t : ℕ+, ∃ z : c.RegularRing, c.regularEmbedding z =
      originalMap (pderiv t P') / originalMap P' - originalMap (pderiv t Q') / originalMap Q' := by
    intro t
    obtain ⟨z1, h1⟩ := regular_div c (pderiv t P') P' hndP
    obtain ⟨z2, h2⟩ := regular_div c (pderiv t Q') Q' hndQ
    exact ⟨z1 - z2, by rw [map_sub, h1, h2]⟩
  by_cases hA : pderiv i π = 0
  · obtain ⟨z, hz⟩ := hbr i
    refine ⟨z, ?_⟩
    rw [hsplit i, hA, map_zero, zero_div, mul_zero, zero_add, hz]
  by_cases hB : rK = rL
  · obtain ⟨z, hz⟩ := hbr i
    refine ⟨z, ?_⟩
    rw [hsplit i, hB, sub_self, zero_mul, zero_add, hz]
  exfalso
  -- the raw `i` occurs in the prime, so the top exceeds `i`
  have hivars : i ∈ π.vars := by
    by_contra hnot
    exact hA (pderiv_eq_zero_of_notMem_vars hnot)
  have hlt : i < c.top := by
    have hle : i ≤ c.top := by
      have hv : π.vars ⊆ c.coefficient.vars ∪ c.remainder.vars ∪ {c.top} := by
        rw [hπdef, c.prime_eq]
        intro j hj
        have h1 := MvPolynomial.vars_add_subset _ _ hj
        simp only [Finset.mem_union] at h1 ⊢
        rcases h1 with h1 | h1
        · rcases Finset.mem_union.mp (MvPolynomial.vars_mul _ _ h1) with h2 | h2
          · exact Or.inl (Or.inl h2)
          · exact Or.inr (by rw [MvPolynomial.vars_X] at h2; simpa using h2)
        · exact Or.inl (Or.inr h1)
      rcases Finset.mem_union.mp (hv hivars) with h1 | h1
      · rcases Finset.mem_union.mp h1 with h2 | h2
        · exact (mem_supported.mp c.coefficient_lower h2 |> fun h => le_of_lt h)
        · exact (mem_supported.mp c.remainder_lower h2 |> fun h => le_of_lt h)
      · exact le_of_eq (by simpa using h1)
    exact lt_of_le_of_ne hle (Ne.symm hne)
  -- the gradient at the top vanishes
  have h0 := hAbove c.top hlt
  rw [hsplit c.top, selected_prime_pderiv c] at h0
  obtain ⟨z, hz⟩ := hbr c.top
  rw [← hz] at h0
  have hπR : c.regularEmbedding (algebraMap Lambda c.RegularRing π) = originalMap π :=
    c.regularEmbedding_polynomial π
  have hcoefR : c.regularEmbedding (algebraMap Lambda c.RegularRing c.coefficient) =
      originalMap c.coefficient := c.regularEmbedding_polynomial _
  have h1 : c.regularEmbedding
      (((rK : c.RegularRing) - rL) * algebraMap Lambda c.RegularRing c.coefficient +
        z * algebraMap Lambda c.RegularRing π) = 0 := by
    simp only [map_add, map_mul, map_sub, map_natCast, hπR, hcoefR]
    have key : ((rK : actualField) - rL) * originalMap c.coefficient +
        c.regularEmbedding z * originalMap π = 0 := by
      have e : ((rK : actualField) - rL) * originalMap c.coefficient +
          c.regularEmbedding z * originalMap π =
          originalMap π * (((rK : actualField) - rL) *
            (originalMap c.coefficient / originalMap π) + c.regularEmbedding z) := by
        field_simp
      rw [e, h0, mul_zero]
    exact key
  have h2 := c.regularEmbedding_injective (h1.trans (map_zero _).symm)
  have h3 := congrArg c.regularResidue h2
  have hρπ : c.regularResidue (algebraMap Lambda c.RegularRing π) = 0 := by
    rw [c.regularResidue_polynomial]; exact (c.residueMap_eq_zero_iff π).mpr dvd_rfl
  simp only [map_add, map_mul, map_sub, map_natCast, hρπ, mul_zero, add_zero, map_zero,
    c.regularResidue_polynomial] at h3
  have hcoef : c.residueMap c.coefficient ≠ 0 :=
    (c.residueMap_ne_zero_iff _).mpr c.not_dvd_coefficient
  have h4 : ((rK : OtherField c.top) - rL) = 0 := by
    rcases mul_eq_zero.mp h3 with h | h
    · exact h
    · exact absurd h hcoef
  apply hB
  have : (rK : OtherField c.top) = rL := sub_eq_zero.mp h4
  exact_mod_cast this

end Poles

end SkewRestorationBash
