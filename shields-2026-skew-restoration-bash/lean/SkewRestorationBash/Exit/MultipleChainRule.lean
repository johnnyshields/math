/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.MultipleProbeGradient
import SkewRestorationBash.Exit.MultipleFamilySpectator

/-!
# The chain rule of a derivation of the residue field along the residue map

A derivation `δ` of the residue field differentiates the residue image of a polynomial through the
partial derivatives of the polynomial and the values of `δ` on the residue images of the letters:
`δ (res f) = Σ_k res (∂_k f) · δ (res X_k)`, the sum over any finite set of letters containing the
variables of `f`.  The chart derivative along an index below the selected top differentiates the
residue image of a polynomial in letters below the top by the plain partial derivative.
-/

open MvPolynomial Finset

namespace SkewRestorationBash

open SkewCornerDescent.Matrix SkewCornerDescent.Matrix.SelectedCoordinate CornerGluing

variable {Y : CornerGluing.Diagram} {hY : CornerGluing.IsConnectedSkew Y}
  (c : SelectedCoordinate Y hY)

/-- **The chain rule of a derivation of the residue field.** -/
theorem residue_chain_rule (δ : Derivation ℚ (OtherField c.top) (OtherField c.top))
    (f : Lambda) : ∀ s : Finset ℕ+, f.vars ⊆ s →
      δ (c.residueMap f) = ∑ k ∈ s, c.residueMap (pderiv k f) * δ (c.residueMap (X k)) := by
  induction f using MvPolynomial.induction_on with
  | C a =>
    intro s _
    have h : c.residueMap (C a) = algebraMap ℚ (OtherField c.top) a :=
      RingHom.congr_fun (RingHom.ext_rat (c.residueMap.comp (C : ℚ →+* Lambda))
        (algebraMap ℚ (OtherField c.top))) a
    rw [h, δ.map_algebraMap]
    simp
  | add p q hp hq =>
    intro s hs
    set s' := s ∪ p.vars ∪ q.vars with hs'
    have hp' := hp s' (fun k hk => by simp [hs', hk])
    have hq' := hq s' (fun k hk => by simp [hs', hk])
    have hsum : ∑ k ∈ s', c.residueMap (pderiv k (p + q)) * δ (c.residueMap (X k)) =
        ∑ k ∈ s, c.residueMap (pderiv k (p + q)) * δ (c.residueMap (X k)) := by
      symm
      apply Finset.sum_subset (by intro k hk; simp [hs', hk])
      intro k _ hk
      have : pderiv k (p + q) = 0 := pderiv_eq_zero_of_notMem_vars (fun h => hk (hs h))
      rw [this, map_zero, zero_mul]
    rw [← hsum, map_add, map_add, hp', hq', ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_add, map_add]; ring
  | mul_X p n hp =>
    intro s hs
    set s' := s ∪ p.vars ∪ {n} with hs'
    have hp' := hp s' (fun k hk => by simp [hs', hk])
    have hsum : ∑ k ∈ s', c.residueMap (pderiv k (p * X n)) * δ (c.residueMap (X k)) =
        ∑ k ∈ s, c.residueMap (pderiv k (p * X n)) * δ (c.residueMap (X k)) := by
      symm
      apply Finset.sum_subset (by intro k hk; simp [hs', hk])
      intro k _ hk
      have : pderiv k (p * X n) = 0 := pderiv_eq_zero_of_notMem_vars (fun h => hk (hs h))
      rw [this, map_zero, zero_mul]
    have hn : n ∈ s' := by simp [hs']
    have e : ∀ k, c.residueMap (pderiv k (p * X n)) =
        c.residueMap (X n) * c.residueMap (pderiv k p) +
          c.residueMap p * (if k = n then 1 else 0) := by
      intro k
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul]
      by_cases hkn : k = n
      · subst hkn
        rw [pderiv_X_self, if_pos rfl]; simp [mul_comm, add_comm]
      · rw [pderiv_X_of_ne (fun h => hkn h.symm), if_neg hkn]; simp [mul_comm]
    have hRHS : ∑ k ∈ s', c.residueMap (pderiv k (p * X n)) * δ (c.residueMap (X k)) =
        c.residueMap (X n) * ∑ k ∈ s', c.residueMap (pderiv k p) * δ (c.residueMap (X k)) +
          c.residueMap p * δ (c.residueMap (X n)) := by
      simp only [e, add_mul, Finset.sum_add_distrib]
      congr 1
      · rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ => by ring
      · simp only [mul_assoc, ← Finset.mul_sum]
        congr 1
        simp [ite_mul, Finset.sum_ite_eq', hn]
    rw [← hsum, hRHS, ← hp', map_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    ring

/-- **A chart derivative along an index at least `p` kills the residue image of a polynomial in
`lowKernel p`.** -/
theorem chartDeriv_kills_lowKernel {p : ℕ} (hp : p ≤ (c.top : ℕ)) (j : ℕ+) (hj : p ≤ (j : ℕ))
    {G : Lambda} (hG : G ∈ lowKernel p) :
    residueChartDeriv c.top j (c.residueMap G) = 0 := by
  rw [c.original_residue_chart_polynomial_chain j G, hG j hj, hG c.top hp]
  simp

/-- **The pivot weight of a spectator is killed by every chart derivative along an index at least
`p`.**  The spectator `δ` fixes the residue image of `F`, takes the value `1` on the letter `d`
and `0` on the letters below the pivot `A` other than `d`; the derivatives `∂_d F` and `∂_A F` lie
in `lowKernel p` and the latter has nonzero residue.  Then its value `π` on the pivot letter
satisfies `res ∂_d F + res ∂_A F · π = 0`, and `π` is killed by the chart derivative. -/
theorem pivot_weight_killed (δ : Derivation ℚ (OtherField c.top) (OtherField c.top))
    {p : ℕ} (hp : p ≤ (c.top : ℕ)) (j : ℕ+) (hj : p ≤ (j : ℕ))
    (F : Lambda) (A d : ℕ+) (hFvars : ∀ k ∈ F.vars, k ≤ A) (hdA : d < A)
    (hδ : δ (c.residueMap F) = 0)
    (hvals : ∀ k : ℕ+, k < A → δ (c.residueMap (X k)) = if k = d then 1 else 0)
    (hd : pderiv d F ∈ lowKernel p) (hAF : pderiv A F ∈ lowKernel p)
    (hne : c.residueMap (pderiv A F) ≠ 0) :
    residueChartDeriv c.top j (δ (c.residueMap (X A))) = 0 := by
  set π := δ (c.residueMap (X A)) with hπ
  have hrel : c.residueMap (pderiv d F) + c.residueMap (pderiv A F) * π = 0 := by
    have hchain := residue_chain_rule c δ F (F.vars ∪ {A, d}) (fun k hk => by simp [hk])
    rw [hδ] at hchain
    have hsplit : ∑ k ∈ F.vars ∪ {A, d}, c.residueMap (pderiv k F) * δ (c.residueMap (X k)) =
        c.residueMap (pderiv d F) + c.residueMap (pderiv A F) * π := by
      rw [← Finset.sum_erase_add _ _ (show A ∈ F.vars ∪ {A, d} by simp)]
      have hd' : d ∈ (F.vars ∪ {A, d}).erase A := by
        simp [ne_of_lt hdA]
      rw [← Finset.sum_erase_add _ _ hd']
      have hzero : ∑ k ∈ ((F.vars ∪ {A, d}).erase A).erase d,
          c.residueMap (pderiv k F) * δ (c.residueMap (X k)) = 0 := by
        refine Finset.sum_eq_zero fun k hk => ?_
        simp only [Finset.mem_erase, Finset.mem_union, Finset.mem_insert,
          Finset.mem_singleton] at hk
        obtain ⟨hkd, hkA, hk⟩ := hk
        have hkltA : k < A := by
          rcases hk with hk | hk | hk
          · exact lt_of_le_of_ne (hFvars k hk) hkA
          · exact absurd hk hkA
          · exact absurd hk hkd
        rw [hvals k hkltA, if_neg hkd, mul_zero]
      rw [hzero, zero_add, hvals d hdA, if_pos rfl, mul_one]
    rw [← hsplit]; exact hchain.symm
  have hD := congrArg (residueChartDeriv c.top j) hrel
  rw [map_add, Derivation.leibniz, smul_eq_mul, smul_eq_mul,
    chartDeriv_kills_lowKernel c hp j hj hd, chartDeriv_kills_lowKernel c hp j hj hAF,
    map_zero] at hD
  simp only [zero_add, mul_zero] at hD
  have : c.residueMap (pderiv A F) * residueChartDeriv c.top j π = 0 := by
    rw [← hD]; ring
  exact (mul_eq_zero.mp this).resolve_left hne

end SkewRestorationBash
