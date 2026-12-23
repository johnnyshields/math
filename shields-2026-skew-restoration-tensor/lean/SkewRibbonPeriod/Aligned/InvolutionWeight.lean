-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Aligned/InvolutionWeight.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Aligned/InvolutionWeight.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Aligned/InvolutionWeight.lean (dependency closure of the cell admission)
import SkewGluing.SchurFunction
import SkewGluing.OlsonHarris.Plan.Kernel.Homogeneity

/-!
# The involution `ω` preserves weight

Supports `prop:full-image` in `shields-2026-skew-ribbon-period.tex` (`app:aligned`), where the
read map of a vertical fine chart is `Φ_η ∘ ω`: the reduced numerator is carried through `ω`, which
must keep it weighted homogeneous and relatively prime to its denominator.

`e_n` is weighted homogeneous of weight `n`, so `ω(h_j) = e_j` keeps the weight of every
monomial; and `ω` is an algebra automorphism, being an involution.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing MvPolynomial

theorem isWeightedHomogeneous_elem (n : ℕ) : IsWeightedHomogeneous degWeight (elem n) n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  rcases n with _ | m
  · rw [elem]; exact isWeightedHomogeneous_one ℚ _
  · rw [elem_succ]
    refine IsWeightedHomogeneous.sum _ _ _ fun k hk => ?_
    have hk' : k < m + 1 := Finset.mem_range.1 hk
    have h1 : IsWeightedHomogeneous degWeight ((-1 : Lambda) ^ (m + k)) 0 := by
      have := ((isWeightedHomogeneous_one ℚ (degWeight : ℕ+ → ℕ)).neg).pow (m + k)
      simpa using this
    have h2 := (h1.mul (ih k hk')).mul (Plan.KernelAux.isWeightedHomogeneous_hPos (m + 1 - k))
    have e : 0 + k + (m + 1 - k) = m + 1 := by omega
    rwa [e] at h2

/-- **`ω` preserves weighted homogeneity.** -/
theorem isWeightedHomogeneous_schurInvolution {f : Lambda} {a : ℕ}
    (hf : IsWeightedHomogeneous degWeight f a) :
    IsWeightedHomogeneous degWeight (schurInvolution f) a := by
  classical
  rw [f.as_sum, map_sum]
  refine IsWeightedHomogeneous.sum _ _ _ fun m hm => ?_
  have hw : Finsupp.weight degWeight m = a := hf (mem_support_iff.1 hm)
  rw [schurInvolution, aeval_monomial, Finsupp.prod]
  have hp : IsWeightedHomogeneous degWeight (∏ i ∈ m.support, elem (i : ℕ) ^ m i)
      (∑ i ∈ m.support, m i * (i : ℕ)) := by
    refine IsWeightedHomogeneous.prod _ _ _ fun i _ => ?_
    have := (isWeightedHomogeneous_elem (i : ℕ)).pow (m i)
    simpa [smul_eq_mul] using this
  have hsum : ∑ i ∈ m.support, m i * (i : ℕ) = a := by
    rw [← hw, Finsupp.weight_apply, Finsupp.sum]
    simp [degWeight, smul_eq_mul]
  rw [hsum] at hp
  have := hp.C_mul (f.coeff m)
  simpa [algebraMap_eq] using this

/-- `ω` as an algebra automorphism. -/
noncomputable def schurInvolutionEquiv : Lambda ≃ₐ[ℚ] Lambda :=
  AlgEquiv.ofAlgHom schurInvolution schurInvolution
    (AlgHom.ext fun f => schurInvolution_involutive f)
    (AlgHom.ext fun f => schurInvolution_involutive f)

@[simp] theorem schurInvolutionEquiv_apply (f : Lambda) :
    schurInvolutionEquiv f = schurInvolution f := rfl

end SkewRibbonPeriod
