-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Poles/EndFilter/Residue.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Poles/EndFilter/Residue.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Poles/EndFilter/Residue.lean (dependency closure of the cell admission)
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic

/-!
# Residues at one independent high variable

Formalizes `shields-2026-skew-ribbon-period.tex`, section "Endpoint poles and outward boundary
defects" (`sec:poles`, `thm:end-filter`, the residue step of its proof, including equal poles) and
appendix "Positive coincident attachment phases" (`app:coincident`, `lem:coincident-reader`: "Every
summand and its denominator omits `h_u`, whereas `φ` is affine with nonzero coefficient in `h_u`.
Thus the residue congruences are whole identities in the lower raw field").

The high variable is the indeterminate `X` of `RatFunc K`, over the lower field `K` of the variables
below it.

* `eq_zero_of_affine_dvd`: a lower element divisible by an affine `a X + b`, `a ≠ 0`, is zero.
* `residue_one_pole`: `s / (X - ω) + ρ = 0` with `s, ω, ρ` lower forces `s = 0`.
* `residue_two_poles`: `s_R / (X - ω_R) + s_L / (X - ω_L) + ρ = 0` forces `s_R + s_L = 0`, and
  `s_R = s_L = 0` when the two factors differ.
* `end_filter_residue` is the residue step of `thm:end-filter`: the endpoint sums `S_R`, `S_L` are
  sums of products `P_u` lying in a subring of `K` with one specialization `ev` making every `P_u`
  positive.  If `-S_R / (X - ω_R) - S_L / (X - ω_L) + ρ = 0`, with the factors different or equal,
  both indexing sets are empty.  `end_filter_residue_one` is the case where only one end has the
  larger span.

Sorry-free.
-/

namespace SkewRibbonPeriod

open Polynomial

variable {K : Type*} [Field K]

/-- A lower element divisible by an affine form `a X + b` with `a ≠ 0` is zero. -/
theorem eq_zero_of_affine_dvd {a b F : K} (ha : a ≠ 0)
    (h : (Polynomial.C a * Polynomial.X + Polynomial.C b) ∣ Polynomial.C F) : F = 0 := by
  by_contra hF
  have hd := Polynomial.natDegree_le_of_dvd h (by simpa using hF)
  have h1 : (Polynomial.C a * Polynomial.X + Polynomial.C b).natDegree = 1 :=
    Polynomial.natDegree_linear ha
  rw [h1, Polynomial.natDegree_C] at hd
  omega

/-- Clearing the two denominators of `s_R / (X - ω_R) + s_L / (X - ω_L) + ρ = 0`. -/
private theorem poly_of_two_poles {sR sL ωR ωL ρ : K}
    (h : RatFunc.C sR / (RatFunc.X - RatFunc.C ωR) + RatFunc.C sL / (RatFunc.X - RatFunc.C ωL) +
      RatFunc.C ρ = 0) :
    Polynomial.C sR * (Polynomial.X - Polynomial.C ωL) +
      Polynomial.C sL * (Polynomial.X - Polynomial.C ωR) +
      Polynomial.C ρ * ((Polynomial.X - Polynomial.C ωR) * (Polynomial.X - Polynomial.C ωL)) =
      0 := by
  have hne : ∀ ω : K, (RatFunc.X - RatFunc.C ω : RatFunc K) ≠ 0 := fun ω => by
    rw [← RatFunc.algebraMap_X, ← RatFunc.algebraMap_C, ← map_sub]
    exact (map_ne_zero_iff _ (RatFunc.algebraMap_injective K)).mpr (Polynomial.X_sub_C_ne_zero ω)
  have hR := hne ωR
  have hL := hne ωL
  apply RatFunc.algebraMap_injective K
  rw [map_zero]
  simp only [map_add, map_mul, map_sub, RatFunc.algebraMap_X, RatFunc.algebraMap_C]
  field_simp at h
  linear_combination h

/-- **Two poles.**  `s_R / (X - ω_R) + s_L / (X - ω_L) + ρ = 0` forces `s_R + s_L = 0`, and both
residues vanish when the factors differ. -/
theorem residue_two_poles {sR sL ωR ωL ρ : K}
    (h : RatFunc.C sR / (RatFunc.X - RatFunc.C ωR) + RatFunc.C sL / (RatFunc.X - RatFunc.C ωL) +
      RatFunc.C ρ = 0) :
    sR + sL = 0 ∧ (ωR ≠ ωL → sR = 0 ∧ sL = 0) := by
  have hp := poly_of_two_poles h
  have e : Polynomial.C sR * (Polynomial.X - Polynomial.C ωL) +
      Polynomial.C sL * (Polynomial.X - Polynomial.C ωR) +
      Polynomial.C ρ * ((Polynomial.X - Polynomial.C ωR) * (Polynomial.X - Polynomial.C ωL)) =
      Polynomial.C ρ * Polynomial.X ^ 2 +
        Polynomial.C (sR + sL - ρ * (ωR + ωL)) * Polynomial.X +
        Polynomial.C (ρ * ωR * ωL - sR * ωL - sL * ωR) := by
    simp only [map_add, map_sub, map_mul]; ring
  rw [e] at hp
  have c2 := congrArg (fun p => Polynomial.coeff p 2) hp
  have c1 := congrArg (fun p => Polynomial.coeff p 1) hp
  have c0 := congrArg (fun p => Polynomial.coeff p 0) hp
  simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
    Polynomial.coeff_X, Polynomial.coeff_C, Polynomial.coeff_zero] at c2 c1 c0
  norm_num at c2 c1 c0
  have hρ : ρ = 0 := c2
  subst hρ
  have hs : sR + sL = 0 := by linear_combination c1
  refine ⟨hs, fun hω => ?_⟩
  have hsL : sL = -sR := by linear_combination hs
  subst hsL
  have : sR * (ωR - ωL) = 0 := by linear_combination c0
  have hR : sR = 0 := (mul_eq_zero.mp this).resolve_right (sub_ne_zero.mpr hω)
  exact ⟨hR, by rw [hR, neg_zero]⟩

/-- **One pole.**  `s / (X - ω) + ρ = 0` forces `s = 0`. -/
theorem residue_one_pole {s ω ρ : K}
    (h : RatFunc.C s / (RatFunc.X - RatFunc.C ω) + RatFunc.C ρ = 0) : s = 0 := by
  have h' : RatFunc.C s / (RatFunc.X - RatFunc.C ω) +
      RatFunc.C (0 : K) / (RatFunc.X - RatFunc.C (ω + 1)) + RatFunc.C ρ = 0 := by
    rw [map_zero, zero_div, add_zero]; exact h
  have := (residue_two_poles h').2 fun e => one_ne_zero (by linear_combination -e : (1 : K) = 0)
  exact this.1

section Filter

variable {ι : Type*} (Rl : Subring K) (ev : Rl →+* ℝ) (P : ι → Rl)

/-- A sum of specialized-positive terms is zero only over the empty set. -/
theorem empty_of_ev_sum {A : Finset ι} (hpos : ∀ u ∈ A, 0 < ev (P u))
    (h : ∑ u ∈ A, P u = 0) : A = ∅ := by
  by_contra hne
  have h1 := congrArg ev h
  rw [map_sum, map_zero] at h1
  have := Finset.sum_pos hpos (Finset.nonempty_iff_ne_empty.mpr hne)
  linarith

/-- **`thm:end-filter`, the residue step, both ends at the larger span.**  Let every endpoint
product `P_u` lie in a subring `Rl` of the lower field with one specialization `ev` making it
positive.  If `-S_R / (X - ω_R) - S_L / (X - ω_L) + ρ = 0`, with `S_R = ∑_{A_R} P_u`,
`S_L = ∑_{A_L} P_u` and `ρ` lower, then `A_R` and `A_L` are empty, whether the two monic factors
differ or coincide. -/
theorem end_filter_residue {AR AL : Finset ι} (hR : ∀ u ∈ AR, 0 < ev (P u))
    (hL : ∀ u ∈ AL, 0 < ev (P u)) {ωR ωL ρ : K}
    (h : -(RatFunc.C ((∑ u ∈ AR, P u : Rl) : K) / (RatFunc.X - RatFunc.C ωR)) -
      RatFunc.C ((∑ u ∈ AL, P u : Rl) : K) / (RatFunc.X - RatFunc.C ωL) + RatFunc.C ρ = 0) :
    AR = ∅ ∧ AL = ∅ := by
  have h' : RatFunc.C (-((∑ u ∈ AR, P u : Rl) : K)) / (RatFunc.X - RatFunc.C ωR) +
      RatFunc.C (-((∑ u ∈ AL, P u : Rl) : K)) / (RatFunc.X - RatFunc.C ωL) + RatFunc.C ρ = 0 := by
    rw [map_neg, map_neg, neg_div, neg_div, ← h]; ring
  obtain ⟨hs, -⟩ := residue_two_poles h'
  -- the sum of the two endpoint sums vanishes in `Rl`
  have hsum : ∑ u ∈ AR, P u + ∑ u ∈ AL, P u = 0 := by
    apply Subtype.ext
    simp only [Subring.coe_add, Subring.coe_zero]
    linear_combination -hs
  have h1 := congrArg ev hsum
  rw [map_add, map_sum, map_sum, map_zero] at h1
  have nR : 0 ≤ ∑ u ∈ AR, ev (P u) := Finset.sum_nonneg fun u hu => (hR u hu).le
  have nL : 0 ≤ ∑ u ∈ AL, ev (P u) := Finset.sum_nonneg fun u hu => (hL u hu).le
  constructor
  · by_contra hne
    have := Finset.sum_pos hR (Finset.nonempty_iff_ne_empty.mpr hne); linarith
  · by_contra hne
    have := Finset.sum_pos hL (Finset.nonempty_iff_ne_empty.mpr hne); linarith

/-- **`thm:end-filter`, the residue step, one end at the larger span.**  If
`-S / (X - ω) + ρ = 0` with `S = ∑_A P_u` and every `P_u` specialized positive, `A` is empty. -/
theorem end_filter_residue_one {A : Finset ι} (hA : ∀ u ∈ A, 0 < ev (P u)) {ω ρ : K}
    (h : -(RatFunc.C ((∑ u ∈ A, P u : Rl) : K) / (RatFunc.X - RatFunc.C ω)) + RatFunc.C ρ = 0) :
    A = ∅ := by
  have h' : RatFunc.C (-((∑ u ∈ A, P u : Rl) : K)) / (RatFunc.X - RatFunc.C ω) +
      RatFunc.C ρ = 0 := by
    rw [map_neg, neg_div]; exact h
  have hs := residue_one_pole h'
  refine empty_of_ev_sum Rl ev P hA (Subtype.ext ?_)
  simpa using hs

end Filter

end SkewRibbonPeriod
