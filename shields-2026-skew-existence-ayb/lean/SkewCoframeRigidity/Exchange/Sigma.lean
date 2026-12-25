/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-coframe-rigidity/lean/SkewCoframeRigidity/Exchange/Sigma.lean (the cited common cut window of the coframe paper)
import SkewCoframeRigidity.Exchange.Setting

/-!
# The set `Σ` and its minimum

Formalizes `shields-2026-skew-coframe-rigidity.tex`, «Periodic refinements of coframe exchange»
(`sec:periodic-exchange`): the terminal coefficient of `U_D` is zero (`M ∉ Y_D`), `Σ = ∅` when
`A = B`, and `q = min Σ < M` whenever `Σ` is nonempty, since a difference only at the terminal
cannot occur between two coframes with terminal zero.  `Σ` may contain `M`.  Sorry-free.
-/

namespace SkewCoframeRigidity.Exchange

open SkewCofactorIndependence SkewCoframeRigidity.Coframe Polynomial
open scoped Polynomial Matrix

variable {n : ℕ} {S : Setting n} {E : Type*} [Field E] [CharZero E]

namespace Point

variable (p : Point S E)

/-- The terminal coefficient of `U_D` vanishes: `M ∉ Y_D`. -/
theorem U_coeff_span {D : BetaDiagram (n + 1)} (hD : S.IsMember D) : (p.U D).coeff S.M = 0 := by
  unfold Point.U
  rw [coframeOf_eq_uniPoly]
  have hM := hD.span_eq
  rw [← hM]
  exact uniPoly_coeff_of_ne _ _ _ (span_pos D) (fun j => (colPos_lt_span D j).ne)

theorem U_coeff_zero {D : BetaDiagram (n + 1)} : (p.U D).coeff 0 = 1 :=
  coeff_coframeOf_zero' p.h D

/-- If `A = B` then `β = 1` and `Σ = ∅` (a paper statement in its own right, no consumer here). -/
theorem sigma_eq_empty_of_eq (h : S.A = S.B) : p.sigma = ∅ := by
  have hβ : p.beta = 1 := by
    unfold Point.beta
    rw [← h]
    exact PowerSeries.mul_inv_cancel _ (p.constantCoeff_ne_zero_U S.A)
  ext j
  simp only [Point.sigma, Finset.mem_filter, Finset.mem_Icc, Finset.notMem_empty, iff_false,
    hβ, PowerSeries.coeff_one]
  rintro ⟨⟨hj, -⟩, hne⟩
  exact hne (ite_eq_right (by omega))

/-- `q = min Σ < M` when `Σ` is nonempty. -/
theorem q_lt_M (hne : p.sigma.Nonempty) : p.q < S.M := by
  have hAm : S.IsMember S.A := Or.inl rfl
  have hBm : S.IsMember S.B := Or.inr rfl
  have hq : p.q = p.sigma.min' hne := by unfold Point.q; rw [dite_eq_left hne]
  have hqmem : p.q ∈ p.sigma := by rw [hq]; exact Finset.min'_mem _ _
  have hqM : p.q ≤ S.M := by
    have := hqmem
    simp only [Point.sigma, Finset.mem_filter, Finset.mem_Icc] at this
    exact this.1.2
  by_contra hcon
  have hqeq : p.q = S.M := by omega
  have hlow : ∀ a, 0 < a → a < S.M → PowerSeries.coeff a p.beta = 0 := by
    intro a ha haM
    by_contra hne'
    have hmem : a ∈ p.sigma := by
      simp only [Point.sigma, Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨ha, haM.le⟩, hne'⟩
    have := Finset.min'_le _ _ hmem
    omega
  have h1 : PowerSeries.coeff S.M (p.beta * (p.U S.A : PowerSeries E)) =
      PowerSeries.coeff S.M (p.U S.B : PowerSeries E) := by rw [p.beta_mul_U]
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Polynomial.coeff_coe, p.U_coeff_span hBm, Finset.sum_range_succ] at h1
  have h2 : ∑ x ∈ Finset.range S.M, PowerSeries.coeff x p.beta *
      (p.U S.A : PowerSeries E).coeff (S.M - x) = 0 := by
    rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr (M_pos S))]
    · simp [Polynomial.coeff_coe, p.U_coeff_span hAm]
    · intro a ha hne0
      rw [hlow a (Nat.pos_of_ne_zero hne0) (Finset.mem_range.mp ha), zero_mul]
  rw [h2, Nat.sub_self, Polynomial.coeff_coe, p.U_coeff_zero, mul_one, zero_add] at h1
  have h3 : PowerSeries.coeff S.M p.beta ≠ 0 := by
    have := hqmem
    rw [hqeq] at this
    simp only [Point.sigma, Finset.mem_filter] at this
    exact this.2
  exact h3 h1

end Point

end SkewCoframeRigidity.Exchange
