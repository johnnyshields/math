/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johnny Shields
-/
import NewtonBoundary.MLPowerSum
import NewtonBoundary.TaylorGap

/-!
# The zero count against the enumeration

`zeroCount_Phi_eq` counts the zeros of `Φ_m` in a disc with multiplicity; `thm:ML-spectrum`
enumerates them as an increasing sequence `w`.  This module identifies the two, which is what
turns a count into a statement about `w_j`.

Three inputs of `MLSpectrumData` do the work: `exhaust`, that the `w j` are all the zeros;
`simple`, that each is a simple zero, so its multiplicity is `1`; and `mono`.  A fourth fact is
derived rather than assumed — the zeros escape every bounded set, because `eq:Phi-sums` makes
`Σw_j^{-1}` converge, so the reciprocals tend to zero.  That is what makes `{j : w_j < R}` a
finite initial segment.

## Main results

* `MLSpectrumData.summable_inv_w`, `tendsto_w_atTop` — the zeros escape to infinity.
* `MLSpectrumData.exists_split` — the zeros below `R` are exactly `w_0, …, w_{N-1}`.
* `MLSpectrumData.analyticOrderNatAt_eq_one` — each zero is counted once.
* `MLSpectrumData.zeroCount_eq_of_split`, `lt_of_zeroCount`, `zeroCount_le` — the count is that
  `N`, so a count of `k` places `w_{k-1}` below the radius and `w_k` above it.
-/

open Filter Topology Metric

namespace NewtonBoundary

namespace MLSpectrumData

variable {m : ℕ}

/-- **The reciprocal zeros are summable.**  Their partial sums are the `recEsymm _ 1`, which
increase to `e_1`. -/
theorem summable_inv_w (D : MLSpectrumData m) : Summable fun i => (D.w i)⁻¹ := by
  refine summable_of_sum_range_le (c := D.esymm 1) (fun i => (inv_pos.mpr (D.pos i)).le) ?_
  intro N
  rw [← recEsymm_one]
  exact D.recEsymm_le_esymm 1 N

/-- **The zeros escape every bounded set.** -/
theorem tendsto_w_atTop (D : MLSpectrumData m) : Tendsto D.w atTop atTop := by
  refine tendsto_atTop.mpr fun b => ?_
  have hcpos : (0 : ℝ) < max b 1 := lt_of_lt_of_le one_pos (le_max_right b 1)
  have h0 : Tendsto (fun i => (D.w i)⁻¹) atTop (𝓝 0) := D.summable_inv_w.tendsto_atTop_zero
  have hev := h0.eventually (gt_mem_nhds (show (0 : ℝ) < (max b 1)⁻¹ from inv_pos.mpr hcpos))
  filter_upwards [hev] with i hi
  have hwi : 0 < D.w i := D.pos i
  rw [inv_lt_inv₀ hwi hcpos] at hi
  exact le_trans (le_max_left b 1) hi.le

/-- **The zeros below a bound form an initial segment.** -/
theorem exists_split (D : MLSpectrumData m) (R : ℝ) :
    ∃ N, (∀ j, j < N → D.w j < R) ∧ (∀ j, N ≤ j → R ≤ D.w j) := by
  obtain ⟨M, hM⟩ := eventually_atTop.mp (tendsto_atTop.mp D.tendsto_w_atTop R)
  have hex : ∃ j, R ≤ D.w j := ⟨M, hM M le_rfl⟩
  classical
  refine ⟨Nat.find hex, fun j hj => ?_, fun j hj => ?_⟩
  · exact lt_of_not_ge (Nat.find_min hex hj)
  · exact le_trans (Nat.find_spec hex) (D.mono.monotone hj)

/-- **Each zero is counted once.**  `simple` says the derivative does not vanish there. -/
theorem analyticOrderNatAt_eq_one (D : MLSpectrumData m) (j : ℕ) :
    analyticOrderNatAt (Phi m) ((D.w j : ℝ) : ℂ) = 1 := by
  obtain ⟨d, hd, hdne⟩ := D.simple j
  have hanal : AnalyticAt ℂ (Phi m) ((D.w j : ℝ) : ℂ) :=
    (differentiable_Phi D.one_le).analyticAt _
  have hderiv : deriv (Phi m) ((D.w j : ℝ) : ℂ) = d := hd.deriv
  have h1 : analyticOrderAt (Phi m) ((D.w j : ℝ) : ℂ) = 1 :=
    hanal.analyticOrderAt_eq_one_of_zero_deriv_ne_zero (D.Phi_eq_zero j)
      (by rw [hderiv]; exact hdne)
  rw [analyticOrderNatAt, h1]
  rfl

/-- **The count is the number of zeros below the radius.** -/
theorem zeroCount_eq_of_split (D : MLSpectrumData m) {R : ℝ} {N : ℕ}
    (hlt : ∀ j, j < N → D.w j < R) (hge : ∀ j, N ≤ j → R ≤ D.w j) :
    Shields.zeroCount (Phi m) 0 R = N := by
  classical
  set S : Finset ℂ := (Finset.range N).image (fun j => ((D.w j : ℝ) : ℂ)) with hS
  have hnormw : ∀ j, ‖((D.w j : ℝ) : ℂ)‖ = D.w j := fun j => by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (D.pos j)]
  have hSball : (S : Set ℂ) ⊆ ball 0 R := by
    intro u hu
    obtain ⟨j, hj, rfl⟩ : ∃ j, j < N ∧ ((D.w j : ℝ) : ℂ) = u := by simpa [hS] using hu
    rw [mem_ball, dist_zero_right, hnormw]
    exact hlt j hj
  have hsupp : ball (0 : ℂ) R ∩ Function.support (fun u => analyticOrderNatAt (Phi m) u)
      ⊆ (S : Set ℂ) := by
    rintro u ⟨hu, hne⟩
    have hzero : Phi m u = 0 := apply_eq_zero_of_analyticOrderNatAt_ne_zero hne
    obtain ⟨j, rfl⟩ := D.exhaust u hzero
    have hlt' : D.w j < R := by
      rw [mem_ball, dist_zero_right, hnormw] at hu; exact hu
    have hjN : j < N := by
      by_contra hcon
      exact absurd (hge j (by omega)) (not_le.mpr hlt')
    exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr hjN, rfl⟩)
  have hcard : S.card = N := by
    rw [hS, Finset.card_image_of_injective _ ?_, Finset.card_range]
    intro a b hab
    exact D.mono.injective (Complex.ofReal_injective hab)
  calc Shields.zeroCount (Phi m) 0 R
      = ∑ᶠ u ∈ ball (0 : ℂ) R, analyticOrderNatAt (Phi m) u := rfl
    _ = ∑ u ∈ S, analyticOrderNatAt (Phi m) u := finsum_mem_eq_sum_of_subset _ hsupp hSball
    _ = ∑ _u ∈ S, 1 := by
        refine Finset.sum_congr rfl fun u hu => ?_
        obtain ⟨j, _, rfl⟩ : ∃ j, j < N ∧ ((D.w j : ℝ) : ℂ) = u := by simpa [hS] using hu
        exact D.analyticOrderNatAt_eq_one j
    _ = N := by rw [Finset.sum_const, hcard, smul_eq_mul, mul_one]

/-- A count of `k` places the `(k-1)`-st zero inside the disc. -/
theorem lt_of_zeroCount (D : MLSpectrumData m) {R : ℝ} {k j : ℕ}
    (hcount : Shields.zeroCount (Phi m) 0 R = k) (hj : j < k) : D.w j < R := by
  obtain ⟨N, hlt, hge⟩ := D.exists_split R
  rw [D.zeroCount_eq_of_split hlt hge] at hcount
  exact hlt j (by omega)

/-- And places the `k`-th zero outside it. -/
theorem zeroCount_le (D : MLSpectrumData m) {R : ℝ} {k j : ℕ}
    (hcount : Shields.zeroCount (Phi m) 0 R = k) (hj : k ≤ j) : R ≤ D.w j := by
  obtain ⟨N, hlt, hge⟩ := D.exists_split R
  rw [D.zeroCount_eq_of_split hlt hge] at hcount
  exact hge j (by omega)

end MLSpectrumData

end NewtonBoundary
