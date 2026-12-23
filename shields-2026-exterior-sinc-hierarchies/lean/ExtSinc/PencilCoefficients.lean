/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
-/
import ExtSinc.TaylorCoeff
import ExtSinc.ClusterWiring
import ExtSinc.Staircase
import ExtSinc.PencilRecurrence

/-!
# The staircase minor is the contour determinant

`ClusterResidue` and `ClusterWiring` prove §6 `thm:exterior-cluster` (iii) of
`../shields-2026-exterior-sinc-hierarchies.tex` for `det[B_{n-i+j}]` where `B` is *any* sequence
given by the contour integral `(2πi)^{-1}∮(1 - p\,h(t))^{-1}t^{-m-1}dt`.  The paper's
`D_{n,k}(p)` is `det[B_{n-i+j}(p)]` for the coefficients of the **formal** series
`F_p = (1 - p\,h)^{-1}`, with `B_m = 0` for `m < 0`.  This module shows they are the same
determinant.

Everything reduces to one identity per index, `pencilCoeff_eq_circleIntegral`, and that in turn
to `TaylorCoeff`: the contour integral is the Taylor coefficient by Cauchy's formula, and the
Taylor coefficient is the formal one because both solve the same triangular system.  The
negative-index convention is Cauchy's theorem.

With that, `det_staircase_cluster_pencil` states `thm:exterior-cluster` (iii) on `D_{n,k}(p)`
itself, over hypotheses that are all about the symbol and the geometry of its level set: `h`
entire with the paper's coefficients, `p ≠ 0`, a zero count for `h - 1/p` on the disk of radius
`R`, no solution in the disk of radius `ρ`, and distinct solutions.  Nothing abstract is left in
the statement.

## Main results

* `pencilCoeff_eq_taylorCoeff` — the formal coefficient is the analytic reciprocal's.
* `pencilCoeff_eq_circleIntegral` — and so is the contour coefficient, negative indices included.
* `staircaseMinor_eq_det_pencilCoeff` — `D_{n,k}(p)` is the contour determinant.
* `det_staircase_cluster_pencil` — **`thm:exterior-cluster` (iii) on `D_{n,k}(p)`**.
* `exists_cluster_of_level_set`, `exists_det_staircase_cluster_of_level_set` — and the whole
  thing from the level set alone: no solution on the outer circle, none in the inner disk,
  every solution simple.
* `exists_cluster_pencil_hypotheses` — the hypotheses are inhabited.

Sorry-free.
-/

open scoped Real
open Complex Filter Metric Set Topology

namespace ExtSinc

variable {d : ℕ → ℂ} {p : ℂ} {H : ℂ → ℂ}

/-! ### The analytic reciprocal of the pencil denominator -/

/-- The analytic pencil denominator `1 - p·h(t)`. -/
noncomputable def pencilDen (p : ℂ) (H : ℂ → ℂ) : ℂ → ℂ := fun t => 1 - p * H t

/-- The analytic pencil resolvent `(1 - p·h(t))^{-1}`, whose contour coefficients are the entries
of the staircase matrix. -/
noncomputable def pencilRes (p : ℂ) (H : ℂ → ℂ) : ℂ → ℂ := fun t => (1 - p * H t)⁻¹

/-- The symbol's constant term vanishes, which is `h(0) = 0`. -/
theorem symbol_apply_zero (hHcoeff : ∀ j, taylorCoeff H j = PowerSeries.coeff j (hSeries d)) :
    H 0 = 0 := by
  have h0 := hHcoeff 0
  rw [taylorCoeff_zero] at h0
  rw [h0]
  simp

theorem pencilDen_zero (hHcoeff : ∀ j, taylorCoeff H j = PowerSeries.coeff j (hSeries d)) :
    pencilDen p H 0 = 1 := by
  change 1 - p * H 0 = 1
  rw [symbol_apply_zero hHcoeff, mul_zero, sub_zero]

theorem taylorCoeff_pencilDen (hHcoeff : ∀ j, taylorCoeff H j = PowerSeries.coeff j (hSeries d))
    (j : ℕ) : taylorCoeff (pencilDen p H) j = PowerSeries.coeff j (pencilDenom p d) := by
  have hunfold : taylorCoeff (pencilDen p H) j = taylorCoeff (fun z => 1 - p * H z) j := rfl
  rw [hunfold, taylorCoeff_one_sub_const_mul, pencilDenom, map_sub, PowerSeries.coeff_C_mul,
    hHcoeff j]
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · rw [ite_eq_left rfl, symbol_apply_zero hHcoeff, mul_zero, sub_zero]
    simp
  · rw [ite_eq_right hj.ne', PowerSeries.coeff_one, ite_eq_right hj.ne', zero_sub]

/-! ### The coefficient identity -/

/-- **The formal coefficient is the analytic reciprocal's Taylor coefficient.**  Both solve the
triangular system cut out by `F·(1 - p·h) = 1`. -/
theorem pencilCoeff_eq_taylorCoeff (hH : AnalyticAt ℂ H 0)
    (hHcoeff : ∀ j, taylorCoeff H j = PowerSeries.coeff j (hSeries d)) (m : ℕ) :
    taylorCoeff (pencilRes p H) m = PowerSeries.coeff m (pencilInv p d) := by
  have hD : AnalyticAt ℂ (pencilDen p H) 0 :=
    (analyticAt_const).sub (analyticAt_const.mul hH)
  have hD0 : pencilDen p H 0 ≠ 0 := by rw [pencilDen_zero hHcoeff]; exact one_ne_zero
  have hF : AnalyticAt ℂ (pencilRes p H) 0 := by
    have : pencilRes p H = fun t => (pencilDen p H t)⁻¹ := rfl
    rw [this]
    exact hD.inv hD0
  have hnhds : ∀ᶠ z in 𝓝 (0 : ℂ), pencilDen p H z ≠ 0 :=
    hD.continuousAt.eventually_ne hD0
  have heq : (fun z => pencilRes p H z * pencilDen p H z) =ᶠ[𝓝 0] fun _ => (1 : ℂ) := by
    filter_upwards [hnhds] with z hz
    exact inv_mul_cancel₀ hz
  refine taylorCoeff_eq_coeff_of_mul_eq_one hF hD heq (taylorCoeff_pencilDen hHcoeff) ?_ ?_ m
  · rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, constantCoeff_pencilDenom]
  · rw [mul_comm]; exact pencilDenom_mul_pencilInv p d

/-! ### The contour coefficient sequence -/

/-- The paper's `B_m(p)`: the formal coefficient at a nonnegative index, zero below. -/
noncomputable def pencilCoeff (p : ℂ) (d : ℕ → ℂ) (m : ℤ) : ℂ :=
  if m < 0 then 0 else PowerSeries.coeff m.toNat (pencilInv p d)

/-- **`B_m(p)` is the contour coefficient of the analytic resolvent**, at every integer index —
the negative ones by Cauchy's theorem, which is what makes the paper's `B_m = 0` convention a
theorem rather than a stipulation. -/
theorem pencilCoeff_eq_circleIntegral {ρ : ℝ} (hρ : 0 < ρ) (hH : Differentiable ℂ H)
    (hHcoeff : ∀ j, taylorCoeff H j = PowerSeries.coeff j (hSeries d))
    (hne : ∀ t ∈ Metric.closedBall (0 : ℂ) ρ, 1 - p * H t ≠ 0) (m : ℤ) :
    pencilCoeff p d m = (2 * Real.pi * I)⁻¹ * ∮ z in C(0, ρ), pencilRes p H z * z ^ (-m - 1) := by
  have hres : DifferentiableOn ℂ (pencilRes p H) (Metric.closedBall 0 ρ) := fun t ht =>
    (((differentiableAt_const _).sub ((differentiableAt_const _).mul (hH t))).inv
      (hne t ht)).differentiableWithinAt
  rw [pencilCoeff]
  by_cases hm : m < 0
  · rw [ite_eq_left hm, circleIntegral_mul_zpow_eq_zero_of_neg hρ hres hm, mul_zero]
  · rw [ite_eq_right hm]
    have hmt : ((m.toNat : ℕ) : ℤ) = m := Int.toNat_of_nonneg (by omega)
    rw [show (-m - 1) = (-(m.toNat : ℤ) - 1) by rw [hmt],
      taylorCoeff_eq_circleIntegral hρ hres m.toNat,
      pencilCoeff_eq_taylorCoeff (hH.analyticAt 0) hHcoeff]

/-! ### The staircase minor as the contour determinant -/

/-- The staircase entry is `B_{n-i+j}` read at an integer index — the paper's `B_m = 0` for
`m < 0` being exactly `pencilCoeff`'s `if`. -/
theorem staircaseEntry_eq_pencilCoeff (p : ℂ) (d : ℕ → ℂ) (n i j : ℕ) :
    staircaseEntry p d n i j = pencilCoeff p d ((n : ℤ) - (i : ℤ) + (j : ℤ)) := by
  rw [staircaseEntry, pencilCoeff]
  by_cases h : n + j < i
  · rw [ite_eq_left h, ite_eq_left (by omega)]
  · have h' : i ≤ n + j := Nat.not_lt.mp h
    have hidx : ((n : ℤ) - (i : ℤ) + (j : ℤ)).toNat = n + j - i := by
      have hcast : ((n + j - i : ℕ) : ℤ) = (n : ℤ) - (i : ℤ) + (j : ℤ) := by
        push_cast [Nat.cast_sub h']
        ring
      rw [← hcast, Int.toNat_natCast]
    rw [ite_eq_right h, ite_eq_right (by omega), hidx]

/-- **`D_{n,k}(p)` is the determinant of the contour coefficients.**  This is the identification
`ClusterResidue` was stated up to. -/
theorem staircaseMinor_eq_det_pencilCoeff (p : ℂ) (d : ℕ → ℂ) (k n : ℕ) :
    staircaseMinor p d k n
      = (Matrix.of fun i j : Fin k =>
          pencilCoeff p d ((n : ℤ) - ((i : ℕ) : ℤ) + ((j : ℕ) : ℤ))).det := by
  rw [staircaseMinor]
  congr 1
  ext i j
  exact staircaseEntry_eq_pencilCoeff p d n i j

/-! ### `thm:exterior-cluster` (iii) on the staircase minor -/

/-- **Paper §6 `thm:exterior-cluster` (iii), on `D_{n,k}(p)` itself.**  Every hypothesis is now
about the symbol and the geometry of its level set: `h` entire with the paper's coefficients, a
nonzero parameter, a zero count for `h - 1/p` on the disk of radius `R`, no solution inside the
disk of radius `ρ`, and distinct solutions.  Nothing abstract survives in the statement — the
coefficient sequence, the cluster, its residues and the regularity of the resolvent are all
produced from those.

The leading term is `eq:exterior-amplitude` times `𝔯_k(p)^{-n} = (∏_ia_i)^{-n}`; the sum is over
the nonempty sets of variables left on the outer contour, which `ClusterResidue`'s tail bounds
estimate. -/
theorem det_staircase_cluster_pencil {k : ℕ} {ρ R : ℝ} (hρ : 0 < ρ) (hρR : ρ ≤ R)
    (hp : p ≠ 0) (hH : Differentiable ℂ H)
    (hHcoeff : ∀ j, taylorCoeff H j = PowerSeries.coeff j (hSeries d))
    {a : ℕ → ℂ} {G : ℂ → ℂ} (hfac : FactoredOn (fun t => H t - p⁻¹) 0 R k a G)
    (hinner : ∀ t : ℂ, ‖t‖ ≤ ρ → H t ≠ p⁻¹)
    (hinj : Function.Injective fun i : Fin k => a i) (n : ℕ) :
    staircaseMinor p d k n
      = exteriorAmplitude p (fun i : Fin k => a i) (fun i : Fin k => -deriv H (a i))
          * (∏ i : Fin k, a i) ^ (-(n : ℤ))
        + (-1) ^ (k * (k - 1) / 2) / ((Nat.factorial k : ℂ) * (2 * Real.pi * I) ^ k)
          * ∑ T ∈ ((Finset.univ : Finset (Fin k)).powerset).erase ∅,
              permPairSum (-(n : ℤ) - (k : ℤ)) fun j m =>
                if j ∈ T then (∮ t in C(0, R), (1 - p * H t)⁻¹ * t ^ m)
                else -(2 * Real.pi * I) * ∑ i : Fin k, (p * -deriv H (a i))⁻¹ * a i ^ m := by
  have hne : ∀ t ∈ Metric.closedBall (0 : ℂ) ρ, 1 - p * H t ≠ 0 := by
    intro t ht h0
    have htn : ‖t‖ ≤ ρ := by simpa [Complex.dist_eq] using ht
    refine hinner t htn ?_
    have : p * H t = 1 := (sub_eq_zero.mp h0).symm
    field_simp
    linear_combination this
  have hB : ∀ m : ℤ, pencilCoeff p d m
      = (2 * Real.pi * I)⁻¹ * ∮ t in C(0, ρ), (1 - p * H t)⁻¹ * t ^ (-m - 1) :=
    pencilCoeff_eq_circleIntegral hρ hH hHcoeff hne
  rw [staircaseMinor_eq_det_pencilCoeff]
  exact det_staircase_cluster_of_factoredOn hρ hρR hp hH hfac hinner hinj hB (n : ℤ)

/-! ### Everything from the level set -/

/-- **The cluster comes out of the level set.**  Zero-freeness on the outer circle makes the
level function factor at all — that is `exists_factoredOn`, which is unconditional — simplicity
makes the displayed solutions distinct, and zero-freeness on the inner disk puts them in the
annulus.  The count `k` is whatever the factorization produces, which is the paper's number of
selected solutions. -/
theorem exists_cluster_of_level_set (hH : Differentiable ℂ H) {c : ℂ} {ρ R : ℝ} (hR : 0 < R)
    (hsphere : ∀ t : ℂ, ‖t‖ = R → H t ≠ c)
    (hinner : ∀ t : ℂ, ‖t‖ ≤ ρ → H t ≠ c)
    (hsimple : ∀ t : ℂ, ‖t‖ ≤ R → H t = c → deriv H t ≠ 0) :
    ∃ (k : ℕ) (a : ℕ → ℂ) (G : ℂ → ℂ),
      FactoredOn (fun t => H t - c) 0 R k a G ∧
      Function.Injective (fun i : Fin k => a i) ∧
      ∀ i : Fin k, ρ < ‖a i‖ ∧ ‖a i‖ < R := by
  have hana : AnalyticOnNhd ℂ (fun t => H t - c) (Metric.closedBall 0 R) :=
    fun t _ => (hH.analyticAt t).sub analyticAt_const
  have hnesph : ∀ t ∈ Metric.sphere (0 : ℂ) R, (fun t => H t - c) t ≠ 0 := by
    intro t ht
    have htn : ‖t‖ = R := by simpa [Complex.dist_eq] using ht
    exact sub_ne_zero.mpr (hsphere t htn)
  obtain ⟨k, a, G, hfac⟩ := exists_factoredOn hR hana hnesph
  refine ⟨k, a, G, hfac, hfac.injective_of_deriv_ne_zero fun i => ?_,
    fun i => hfac.cluster_mem_annulus hinner i⟩
  refine hsimple (a i) ?_ (hfac.cluster_isRoot i)
  simpa [Complex.dist_eq] using hfac.cluster_mem_closedBall i

/-- **`thm:exterior-cluster` (iii) from the level set alone.**  The hypotheses are now exactly the
paper's: the symbol, a nonzero parameter, and three facts about the level set `h(t) = 1/p` — no
solution on the outer circle, none inside the inner disk, and every solution simple.  The cluster,
its size, its residues and the distinctness are all produced. -/
theorem exists_det_staircase_cluster_of_level_set {ρ R : ℝ} (hρ : 0 < ρ) (hρR : ρ ≤ R)
    (hp : p ≠ 0) (hH : Differentiable ℂ H)
    (hHcoeff : ∀ j, taylorCoeff H j = PowerSeries.coeff j (hSeries d))
    (hsphere : ∀ t : ℂ, ‖t‖ = R → H t ≠ p⁻¹)
    (hinner : ∀ t : ℂ, ‖t‖ ≤ ρ → H t ≠ p⁻¹)
    (hsimple : ∀ t : ℂ, ‖t‖ ≤ R → H t = p⁻¹ → deriv H t ≠ 0) :
    ∃ (k : ℕ) (a : ℕ → ℂ), (∀ i : Fin k, ρ < ‖a i‖ ∧ ‖a i‖ < R) ∧ ∀ n : ℕ,
      staircaseMinor p d k n
        = exteriorAmplitude p (fun i : Fin k => a i) (fun i : Fin k => -deriv H (a i))
            * (∏ i : Fin k, a i) ^ (-(n : ℤ))
          + (-1) ^ (k * (k - 1) / 2) / ((Nat.factorial k : ℂ) * (2 * Real.pi * I) ^ k)
            * ∑ T ∈ ((Finset.univ : Finset (Fin k)).powerset).erase ∅,
                permPairSum (-(n : ℤ) - (k : ℤ)) fun j m =>
                  if j ∈ T then (∮ t in C(0, R), (1 - p * H t)⁻¹ * t ^ m)
                  else -(2 * Real.pi * I) * ∑ i : Fin k, (p * -deriv H (a i))⁻¹ * a i ^ m := by
  obtain ⟨k, a, G, hfac, hinj, hann⟩ :=
    exists_cluster_of_level_set hH (lt_of_lt_of_le hρ hρR) hsphere hinner hsimple
  exact ⟨k, a, hann, fun n =>
    det_staircase_cluster_pencil hρ hρR hp hH hHcoeff hfac hinner hinj n⟩

/-! ### The hypotheses are inhabited -/

/-- At the degenerate symbol `h(t) = t` the Taylor coefficients are the formal ones. -/
theorem taylorCoeff_id_eq_hSeries_degenerate (j : ℕ) :
    taylorCoeff (fun t : ℂ => t) j
      = PowerSeries.coeff j (hSeries (degenerateSymbol : ℕ → ℂ)) := by
  rw [taylorCoeff, iteratedDeriv_fun_id_zero, coeff_hSeries]
  match j with
  | 0 => simp
  | 1 => simp [degenerateSymbol]
  | (n + 2) => simp [degenerateSymbol]

/-- **The hypotheses of `det_staircase_cluster_pencil` are inhabited**, so the theorem is not a
statement about an empty class.  At the degenerate symbol `h(t) = t` the level set of `1/p` is a
single simple point, and every hypothesis holds outright for any radii separating it from the
origin. -/
theorem exists_cluster_pencil_hypotheses {p : ℂ} {ρ R : ℝ} (hρp : ρ < ‖p⁻¹‖) (hpR : ‖p⁻¹‖ < R) :
    ∃ (H : ℂ → ℂ) (a : ℕ → ℂ) (G : ℂ → ℂ),
      Differentiable ℂ H ∧
      (∀ j, taylorCoeff H j = PowerSeries.coeff j (hSeries (degenerateSymbol : ℕ → ℂ))) ∧
      FactoredOn (fun t => H t - p⁻¹) 0 R 1 a G ∧
      (∀ t : ℂ, ‖t‖ ≤ ρ → H t ≠ p⁻¹) ∧
      Function.Injective (fun i : Fin 1 => a i) := by
  refine ⟨fun t => t, fun _ => p⁻¹, fun _ => 1, differentiable_id,
    taylorCoeff_id_eq_hSeries_degenerate, ⟨fun j _ => ?_, fun _ _ => analyticAt_const,
      fun _ _ => one_ne_zero, fun z => ?_⟩, fun t ht hteq => ?_,
    fun i j _ => Subsingleton.elim i j⟩
  · simpa [Complex.dist_eq] using hpR
  · rw [Finset.prod_range_one, mul_one]
  · exact absurd (hteq ▸ ht) (not_le.mpr hρp)

/-! ### Axiom footprint -/

/--
info: 'ExtSinc.pencilCoeff_eq_taylorCoeff' depends on axioms: [propext,
Classical.choice,
Quot.sound]
-/
#guard_msgs in
#print axioms pencilCoeff_eq_taylorCoeff

/--
info: 'ExtSinc.pencilCoeff_eq_circleIntegral' depends on axioms: [propext,
Classical.choice,
Quot.sound]
-/
#guard_msgs in
#print axioms pencilCoeff_eq_circleIntegral

/--
info: 'ExtSinc.staircaseMinor_eq_det_pencilCoeff' depends on axioms: [propext,
Classical.choice,
Quot.sound]
-/
#guard_msgs in
#print axioms staircaseMinor_eq_det_pencilCoeff

/--
info: 'ExtSinc.det_staircase_cluster_pencil' depends on axioms: [propext,
Classical.choice,
Quot.sound]
-/
#guard_msgs in
#print axioms det_staircase_cluster_pencil

/--
info: 'ExtSinc.exists_cluster_pencil_hypotheses' depends on axioms: [propext,
Classical.choice,
Quot.sound]
-/
#guard_msgs in
#print axioms exists_cluster_pencil_hypotheses

/--
info: 'ExtSinc.exists_det_staircase_cluster_of_level_set' depends on axioms: [propext,
Classical.choice,
Quot.sound]
-/
#guard_msgs in
#print axioms exists_det_staircase_cluster_of_level_set

end ExtSinc
