/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johnny Shields
-/
import EdreiClass.Switching
import Shields.Analysis.Complex.PickRigidity

/-!
# Pick rigidity, radial rank, and the exterior phase law

Formalizes `shields-2026-edrei-spectral-classification.tex`, §7 «Meromorphic exterior
asymptotics» (`sec:exterior-asymptotics`, `lem:pick-rigidity`, `lem:radial-rank`) and §8
«Exterior inverse-root envelopes and Riesz measures» (`sec:riesz`,
`prop:collision-filter`, `cor:phase-density`).

Everything is proved for the **finite-parameter** symbol of `eq:fAC`: `f = A/C` with
`A(t) = e^{-γt} ∏_{i<a} (1 - α_i t)` and `C(t) = ∏_{j<b} (1 + β_j t)`, finitely many
parameters, `γ ≥ 0`, `α_i > 0`, `β_j > 0`.  The paper states `lem:pick-rigidity` for the full
Schoenberg–Edrei class, where the products are infinite; that generality is *not* proved here,
and no theorem below claims it.

Proved:

* `im_pickR`, `pickWeight_pos`, `im_pickR_pos`, `im_pickR_neg` — `eq:PickR` and `eq:Rprime`:
  `Im R(z) = Im z · (γ + ∑ α_i/|1-α_i z|² + ∑ β_j/|1+β_j z|²)`, one identity carrying both
  the Pick property off the real axis and the positivity of `R'` on it.
* `im_eq_zero_of_deriv_eq_zero` and `pick_rigidity` — `lem:pick-rigidity`, reality of the
  critical points, the second in the Wronskian form of the `SwitchingData.pick` field.
* `iteratedDeriv_two_symbolF` and `iteratedDeriv_two_symbolF_ne_zero` — `lem:pick-rigidity`,
  nondegeneracy: `f''(τ) = -f(τ) R'(τ)/τ ≠ 0` at a nonzero real critical point.  This is the
  hypothesis `Confluence` takes as given.
* `levelFn_order_two`, `eq_of_levelFn_eq_zero_of_norm_eq` — the two steps `lem:radial-rank`
  draws from §7: the level function `g_c = A - cC` of its own proof has a zero of
  multiplicity exactly two at `τ`, and `τ` is the only point of `|t| = |τ|` at that level.
* `branch_logDeriv_eq`, `im_branch_logDeriv_neg`, `phase_density_pos` — `cor:phase-density`:
  `ζ_k'/ζ_k = 1/(p(1-p) R(ζ_k))`, hence `θ_k' = Im(ζ_k'/ζ_k) < 0` and the density
  `-θ_k'/π > 0`.
* `prod_range_swap_eq`, `range_image_swap_ne` — `prop:collision-filter`, the combinatorial
  half: a rank exchange away from the interface leaves the selected product unchanged, and at
  the interface it does not.

Named as hypotheses rather than proved: `lem:circular-rigidity` (`hcirc` in
`eq_of_levelFn_eq_zero_of_norm_eq`), and the branch itself (`hband`: that `ζ` solves
`f(ζ(s)) = 1 - 1/s` near `p`, with `ζ(p)` in the open upper half-plane).

The rank arithmetic of `lem:radial-rank` is in `RadialRank`: `eq:radial-signs`, the circle
extremum, the homotopy in the level `c'` with its Rouché count stability, the endpoint counts,
the coalescing pair and the coalescence bookkeeping are all proved there; what stays open is
the argument-principle read-out of the counting integral for a non-factored `g_{c'}` and the
Hurwitz limit at the critical level.

Not formalized at all: the potential-theoretic half of `prop:collision-filter`,
which needs the exterior potential and its Riesz charge; and the Sokhotski–Plemelj
identification of `-θ_k'/π` with the Riesz density `μ'_{f,k}`.  `phase_density_pos` proves the
sign of `θ_k'`, which is the half that consumes `lem:pick-rigidity`.

Sorry-free.
-/

open Set Filter Topology

namespace EdreiClass

namespace Rigidity

variable {a b : ℕ} {γ : ℝ} {α : Fin a → ℝ} {β : Fin b → ℝ} {c z τ : ℂ}

/-! ## The symbol, its Pick function, and the two rigidity theorems

For `γ ≥ 0` and positive families `α`, `β` the symbol of `eq:fAC` is
`A(z) = e^{-γz}∏(1-α_i z)`, `C(z) = ∏(1+β_j z)`, `f = A/C`, and everything `lem:pick-rigidity`
and `lem:circular-rigidity` say about it runs off the identity
`Im R(z) = Im z · (γ + ∑ α_i/|1-α_i z|² + ∑ β_j/|1+β_j z|²)` for `R = -z f'/f`.  None of that
mentions the paper, so the symbol, `R`, the level function `g_c = A - cC`, the reality of the
critical points, their nondegeneracy, the double zero of `g_c`, the angular monotonicity and
the circular rigidity are `Shields.PickRigidity`, shared across the papers in this repository.
The names are re-exported here, so every reference in this development resolves exactly as
before. -/

export Shields (numerA denomC symbolF differentiable_numerA differentiable_denomC
  differentiableAt_symbolF numerA_eq_zero_of_factor denomC_eq_zero_of_factor
  one_sub_ne_zero_of_numerA one_add_ne_zero_of_denomC symbolF_ne_zero logDerivF pickR pickDeriv
  pickWeight pickR_eq_neg_mul_logDerivF im_mul_div_one_sub im_mul_div_one_add im_pickR
  pickWeight_nonneg_terms pickWeight_pos one_sub_ne_zero_of_im_ne_zero
  one_add_ne_zero_of_im_ne_zero im_pickR_pos im_pickR_neg pickDeriv_ofReal hasDerivAt_pickR
  differentiableAt_logDerivF logDeriv_exp_linear logDeriv_one_sub logDeriv_one_add
  logDeriv_numerA logDeriv_denomC logDeriv_symbolF deriv_symbolF
  logDerivF_eq_zero_of_deriv_eq_zero numerA_ne_zero_of_im_ne_zero denomC_ne_zero_of_im_ne_zero
  im_eq_zero_of_deriv_eq_zero deriv_symbolF_eq_wronskian pick_rigidity iteratedDeriv_two_symbolF
  iteratedDeriv_two_symbolF_ne_zero levelFn differentiable_levelFn
  levelFn_ne_zero_of_denomC_eq_zero levelFn_self_eq_zero deriv_levelFn_eq_zero
  analyticAt_symbolF iteratedDeriv_two_levelFn levelFn_order_two
  eq_of_levelFn_eq_zero_of_norm_eq)

/-! ## `cor:phase-density`: the phase law is strictly decreasing

`subsec:riesz-phase` obtains `μ'_{f,k} = -θ_k'/π > 0` from the Sokhotski--Plemelj jump formula
together with the sign `θ_k' < 0`.  The jump formula and the Riesz measure are not formalized;
the sign is, and it is the part that consumes `lem:pick-rigidity`. -/

/-- `eq:PickR` solved for `f'`: `f'(w) = -f(w) R(w)/w`. -/
theorem deriv_symbolF_eq_pickR {z : ℂ} (hz : z ≠ 0) (hA : numerA γ α z ≠ 0)
    (hC : denomC β z ≠ 0) :
    deriv (symbolF γ α β) z = -(symbolF γ α β z * pickR γ α β z) / z := by
  rw [deriv_symbolF hA hC, pickR_eq_neg_mul_logDerivF]
  field_simp

/-- **Paper `cor:phase-density`, the branch derivative.**  On the open band the active branch
solves `f(ζ(p)) = 1 - 1/p`; differentiating in `p` and substituting `eq:PickR` gives
`ζ'(p)/ζ(p) = 1/(p(1-p) R(ζ(p)))`. -/
theorem branch_logDeriv_eq (hα : ∀ i, 0 < α i) (hβ : ∀ j, 0 < β j)
    {ζ : ℝ → ℂ} {ζ' : ℂ} {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hζd : HasDerivAt ζ ζ' p) (him : 0 < (ζ p).im)
    (hband : ∀ᶠ s in 𝓝 p, symbolF γ α β (ζ s) = 1 - 1 / (s : ℂ)) :
    ζ' / ζ p = ((((p * (1 - p) : ℝ)) : ℂ) * pickR γ α β (ζ p))⁻¹ := by
  have hζ0 : ζ p ≠ 0 := fun h => by rw [h] at him; simp at him
  have hA : numerA γ α (ζ p) ≠ 0 := numerA_ne_zero_of_im_ne_zero (γ := γ) hα him.ne'
  have hC : denomC β (ζ p) ≠ 0 := denomC_ne_zero_of_im_ne_zero hβ him.ne'
  have hpC : ((p : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp0.ne'
  have h1pC : (1 : ℂ) - (p : ℂ) ≠ 0 := by
    intro h
    exact hp1.ne (by exact_mod_cast (sub_eq_zero.mp h).symm)
  -- the value of `f` on the branch
  have hval : symbolF γ α β (ζ p) = 1 - 1 / (p : ℂ) := hband.self_of_nhds
  -- differentiate both sides of `f ∘ ζ = 1 - 1/p`
  have hlhs : HasDerivAt (symbolF γ α β ∘ ζ) (ζ' • deriv (symbolF γ α β) (ζ p)) p :=
    ((differentiableAt_symbolF hC).hasDerivAt).scomp p hζd
  have hofR : HasDerivAt (fun s : ℝ => ((s : ℝ) : ℂ)) 1 p := Complex.ofRealCLM.hasDerivAt
  have hrhs : HasDerivAt (fun s : ℝ => 1 - 1 / ((s : ℝ) : ℂ)) (1 / (p : ℂ) ^ 2) p := by
    refine (((hasDerivAt_const p (1 : ℂ)).div hofR hpC).const_sub (1 : ℂ)).congr_deriv ?_
    field_simp
    ring
  have heq : symbolF γ α β ∘ ζ =ᶠ[𝓝 p] fun s : ℝ => 1 - 1 / ((s : ℝ) : ℂ) := hband
  have hderiv : ζ' * deriv (symbolF γ α β) (ζ p) = 1 / (p : ℂ) ^ 2 :=
    (hlhs.congr_of_eventuallyEq heq.symm).unique hrhs
  -- substitute `eq:PickR`
  rw [deriv_symbolF_eq_pickR hζ0 hA hC, hval] at hderiv
  have hRne : pickR γ α β (ζ p) ≠ 0 := by
    intro h
    rw [h, mul_zero, neg_zero, zero_div, mul_zero] at hderiv
    exact one_div_ne_zero (pow_ne_zero 2 hpC) hderiv.symm
  have hcast : (((p * (1 - p) : ℝ)) : ℂ) = (p : ℂ) * (1 - (p : ℂ)) := by push_cast; ring
  have hX : ((p : ℂ) * (1 - (p : ℂ))) * pickR γ α β (ζ p) ≠ 0 :=
    mul_ne_zero (mul_ne_zero hpC h1pC) hRne
  have hgoal : ζ' * (((p : ℂ) * (1 - (p : ℂ))) * pickR γ α β (ζ p)) = ζ p := by
    field_simp at hderiv
    linear_combination hderiv
  rw [hcast, div_eq_iff hζ0, inv_mul_eq_div, eq_div_iff hX]
  exact hgoal

/-- **Paper `cor:phase-density`, the sign.**  `Im(ζ'/ζ) = -Im R(ζ)/(p(1-p)|R(ζ)|²) < 0`,
because `ζ(p)` lies in the open upper half-plane, where `Im R > 0` by `lem:pick-rigidity`. -/
theorem im_branch_logDeriv_neg (hγ : 0 ≤ γ) (hα : ∀ i, 0 < α i) (hβ : ∀ j, 0 < β j)
    (hnd : 0 < γ ∨ a ≠ 0 ∨ b ≠ 0)
    {ζ : ℝ → ℂ} {ζ' : ℂ} {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hζd : HasDerivAt ζ ζ' p) (him : 0 < (ζ p).im)
    (hband : ∀ᶠ s in 𝓝 p, symbolF γ α β (ζ s) = 1 - 1 / (s : ℂ)) :
    (ζ' / ζ p).im < 0 := by
  have hRim : 0 < (pickR γ α β (ζ p)).im := im_pickR_pos hγ hα hβ hnd him
  have hc : (0 : ℝ) < p * (1 - p) := mul_pos hp0 (by linarith)
  have hprod : (((p * (1 - p) : ℝ)) : ℂ) * pickR γ α β (ζ p) ≠ 0 := by
    refine mul_ne_zero (Complex.ofReal_ne_zero.mpr hc.ne') fun h => ?_
    rw [h] at hRim
    simp at hRim
  rw [branch_logDeriv_eq hα hβ hp0 hp1 hζd him hband, Complex.inv_im, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
  refine div_neg_of_neg_of_pos (by nlinarith) ?_
  exact Complex.normSq_pos.mpr hprod

/-- **Paper `eq:phase-law`, the sign.**  `θ_k(p) = arg ζ_k(p)` is strictly decreasing on the
open band, so the Riesz density `μ'_{f,k} = -θ_k'/π` is strictly positive.

`hdensity` names `θ'` and nothing more: the proof derives `HasDerivAt (arg ∘ ζ) ((ζ'/ζ p).im) p`
itself and identifies the two by uniqueness.  What is not formalized is that `-θ'/π` is the
density of `μ_{f,k}`.  That does **not** need a jump formula or a Riesz measure:
`PoissonDensity.plemeljBoundary_of_phase` reduces it to the *vertical boundary limit* of
`G_{f,k}` at every real point, and `PotentialTheory.integral_eq_phase_density` turns that limit
into the density with no further input.  What is missing is the limit — the analytic continuation
of the selected branch to a two-sided neighborhood of the band. -/
theorem phase_density_pos (hγ : 0 ≤ γ) (hα : ∀ i, 0 < α i) (hβ : ∀ j, 0 < β j)
    (hnd : 0 < γ ∨ a ≠ 0 ∨ b ≠ 0)
    {ζ : ℝ → ℂ} {ζ' : ℂ} {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hζd : HasDerivAt ζ ζ' p) (him : 0 < (ζ p).im)
    (hband : ∀ᶠ s in 𝓝 p, symbolF γ α β (ζ s) = 1 - 1 / (s : ℂ))
    {θ' : ℝ} (hdensity : HasDerivAt (fun s => (ζ s).arg) θ' p) :
    θ' < 0 ∧ 0 < -θ' / Real.pi := by
  have hζ0 : ζ p ≠ 0 := fun h => by rw [h] at him; simp at him
  have hslit : ∀ᶠ s in 𝓝 p, 0 < (ζ s).im :=
    (Complex.continuous_im.continuousAt.comp hζd.continuousAt) (lt_mem_nhds him)
  have hlog : HasDerivAt (Complex.log ∘ ζ) (ζ' • (ζ p)⁻¹) p :=
    (Complex.hasDerivAt_log (Or.inr him.ne')).scomp p hζd
  have him' : HasDerivAt (fun s : ℝ => (Complex.log (ζ s)).im) (ζ' * (ζ p)⁻¹).im p :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt p hlog
  have harg : HasDerivAt (fun s : ℝ => (ζ s).arg) (ζ' * (ζ p)⁻¹).im p := by
    refine him'.congr_of_eventuallyEq ?_
    filter_upwards [hslit] with s hs
    exact (Complex.log_im (ζ s)).symm
  have hθ : θ' = (ζ' / ζ p).im := by
    rw [← div_eq_mul_inv] at harg
    exact hdensity.unique harg
  have hneg : θ' < 0 := by
    rw [hθ]; exact im_branch_logDeriv_neg hγ hα hβ hnd hp0 hp1 hζd him hband
  exact ⟨hneg, div_pos (neg_pos.mpr hneg) Real.pi_pos⟩

/-! ## `prop:collision-filter`: the rank filter

`eq:root-subset` selects the `k` modulus-smallest branches, so the selected product `𝔛_k` is
the product over the first `k` ranks.  A collision exchanges two adjacent ranks `i` and `i+1`.
The combinatorial half of `prop:collision-filter` is that the selected product is *unchanged*
by that exchange unless the interface falls between them: when `i + 1 < k` both ranks are
selected, and when `k ≤ i` neither is, so in either case `𝔛_k` — and hence `log|𝔛_k|` and the
Riesz charge — passes through the collision unaltered.

The potential-theoretic half — that the `i + 1 = k` interface carries charge exactly where the
two sheets exchange dominance — is not formalized: it is a jump in the normal derivative of
`U_{f,k}`, and neither the exterior potential nor its Riesz charge is defined here. -/

/-- Away from the interface the rank exchange fixes the selected rank set. -/
theorem range_image_swap_eq (k i : ℕ) (h : i + 1 < k ∨ k ≤ i) :
    (Finset.range k).image (Equiv.swap i (i + 1)) = Finset.range k := by
  rcases h with h | h
  · refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro r hr
      obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hr
      rw [Finset.mem_range] at hs ⊢
      rcases eq_or_ne s i with rfl | hsi
      · rw [Equiv.swap_apply_left]; omega
      rcases eq_or_ne s (i + 1) with rfl | hsi'
      · rw [Equiv.swap_apply_right]; omega
      · rw [Equiv.swap_apply_of_ne_of_ne hsi hsi']; omega
    · rw [Finset.card_image_of_injective _ (Equiv.injective _)]
  · refine Finset.image_congr (fun r hr => ?_) |>.trans (Finset.image_id)
    rw [Finset.mem_coe, Finset.mem_range] at hr
    exact Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)

/-- **Paper `prop:collision-filter`, the `j ≠ k` cases.**  A collision exchanging ranks `i`
and `i+1` leaves the selected product `𝔛_k` unchanged when `i + 1 < k` (both ranks selected)
or `k ≤ i` (neither selected), so it carries no Riesz charge. -/
theorem prod_range_swap_eq (t : ℕ → ℂ) (k i : ℕ) (h : i + 1 < k ∨ k ≤ i) :
    ∏ r ∈ Finset.range k, t (Equiv.swap i (i + 1) r) = ∏ r ∈ Finset.range k, t r := by
  rcases h with h | h
  · refine Equiv.Perm.prod_comp _ _ t fun s hs => ?_
    rw [Finset.mem_coe, Finset.mem_range]
    by_contra hk
    exact hs (Equiv.swap_apply_of_ne_of_ne (by omega) (by omega))
  · refine Finset.prod_congr rfl fun r hr => ?_
    rw [Finset.mem_range] at hr
    rw [Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)]

/-- Sharpness: the exchange does move the selected set at the interface `i + 1 = k`, which is
the paper's `j = k`.  This is what makes `prop:collision-filter` a filter rather than a
vacuous statement. -/
theorem range_image_swap_ne (k i : ℕ) (h : i + 1 = k) :
    (Finset.range k).image (Equiv.swap i (i + 1)) ≠ Finset.range k := by
  intro hcon
  have hmem : i + 1 ∈ (Finset.range k).image (Equiv.swap i (i + 1)) :=
    Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr (by omega), Equiv.swap_apply_left i (i + 1)⟩
  rw [hcon, Finset.mem_range] at hmem
  omega

end Rigidity

end EdreiClass
