import EdreiClass.Deformation

/-!
# The relative cluster estimate at general rank, and its uniformity in the parameter

Formalizes `shields-2026-edrei-spectral-classification.tex`, Appendix A «Uniform meromorphic
Andréief and residue estimates» (`app:uniform-asymptotics`, `prop:app-local-extraction`,
`eq:app-relative-error`, `eq:app-local-error`, `eq:app-cluster-final`).

`EdreiClass.Deformation` proves `eq:app-relative-error` at rank one
(`relative_error_rank_one`) and, separately, the outer-contour bound for a term leaving `ℓ ≥ 1`
variables on the outer circle (`norm_circleIntegralPow_outer_div_le`), which is the one estimate
in the appendix that decays in `n` at **fixed** outer radius.  Three things follow, and none of
them is rank-one:

* `relative_error_packet` — `eq:app-relative-error` at general rank.  It is the rank-one lemma at
  the packet product `ℜ_k = ∏_ν ζ_ν`, so the relative form was never rank-limited: what is
  rank-limited is the *provenance* of its error hypothesis, not the algebra.
* `norm_circleIntegralPow_outer_packet_le` — the outer-contour term of `ℓ` variables, measured
  against the product of any `ℓ` selected roots inside radius `s`, is bounded by
  `Mb·q^n/‖∏ζ‖^n` with `q = s/R < 1` and `Mb` free of `n`.  This is exactly the hypothesis
  `relative_error_packet` consumes, so the two fit together with nothing between them.
* `cluster_relative_error_uniform` — `eq:app-cluster-final` with **one** `q` and **one** constant
  for a whole compact parameter set.  The uniform `q_K` clause needs no more than a uniform lower
  bound on the amplitude, which `exists_norm_amplitude_lower_bound` reads off compactness and the
  holomorphic non-vanishing of `𝒜_k`.

What is still missing is **not** the `2^k`-term expansion of the `k` simultaneous contour
deformations, which is proved: `Closures.torusIntegral_deform_expansion_aux` runs the induction
over the `k` coordinates, `torusIntegral_deform_expansion_bool` regroups it into the `2^k` terms,
`torusIntegral_deform_split` separates head from remainder, and `DeformAndreief.deformStep_andreief`
discharges the hypothesis.  `eq:app-cluster-derivative` is proved too, in `ClusterDerivative`.

What is missing is the **`n`-decay bound on a mixed term at fixed `R`**, and
`norm_circleIntegralPow_outer_packet_le` is the wrong shape for it twice over: it is stated for a
pure `ℓ`-fold polycircle at a common center and radius, whereas a mixed term sits at mixed centers
and radii with `Δ(t)²` coupling outer variables to inner ones; and the inner variables have to be
*evaluated as residues*, not bounded — a sup bound on `|t-ζ|=ε` carries `(|ζ|-ε)^m` where the
residue carries `|ζ|^m`, so a sup route survives only under `q^ℓ(1-ε/|ζ_min|)^{-(k-ℓ)} < 1`, which
couples the small-circle radius to the gap.  The shape it needs is the `(σ,τ)` decoupling already
in `ResidueEval`: `andreiefIntegrand_eq_sum` with `torusIntegral_prod` factorizes a mixed torus
integral into one-variable circle integrals, the inner ones exact through
`circleIntegral_kernelFactor`.  The subset-domination step `lem:app-subset-gap` is also missing.

Sorry-free.
-/

open scoped Real BigOperators
open Set Filter Topology

namespace EdreiClass

/-! ## `eq:app-relative-error` at general rank -/

/-- **`eq:app-relative-error` at general rank.**  Where the amplitude does not vanish, the error
of `eq:app-local-extraction` is relative for the whole selected packet, not merely for a single
root: the packet product `ℜ_k = ∏_ν ζ_ν` carries a factor `1 + O(q^n)` with the same `q` and a
constant divided by the amplitude.

The rank-one lemma already proves this — the packet product is a single nonzero complex number —
so the recorded restriction to rank one is a restriction on where the error hypothesis comes
from, not on the estimate. -/
theorem relative_error_packet {k : ℕ} {a Dn e : ℂ} {ζ : Fin k → ℂ} {Mb q : ℝ} (n : ℕ)
    (ha : a ≠ 0) (hζ0 : ∀ ν, ζ ν ≠ 0)
    (hD : Dn = a * (∏ ν, ζ ν) ^ (-(n : ℤ)) + e)
    (he : ‖e‖ ≤ Mb * q ^ n / ‖∏ ν, ζ ν‖ ^ n) :
    ∃ w : ℂ, Dn = a * (∏ ν, ζ ν) ^ (-(n : ℤ)) * (1 + w) ∧ ‖w‖ ≤ Mb / ‖a‖ * q ^ n :=
  relative_error_rank_one n ha (Finset.prod_ne_zero_iff.mpr fun ν _ => hζ0 ν) hD he

/-! ## The outer-contour term against the packet -/

/-- **`eq:app-local-error` at general `ℓ`, in the form the relative estimate consumes.**

A term of the `k`-fold deformation that leaves `ℓ ≥ 1` variables on the outer circle `|t| = R`
is, measured against the product of *any* `ℓ` selected roots of modulus at most `s < R`, bounded
by `Mb·(s/R)^n/‖∏ζ‖^n` with `Mb` independent of `n`.  The decay is in `n` at fixed outer radius,
which is what the relative estimate needs.

The `ℓ` outer variables are paired against `ℓ` packet roots, and that is what makes the constant
free of `n`: pairing them against all `k` roots instead leaves a factor `s^{n(k-ℓ)}`, which is
`n`-free only when `ℓ = k`. -/
theorem norm_circleIntegralPow_outer_packet_le {ℓ : ℕ} (hℓ : 0 < ℓ) {R s M : ℝ}
    (hs : 0 < s) (hsR : s < R) (n k : ℕ) {F : (Fin ℓ → ℂ) → ℂ}
    (hF : ∀ t ∈ polyCircle ℓ R, ‖F t‖ ≤ M)
    {ζ : Fin ℓ → ℂ} (hζ0 : ∀ a, ζ a ≠ 0) (hζs : ∀ a, ‖ζ a‖ ≤ s) :
    ‖circleIntegralPow ℓ R (fun t => F t * ∏ a, t a ^ (-(n : ℤ) - (k : ℤ)))‖
      ≤ ((2 * π * R) ^ ℓ * M / s ^ (k * ℓ)) * (s / R) ^ n / ‖∏ a, ζ a‖ ^ n := by
  have hR : 0 < R := hs.trans hsR
  have hMnn : 0 ≤ M :=
    le_trans (norm_nonneg _) (hF _ (circleMap_mem_polyCircle ℓ R fun _ => 0))
  have hP : 0 < ‖∏ a, ζ a‖ := by
    rw [norm_prod]
    exact Finset.prod_pos fun a _ => norm_pos_iff.mpr (hζ0 a)
  have hden : (0 : ℝ) < (s ^ (-(n : ℤ) - (k : ℤ))) ^ ℓ := pow_pos (zpow_pos hs _) ℓ
  have hdiv := norm_circleIntegralPow_outer_div_le hℓ hs hsR n k hF
  rw [div_le_iff₀ hden] at hdiv
  have hDeq : (s ^ (-(n : ℤ) - (k : ℤ))) ^ ℓ = (s ^ ((n + k) * ℓ))⁻¹ := by
    have h1 : (-(n : ℤ) - (k : ℤ)) = -((n + k : ℕ) : ℤ) := by push_cast; ring
    rw [h1, zpow_neg, zpow_natCast, inv_pow, ← pow_mul]
  rw [hDeq] at hdiv
  refine hdiv.trans ?_
  rw [le_div_iff₀ (pow_pos hP n)]
  -- `A · q^n · (s^{(n+k)ℓ})⁻¹ · P^n ≤ (A / s^{kℓ}) · q^n`, from `P^n · s^{kℓ} ≤ s^{(n+k)ℓ}`.
  have hPle : ‖∏ a, ζ a‖ ^ n ≤ (s ^ ℓ) ^ n := by
    refine pow_le_pow_left₀ (norm_nonneg _) ?_ n
    rw [norm_prod]
    calc ∏ a, ‖ζ a‖ ≤ ∏ _a : Fin ℓ, s :=
          Finset.prod_le_prod₀ (fun a _ => norm_nonneg _) fun a _ => hζs a
      _ = s ^ ℓ := by simp
  have hkey : ‖∏ a, ζ a‖ ^ n * s ^ (k * ℓ) ≤ s ^ ((n + k) * ℓ) := by
    calc ‖∏ a, ζ a‖ ^ n * s ^ (k * ℓ) ≤ (s ^ ℓ) ^ n * s ^ (k * ℓ) := by
          gcongr
      _ = s ^ ((n + k) * ℓ) := by rw [← pow_mul, ← pow_add]; ring_nf
  have hstep : (s ^ ((n + k) * ℓ))⁻¹ * ‖∏ a, ζ a‖ ^ n ≤ (s ^ (k * ℓ))⁻¹ := by
    rw [inv_mul_eq_div, div_le_iff₀ (pow_pos hs _), inv_mul_eq_div,
      le_div_iff₀ (pow_pos hs _)]
    linarith [hkey]
  have hAq : 0 ≤ (2 * π * R) ^ ℓ * M * (s / R) ^ n := by positivity
  calc (2 * π * R) ^ ℓ * M * (s / R) ^ n * (s ^ ((n + k) * ℓ))⁻¹ * ‖∏ a, ζ a‖ ^ n
      = ((2 * π * R) ^ ℓ * M * (s / R) ^ n) *
          ((s ^ ((n + k) * ℓ))⁻¹ * ‖∏ a, ζ a‖ ^ n) := by ring
    _ ≤ ((2 * π * R) ^ ℓ * M * (s / R) ^ n) * (s ^ (k * ℓ))⁻¹ :=
        mul_le_mul_of_nonneg_left hstep hAq
    _ = (2 * π * R) ^ ℓ * M / s ^ (k * ℓ) * (s / R) ^ n := by ring

/-! ## Uniformity in the parameter -/

/-- A continuous nonvanishing amplitude on a nonempty compact parameter set is bounded below in
modulus.  This is all the uniform `q_K` clause of `eq:app-cluster-final` needs from the
holomorphic non-vanishing of `𝒜_k`. -/
theorem exists_norm_amplitude_lower_bound {K : Set ℂ} (hK : IsCompact K) (hne : K.Nonempty)
    {A : ℂ → ℂ} (hcont : ContinuousOn A K) (hnz : ∀ z ∈ K, A z ≠ 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ z ∈ K, c ≤ ‖A z‖ := by
  obtain ⟨z₀, hz₀, hmin⟩ := hK.exists_isMinOn hne hcont.norm
  exact ⟨‖A z₀‖, norm_pos_iff.mpr (hnz z₀ hz₀), fun z hz => isMinOn_iff.mp hmin z hz⟩

/-- **`eq:app-cluster-final` at general rank, uniform in the parameter.**  Given the extraction
identity with an error obeying one bound `Mb·q^n/‖ℜ_k‖^n` across the compact set — which
`norm_circleIntegralPow_outer_packet_le` supplies term by term — the relative form holds with a
single `q` and a single constant for every parameter at once.  The only extra input is a uniform
lower bound on the amplitude, and compactness supplies that from non-vanishing alone.

The hypotheses are the two halves of `prop:app-local-extraction`; what this theorem does not do
is prove them at general rank, which needs the mixed-term `n`-decay bound described in the
module docstring. -/
theorem cluster_relative_error_uniform {K : Set ℂ} (hK : IsCompact K) (hne : K.Nonempty)
    {k : ℕ} {D : ℕ → ℂ → ℂ} {A : ℂ → ℂ} {ζ : ℂ → Fin k → ℂ} {err : ℕ → ℂ → ℂ} {Mb q : ℝ}
    (hq : 0 ≤ q) (hcont : ContinuousOn A K) (hnz : ∀ z ∈ K, A z ≠ 0)
    (hζ0 : ∀ z ∈ K, ∀ ν, ζ z ν ≠ 0)
    (hD : ∀ n, ∀ z ∈ K, D n z = A z * (∏ ν, ζ z ν) ^ (-(n : ℤ)) + err n z)
    (herr : ∀ n, ∀ z ∈ K, ‖err n z‖ ≤ Mb * q ^ n / ‖∏ ν, ζ z ν‖ ^ n) :
    ∃ c : ℝ, 0 < c ∧ ∀ n, ∀ z ∈ K, ∃ w : ℂ,
      D n z = A z * (∏ ν, ζ z ν) ^ (-(n : ℤ)) * (1 + w) ∧ ‖w‖ ≤ Mb / c * q ^ n := by
  obtain ⟨c, hc, hcle⟩ := exists_norm_amplitude_lower_bound hK hne hcont hnz
  obtain ⟨z₁, hz₁⟩ := hne
  have hMb : 0 ≤ Mb := by
    have h0 := herr 0 z₁ hz₁
    simpa using le_trans (norm_nonneg _) h0
  refine ⟨c, hc, fun n z hz => ?_⟩
  obtain ⟨w, hw1, hw2⟩ :=
    relative_error_packet n (hnz z hz) (hζ0 z hz) (hD n z hz) (herr n z hz)
  refine ⟨w, hw1, hw2.trans ?_⟩
  have : Mb / ‖A z‖ ≤ Mb / c := by
    apply div_le_div_of_nonneg_left hMb hc (hcle z hz)
  exact mul_le_mul_of_nonneg_right this (pow_nonneg hq n)

/-- The hypothesis bundle of `cluster_relative_error_uniform` is satisfiable with a nonzero
amplitude and a genuine geometric rate, so it is not a disguised contradiction. -/
theorem cluster_relative_error_uniform_nonvacuous :
    ∃ (K : Set ℂ) (D : ℕ → ℂ → ℂ) (A : ℂ → ℂ) (ζ : ℂ → Fin 1 → ℂ) (err : ℕ → ℂ → ℂ)
      (Mb q : ℝ), IsCompact K ∧ K.Nonempty ∧ ContinuousOn A K ∧ (∀ z ∈ K, A z ≠ 0) ∧
      (∀ z ∈ K, ∀ ν, ζ z ν ≠ 0) ∧
      (∀ n, ∀ z ∈ K, D n z = A z * (∏ ν, ζ z ν) ^ (-(n : ℤ)) + err n z) ∧
      (∀ n, ∀ z ∈ K, ‖err n z‖ ≤ Mb * q ^ n / ‖∏ ν, ζ z ν‖ ^ n) ∧ 0 < q ∧ q < 1 := by
  refine ⟨{0}, fun n _ => (2 : ℂ) ^ (-(n : ℤ)), fun _ => 1, fun _ _ => 2, fun _ _ => 0,
    1, 1 / 2, isCompact_singleton, ⟨0, rfl⟩, continuousOn_const,
    fun _ _ => one_ne_zero, fun _ _ _ => two_ne_zero, fun n z _ => ?_, fun n z _ => ?_,
    by norm_num, by norm_num⟩
  · simp
  · rw [norm_zero]
    positivity

/-! ## Axiom-footprint guards -/

/-- info: 'EdreiClass.relative_error_packet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms relative_error_packet

/-- info: 'EdreiClass.norm_circleIntegralPow_outer_packet_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms norm_circleIntegralPow_outer_packet_le

/-- info: 'EdreiClass.cluster_relative_error_uniform' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cluster_relative_error_uniform

/-- info: 'EdreiClass.cluster_relative_error_uniform_nonvacuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cluster_relative_error_uniform_nonvacuous

end EdreiClass
