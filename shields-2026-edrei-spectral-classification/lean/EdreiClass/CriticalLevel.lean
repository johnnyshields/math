/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johnny Shields
-/
import EdreiClass.ArgPrinciple
import EdreiClass.Confluence
import EdreiClass.LocalFactor

/-!
# The critical level of `lem:radial-rank`

Formalizes `shields-2026-edrei-spectral-classification.tex`, §7 «Meromorphic exterior
asymptotics» (`sec:exterior-asymptotics`, `lem:radial-rank`, `eq:fAC`, `eq:level`).

`RadialRank` runs the Rouché homotopy in the level and `ArgPrinciple` reads a *count* off it:
for every level `c'` strictly inside the homotopy the zeros of `g_{c'} = A - c'C` in `|t| < τ`
number `Z(τ)`.  This module closes the passage to the critical level `c = f(τ)` itself, where
the Rouché domination degenerates to an equality at `t = τ`.  The perturbation is the explicit
`g_{c'} - g_c = (c - c')C`, so nothing here is Hurwitz's theorem in general form.

What is proved:

* **A strict local extremum at a real critical point.**  `iteratedDeriv_two_symbolF_ofReal`
  evaluates `Rigidity.iteratedDeriv_two_symbolF` on the real axis: `f''(τ) = -f(τ)R'(τ)/τ`
  with `R'` the strictly positive weight of `eq:Rprime`.  So the sign of `f''` at a real
  critical point is decided by those of `f(τ)` and `τ`, and
  `eventually_symbolFReal_sub_mul_pos` turns that into the increment law
  `sgn(f(t) - f(τ)) = sgn f''(τ)` for real `t` near `τ`: a strict local *minimum* on the
  positive ray, where `f(τ) < 0 < τ`, and a strict local *maximum* on the negative one.  This
  is what places the coalescing pair, and it is not assumed anywhere.

* **An annulus about the critical circle carrying no other zero.**  `exists_radii`: a finite
  bad set meeting the circle `|z| = R` only at `w₀` misses some closed annulus
  `ρ ≤ |z| ≤ σ` about it, except at `w₀`.  Applied to the zeros of `g_c` of modulus at most
  `τ + 1` — finite by `LocalFactor.finite_zeros`, and meeting the critical circle only at `τ`
  by `RadialRank.eq_of_mem_critical_circle` — and, on the negative ray, to the zeros of `C` as
  well, so that `f` is continuous on the real segment the intermediate value theorem runs on.

* **The perturbation is dominated, by compactness.**  `exists_delta_dominates`: on a compact
  set where `F` is zero-free, `‖μG‖ < ‖F‖` for every `μ` of small enough norm, with the
  explicit bound `min‖F‖/(max‖G‖ + 1)`.

* **The count drop.**  `sum_analyticOrder_add_one` is the abstract statement: with `F` carrying
  a double zero at `w₀`, `|w₀| = R`, no other zero in the annulus, a perturbation `F + μG`
  dominated outside `|z - w₀| < ε`, and zeros `p`, `q` of `F + μG` with `ρ ≤ |p| < R` and
  `R < |q| ≤ σ`, the perturbed function has exactly one more zero than `F` in `|z| < R`.
  Rouché is applied on two circles on which nothing degenerates, `|z| = ρ` and `|z - w₀| = ε`,
  and the difference of the two disc counts is carried by `p` alone.

* **`RadialRank`'s `hstable`, discharged.**  `sum_analyticOrder_levelFn_critical_pos` and
  `sum_analyticOrder_levelFn_critical_neg`: at the critical level the zeros of `g_c` in
  `|t| < |τ|`, counted with multiplicity, number `Z(τ) - 1` on the positive ray and
  `P(|τ|) - 1` on the negative one.

* **`lem:radial-rank`, unconditionally.**  `exists_enum_levelRoots_pos` and
  `exists_enum_levelRoots_neg` list the level roots of the closed critical disc with
  multiplicity — `exists_enum` is the enumeration, `exists_zeros_ball` the zero set — and
  supply both hypotheses `RadialRank.radial_rank_pos` and `radial_rank_neg` carry.
  `CriticalLevel.radial_rank_pos` and `CriticalLevel.radial_rank_neg` are the two clauses with
  nothing assumed but the paper's hypotheses on `τ`.

`scripts/verify_critical_level.py` instantiates every statement here: the second-derivative
law and its sign, the local extremum, the annulus, the explicit domination bound, and the count
drop, all counts being contour integrals so that `γ > 0` is treated exactly like `γ = 0`.

Sorry-free.
-/

open Set Filter Topology

namespace EdreiClass

namespace CriticalLevel

/-! ## Two radii isolating a point on its own circle

The critical point `τ` is the only zero of `g_c` on the circle `|t| = τ`
(`RadialRank.levelRoots_inter_circle`), and the zeros of `g_c` in a bounded region are finite
in number (`LocalFactor.finite_zeros`).  Both counts below are read on circles centered at the
origin, so what the argument needs is an annulus `ρ ≤ |t| ≤ σ` around that circle carrying no
zero but `τ`. -/

/-- **An annulus around `|z| = R` meeting a finite bad set only at `w₀`.**  If the only point of
a finite set `B` on the circle `|z| = R` is `w₀`, then some closed annulus `ρ ≤ |z| ≤ σ` about
that circle meets `B` only at `w₀`.  The bound `σ < R + 1` lets the caller take `B` to be the
bad points of modulus at most `R + 1`, which is a finite set. -/
theorem exists_radii {B : Set ℂ} (hB : B.Finite) {w₀ : ℂ} {R : ℝ} (hR : 0 < R)
    (hone : ∀ z ∈ B, ‖z‖ = R → z = w₀) :
    ∃ ρ σ : ℝ, 0 < ρ ∧ ρ < R ∧ R < σ ∧ σ < R + 1 ∧
      ∀ z ∈ B, ρ ≤ ‖z‖ → ‖z‖ ≤ σ → z = w₀ := by
  classical
  set T : Finset ℂ := hB.toFinset.filter (fun z => z ≠ w₀) with hT
  set M : Finset ℝ := T.image (fun z => ‖z‖) with hM
  set Mlo : Finset ℝ := M.filter (fun x => x < R) with hMlo
  set Mhi : Finset ℝ := M.filter (fun x => R < x) with hMhi
  have hlo_ne : (insert (0 : ℝ) Mlo).Nonempty := ⟨0, Finset.mem_insert_self _ _⟩
  have hhi_ne : (insert (R + 1) Mhi).Nonempty := ⟨R + 1, Finset.mem_insert_self _ _⟩
  set mlo : ℝ := (insert (0 : ℝ) Mlo).max' hlo_ne with hmlo
  set mhi : ℝ := (insert (R + 1) Mhi).min' hhi_ne with hmhi
  have hmlo_nonneg : 0 ≤ mlo := Finset.le_max' _ _ (Finset.mem_insert_self _ _)
  have hmlo_lt : mlo < R := by
    have hmem : mlo ∈ insert (0 : ℝ) Mlo := Finset.max'_mem _ hlo_ne
    rw [Finset.mem_insert] at hmem
    rcases hmem with h | h
    · rw [h]; exact hR
    · rw [hMlo, Finset.mem_filter] at h
      exact h.2
  have hmhi_gt : R < mhi := by
    have hmem : mhi ∈ insert (R + 1) Mhi := Finset.min'_mem _ hhi_ne
    rw [Finset.mem_insert] at hmem
    rcases hmem with h | h
    · rw [h]; linarith
    · rw [hMhi, Finset.mem_filter] at h
      exact h.2
  have hmhi_le : mhi ≤ R + 1 := Finset.min'_le _ _ (Finset.mem_insert_self _ _)
  refine ⟨(mlo + R) / 2, (R + mhi) / 2, by linarith, by linarith, by linarith, by linarith, ?_⟩
  intro z hz hlow hhigh
  by_contra hne
  have hzT : z ∈ T := by
    rw [hT, Finset.mem_filter]
    exact ⟨hB.mem_toFinset.mpr hz, hne⟩
  have hzM : ‖z‖ ∈ M := Finset.mem_image_of_mem _ hzT
  rcases lt_trichotomy ‖z‖ R with h | h | h
  · have : ‖z‖ ∈ insert (0 : ℝ) Mlo :=
      Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hzM, h⟩)
    have := Finset.le_max' _ _ this
    rw [← hmlo] at this
    linarith
  · exact hne (hone z hz h)
  · have : ‖z‖ ∈ insert (R + 1) Mhi :=
      Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hzM, h⟩)
    have := Finset.min'_le _ _ this
    rw [← hmhi] at this
    linarith

/-! ## The perturbation is dominated on a compact zero-free set

The perturbation from the critical level to a nearby one is the explicit `(c - c')C`, so
nothing about Hurwitz's theorem is needed: on a compact set where `g_c` is zero-free, `|g_c|`
has a positive minimum and `|C|` a finite maximum, and the domination is an inequality between
those two numbers. -/

/-- **The explicit perturbation is dominated for small parameters.**  On a compact set where
`F` is zero-free, `‖μ G‖ < ‖F‖` for every `μ` of small enough norm. -/
theorem exists_delta_dominates {F G : ℂ → ℂ} (hF : Continuous F) (hG : Continuous G)
    {K : Set ℂ} (hK : IsCompact K) (hFne : ∀ z ∈ K, F z ≠ 0) :
    ∃ δ > 0, ∀ μ : ℂ, ‖μ‖ < δ → ∀ z ∈ K, ‖μ * G z‖ < ‖F z‖ := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact ⟨1, one_pos, fun μ _ z hz => absurd hz (Set.notMem_empty z)⟩
  · obtain ⟨z₀, hz₀, hmin⟩ := hK.exists_isMinOn hne hF.norm.continuousOn
    obtain ⟨z₁, hz₁, hmax⟩ := hK.exists_isMaxOn hne hG.norm.continuousOn
    have hδ₁ : 0 < ‖F z₀‖ := norm_pos_iff.mpr (hFne z₀ hz₀)
    have hM : 0 ≤ ‖G z₁‖ := norm_nonneg _
    refine ⟨‖F z₀‖ / (‖G z₁‖ + 1), div_pos hδ₁ (by linarith), fun μ hμ z hz => ?_⟩
    have h1 : ‖G z‖ ≤ ‖G z₁‖ := hmax hz
    have h2 : ‖F z₀‖ ≤ ‖F z‖ := hmin hz
    have h3 : ‖μ‖ * ‖G z‖ ≤ ‖μ‖ * (‖G z₁‖ + 1) := by
      have : (0 : ℝ) ≤ ‖μ‖ := norm_nonneg _
      nlinarith
    have h4 : ‖μ‖ * (‖G z₁‖ + 1) < ‖F z₀‖ := by
      have hpos : (0 : ℝ) < ‖G z₁‖ + 1 := by linarith
      calc ‖μ‖ * (‖G z₁‖ + 1) < (‖F z₀‖ / (‖G z₁‖ + 1)) * (‖G z₁‖ + 1) :=
            mul_lt_mul_of_pos_right hμ hpos
        _ = ‖F z₀‖ := div_mul_cancel₀ _ hpos.ne'
    rw [norm_mul]
    linarith

/-! ## Rouché, read as a count

`RoucheCount.rouche_of_norm_lt` equates the two counting integrals and
`ArgPrinciple.circleIntegral_logDeriv_eq_sum_analyticOrder` reads each of them as a sum of
analytic orders, so a strict boundary domination equates the two counts. -/

/-- **Rouché in counted form.**  If `‖G‖ < ‖F‖` on a circle, then `F` and `F + G` have the same
number of zeros inside it, counted with multiplicity.  Neither function is presented in
factored form. -/
theorem sum_analyticOrder_eq_of_dominates {F G : ℂ → ℂ} (hFd : Differentiable ℂ F)
    (hGd : Differentiable ℂ G) {ctr : ℂ} {r : ℝ} (hr : 0 < r)
    (hlt : ∀ z ∈ Metric.sphere ctr r, ‖G z‖ < ‖F z‖)
    (s s' : Finset ℂ)
    (hs : ∀ w, w ∈ s ↔ (w ∈ Metric.ball ctr r ∧ F w = 0))
    (hs' : ∀ w, w ∈ s' ↔ (w ∈ Metric.ball ctr r ∧ F w + G w = 0)) :
    ∑ w ∈ s', (analyticOrderAt (fun z => F z + G z) w).toNat
      = ∑ w ∈ s, (analyticOrderAt F w).toNat := by
  have habs : |r| = r := abs_of_pos hr
  have hFne : ∀ z ∈ Metric.sphere ctr r, F z ≠ 0 := fun z hz =>
    norm_pos_iff.mp (lt_of_le_of_lt (norm_nonneg _) (hlt z hz))
  have hFGne : ∀ z ∈ Metric.sphere ctr r, F z + G z ≠ 0 := by
    intro z hz hzero
    have : ‖F z‖ = ‖G z‖ := by
      rw [add_eq_zero_iff_eq_neg] at hzero
      rw [hzero, norm_neg]
    exact absurd (hlt z hz) (by rw [this]; exact lt_irrefl _)
  have hrouche := rouche_of_norm_lt F G
    (fun z _ => (hFd.analyticAt z)) (fun z _ => (hGd.analyticAt z))
    (fun z hz => hlt z (by rwa [habs] at hz))
  have h1 := ArgPrinciple.circleIntegral_logDeriv_eq_sum_analyticOrder hr
    (fun z => hFd.analyticAt z) hFne s hs
  have h2 := ArgPrinciple.circleIntegral_logDeriv_eq_sum_analyticOrder (f := fun z => F z + G z)
    hr (fun z => (hFd.analyticAt z).add (hGd.analyticAt z)) hFGne s' hs'
  rw [h1] at hrouche
  rw [h2] at hrouche
  have h2pi : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  exact_mod_cast (mul_right_cancel₀ h2pi hrouche).symm

/-! ## Enumerating a finite set with multiplicities

`RadialRank.radial_rank_pos` takes the level roots as a family `t : Fin n → ℂ` listing them
with multiplicity, and states its counts as cardinalities of filters of `Fin n`.  The
argument-principle count is a sum of analytic orders over a `Finset`, so the two have to be
matched. -/

/-- **A finite set with multiplicities, enumerated.**  For a `Finset` `S` and a multiplicity
function `ord`, some family `t : Fin n → ℂ` takes values in `S` and satisfies, for every
predicate, `#{ν : p (t ν)} = ∑_{w ∈ S} [p w] · ord w`. -/
theorem exists_enum (S : Finset ℂ) (ord : ℂ → ℕ) :
    ∃ (n : ℕ) (t : Fin n → ℂ), (∀ ν, t ν ∈ S) ∧
      ∀ p : ℂ → Bool, (Finset.univ.filter fun ν => p (t ν) = true).card
        = ∑ w ∈ S, if p w then ord w else 0 := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨0, Fin.elim0, fun ν => ν.elim0, fun p => by simp⟩
  | insert w S' hw ih =>
    obtain ⟨n', t', hmem', hcount'⟩ := ih
    refine ⟨ord w + n', Fin.append (fun _ : Fin (ord w) => w) t', ?_, ?_⟩
    · refine Fin.addCases ?_ ?_
      · intro i
        rw [Fin.append_left]
        exact Finset.mem_insert_self _ _
      · intro i
        rw [Fin.append_right]
        exact Finset.mem_insert_of_mem (hmem' i)
    · intro p
      have hc' := hcount' p
      rw [Finset.card_filter] at hc' ⊢
      rw [Fin.sum_univ_add]
      simp only [Fin.append_left, Fin.append_right]
      rw [Finset.sum_insert hw, hc']
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      by_cases hp : p w = true <;> simp [hp]


/-! ## A continuous nonvanishing function keeps its sign

The two counts below are placed by locating a level root strictly inside the critical circle
and one strictly outside.  Both come from the intermediate value theorem applied to `f - c` on
a real segment where that function does not vanish, so what is needed is only that a continuous
nonvanishing function on a segment has one sign. -/

/-- Sign propagation, from the right endpoint. -/
theorem pos_of_pos_right {φ : ℝ → ℝ} {x y : ℝ} (hxy : x ≤ y)
    (hcont : ContinuousOn φ (Icc x y)) (hne : ∀ t ∈ Icc x y, φ t ≠ 0) (hy : 0 < φ y) :
    0 < φ x := by
  rcases lt_trichotomy (φ x) 0 with h | h | h
  · obtain ⟨s, hs, hs0⟩ := intermediate_value_Icc hxy hcont ⟨h.le, hy.le⟩
    exact absurd hs0 (hne s hs)
  · exact absurd h (hne x (left_mem_Icc.mpr hxy))
  · exact h

/-- Sign propagation, from the left endpoint. -/
theorem pos_of_pos_left {φ : ℝ → ℝ} {x y : ℝ} (hxy : x ≤ y)
    (hcont : ContinuousOn φ (Icc x y)) (hne : ∀ t ∈ Icc x y, φ t ≠ 0) (hx : 0 < φ x) :
    0 < φ y := by
  rcases lt_trichotomy (φ y) 0 with h | h | h
  · obtain ⟨s, hs, hs0⟩ := intermediate_value_Icc' hxy hcont ⟨h.le, hx.le⟩
    exact absurd hs0 (hne s hs)
  · exact absurd h (hne y (right_mem_Icc.mpr hxy))
  · exact h

/-! ## The symbol at a real critical point

`Rigidity.iteratedDeriv_two_symbolF` gives `f''(τ) = -f(τ)R'(τ)/τ` at a nonzero critical point,
and on the real axis both factors on the right are real: `R'(τ)` is the strictly positive weight
of `eq:Rprime`.  So the *sign* of `f''` at a real critical point is decided by those of `f(τ)`
and `τ`, and the critical point is a strict local extremum of `f` in that direction — a local
minimum on the positive ray, where `f(τ) < 0 < τ`, and a local maximum on the negative one. -/

section Symbol

variable {a b : ℕ} {γ : ℝ} {α : Fin a → ℝ} {β : Fin b → ℝ}

open Rigidity RadialRank

/-- **`g_c(0) = 1 - c`.**  A level function at a level other than `1` is not the zero function,
which is what every order and finiteness statement below needs. -/
theorem levelFn_ne_zero_fun {c : ℂ} (hc : c ≠ 1) : levelFn γ α β c ≠ 0 := by
  intro h
  have h0 : levelFn γ α β c 0 = 0 := by rw [h]; rfl
  simp only [levelFn, numerA, denomC, mul_zero, Complex.exp_zero,
    sub_zero, add_zero, Finset.prod_const_one, mul_one] at h0
  exact hc (by linear_combination -h0)

/-- **The second derivative at a real critical point, as a real number.**  `f''(τ) = -f(τ)R'(τ)/τ`
with `f(τ)` the real symbol and `R'(τ)` the weight of `eq:Rprime`. -/
theorem iteratedDeriv_two_symbolF_ofReal {τ : ℝ} (hτ : τ ≠ 0)
    (hA : numerA γ α (τ : ℂ) ≠ 0) (hC : denomC β (τ : ℂ) ≠ 0)
    (hcrit : deriv (symbolF γ α β) (τ : ℂ) = 0) :
    iteratedDeriv 2 (symbolF γ α β) (τ : ℂ)
      = ((-(symbolFReal γ α β τ * pickWeight γ α β (τ : ℂ)) / τ : ℝ) : ℂ) := by
  rw [iteratedDeriv_two_symbolF (Complex.ofReal_ne_zero.mpr hτ) hA hC hcrit,
    symbolF_ofReal, pickDeriv_ofReal]
  push_cast
  ring

/-- **A real critical point is a strict local extremum of the symbol.**  For real `t` near `τ`
the increment `f(t) - f(τ)` has the strict sign of `f''(τ) = -f(τ)R'(τ)/τ`. -/
theorem eventually_symbolFReal_sub_mul_pos (hγ : 0 ≤ γ) (hα : ∀ i, 0 < α i) (hβ : ∀ j, 0 < β j)
    (hnd : 0 < γ ∨ a ≠ 0 ∨ b ≠ 0) {τ : ℝ} (hτ : τ ≠ 0)
    (hA : numerA γ α (τ : ℂ) ≠ 0) (hC : denomC β (τ : ℂ) ≠ 0)
    (hcrit : deriv (symbolF γ α β) (τ : ℂ) = 0) :
    ∀ᶠ t : ℝ in 𝓝 τ, t ≠ τ →
      0 < (symbolFReal γ α β t - symbolFReal γ α β τ)
            * (-(symbolFReal γ α β τ * pickWeight γ α β (τ : ℂ)) / τ) := by
  set κ : ℝ := -(symbolFReal γ α β τ * pickWeight γ α β (τ : ℂ)) / τ with hκdef
  have hval : iteratedDeriv 2 (symbolF γ α β) (τ : ℂ) = ((κ : ℝ) : ℂ) :=
    iteratedDeriv_two_symbolF_ofReal hτ hA hC hcrit
  have hne : iteratedDeriv 2 (symbolF γ α β) (τ : ℂ) ≠ 0 :=
    iteratedDeriv_two_symbolF_ne_zero hγ hα hβ hnd hτ hA hC hcrit
  have hκne : κ ≠ 0 := by
    intro h
    rw [hval, h] at hne
    exact hne (by norm_num)
  obtain ⟨g, hg, hgval, -, hgeq⟩ :=
    exists_quadratic_factor (f := symbolF γ α β) (c := symbolF γ α β (τ : ℂ))
      (analyticAt_symbolF hC) rfl hcrit hne
  have hgre : (g (τ : ℂ)).re = κ / 2 := by
    rw [hgval, hval]
    simp
  have hcont2 : ContinuousAt (fun z : ℂ => (g z).re * κ) (τ : ℂ) :=
    (Complex.continuous_re.continuousAt.comp hg.continuousAt).mul continuousAt_const
  have hpos : 0 < (fun z : ℂ => (g z).re * κ) (τ : ℂ) := by
    change 0 < (g (τ : ℂ)).re * κ
    rw [hgre]
    have hsq : 0 < κ * κ := mul_self_pos.mpr hκne
    nlinarith
  have hev2 : ∀ᶠ z : ℂ in 𝓝 ((τ : ℝ) : ℂ), 0 < (g z).re * κ :=
    hcont2.eventually (eventually_gt_nhds hpos)
  filter_upwards [Complex.continuous_ofReal.continuousAt.eventually (hgeq.and hev2)] with t ht hne'
  obtain ⟨h1, h2⟩ := ht
  have hre : symbolFReal γ α β t - symbolFReal γ α β τ = (t - τ) ^ 2 * (g (t : ℂ)).re := by
    have hcast : symbolF γ α β (t : ℂ) - symbolF γ α β (τ : ℂ)
        = ((symbolFReal γ α β t - symbolFReal γ α β τ : ℝ) : ℂ) := by
      rw [symbolF_ofReal, symbolF_ofReal]; push_cast; ring
    have hsq : ((t : ℂ) - (τ : ℂ)) ^ 2 • g (t : ℂ)
        = (((t - τ) ^ 2 : ℝ) : ℂ) * g (t : ℂ) := by
      push_cast
      simp [smul_eq_mul]
    rw [hcast, hsq] at h1
    have h3 := congrArg Complex.re h1
    rw [Complex.ofReal_re, Complex.re_ofReal_mul] at h3
    exact h3
  have hsqpos : 0 < (t - τ) ^ 2 := by
    have : t - τ ≠ 0 := sub_ne_zero.mpr hne'
    positivity
  rw [hre]
  calc (0 : ℝ) < (t - τ) ^ 2 * ((g (t : ℂ)).re * κ) := mul_pos hsqpos h2
    _ = (t - τ) ^ 2 * (g (t : ℂ)).re * κ := by ring

end Symbol


/-! ## The count drop across the critical level

At the critical level the Rouché domination on the circle `|t| = τ` degenerates to an equality
at `t = τ`, so the count inside that circle cannot be read there.  What is used instead is an
annulus `ρ ≤ |t| ≤ σ` about the critical circle carrying no zero of `g_c` but `τ`.  Rouché then
applies on *two* circles on which nothing degenerates — `|t| = ρ` and `|t - τ| = ε` — and the
difference of the two counts inside `|t| < τ` and inside `|t| < ρ` is carried entirely by the
single level root that has entered the annulus.  This is the general statement; the geometric
hypotheses are discharged for `eq:fAC` below.

Nothing here is Hurwitz's theorem: the perturbation `μG` is explicit and enters only through
the strict inequality `hdom`, which `exists_delta_dominates` supplies by compactness. -/

section Core

/-- **The critical-level count, in the abstract.**  Let `F` be entire with a double zero at
`w₀`, `|w₀| = R`, and no other zero in the closed annulus `ρ ≤ |z| ≤ σ`.  Let
`F_μ = F + μG` be a perturbation dominated by `F` on that annulus outside the disc
`|z - w₀| < ε`, and suppose `F_μ` has a zero `p` with `ρ ≤ |p| < R` and a zero `q` with
`R < |q| ≤ σ`.  Then `F_μ` has exactly one more zero than `F` in `|z| < R`, counted with
multiplicity.

The two zeros `p`, `q` are the coalescing pair of `lem:radial-rank`: they are forced into
`|z - w₀| < ε` by the domination, they are therefore the whole of the double zero of `F` at
`w₀` after perturbation, and exactly one of them — `p` — lies inside the circle. -/
theorem sum_analyticOrder_add_one {F G Fμ : ℂ → ℂ} (hFd : Differentiable ℂ F)
    (hGd : Differentiable ℂ G) {μ : ℂ} (hFμeq : Fμ = fun z => F z + μ * G z) (hFμ0 : Fμ ≠ 0)
    {w₀ : ℂ} {R ρ σ ε : ℝ} (hρ : 0 < ρ) (hρR : ρ < R) (hRσ : R < σ) (hε : 0 < ε)
    (hεlo : ε ≤ R - ρ) (hεhi : ε ≤ σ - R) (hw₀ : ‖w₀‖ = R)
    (hfree : ∀ z, ρ ≤ ‖z‖ → ‖z‖ ≤ σ → F z = 0 → z = w₀)
    (hord : (analyticOrderAt F w₀).toNat = 2)
    (hdom : ∀ z, ρ ≤ ‖z‖ → ‖z‖ ≤ σ → ε ≤ ‖z - w₀‖ → ‖μ * G z‖ < ‖F z‖)
    {p q : ℂ} (hpz : Fμ p = 0) (hqz : Fμ q = 0)
    (hplo : ρ ≤ ‖p‖) (hphi : ‖p‖ < R) (hqlo : R < ‖q‖) (hqhi : ‖q‖ ≤ σ)
    (sF sμ : Finset ℂ)
    (hsF : ∀ w, w ∈ sF ↔ (w ∈ Metric.ball (0 : ℂ) R ∧ F w = 0))
    (hsμ : ∀ w, w ∈ sμ ↔ (w ∈ Metric.ball (0 : ℂ) R ∧ Fμ w = 0)) :
    ∑ w ∈ sμ, (analyticOrderAt Fμ w).toNat = ∑ w ∈ sF, (analyticOrderAt F w).toNat + 1 := by
  classical
  subst hFμeq
  have hFμd : Differentiable ℂ fun z => F z + μ * G z := hFd.add (hGd.const_mul μ)
  have hGμd : Differentiable ℂ fun z => μ * G z := hGd.const_mul μ
  -- the two triangle inequalities the annulus geometry rests on
  have hlow : ∀ z : ℂ, ‖w₀‖ ≤ ‖z‖ + ‖z - w₀‖ := fun z => by
    simpa using norm_sub_le z (z - w₀)
  have hhigh : ∀ z : ℂ, ‖z‖ ≤ ‖w₀‖ + ‖z - w₀‖ := fun z => by
    simpa using norm_add_le w₀ (z - w₀)
  -- the small disc about `w₀` sits inside the annulus
  have hballε : ∀ z : ℂ, ‖z - w₀‖ ≤ ε → ρ ≤ ‖z‖ ∧ ‖z‖ ≤ σ := by
    intro z hz
    have h1 := hlow z
    have h2 := hhigh z
    rw [hw₀] at h1 h2
    exact ⟨by linarith, by linarith⟩
  -- `F` is zero-free on the two circles the argument uses
  have hFne_ρ : ∀ z ∈ Metric.sphere (0 : ℂ) ρ, F z ≠ 0 := by
    intro z hz hzero
    rw [mem_sphere_zero_iff_norm] at hz
    have h := hfree z hz.ge (by linarith) hzero
    rw [h, hw₀] at hz
    linarith
  have hFne_ε : ∀ z ∈ Metric.sphere w₀ ε, F z ≠ 0 := by
    intro z hz hzero
    rw [mem_sphere_iff_norm] at hz
    obtain ⟨h1, h2⟩ := hballε z hz.le
    have h := hfree z h1 h2 hzero
    rw [h, sub_self, norm_zero] at hz
    exact hε.ne hz
  -- the perturbed function is zero-free there too, by the domination
  have hlt_ρ : ∀ z ∈ Metric.sphere (0 : ℂ) ρ, ‖μ * G z‖ < ‖F z‖ := by
    intro z hz
    rw [mem_sphere_zero_iff_norm] at hz
    refine hdom z hz.ge (by linarith) ?_
    have h1 := hlow z
    rw [hw₀, hz] at h1
    linarith
  have hlt_ε : ∀ z ∈ Metric.sphere w₀ ε, ‖μ * G z‖ < ‖F z‖ := by
    intro z hz
    rw [mem_sphere_iff_norm] at hz
    obtain ⟨h1, h2⟩ := hballε z hz.le
    exact hdom z h1 h2 hz.ge
  have hFμne : ∀ z : ℂ, ‖μ * G z‖ < ‖F z‖ → F z + μ * G z ≠ 0 := by
    intro z hz hzero
    have : F z = -(μ * G z) := by linear_combination hzero
    rw [this, norm_neg] at hz
    exact lt_irrefl _ hz
  -- the four zero sets
  obtain ⟨sFρ, -, hsFρ, -, -, -⟩ :=
    ArgPrinciple.exists_factored_of_analytic hρ (fun z => hFd.analyticAt z) hFne_ρ
  obtain ⟨sFε, -, hsFε, -, -, -⟩ :=
    ArgPrinciple.exists_factored_of_analytic hε (fun z => hFd.analyticAt z) hFne_ε
  obtain ⟨sμρ, -, hsμρ, -, -, -⟩ :=
    ArgPrinciple.exists_factored_of_analytic hρ (fun z => hFμd.analyticAt z)
      (fun z hz => hFμne z (hlt_ρ z hz))
  obtain ⟨sμε, -, hsμε, -, -, -⟩ :=
    ArgPrinciple.exists_factored_of_analytic hε (fun z => hFμd.analyticAt z)
      (fun z hz => hFμne z (hlt_ε z hz))
  -- Rouché on the two circles
  have hstep1 : ∑ w ∈ sμρ, (analyticOrderAt (fun z => F z + μ * G z) w).toNat
      = ∑ w ∈ sFρ, (analyticOrderAt F w).toNat :=
    sum_analyticOrder_eq_of_dominates hFd hGμd hρ hlt_ρ sFρ sμρ hsFρ hsμρ
  have hstep2 : ∑ w ∈ sμε, (analyticOrderAt (fun z => F z + μ * G z) w).toNat
      = ∑ w ∈ sFε, (analyticOrderAt F w).toNat :=
    sum_analyticOrder_eq_of_dominates hFd hGμd hε hlt_ε sFε sμε hsFε hsμε
  -- the unperturbed double zero
  have hFw₀ : F w₀ = 0 := by
    refine apply_eq_zero_of_analyticOrderAt_ne_zero ?_
    intro h
    rw [h] at hord
    simp at hord
  have hsFε_eq : sFε = {w₀} := by
    ext w
    rw [hsFε w, Finset.mem_singleton, Metric.mem_ball, dist_eq_norm]
    constructor
    · rintro ⟨hw1, hw2⟩
      obtain ⟨h1, h2⟩ := hballε w hw1.le
      exact hfree w h1 h2 hw2
    · rintro rfl
      exact ⟨by rw [sub_self, norm_zero]; exact hε, hFw₀⟩
  have hsumFε : ∑ w ∈ sFε, (analyticOrderAt F w).toNat = 2 := by
    rw [hsFε_eq, Finset.sum_singleton, hord]
  -- the count inside `|z| < ρ` is the count inside `|z| < R`
  have hsFρ_eq : sFρ = sF := by
    ext w
    rw [hsFρ w, hsF w, Metric.mem_ball, Metric.mem_ball, dist_zero_right]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨lt_trans h1 hρR, h2⟩
    · rintro ⟨h1, h2⟩
      refine ⟨?_, h2⟩
      by_contra hle
      push Not at hle
      have h := hfree w hle (by linarith) h2
      rw [h, hw₀] at h1
      linarith
  -- the perturbed zeros in the annulus are forced into the small disc
  have hclose : ∀ z : ℂ, ρ ≤ ‖z‖ → ‖z‖ ≤ σ → F z + μ * G z = 0 → ‖z - w₀‖ < ε := by
    intro z h1 h2 h3
    by_contra hge
    push Not at hge
    exact hFμne z (hdom z h1 h2 hge) h3
  have hpμ : p ∈ sμ :=
    (hsμ p).mpr ⟨by rw [Metric.mem_ball, dist_zero_right]; exact hphi, hpz⟩
  have hpnρ : p ∉ sμρ := by
    intro h
    have h1 := (hsμρ p).mp h
    rw [Metric.mem_ball, dist_zero_right] at h1
    linarith [h1.1]
  have hqε : q ∈ sμε :=
    (hsμε q).mpr ⟨by
      rw [Metric.mem_ball, dist_eq_norm]
      exact hclose q (by linarith) hqhi hqz, hqz⟩
  have hsubρ : sμρ ⊆ sμ := by
    intro w hw
    have h1 := (hsμρ w).mp hw
    rw [Metric.mem_ball, dist_zero_right] at h1
    exact (hsμ w).mpr ⟨by rw [Metric.mem_ball, dist_zero_right]; linarith [h1.1], h1.2⟩
  have hsub : sμ \ sμρ ⊆ sμε.erase q := by
    intro w hw
    rw [Finset.mem_sdiff] at hw
    obtain ⟨hw1, hw2⟩ := hw
    have hb := (hsμ w).mp hw1
    rw [Metric.mem_ball, dist_zero_right] at hb
    have hwρ : ρ ≤ ‖w‖ := by
      by_contra h
      push Not at h
      exact hw2 ((hsμρ w).mpr ⟨by rw [Metric.mem_ball, dist_zero_right]; exact h, hb.2⟩)
    refine Finset.mem_erase.mpr ⟨?_, ?_⟩
    · intro hwq
      rw [hwq] at hb
      linarith [hb.1]
    · exact (hsμε w).mpr ⟨by
        rw [Metric.mem_ball, dist_eq_norm]
        exact hclose w hwρ (by linarith [hb.1]) hb.2, hb.2⟩
  -- the arithmetic
  have hordp : 1 ≤ (analyticOrderAt (fun z => F z + μ * G z) p).toNat :=
    LocalFactor.one_le_toNat_analyticOrderAt hFμd hFμ0 hpz
  have hordq : 1 ≤ (analyticOrderAt (fun z => F z + μ * G z) q).toNat :=
    LocalFactor.one_le_toNat_analyticOrderAt hFμd hFμ0 hqz
  have herase : ∑ w ∈ sμε.erase q, (analyticOrderAt (fun z => F z + μ * G z) w).toNat
      + (analyticOrderAt (fun z => F z + μ * G z) q).toNat = 2 := by
    rw [Finset.sum_erase_add _ _ hqε, hstep2, hsumFε]
  have hle1 : ∑ w ∈ sμ \ sμρ, (analyticOrderAt (fun z => F z + μ * G z) w).toNat
      ≤ ∑ w ∈ sμε.erase q, (analyticOrderAt (fun z => F z + μ * G z) w).toNat :=
    Finset.sum_le_sum_of_subset hsub
  have hge1 : 1 ≤ ∑ w ∈ sμ \ sμρ, (analyticOrderAt (fun z => F z + μ * G z) w).toNat := by
    refine le_trans hordp (Finset.single_le_sum (f := fun w =>
      (analyticOrderAt (fun z => F z + μ * G z) w).toNat) (fun i _ => Nat.zero_le _) ?_)
    exact Finset.mem_sdiff.mpr ⟨hpμ, hpnρ⟩
  have hdrop : ∑ w ∈ sμ \ sμρ, (analyticOrderAt (fun z => F z + μ * G z) w).toNat = 1 := by
    omega
  have hsplit := Finset.sum_sdiff (f := fun w =>
    (analyticOrderAt (fun z => F z + μ * G z) w).toNat) hsubρ
  rw [← hsplit, hdrop, hstep1, hsFρ_eq]
  omega

end Core


/-! ## `lem:radial-rank`, clause 1: the count at the critical level

The geometric hypotheses of `sum_analyticOrder_add_one` are discharged for `eq:fAC` on the
positive ray.  The annulus comes from `exists_radii` applied to the zeros of `g_c` of modulus at
most `τ + 1`, which are finite in number and meet the critical circle only at `τ`
(`RadialRank.eq_of_mem_critical_circle`).  The coalescing pair is placed by the intermediate
value theorem on `[ρ, τ]` and `[τ, σ]`: `τ` is a strict local *minimum* of `f` there, because
`f''(τ) = -f(τ)R'(τ)/τ > 0` when `f(τ) < 0 < τ`. -/

section ClauseOne

variable {a b : ℕ} {γ : ℝ} {α : Fin a → ℝ} {β : Fin b → ℝ}

open Rigidity RadialRank

/-- **Paper `lem:radial-rank`, clause 1, the count at the critical level.**  At a positive real
critical point `τ` with `f(τ) < 0`, the zeros of `g_c = A - cC` in `|t| < τ`, counted with
multiplicity, number `Z(τ) - 1`.  This is `RadialRank`'s `hstable`, proved.

`ArgPrinciple.sum_analyticOrder_levelFn_eq_zeroCount` gives the count `Z(τ)` at every level
`c'` with `f(τ) < c' < 0`; the passage to `c' = f(τ)` is
`CriticalLevel.sum_analyticOrder_add_one`. -/
theorem sum_analyticOrder_levelFn_critical_pos (hγ : 0 ≤ γ) (hα : ∀ i, 0 < α i)
    (hβ : ∀ j, 0 < β j) (hnd : 0 < γ ∨ a ≠ 0 ∨ b ≠ 0) {τ : ℝ} (hτ : 0 < τ)
    (hA : numerA γ α (τ : ℂ) ≠ 0) (hcrit : deriv (symbolF γ α β) (τ : ℂ) = 0)
    (hneg : symbolFReal γ α β τ < 0) (s : Finset ℂ)
    (hs : ∀ w, w ∈ s ↔ (w ∈ Metric.ball (0 : ℂ) τ ∧
      levelFn γ α β (symbolF γ α β (τ : ℂ)) w = 0)) :
    ∑ w ∈ s, (analyticOrderAt (levelFn γ α β (symbolF γ α β (τ : ℂ))) w).toNat + 1
      = zeroCount α τ := by
  classical
  set cR : ℝ := symbolFReal γ α β τ with hcR
  have hC : denomC β (τ : ℂ) ≠ 0 := denomC_ofReal_ne_zero_of_nonneg hβ hτ.le
  have hcast : symbolF γ α β (τ : ℂ) = ((cR : ℝ) : ℂ) := symbolF_ofReal γ α β τ
  set F : ℂ → ℂ := levelFn γ α β (symbolF γ α β (τ : ℂ)) with hFdef
  have hFd : Differentiable ℂ F := differentiable_levelFn
  have hcne1 : symbolF γ α β (τ : ℂ) ≠ 1 := by
    rw [hcast]
    intro h
    have : cR = 1 := by exact_mod_cast h
    linarith
  have hF0 : F ≠ 0 := levelFn_ne_zero_fun hcne1
  have hnormR : ∀ t : ℝ, 0 ≤ t → ‖((t : ℝ) : ℂ)‖ = t := fun t ht => by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht]
  have hnormτ : ‖((τ : ℝ) : ℂ)‖ = τ := hnormR τ hτ.le
  -- the annulus about the critical circle
  have hBfin : {z : ℂ | ‖z‖ ≤ τ + 1 ∧ F z = 0}.Finite := LocalFactor.finite_zeros hFd hF0 (τ + 1)
  obtain ⟨ρ, σ, hρ, hρτ, hτσ, hσ, hann⟩ :=
    exists_radii (w₀ := ((τ : ℝ) : ℂ)) hBfin hτ (fun z hz hznorm =>
      eq_of_mem_critical_circle hγ hα hβ hnd hC hA (by rw [hznorm, hnormτ]) hz.2)
  have hfree : ∀ z : ℂ, ρ ≤ ‖z‖ → ‖z‖ ≤ σ → F z = 0 → z = ((τ : ℝ) : ℂ) := by
    intro z h1 h2 h3
    exact hann z ⟨by linarith, h3⟩ h1 h2
  -- the double zero, as an analytic order
  obtain ⟨hz0, hz1, hz2⟩ := levelFn_order_two hγ hα hβ hnd hτ.ne' hA hC hcrit
  have hord : (analyticOrderAt F ((τ : ℝ) : ℂ)).toNat = 2 := by
    have hord2 : analyticOrderAt F ((τ : ℝ) : ℂ) = (2 : ℕ) := by
      rw [analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero (hFd.analyticAt _)]
      refine ⟨fun k hk => ?_, hz2⟩
      interval_cases k
      · rw [iteratedDeriv_zero]; exact hz0
      · rw [iteratedDeriv_one]; exact hz1
    rw [hord2]
    simp
  -- the excluded disc about `τ`
  set ε : ℝ := min (τ - ρ) (σ - τ) with hεdef
  have hε : 0 < ε := lt_min (by linarith) (by linarith)
  have hεlo : ε ≤ τ - ρ := min_le_left _ _
  have hεhi : ε ≤ σ - τ := min_le_right _ _
  -- the compact set on which the perturbation is dominated
  set K : Set ℂ := {z : ℂ | ρ ≤ ‖z‖ ∧ ‖z‖ ≤ σ ∧ ε ≤ ‖z - ((τ : ℝ) : ℂ)‖} with hKdef
  have hKcompact : IsCompact K := by
    refine (isCompact_closedBall (0 : ℂ) σ).of_isClosed_subset ?_ ?_
    · refine IsClosed.inter (isClosed_le continuous_const continuous_norm) ?_
      exact IsClosed.inter (isClosed_le continuous_norm continuous_const)
        (isClosed_le continuous_const (continuous_norm.comp (continuous_id.sub continuous_const)))
    · intro z hz
      simpa [Metric.mem_closedBall, dist_zero_right] using hz.2.1
  have hFneK : ∀ z ∈ K, F z ≠ 0 := by
    intro z hz hzero
    obtain ⟨h1, h2, h3⟩ := hz
    have heq := hfree z h1 h2 hzero
    rw [heq, sub_self, norm_zero] at h3
    linarith
  obtain ⟨δ, hδ, hdomδ⟩ :=
    exists_delta_dominates (F := F) (G := denomC β) hFd.continuous
      (differentiable_denomC (β := β)).continuous hKcompact hFneK
  -- `τ` is a strict local minimum of the real symbol
  have hκ : 0 < -(cR * pickWeight γ α β ((τ : ℝ) : ℂ)) / τ := by
    have hW : 0 < pickWeight γ α β ((τ : ℝ) : ℂ) :=
      pickWeight_pos hγ hα hβ hnd (one_sub_ne_zero_of_numerA hA) (one_add_ne_zero_of_denomC hC)
    have : 0 < -(cR * pickWeight γ α β ((τ : ℝ) : ℂ)) := by nlinarith
    positivity
  obtain ⟨δ', hδ', hloc⟩ := Metric.eventually_nhds_iff.mp
    (eventually_symbolFReal_sub_mul_pos hγ hα hβ hnd hτ.ne' hA hC hcrit)
  have hlocmin : ∀ t : ℝ, |t - τ| < δ' → t ≠ τ → cR < symbolFReal γ α β t := by
    intro t ht hne
    have := hloc (by rwa [Real.dist_eq]) hne
    nlinarith
  -- a point on each side of `τ`, inside the local-minimum window
  set t₀ : ℝ := τ - min δ' (τ - ρ) / 2 with ht₀def
  set t₁ : ℝ := τ + min δ' (σ - τ) / 2 with ht₁def
  have hmin₀ : 0 < min δ' (τ - ρ) := lt_min hδ' (by linarith)
  have hmin₁ : 0 < min δ' (σ - τ) := lt_min hδ' (by linarith)
  have ht₀ρ : ρ < t₀ := by
    have := min_le_right δ' (τ - ρ)
    simp only [ht₀def]
    linarith
  have ht₀τ : t₀ < τ := by simp only [ht₀def]; linarith
  have ht₁τ : τ < t₁ := by simp only [ht₁def]; linarith
  have ht₁σ : t₁ < σ := by
    have := min_le_right δ' (σ - τ)
    simp only [ht₁def]
    linarith
  have ht₀val : cR < symbolFReal γ α β t₀ := by
    refine hlocmin t₀ ?_ (by linarith)
    have h1 := min_le_left δ' (τ - ρ)
    rw [abs_of_nonpos (by simp only [ht₀def]; linarith)]
    simp only [ht₀def]
    linarith
  have ht₁val : cR < symbolFReal γ α β t₁ := by
    refine hlocmin t₁ ?_ (by linarith)
    have h1 := min_le_left δ' (σ - τ)
    rw [abs_of_nonneg (by simp only [ht₁def]; linarith)]
    simp only [ht₁def]
    linarith
  -- the level is not attained again on either side, so the sign propagates to `ρ` and `σ`
  have hlevzero : ∀ t : ℝ, 0 ≤ t → (symbolFReal γ α β t = cR ↔ F ((t : ℝ) : ℂ) = 0) := by
    intro t ht
    rw [hFdef, hcast]
    exact (levelFn_ofReal_eq_zero_iff hβ ht).symm
  have hnevan : ∀ t : ℝ, ρ ≤ t → t ≤ σ → t ≠ τ → symbolFReal γ α β t - cR ≠ 0 := by
    intro t h1 h2 h3 hzero
    have ht0 : 0 ≤ t := by linarith
    have hFz : F ((t : ℝ) : ℂ) = 0 := (hlevzero t ht0).mp (by linarith)
    have := hfree ((t : ℝ) : ℂ) (by rw [hnormR t ht0]; exact h1) (by rw [hnormR t ht0]; exact h2)
      hFz
    exact h3 (Complex.ofReal_injective this)
  have hcontOn : ∀ x y : ℝ, 0 ≤ x → ContinuousOn (fun t => symbolFReal γ α β t - cR) (Icc x y) :=
    fun x y hx =>
      (continuousOn_symbolFReal hβ (fun t ht => le_trans hx ht.1)).sub continuousOn_const
  have hρval : cR < symbolFReal γ α β ρ := by
    have := pos_of_pos_right (φ := fun t => symbolFReal γ α β t - cR) ht₀ρ.le
      (hcontOn ρ t₀ hρ.le)
      (fun t ht => hnevan t ht.1 (by linarith [ht.2]) (by linarith [ht.2]))
      (by simpa using sub_pos.mpr ht₀val)
    simpa [sub_pos] using this
  have hσval : cR < symbolFReal γ α β σ := by
    have := pos_of_pos_left (φ := fun t => symbolFReal γ α β t - cR) ht₁σ.le
      (hcontOn t₁ σ (by linarith))
      (fun t ht => hnevan t (by linarith [ht.1]) ht.2 (by linarith [ht.1]))
      (by simpa using sub_pos.mpr ht₁val)
    simpa [sub_pos] using this
  -- a level strictly inside the homotopy and close enough to the critical one
  set d : ℝ := min (min δ (-cR)) (min (symbolFReal γ α β ρ - cR) (symbolFReal γ α β σ - cR))
    with hddef
  have hd : 0 < d :=
    lt_min (lt_min hδ (by linarith)) (lt_min (by linarith) (by linarith))
  set c' : ℝ := cR + d / 2 with hc'def
  have hc'lo : cR < c' := by simp only [hc'def]; linarith
  have hc'hi : c' < 0 := by
    have h1 : d ≤ -cR := le_trans (min_le_left _ _) (min_le_right _ _)
    simp only [hc'def]
    linarith
  have hc'δ : |cR - c'| < δ := by
    have h1 : d ≤ δ := le_trans (min_le_left _ _) (min_le_left _ _)
    rw [abs_of_nonpos (by simp only [hc'def]; linarith)]
    simp only [hc'def]
    linarith
  have hc'ρ : c' < symbolFReal γ α β ρ := by
    have h1 : d ≤ symbolFReal γ α β ρ - cR := le_trans (min_le_right _ _) (min_le_left _ _)
    simp only [hc'def]
    linarith
  have hc'σ : c' < symbolFReal γ α β σ := by
    have h1 : d ≤ symbolFReal γ α β σ - cR := le_trans (min_le_right _ _) (min_le_right _ _)
    simp only [hc'def]
    linarith
  -- the coalescing pair
  obtain ⟨p, hp, hpval⟩ := intermediate_value_Ioo' hρτ.le
    (continuousOn_symbolFReal hβ (fun t ht => le_trans hρ.le ht.1))
    (show c' ∈ Ioo (symbolFReal γ α β τ) (symbolFReal γ α β ρ) from ⟨hc'lo, hc'ρ⟩)
  obtain ⟨q, hq, hqval⟩ := intermediate_value_Ioo hτσ.le
    (continuousOn_symbolFReal hβ (fun t ht => le_trans hτ.le ht.1))
    (show c' ∈ Ioo (symbolFReal γ α β τ) (symbolFReal γ α β σ) from ⟨hc'lo, hc'σ⟩)
  -- the perturbed level function
  have hlevc' : ∀ z : ℂ, levelFn γ α β ((c' : ℝ) : ℂ) z
      = F z + ((cR - c' : ℝ) : ℂ) * denomC β z := by
    intro z
    rw [hFdef, hcast, levelFn, levelFn]
    push_cast
    ring
  have hFμ0 : levelFn γ α β ((c' : ℝ) : ℂ) ≠ 0 :=
    levelFn_ne_zero_fun (by
      intro h
      have : c' = 1 := by exact_mod_cast h
      linarith)
  have hpz : levelFn γ α β ((c' : ℝ) : ℂ) ((p : ℝ) : ℂ) = 0 :=
    (levelFn_ofReal_eq_zero_iff hβ (by linarith [hp.1])).mpr hpval
  have hqz : levelFn γ α β ((c' : ℝ) : ℂ) ((q : ℝ) : ℂ) = 0 :=
    (levelFn_ofReal_eq_zero_iff hβ (by linarith [hq.1])).mpr hqval
  -- the Rouché domination at the critical circle for the perturbed level
  have hAnorm : ‖numerA γ α (τ : ℂ)‖ = |cR| * ‖denomC β (τ : ℂ)‖ := by
    have hD : 0 < denomCReal β τ := denomCReal_pos_of_nonneg hβ hτ.le
    have hN : numerAReal γ α τ = cR * denomCReal β τ := by
      rw [hcR, symbolFReal, div_mul_cancel₀ _ hD.ne']
    rw [norm_numerA_ofReal, norm_denomC_ofReal, hN, abs_mul, abs_of_pos hD]
  have hdomτ : ‖((c' : ℝ) : ℂ)‖ * ‖denomC β (τ : ℂ)‖ < ‖numerA γ α (τ : ℂ)‖ := by
    have hDnorm : 0 < ‖denomC β (τ : ℂ)‖ := norm_pos_iff.mpr hC
    have habs : |c'| < |cR| := by
      rw [abs_of_neg hc'hi, abs_of_neg hneg]
      linarith
    rw [hAnorm, Complex.norm_real, Real.norm_eq_abs]
    exact mul_lt_mul_of_pos_right habs hDnorm
  obtain ⟨sμ, hsμ⟩ := ArgPrinciple.exists_levelRoots_finset hγ hα hβ hnd hτ hA hdomτ
  -- the count at the nearby level
  have hcount : ∑ w ∈ sμ, (analyticOrderAt (levelFn γ α β ((c' : ℝ) : ℂ)) w).toNat
      = zeroCount α τ :=
    ArgPrinciple.sum_analyticOrder_levelFn_eq_zeroCount hγ hα hβ hnd hτ hA hdomτ sμ hsμ
  -- the count drop
  have hdrop := sum_analyticOrder_add_one (F := F) (G := denomC β)
    (Fμ := levelFn γ α β ((c' : ℝ) : ℂ)) hFd (differentiable_denomC (β := β))
    (funext hlevc') hFμ0 hρ hρτ hτσ hε hεlo hεhi hnormτ hfree hord
    (fun z h1 h2 h3 => hdomδ _ (by rwa [Complex.norm_real, Real.norm_eq_abs]) z ⟨h1, h2, h3⟩)
    hpz hqz
    (by rw [hnormR p (by linarith [hp.1])]; linarith [hp.1])
    (by rw [hnormR p (by linarith [hp.1])]; exact hp.2)
    (by rw [hnormR q (by linarith [hq.1])]; exact hq.1)
    (by rw [hnormR q (by linarith [hq.1])]; linarith [hq.2])
    s sμ hs hsμ
  rw [hcount] at hdrop
  omega

end ClauseOne


/-! ## `lem:radial-rank`, clause 1, unconditional

`RadialRank.radial_rank_pos` states the rank arithmetic against a family `t : Fin n → ℂ`
enumerating the level roots with multiplicity, and carries the count as the hypothesis
`hstable`.  Enumerating the zeros of `g_c` in the closed disc `|t| ≤ τ` with their analytic
orders discharges it. -/

/-- The zeros of a nonzero entire function in an open disc, as a `Finset`.  Unlike
`ArgPrinciple.exists_factored_of_analytic` this asks nothing about the boundary circle, which
at the critical level carries the double zero. -/
theorem exists_zeros_ball {f : ℂ → ℂ} (hf : Differentiable ℂ f) (hf0 : f ≠ 0) (r : ℝ) :
    ∃ s : Finset ℂ, ∀ w, w ∈ s ↔ (w ∈ Metric.ball (0 : ℂ) r ∧ f w = 0) := by
  classical
  refine ⟨(LocalFactor.finite_zeros hf hf0 r).toFinset.filter (fun w => ‖w‖ < r), fun w => ?_⟩
  rw [Finset.mem_filter, Set.Finite.mem_toFinset, Metric.mem_ball, dist_zero_right]
  constructor
  · rintro ⟨⟨-, h2⟩, h3⟩
    exact ⟨h3, h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨⟨h1.le, h2⟩, h1⟩

section ClauseOneEnum

variable {a b : ℕ} {γ : ℝ} {α : Fin a → ℝ} {β : Fin b → ℝ}

open Rigidity RadialRank

/-- **Paper `lem:radial-rank`, clause 1: the level roots, enumerated and counted.**  At a
positive real critical point `τ` with `f(τ) < 0` the level roots of the critical level in the
closed disc `|t| ≤ τ` can be listed with multiplicity so that exactly `Z(τ) - 1` of them have
modulus `< τ` and the point `τ` occurs twice.  These are the two hypotheses
`RadialRank.radial_rank_pos` carries. -/
theorem exists_enum_levelRoots_pos (hγ : 0 ≤ γ) (hα : ∀ i, 0 < α i) (hβ : ∀ j, 0 < β j)
    (hnd : 0 < γ ∨ a ≠ 0 ∨ b ≠ 0) {τ : ℝ} (hτ : 0 < τ) (hA : numerA γ α (τ : ℂ) ≠ 0)
    (hcrit : deriv (symbolF γ α β) (τ : ℂ) = 0) (hneg : symbolFReal γ α β τ < 0) :
    ∃ (n : ℕ) (t : Fin n → ℂ),
      (∀ ν, levelFn γ α β (symbolF γ α β (τ : ℂ)) (t ν) = 0) ∧
      (Finset.univ.filter fun ν => ‖t ν‖ < τ).card + 1 = zeroCount α τ ∧
      2 ≤ (Finset.univ.filter fun ν => t ν = (τ : ℂ)).card := by
  classical
  have hC : denomC β (τ : ℂ) ≠ 0 := denomC_ofReal_ne_zero_of_nonneg hβ hτ.le
  set F : ℂ → ℂ := levelFn γ α β (symbolF γ α β (τ : ℂ)) with hFdef
  have hFd : Differentiable ℂ F := differentiable_levelFn
  have hcne1 : symbolF γ α β (τ : ℂ) ≠ 1 := by
    rw [symbolF_ofReal]
    intro h
    have : symbolFReal γ α β τ = 1 := by exact_mod_cast h
    linarith
  have hF0 : F ≠ 0 := levelFn_ne_zero_fun hcne1
  have hnormτ : ‖((τ : ℝ) : ℂ)‖ = τ := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hτ]
  obtain ⟨s, hs⟩ := exists_zeros_ball hFd hF0 τ
  have hcount := sum_analyticOrder_levelFn_critical_pos hγ hα hβ hnd hτ hA hcrit hneg s hs
  set ord : ℂ → ℕ := fun w => (analyticOrderAt F w).toNat with horddef
  -- the double zero at `τ`
  obtain ⟨hz0, hz1, hz2⟩ := levelFn_order_two hγ hα hβ hnd hτ.ne' hA hC hcrit
  have hordτ : ord ((τ : ℝ) : ℂ) = 2 := by
    have hord2 : analyticOrderAt F ((τ : ℝ) : ℂ) = (2 : ℕ) := by
      rw [analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero (hFd.analyticAt _)]
      refine ⟨fun k hk => ?_, hz2⟩
      interval_cases k
      · rw [iteratedDeriv_zero]; exact hz0
      · rw [iteratedDeriv_one]; exact hz1
    change (analyticOrderAt F ((τ : ℝ) : ℂ)).toNat = 2
    rw [hord2]
    simp
  have hτnotin : ((τ : ℝ) : ℂ) ∉ s := by
    intro h
    have h1 := (hs _).mp h
    rw [Metric.mem_ball, dist_zero_right, hnormτ] at h1
    exact lt_irrefl _ h1.1
  set S : Finset ℂ := insert ((τ : ℝ) : ℂ) s with hSdef
  obtain ⟨n, t, hmem, hcnt⟩ := exists_enum S ord
  refine ⟨n, t, ?_, ?_, ?_⟩
  · intro ν
    have h := hmem ν
    rw [hSdef, Finset.mem_insert] at h
    rcases h with h | h
    · rw [h]; exact hz0
    · exact ((hs _).mp h).2
  · have h1 := hcnt (fun w => decide (‖w‖ < τ))
    simp only [decide_eq_true_eq] at h1
    have h3 : ∑ w ∈ s, (if ‖w‖ < τ then ord w else 0) = ∑ w ∈ s, ord w := by
      refine Finset.sum_congr rfl fun w hw => ?_
      have h2 := (hs w).mp hw
      rw [Metric.mem_ball, dist_zero_right] at h2
      rw [ite_eq_left h2.1]
    rw [h1, hSdef, Finset.sum_insert hτnotin, ite_eq_right (by rw [hnormτ]; exact lt_irrefl _),
      zero_add, h3]
    exact hcount
  · have h1 := hcnt (fun w => decide (w = ((τ : ℝ) : ℂ)))
    simp only [decide_eq_true_eq] at h1
    have h3 : ∑ w ∈ s, (if w = ((τ : ℝ) : ℂ) then ord w else 0) = 0 := by
      refine Finset.sum_eq_zero fun w hw => ?_
      refine ite_eq_right fun hwτ => hτnotin ?_
      rwa [hwτ] at hw
    rw [h1, hSdef, Finset.sum_insert hτnotin, ite_eq_left rfl, hordτ, h3]

/-- **Paper `lem:radial-rank`, clause 1, unconditional.**  Let `τ > 0` be a real critical point
with `f(τ) < 0` and `Z(τ) = k`.  Then the level roots of the critical level in `|t| ≤ τ` can be
enumerated with multiplicity so that their moduli, in increasing order, carry `τ` at the
zero-based positions `k - 1` and `k`.

This is `RadialRank.radial_rank_pos` with `hstable` and `hdouble` discharged. -/
theorem radial_rank_pos (hγ : 0 ≤ γ) (hα : ∀ i, 0 < α i) (hβ : ∀ j, 0 < β j)
    (hnd : 0 < γ ∨ a ≠ 0 ∨ b ≠ 0) {τ : ℝ} (hτ : 0 < τ) (hA : numerA γ α (τ : ℂ) ≠ 0)
    (hcrit : deriv (symbolF γ α β) (τ : ℂ) = 0) (hneg : symbolFReal γ α β τ < 0)
    {k : ℕ} (hk : zeroCount α τ = k) :
    ∃ (n : ℕ) (t : Fin n → ℂ),
      (∀ ν, levelFn γ α β (symbolF γ α β (τ : ℂ)) (t ν) = 0) ∧
      orderStat (k - 1) (fun ν => ‖t ν‖) = τ ∧ orderStat k (fun ν => ‖t ν‖) = τ := by
  obtain ⟨n, t, hroot, hstable, hdouble⟩ :=
    exists_enum_levelRoots_pos hγ hα hβ hnd hτ hA hcrit hneg
  exact ⟨n, t, hroot,
    RadialRank.radial_rank_pos hγ hα hβ hnd hτ hA hk t hroot hstable hdouble⟩

end ClauseOneEnum


/-! ## `lem:radial-rank`, clause 2: the count at the critical level

The negative ray runs the same argument with three changes.  The levels of the homotopy are
*further* from `0` than the critical one, so the perturbation is taken with the opposite sign;
`τ = -r` is a strict local *maximum* of `f`, because `f''(-r) = -f(-r)R'(-r)/(-r) < 0` when
`f(-r) < 0 < r`; and the symbol has poles on the negative axis, so the annulus is chosen to
avoid the zeros of `C` as well as those of `g_c`.  On such an annulus `f` is continuous and the
intermediate value theorem places the coalescing pair exactly as before. -/

section ClauseTwo

variable {a b : ℕ} {γ : ℝ} {α : Fin a → ℝ} {β : Fin b → ℝ}

open Rigidity RadialRank

/-- `C(0) = 1`, so the denominator of `eq:fAC` is not the zero function. -/
theorem denomC_ne_zero_fun : denomC β ≠ 0 := by
  intro h
  have h0 : denomC β 0 = 0 := by rw [h]; rfl
  simp only [denomC, mul_zero, add_zero, Finset.prod_const_one] at h0
  exact one_ne_zero h0

/-- The real symbol is continuous wherever the real denominator does not vanish.  On the
negative ray this is a genuine restriction: `RadialRank.continuousOn_symbolFReal` is stated for
the closed positive ray, where no pole can sit. -/
theorem continuousOn_symbolFReal' {s : Set ℝ} (hs : ∀ t ∈ s, denomCReal β t ≠ 0) :
    ContinuousOn (symbolFReal γ α β) s :=
  continuous_numerAReal.continuousOn.div continuous_denomCReal.continuousOn hs

/-- A real point that is not a pole is a level root exactly when the real symbol takes the
level.  `RadialRank.levelFn_ofReal_eq_zero_iff` is the positive-ray case. -/
theorem levelFn_ofReal_eq_zero_iff' {t : ℝ} (hCt : denomC β ((t : ℝ) : ℂ) ≠ 0) {c : ℝ} :
    levelFn γ α β (c : ℂ) ((t : ℝ) : ℂ) = 0 ↔ symbolFReal γ α β t = c := by
  have hD : denomCReal β t ≠ 0 := fun h =>
    hCt (by rw [denomC_ofReal, h, Complex.ofReal_zero])
  rw [levelFn, numerA_ofReal, denomC_ofReal, ← Complex.ofReal_mul, ← Complex.ofReal_sub,
    Complex.ofReal_eq_zero, sub_eq_zero, symbolFReal, div_eq_iff hD]

/-- **Paper `lem:radial-rank`, clause 2, the count at the critical level.**  At a negative real
critical point `-r` with `f(-r) < 0`, the zeros of `g_c` in `|t| < r`, counted with
multiplicity, number `P(r) - 1`. -/
theorem sum_analyticOrder_levelFn_critical_neg (hγ : 0 ≤ γ) (hα : ∀ i, 0 < α i)
    (hβ : ∀ j, 0 < β j) (hnd : 0 < γ ∨ a ≠ 0 ∨ b ≠ 0) {r : ℝ} (hr : 0 < r)
    (hC : denomC β ((-r : ℝ) : ℂ) ≠ 0)
    (hcrit : deriv (symbolF γ α β) ((-r : ℝ) : ℂ) = 0)
    (hneg : symbolFReal γ α β (-r) < 0) (s : Finset ℂ)
    (hs : ∀ w, w ∈ s ↔ (w ∈ Metric.ball (0 : ℂ) r ∧
      levelFn γ α β (symbolF γ α β ((-r : ℝ) : ℂ)) w = 0)) :
    ∑ w ∈ s, (analyticOrderAt (levelFn γ α β (symbolF γ α β ((-r : ℝ) : ℂ))) w).toNat + 1
      = poleCount β r := by
  classical
  set cR : ℝ := symbolFReal γ α β (-r) with hcR
  have hA : numerA γ α ((-r : ℝ) : ℂ) ≠ 0 :=
    numerA_ofReal_ne_zero_of_nonpos hα (by linarith)
  have hcast : symbolF γ α β ((-r : ℝ) : ℂ) = ((cR : ℝ) : ℂ) := symbolF_ofReal γ α β (-r)
  set F : ℂ → ℂ := levelFn γ α β (symbolF γ α β ((-r : ℝ) : ℂ)) with hFdef
  have hFd : Differentiable ℂ F := differentiable_levelFn
  have hcne1 : symbolF γ α β ((-r : ℝ) : ℂ) ≠ 1 := by
    rw [hcast]
    intro h
    have : cR = 1 := by exact_mod_cast h
    linarith
  have hF0 : F ≠ 0 := levelFn_ne_zero_fun hcne1
  have hnormN : ∀ t : ℝ, t ≤ 0 → ‖((t : ℝ) : ℂ)‖ = -t := fun t ht => by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos ht]
  have hnormw : ‖((-r : ℝ) : ℂ)‖ = r := by rw [hnormN (-r) (by linarith)]; ring
  have hCreal0 : denomCReal β (-r) ≠ 0 := fun h =>
    hC (by rw [denomC_ofReal, h, Complex.ofReal_zero])
  -- the annulus avoids the other zeros of `g_c` and every pole of `f`
  have hBfin : ({z : ℂ | ‖z‖ ≤ r + 1 ∧ F z = 0}
      ∪ {z : ℂ | ‖z‖ ≤ r + 1 ∧ denomC β z = 0}).Finite :=
    (LocalFactor.finite_zeros hFd hF0 (r + 1)).union
      (LocalFactor.finite_zeros (differentiable_denomC (β := β)) denomC_ne_zero_fun (r + 1))
  obtain ⟨ρ, σ, hρ, hρr, hrσ, hσ, hann⟩ :=
    exists_radii (w₀ := ((-r : ℝ) : ℂ)) hBfin hr (by
      rintro z (⟨-, hz⟩ | ⟨-, hz⟩) hznorm
      · exact eq_of_mem_critical_circle hγ hα hβ hnd hC hA (by rw [hznorm, hnormw]) hz
      · obtain ⟨j, rfl⟩ := (denomC_eq_zero_iff hβ).mp hz
        rw [hnormN _ (by simpa using (inv_pos.mpr (hβ j)).le)] at hznorm
        congr 1
        linarith)
  have hfree : ∀ z : ℂ, ρ ≤ ‖z‖ → ‖z‖ ≤ σ → F z = 0 → z = ((-r : ℝ) : ℂ) := fun z h1 h2 h3 =>
    hann z (Set.mem_union_left _ ⟨by linarith, h3⟩) h1 h2
  have hCseg : ∀ t : ℝ, -σ ≤ t → t ≤ -ρ → denomCReal β t ≠ 0 := by
    intro t h1 h2 hzero
    have hCz : denomC β ((t : ℝ) : ℂ) = 0 := by
      rw [denomC_ofReal, hzero, Complex.ofReal_zero]
    have hnt : ‖((t : ℝ) : ℂ)‖ = -t := hnormN t (by linarith)
    have heq := hann ((t : ℝ) : ℂ)
      (Set.mem_union_right _ ⟨by rw [hnt]; linarith, hCz⟩)
      (by rw [hnt]; linarith) (by rw [hnt]; linarith)
    have : t = -r := Complex.ofReal_injective heq
    rw [this] at hzero
    exact hCreal0 hzero
  have hCsegC : ∀ t : ℝ, -σ ≤ t → t ≤ -ρ → denomC β ((t : ℝ) : ℂ) ≠ 0 := by
    intro t h1 h2
    rw [denomC_ofReal]
    exact Complex.ofReal_ne_zero.mpr (hCseg t h1 h2)
  -- the double zero, as an analytic order
  obtain ⟨hz0, hz1, hz2⟩ :=
    levelFn_order_two hγ hα hβ hnd (by linarith : (-r : ℝ) ≠ 0) hA hC hcrit
  have hord : (analyticOrderAt F ((-r : ℝ) : ℂ)).toNat = 2 := by
    have hord2 : analyticOrderAt F ((-r : ℝ) : ℂ) = (2 : ℕ) := by
      rw [analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero (hFd.analyticAt _)]
      refine ⟨fun k hk => ?_, hz2⟩
      interval_cases k
      · rw [iteratedDeriv_zero]; exact hz0
      · rw [iteratedDeriv_one]; exact hz1
    rw [hord2]
    simp
  -- the excluded disc and the perturbation bound
  set ε : ℝ := min (r - ρ) (σ - r) with hεdef
  have hε : 0 < ε := lt_min (by linarith) (by linarith)
  have hεlo : ε ≤ r - ρ := min_le_left _ _
  have hεhi : ε ≤ σ - r := min_le_right _ _
  set K : Set ℂ := {z : ℂ | ρ ≤ ‖z‖ ∧ ‖z‖ ≤ σ ∧ ε ≤ ‖z - ((-r : ℝ) : ℂ)‖} with hKdef
  have hKcompact : IsCompact K := by
    refine (isCompact_closedBall (0 : ℂ) σ).of_isClosed_subset ?_ ?_
    · refine IsClosed.inter (isClosed_le continuous_const continuous_norm) ?_
      exact IsClosed.inter (isClosed_le continuous_norm continuous_const)
        (isClosed_le continuous_const (continuous_norm.comp (continuous_id.sub continuous_const)))
    · intro z hz
      simpa [Metric.mem_closedBall, dist_zero_right] using hz.2.1
  have hFneK : ∀ z ∈ K, F z ≠ 0 := by
    intro z hz hzero
    obtain ⟨h1, h2, h3⟩ := hz
    have heq := hfree z h1 h2 hzero
    rw [heq, sub_self, norm_zero] at h3
    linarith
  obtain ⟨δ, hδ, hdomδ⟩ :=
    exists_delta_dominates (F := F) (G := denomC β) hFd.continuous
      (differentiable_denomC (β := β)).continuous hKcompact hFneK
  -- `-r` is a strict local maximum of the real symbol
  have hκ : -(cR * pickWeight γ α β ((-r : ℝ) : ℂ)) / (-r) < 0 := by
    have hW : 0 < pickWeight γ α β ((-r : ℝ) : ℂ) :=
      pickWeight_pos hγ hα hβ hnd (one_sub_ne_zero_of_numerA hA) (one_add_ne_zero_of_denomC hC)
    have hnum : 0 < -(cR * pickWeight γ α β ((-r : ℝ) : ℂ)) := by nlinarith
    exact div_neg_of_pos_of_neg hnum (by linarith)
  obtain ⟨δ', hδ', hloc⟩ := Metric.eventually_nhds_iff.mp
    (eventually_symbolFReal_sub_mul_pos hγ hα hβ hnd (by linarith : (-r : ℝ) ≠ 0) hA hC hcrit)
  have hlocmax : ∀ t : ℝ, |t - -r| < δ' → t ≠ -r → symbolFReal γ α β t < cR := by
    intro t ht hne
    have h := hloc (by rwa [Real.dist_eq]) hne
    nlinarith
  -- a point on each side of `-r`, inside the local-maximum window
  set u₀ : ℝ := -r - min δ' (σ - r) / 2 with hu₀def
  set u₁ : ℝ := -r + min δ' (r - ρ) / 2 with hu₁def
  have hmin₀ : 0 < min δ' (σ - r) := lt_min hδ' (by linarith)
  have hmin₁ : 0 < min δ' (r - ρ) := lt_min hδ' (by linarith)
  have hu₀lo : -σ < u₀ := by
    have := min_le_right δ' (σ - r)
    simp only [hu₀def]; linarith
  have hu₀hi : u₀ < -r := by simp only [hu₀def]; linarith
  have hu₁lo : -r < u₁ := by simp only [hu₁def]; linarith
  have hu₁hi : u₁ < -ρ := by
    have := min_le_right δ' (r - ρ)
    simp only [hu₁def]; linarith
  have hu₀val : symbolFReal γ α β u₀ < cR := by
    refine hlocmax u₀ ?_ (by linarith)
    have h1 := min_le_left δ' (σ - r)
    rw [abs_of_nonpos (by simp only [hu₀def]; linarith)]
    simp only [hu₀def]; linarith
  have hu₁val : symbolFReal γ α β u₁ < cR := by
    refine hlocmax u₁ ?_ (by linarith)
    have h1 := min_le_left δ' (r - ρ)
    rw [abs_of_nonneg (by simp only [hu₁def]; linarith)]
    simp only [hu₁def]; linarith
  -- the level is not attained again on either side
  have hnevan : ∀ t : ℝ, -σ ≤ t → t ≤ -ρ → t ≠ -r → cR - symbolFReal γ α β t ≠ 0 := by
    intro t h1 h2 h3 hzero
    have hnt : ‖((t : ℝ) : ℂ)‖ = -t := hnormN t (by linarith)
    have hFz : F ((t : ℝ) : ℂ) = 0 := by
      rw [hFdef, hcast]
      exact (levelFn_ofReal_eq_zero_iff' (hCsegC t h1 h2)).mpr (by linarith)
    have := hfree ((t : ℝ) : ℂ) (by rw [hnt]; linarith) (by rw [hnt]; linarith) hFz
    exact h3 (Complex.ofReal_injective this)
  have hcontOn : ∀ x y : ℝ, -σ ≤ x → y ≤ -ρ →
      ContinuousOn (fun t => cR - symbolFReal γ α β t) (Icc x y) := by
    intro x y hx hy
    exact continuousOn_const.sub
      (continuousOn_symbolFReal' fun t ht => hCseg t (le_trans hx ht.1) (le_trans ht.2 hy))
  have hσval : symbolFReal γ α β (-σ) < cR := by
    have := pos_of_pos_right (φ := fun t => cR - symbolFReal γ α β t) hu₀lo.le
      (hcontOn (-σ) u₀ le_rfl (by linarith))
      (fun t ht => hnevan t ht.1 (by linarith [ht.2]) (by linarith [ht.2]))
      (by simpa using sub_pos.mpr hu₀val)
    simpa [sub_pos] using this
  have hρval : symbolFReal γ α β (-ρ) < cR := by
    have := pos_of_pos_left (φ := fun t => cR - symbolFReal γ α β t) hu₁hi.le
      (hcontOn u₁ (-ρ) (by linarith) le_rfl)
      (fun t ht => hnevan t (by linarith [ht.1]) ht.2 (by linarith [ht.1]))
      (by simpa using sub_pos.mpr hu₁val)
    simpa [sub_pos] using this
  -- a level strictly further from `0` than the critical one, and close enough to it
  set d : ℝ := min (min δ (cR - symbolFReal γ α β (-σ))) (cR - symbolFReal γ α β (-ρ)) with hddef
  have hd : 0 < d := lt_min (lt_min hδ (by linarith)) (by linarith)
  set c' : ℝ := cR - d / 2 with hc'def
  have hc'hi : c' < cR := by simp only [hc'def]; linarith
  have hc'neg : c' < 0 := by linarith
  have hc'δ : |cR - c'| < δ := by
    have h1 : d ≤ δ := le_trans (min_le_left _ _) (min_le_left _ _)
    rw [abs_of_nonneg (by simp only [hc'def]; linarith)]
    simp only [hc'def]; linarith
  have hc'σ : symbolFReal γ α β (-σ) < c' := by
    have h1 : d ≤ cR - symbolFReal γ α β (-σ) := le_trans (min_le_left _ _) (min_le_right _ _)
    simp only [hc'def]; linarith
  have hc'ρ : symbolFReal γ α β (-ρ) < c' := by
    have h1 : d ≤ cR - symbolFReal γ α β (-ρ) := min_le_right _ _
    simp only [hc'def]; linarith
  -- the coalescing pair
  have hcontS : ∀ x y : ℝ, -σ ≤ x → y ≤ -ρ → ContinuousOn (symbolFReal γ α β) (Icc x y) :=
    fun x y hx hy =>
      continuousOn_symbolFReal' fun t ht => hCseg t (le_trans hx ht.1) (le_trans ht.2 hy)
  obtain ⟨p, hp, hpval⟩ := intermediate_value_Ioo' (by linarith : (-r : ℝ) ≤ -ρ)
    (hcontS (-r) (-ρ) (by linarith) le_rfl)
    (show c' ∈ Ioo (symbolFReal γ α β (-ρ)) (symbolFReal γ α β (-r)) from ⟨hc'ρ, hc'hi⟩)
  obtain ⟨q, hq, hqval⟩ := intermediate_value_Ioo (by linarith : (-σ : ℝ) ≤ -r)
    (hcontS (-σ) (-r) le_rfl (by linarith))
    (show c' ∈ Ioo (symbolFReal γ α β (-σ)) (symbolFReal γ α β (-r)) from ⟨hc'σ, hc'hi⟩)
  -- the perturbed level function
  have hlevc' : ∀ z : ℂ, levelFn γ α β ((c' : ℝ) : ℂ) z
      = F z + ((cR - c' : ℝ) : ℂ) * denomC β z := by
    intro z
    rw [hFdef, hcast, levelFn, levelFn]
    push_cast
    ring
  have hFμ0 : levelFn γ α β ((c' : ℝ) : ℂ) ≠ 0 :=
    levelFn_ne_zero_fun (by
      intro h
      have : c' = 1 := by exact_mod_cast h
      linarith)
  have hpz : levelFn γ α β ((c' : ℝ) : ℂ) ((p : ℝ) : ℂ) = 0 :=
    (levelFn_ofReal_eq_zero_iff' (hCsegC p (by linarith [hp.1]) (by linarith [hp.2]))).mpr hpval
  have hqz : levelFn γ α β ((c' : ℝ) : ℂ) ((q : ℝ) : ℂ) = 0 :=
    (levelFn_ofReal_eq_zero_iff' (hCsegC q (by linarith [hq.1]) (by linarith [hq.2]))).mpr hqval
  -- the Rouché domination at the critical circle for the perturbed level
  have hAnorm : ‖numerA γ α ((-r : ℝ) : ℂ)‖ = |cR| * ‖denomC β ((-r : ℝ) : ℂ)‖ := by
    have hN : numerAReal γ α (-r) = cR * denomCReal β (-r) := by
      rw [hcR, symbolFReal, div_mul_cancel₀ _ hCreal0]
    rw [norm_numerA_ofReal, norm_denomC_ofReal, hN, abs_mul]
  have hdomτ : ‖numerA γ α ((-r : ℝ) : ℂ)‖
      < ‖((c' : ℝ) : ℂ)‖ * ‖denomC β ((-r : ℝ) : ℂ)‖ := by
    have hDnorm : 0 < ‖denomC β ((-r : ℝ) : ℂ)‖ := norm_pos_iff.mpr hC
    have habs : |cR| < |c'| := by
      rw [abs_of_neg hc'neg, abs_of_neg hneg]
      linarith
    rw [hAnorm, Complex.norm_real, Real.norm_eq_abs]
    exact mul_lt_mul_of_pos_right habs hDnorm
  obtain ⟨sμ, hsμ⟩ := exists_zeros_ball
    (differentiable_levelFn (γ := γ) (α := α) (β := β) (c := ((c' : ℝ) : ℂ))) hFμ0 r
  have hcount : ∑ w ∈ sμ, (analyticOrderAt (levelFn γ α β ((c' : ℝ) : ℂ)) w).toNat
      = poleCount β r :=
    ArgPrinciple.sum_analyticOrder_levelFn_eq_poleCount hγ hα hβ hnd hr hC hdomτ sμ hsμ
  -- the count drop
  have hdrop := sum_analyticOrder_add_one (F := F) (G := denomC β)
    (Fμ := levelFn γ α β ((c' : ℝ) : ℂ)) hFd (differentiable_denomC (β := β))
    (funext hlevc') hFμ0 hρ hρr hrσ hε hεlo hεhi hnormw hfree hord
    (fun z h1 h2 h3 => hdomδ _ (by rwa [Complex.norm_real, Real.norm_eq_abs]) z ⟨h1, h2, h3⟩)
    hpz hqz
    (by rw [hnormN p (by linarith [hp.2])]; linarith [hp.2])
    (by rw [hnormN p (by linarith [hp.2])]; linarith [hp.1])
    (by rw [hnormN q (by linarith [hq.2])]; linarith [hq.2])
    (by rw [hnormN q (by linarith [hq.2])]; linarith [hq.1])
    s sμ hs hsμ
  rw [hcount] at hdrop
  omega

/-! ## `lem:radial-rank`, clause 2, unconditional -/

/-- **Paper `lem:radial-rank`, clause 2: the level roots, enumerated and counted.**  At a
negative real critical point `-r` with `f(-r) < 0` the level roots of the critical level in
`|t| ≤ r` can be listed with multiplicity so that exactly `P(r) - 1` of them have modulus `< r`
and the point `-r` occurs twice. -/
theorem exists_enum_levelRoots_neg (hγ : 0 ≤ γ) (hα : ∀ i, 0 < α i) (hβ : ∀ j, 0 < β j)
    (hnd : 0 < γ ∨ a ≠ 0 ∨ b ≠ 0) {r : ℝ} (hr : 0 < r)
    (hC : denomC β ((-r : ℝ) : ℂ) ≠ 0)
    (hcrit : deriv (symbolF γ α β) ((-r : ℝ) : ℂ) = 0)
    (hneg : symbolFReal γ α β (-r) < 0) :
    ∃ (n : ℕ) (t : Fin n → ℂ),
      (∀ ν, levelFn γ α β (symbolF γ α β ((-r : ℝ) : ℂ)) (t ν) = 0) ∧
      (Finset.univ.filter fun ν => ‖t ν‖ < r).card + 1 = poleCount β r ∧
      2 ≤ (Finset.univ.filter fun ν => t ν = ((-r : ℝ) : ℂ)).card := by
  classical
  have hA : numerA γ α ((-r : ℝ) : ℂ) ≠ 0 :=
    numerA_ofReal_ne_zero_of_nonpos hα (by linarith)
  set F : ℂ → ℂ := levelFn γ α β (symbolF γ α β ((-r : ℝ) : ℂ)) with hFdef
  have hFd : Differentiable ℂ F := differentiable_levelFn
  have hcne1 : symbolF γ α β ((-r : ℝ) : ℂ) ≠ 1 := by
    rw [symbolF_ofReal]
    intro h
    have : symbolFReal γ α β (-r) = 1 := by exact_mod_cast h
    linarith
  have hF0 : F ≠ 0 := levelFn_ne_zero_fun hcne1
  have hnormw : ‖((-r : ℝ) : ℂ)‖ = r := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith : (-r : ℝ) ≤ 0)]
    ring
  obtain ⟨s, hs⟩ := exists_zeros_ball hFd hF0 r
  have hcount := sum_analyticOrder_levelFn_critical_neg hγ hα hβ hnd hr hC hcrit hneg s hs
  set ord : ℂ → ℕ := fun w => (analyticOrderAt F w).toNat with horddef
  obtain ⟨hz0, hz1, hz2⟩ :=
    levelFn_order_two hγ hα hβ hnd (by linarith : (-r : ℝ) ≠ 0) hA hC hcrit
  have hordw : ord ((-r : ℝ) : ℂ) = 2 := by
    have hord2 : analyticOrderAt F ((-r : ℝ) : ℂ) = (2 : ℕ) := by
      rw [analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero (hFd.analyticAt _)]
      refine ⟨fun k hk => ?_, hz2⟩
      interval_cases k
      · rw [iteratedDeriv_zero]; exact hz0
      · rw [iteratedDeriv_one]; exact hz1
    change (analyticOrderAt F ((-r : ℝ) : ℂ)).toNat = 2
    rw [hord2]
    simp
  have hwnotin : ((-r : ℝ) : ℂ) ∉ s := by
    intro h
    have h1 := (hs _).mp h
    rw [Metric.mem_ball, dist_zero_right, hnormw] at h1
    exact lt_irrefl _ h1.1
  set S : Finset ℂ := insert ((-r : ℝ) : ℂ) s with hSdef
  obtain ⟨n, t, hmem, hcnt⟩ := exists_enum S ord
  refine ⟨n, t, ?_, ?_, ?_⟩
  · intro ν
    have h := hmem ν
    rw [hSdef, Finset.mem_insert] at h
    rcases h with h | h
    · rw [h]; exact hz0
    · exact ((hs _).mp h).2
  · have h1 := hcnt (fun w => decide (‖w‖ < r))
    simp only [decide_eq_true_eq] at h1
    have h3 : ∑ w ∈ s, (if ‖w‖ < r then ord w else 0) = ∑ w ∈ s, ord w := by
      refine Finset.sum_congr rfl fun w hw => ?_
      have h2 := (hs w).mp hw
      rw [Metric.mem_ball, dist_zero_right] at h2
      rw [ite_eq_left h2.1]
    rw [h1, hSdef, Finset.sum_insert hwnotin, ite_eq_right (by rw [hnormw]; exact lt_irrefl _),
      zero_add, h3]
    exact hcount
  · have h1 := hcnt (fun w => decide (w = ((-r : ℝ) : ℂ)))
    simp only [decide_eq_true_eq] at h1
    have h3 : ∑ w ∈ s, (if w = ((-r : ℝ) : ℂ) then ord w else 0) = 0 := by
      refine Finset.sum_eq_zero fun w hw => ?_
      refine ite_eq_right fun hwτ => hwnotin ?_
      rwa [hwτ] at hw
    rw [h1, hSdef, Finset.sum_insert hwnotin, ite_eq_left rfl, hordw, h3]

/-- **Paper `lem:radial-rank`, clause 2, unconditional.**  Let `-r < 0` be a real critical point
with `f(-r) < 0` and `P(r) = k`.  Then the level roots of the critical level in `|t| ≤ r` can be
enumerated with multiplicity so that their moduli, in increasing order, carry `r` at the
zero-based positions `k - 1` and `k`.

This is `RadialRank.radial_rank_neg` with `hstable` and `hdouble` discharged. -/
theorem radial_rank_neg (hγ : 0 ≤ γ) (hα : ∀ i, 0 < α i) (hβ : ∀ j, 0 < β j)
    (hnd : 0 < γ ∨ a ≠ 0 ∨ b ≠ 0) {r : ℝ} (hr : 0 < r)
    (hC : denomC β ((-r : ℝ) : ℂ) ≠ 0)
    (hcrit : deriv (symbolF γ α β) ((-r : ℝ) : ℂ) = 0)
    (hneg : symbolFReal γ α β (-r) < 0) {k : ℕ} (hk : poleCount β r = k) :
    ∃ (n : ℕ) (t : Fin n → ℂ),
      (∀ ν, levelFn γ α β (symbolF γ α β ((-r : ℝ) : ℂ)) (t ν) = 0) ∧
      orderStat (k - 1) (fun ν => ‖t ν‖) = r ∧ orderStat k (fun ν => ‖t ν‖) = r := by
  obtain ⟨n, t, hroot, hstable, hdouble⟩ :=
    exists_enum_levelRoots_neg hγ hα hβ hnd hr hC hcrit hneg
  exact ⟨n, t, hroot,
    RadialRank.radial_rank_neg hγ hα hβ hnd hr hC hk t hroot hstable hdouble⟩

end ClauseTwo

end CriticalLevel

/-! ## Axiom footprint -/

/-- info: 'EdreiClass.CriticalLevel.exists_radii' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CriticalLevel.exists_radii

/-- info: 'EdreiClass.CriticalLevel.exists_delta_dominates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CriticalLevel.exists_delta_dominates

/-- info: 'EdreiClass.CriticalLevel.sum_analyticOrder_eq_of_dominates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CriticalLevel.sum_analyticOrder_eq_of_dominates

/-- info: 'EdreiClass.CriticalLevel.exists_enum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CriticalLevel.exists_enum

/-- info: 'EdreiClass.CriticalLevel.pos_of_pos_right' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CriticalLevel.pos_of_pos_right

/-- info: 'EdreiClass.CriticalLevel.pos_of_pos_left' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CriticalLevel.pos_of_pos_left

/-- info: 'EdreiClass.CriticalLevel.levelFn_ne_zero_fun' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CriticalLevel.levelFn_ne_zero_fun

/-- info: 'EdreiClass.CriticalLevel.iteratedDeriv_two_symbolF_ofReal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CriticalLevel.iteratedDeriv_two_symbolF_ofReal

/-- info: 'EdreiClass.CriticalLevel.eventually_symbolFReal_sub_mul_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CriticalLevel.eventually_symbolFReal_sub_mul_pos

/-- info: 'EdreiClass.CriticalLevel.sum_analyticOrder_add_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CriticalLevel.sum_analyticOrder_add_one

/-- info: 'EdreiClass.CriticalLevel.exists_zeros_ball' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CriticalLevel.exists_zeros_ball

/-- info: 'EdreiClass.CriticalLevel.sum_analyticOrder_levelFn_critical_pos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms CriticalLevel.sum_analyticOrder_levelFn_critical_pos

/-- info: 'EdreiClass.CriticalLevel.exists_enum_levelRoots_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CriticalLevel.exists_enum_levelRoots_pos

/-- info: 'EdreiClass.CriticalLevel.radial_rank_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CriticalLevel.radial_rank_pos

/-- info: 'EdreiClass.CriticalLevel.denomC_ne_zero_fun' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CriticalLevel.denomC_ne_zero_fun

/-- info: 'EdreiClass.CriticalLevel.continuousOn_symbolFReal'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CriticalLevel.continuousOn_symbolFReal'

/-- info: 'EdreiClass.CriticalLevel.levelFn_ofReal_eq_zero_iff'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CriticalLevel.levelFn_ofReal_eq_zero_iff'

/-- info: 'EdreiClass.CriticalLevel.sum_analyticOrder_levelFn_critical_neg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms CriticalLevel.sum_analyticOrder_levelFn_critical_neg

/-- info: 'EdreiClass.CriticalLevel.exists_enum_levelRoots_neg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CriticalLevel.exists_enum_levelRoots_neg

/-- info: 'EdreiClass.CriticalLevel.radial_rank_neg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CriticalLevel.radial_rank_neg

end EdreiClass
