/-
# The local Weierstrass factorization, and the residue at a simple pole

Formalizes `shields-2026-edrei-spectral-classification.tex`, Appendix A «Uniform meromorphic
Andréief and residue estimates» (`app:uniform-asymptotics`, `lem:app-root-convergence`,
`prop:app-local-extraction`, `eq:app-packet-extraction`).

Three hypotheses carried elsewhere in the development are discharged or reduced here.

* **The local Weierstrass factorization is a theorem.**  `RootConvergence.lean` carries it as
  data, in the structure `PacketFactor`.  `exists_packetFactor` produces that structure for an
  entire `f`, not identically zero, with no zero on the circle `‖t‖ = r`: `f = W · U` with `W`
  the monic polynomial of the zeros in the open disc, listed with multiplicity, and `U` entire
  and zero-free on the closed disc.  Two ingredients do it.  Mathlib's `dslope` divides out one
  zero — `dslope f a` is the difference quotient with the removable singularity filled,
  `Complex.differentiableOn_dslope` is its holomorphy, and `sub_smul_dslope` gives
  `f t = (t - a) · dslope f a t` once `f a = 0`.  The induction repeating this terminates on the
  total multiplicity `∑_b ord_b(f)` carried by the zeros in the closed disc, which is finite
  because a zero of an entire `f ≢ 0` is isolated: dividing by `(t - a)` drops `ord_a` by one
  through `analyticOrderAt_mul` and leaves every other order fixed.  For the pencil of
  `eq:app-Hz` the only remaining condition is the contour one, since `H_z(0) = 1`; the same
  holds along the approximants `H_{N,z}` of `eq:app-approximants`, which is what
  `eventually_card_eq` and `tendsto_packetPoly_coeff` need on both sides.
* **The residue evaluation `hres` of `AndreiefRep.det_staircase_eq_root_subset`** is reduced to
  the small-circle integrals.  `circleIntegralPow_eq_rootTerm_sum` runs the `k` deformations of
  `Closures.torusIntegral_deform_split`, evaluates the all-residue term through one hypothesis
  per assignment of variables to roots, and kills the remainder in the limit of large outer
  radius.  Two facts turn the sum over assignments into the `k`-subset sum of `eq:root-subset`:
  an assignment repeating a root contributes nothing, because `Δ(ζ ∘ v)^2` vanishes, and the
  remaining ones fall into orbits of `k!` under permuting the variables, one orbit per
  `k`-subset.  `det_staircase_eq_root_subset_of_deformation` is `eq:root-subset` with `hres`
  replaced by those inputs, and `smallCircle_rank_one` discharges the per-assignment evaluation
  at `k = 1`, where the torus integral is a circle integral and the residue cancellation
  `eq:app-residue-cancellation` turns `C(ζ)/H_p'(ζ)` into `1/(p f'(ζ))`.
* **The one-variable step of `Closures.DeformStep`** is assembled in
  `deformStep_of_partialIntegrand` from regularity and integrability of the partially integrated
  integrand.  The bridge it needed is `circleIntegral_of_simplePole`, the residue theorem for a
  single simple pole on a small circle about itself: `Deformation.lean` deforms past a cluster
  of poles without evaluating any one of them, producing `2πi` times the residues, while
  `DeformStep` is written in the small circles themselves.  Subtracting the principal part
  leaves a removable singularity, which `differentiableOn_update_sub_principalPart` fills, and
  Cauchy--Goursat kills what is left.

Mathlib has no local factorization theorem: `MeromorphicOn.extract_zeros_poles` factors a
meromorphic function over a compact set, but only up to equality on a codiscrete set and with a
cofactor analytic on that set alone, where `PacketFactor` needs equality at every point of the
disc — the roots included — and an entire cofactor.  The route below gives both.

The three inputs the last two items carry as hypotheses are all discharged elsewhere.
`ResidueEval` proves the `k`-fold small-circle evaluation `hsmall` at every rank and every
assignment, and the regularity and integrability of `partialIntegrand` for the Andréief
integrand; `DeformAndreief` proves `DeformStep` itself and the tail `htail`, the latter under a
strict inequality on the order `n` against the rank and the degrees.  The deformation is asked
for here at all large enough outer radii rather than at every one, which is all the `atTop`
limit consumes and all that holds: below the packet the enlarged contour separates no root from
the origin.

`scripts/verify_lean_local_factor.py` checks the factorization and its two failure modes, the
order bookkeeping the induction runs on, the residue evaluation on a small circle, and the
`k!` regrouping.

Sorry-free.
-/
import Mathlib
import EdreiClass.RootConvergence
import EdreiClass.AndreiefRep
import EdreiClass.Deformation
import EdreiClass.Closures

open Filter Topology Set MeasureTheory Complex
open scoped Real

namespace EdreiClass.LocalFactor


/-! ### Dividing out a single zero

Mathlib's `dslope f a` is `fun t => (f t - f a) / (t - a)` with the value at `a` filled in by
`deriv f a`.  At a zero of `f` it is the quotient `f(t)/(t - a)`, and it is entire. -/

variable {f : ℂ → ℂ} {a : ℂ}

/-- `f t = (t - a) · dslope f a t` at a zero of `f`. -/
theorem eq_sub_mul_dslope (ha : f a = 0) (t : ℂ) : f t = (t - a) * dslope f a t := by
  have h := sub_smul_dslope f a t
  rw [ha, sub_zero, smul_eq_mul] at h
  exact h.symm

/-- The quotient is entire: this is the removable singularity at `a`. -/
theorem differentiable_dslope (hf : Differentiable ℂ f) (a : ℂ) :
    Differentiable ℂ (dslope f a) := by
  rw [← differentiableOn_univ]
  exact (Complex.differentiableOn_dslope univ_mem).mpr hf.differentiableOn

/-- Dividing out a zero of a function that is not identically zero leaves one that is not
identically zero. -/
theorem dslope_ne_zero (hf0 : f ≠ 0) (ha : f a = 0) : dslope f a ≠ 0 := by
  intro h
  refine hf0 (funext fun t => ?_)
  rw [eq_sub_mul_dslope ha t, h]
  simp

/-! ### Orders, and why the induction terminates -/

/-- An entire function that is not identically zero has finite order at every point: an infinite
order is a neighborhood of zeros, and `ℂ` is connected. -/
theorem analyticOrderAt_ne_top (hf : Differentiable ℂ f) (hf0 : f ≠ 0) (b : ℂ) :
    analyticOrderAt f b ≠ ⊤ := by
  intro h
  exact hf0
    ((AnalyticOnNhd.analyticOrderAt_eq_top_iff_eq_zero b fun z => hf.analyticAt z).1 h)

/-- The linear factor is analytic. -/
theorem analyticAt_sub_const (a b : ℂ) : AnalyticAt ℂ (fun t : ℂ => t - a) b := by
  have h : Differentiable ℂ (fun t : ℂ => t - a) := by fun_prop
  exact h.analyticAt b

/-- The order splits over the factorization `f = (· - a) · dslope f a`. -/
theorem analyticOrderAt_split (hf : Differentiable ℂ f) (ha : f a = 0) (b : ℂ) :
    analyticOrderAt f b
      = analyticOrderAt (fun t : ℂ => t - a) b + analyticOrderAt (dslope f a) b := by
  have hfe : f = (fun t : ℂ => t - a) * dslope f a := by
    funext t
    simpa [Pi.mul_apply] using eq_sub_mul_dslope ha t
  calc analyticOrderAt f b
      = analyticOrderAt ((fun t : ℂ => t - a) * dslope f a) b := by rw [← hfe]
    _ = analyticOrderAt (fun t : ℂ => t - a) b + analyticOrderAt (dslope f a) b :=
        analyticOrderAt_mul (analyticAt_sub_const a b)
          ((differentiable_dslope hf a).analyticAt b)

/-- At the divided-out zero the order drops by exactly one. -/
theorem analyticOrderAt_dslope_self (hf : Differentiable ℂ f) (ha : f a = 0) :
    analyticOrderAt f a = 1 + analyticOrderAt (dslope f a) a := by
  rw [analyticOrderAt_split hf ha a]
  congr 1
  have hmon : (fun t : ℂ => t - a) = ((· - a) ^ 1) := by
    funext t; simp
  rw [hmon, analyticOrderAt_centeredMonomial]
  simp

/-- Away from the divided-out zero the order is unchanged. -/
theorem analyticOrderAt_dslope_of_ne (hf : Differentiable ℂ f) (ha : f a = 0) {b : ℂ}
    (hb : b ≠ a) : analyticOrderAt (dslope f a) b = analyticOrderAt f b := by
  have h0 : analyticOrderAt (fun t : ℂ => t - a) b = 0 :=
    (analyticAt_sub_const a b).analyticOrderAt_eq_zero.2 (sub_ne_zero.2 hb)
  rw [analyticOrderAt_split hf ha b, h0, zero_add]

/-- The order at a zero is at least one, as a natural number. -/
theorem one_le_toNat_analyticOrderAt (hf : Differentiable ℂ f) (hf0 : f ≠ 0) {b : ℂ}
    (hb : f b = 0) : 1 ≤ (analyticOrderAt f b).toNat := by
  have hne : analyticOrderAt f b ≠ 0 := analyticOrderAt_ne_zero.2 ⟨hf.analyticAt b, hb⟩
  have htop := analyticOrderAt_ne_top hf hf0 b
  rcases Nat.eq_zero_or_pos (analyticOrderAt f b).toNat with h | h
  · exact absurd ((ENat.toNat_eq_zero.1 h).resolve_right htop) hne
  · exact h

/-! ### The zeros in a closed disc are finite in number -/

/-- A zero of an entire function that is not identically zero is isolated, so the zeros inside a
closed disc form a discrete closed subset of a compact set. -/
theorem finite_zeros (hf : Differentiable ℂ f) (hf0 : f ≠ 0) (r : ℝ) :
    {b : ℂ | ‖b‖ ≤ r ∧ f b = 0}.Finite := by
  set Z : Set ℂ := {b : ℂ | ‖b‖ ≤ r ∧ f b = 0} with hZ
  have hZsub : Z ⊆ Metric.closedBall (0 : ℂ) r := fun b hb => by
    simpa [Metric.mem_closedBall, dist_zero_right] using hb.1
  have hclosed : IsClosed Z := by
    have h1 : IsClosed {b : ℂ | ‖b‖ ≤ r} := isClosed_le continuous_norm continuous_const
    have h2 : IsClosed {b : ℂ | f b = 0} := isClosed_eq hf.continuous continuous_const
    exact h1.inter h2
  have hcompact : IsCompact Z :=
    (isCompact_closedBall (0 : ℂ) r).of_isClosed_subset hclosed hZsub
  refine hcompact.finite ?_
  rw [isDiscrete_iff_nhdsNE]
  intro x _
  rcases (hf.analyticAt x).eventually_eq_zero_or_eventually_ne_zero with h | h
  · exact absurd (analyticOrderAt_eq_top.2 h) (analyticOrderAt_ne_top hf hf0 x)
  · rw [Filter.inf_principal_eq_bot]
    filter_upwards [h] with z hz
    exact fun hzZ => hz hzZ.2

/-! ### The factorization -/

/-- The induction behind `exists_packetFactor`: with the zeros of `f` in the closed disc listed
inside a finset `F` of total multiplicity at most `n`, the function factors over them.  Each step
divides out one zero, which drops the total multiplicity by one. -/
theorem exists_prod_factor (r : ℝ) :
    ∀ n : ℕ, ∀ f : ℂ → ℂ, Differentiable ℂ f → f ≠ 0 → ∀ F : Finset ℂ,
      (∀ b : ℂ, ‖b‖ ≤ r → f b = 0 → b ∈ F) →
      (∑ b ∈ F, (analyticOrderAt f b).toNat) ≤ n →
      ∃ (k : ℕ) (a : Fin k → ℂ) (g : ℂ → ℂ), (∀ j, ‖a j‖ ≤ r) ∧ Differentiable ℂ g ∧
        (∀ t : ℂ, ‖t‖ ≤ r → g t ≠ 0) ∧ ∀ t : ℂ, f t = (∏ j, (t - a j)) * g t := by
  intro n
  induction n with
  | zero =>
    intro f hf hf0 F hF hsum
    by_cases hz : ∃ a : ℂ, ‖a‖ ≤ r ∧ f a = 0
    · obtain ⟨a, har, ha⟩ := hz
      exfalso
      have hle : (analyticOrderAt f a).toNat ≤ ∑ b ∈ F, (analyticOrderAt f b).toNat :=
        Finset.single_le_sum (f := fun b => (analyticOrderAt f b).toNat)
          (fun _ _ => Nat.zero_le _) (hF a har ha)
      have h1 := one_le_toNat_analyticOrderAt hf hf0 ha
      omega
    · push Not at hz
      exact ⟨0, Fin.elim0, f, fun j => j.elim0, hf, fun t ht => hz t ht, by simp⟩
  | succ n ih =>
    intro f hf hf0 F hF hsum
    by_cases hz : ∃ a : ℂ, ‖a‖ ≤ r ∧ f a = 0
    · obtain ⟨a, har, ha⟩ := hz
      have haF : a ∈ F := hF a har ha
      have hgdiff : Differentiable ℂ (dslope f a) := differentiable_dslope hf a
      have hg0 : dslope f a ≠ 0 := dslope_ne_zero hf0 ha
      have hfe : ∀ t : ℂ, f t = (t - a) * dslope f a t := eq_sub_mul_dslope ha
      have hFg : ∀ b : ℂ, ‖b‖ ≤ r → dslope f a b = 0 → b ∈ F := fun b hb hgb =>
        hF b hb (by rw [hfe b, hgb, mul_zero])
      have hkey : ∑ b ∈ F, (analyticOrderAt f b).toNat
          = (∑ b ∈ F, (analyticOrderAt (dslope f a) b).toNat) + 1 := by
        rw [← Finset.sum_erase_add F (fun b => (analyticOrderAt f b).toNat) haF,
          ← Finset.sum_erase_add F (fun b => (analyticOrderAt (dslope f a) b).toNat) haF]
        have hterm : ∀ b ∈ F.erase a,
            (analyticOrderAt f b).toNat = (analyticOrderAt (dslope f a) b).toNat := by
          intro b hb
          rw [analyticOrderAt_dslope_of_ne hf ha (Finset.ne_of_mem_erase hb)]
        have hat : (analyticOrderAt f a).toNat = (analyticOrderAt (dslope f a) a).toNat + 1 := by
          rw [analyticOrderAt_dslope_self hf ha,
            ENat.toNat_add (by simp) (analyticOrderAt_ne_top hgdiff hg0 a)]
          simp [Nat.add_comm]
        rw [Finset.sum_congr rfl hterm, hat]
        omega
      obtain ⟨k, a', g, hak, hgd, hgne, hgprod⟩ :=
        ih (dslope f a) hgdiff hg0 F hFg (by omega)
      refine ⟨k + 1, Fin.cons a a', g, ?_, hgd, hgne, ?_⟩
      · intro j
        refine Fin.cases ?_ ?_ j
        · simpa using har
        · intro i; simpa using hak i
      · intro t
        rw [Fin.prod_univ_succ]
        simp only [Fin.cons_zero, Fin.cons_succ]
        rw [hfe t, hgprod t]
        ring
    · push Not at hz
      exact ⟨0, Fin.elim0, f, fun j => j.elim0, hf, fun t ht => hz t ht, by simp⟩

/-- **The local Weierstrass factorization.**  An entire function that is not identically zero and
has no zero on the circle `‖t‖ = r` carries a `PacketFactor`: it is the monic polynomial of its
zeros in the open disc, listed with multiplicity, times an entire function with no zero on the
closed disc.  This is the analytic input `lem:app-root-convergence` was stated against. -/
theorem exists_packetFactor (hf : Differentiable ℂ f) (hf0 : f ≠ 0) {r : ℝ} (hr : 0 < r)
    (hsphere : ∀ t : ℂ, ‖t‖ = r → f t ≠ 0) :
    ∃ k : ℕ, Nonempty (PacketFactor f r k) := by
  classical
  obtain ⟨k, a, g, hak, hgd, hgne, hgprod⟩ :=
    exists_prod_factor r (∑ b ∈ (finite_zeros hf hf0 r).toFinset, (analyticOrderAt f b).toNat)
      f hf hf0 (finite_zeros hf hf0 r).toFinset
      (fun b hb hfb => by simp only [Set.Finite.mem_toFinset]; exact ⟨hb, hfb⟩) le_rfl
  have hroot0 : ∀ j, f (a j) = 0 := by
    intro j
    rw [hgprod (a j), Finset.prod_eq_zero (Finset.mem_univ j) (by simp), zero_mul]
  refine ⟨k, ⟨{ radius_pos := hr
                root := a
                cofactor := g
                root_mem_ball := ?_
                cofactor_differentiable := hgd
                cofactor_ne_zero := hgne
                eq_prod := hgprod }⟩⟩
  intro j
  rcases lt_or_eq_of_le (hak j) with h | h
  · exact h
  · exact absurd (hroot0 j) (hsphere _ h)

/-! ### The pencil and its approximants

`lem:app-root-convergence` needs the factorization on both sides of the limit: for `H_z` of
`eq:app-Hz` and for the approximants `H_{N,z}` of `eq:app-approximants`.  Both are entire and
both take the value `1` at the origin, so neither is identically zero and the contour condition
is all that is left to check. -/

/-- `H_z(0) = 1`. -/
theorem edreiH_zero (γ : ℝ) (α β : ℕ → ℝ) (z : ℂ) : edreiH γ α β z 0 = 1 := by
  have hA0 : edreiA γ α 0 = 1 := by simp [edreiA, linTProd]
  have hC0 : edreiC β 0 = 1 := by simp [edreiC, linTProd]
  simp [edreiH, hA0, hC0]

/-- `H_{N,z}(0) = 1`. -/
theorem edreiHApprox_zero (γ : ℝ) (α β : ℕ → ℝ) (N : ℕ) (z : ℂ) :
    edreiHApprox γ α β N z 0 = 1 := by
  have hA0 : edreiAApprox γ α N 0 = 1 := by simp [edreiAApprox, linTProdApprox]
  have hC0 : edreiCApprox β N 0 = 1 := by simp [edreiCApprox, linTProdApprox]
  simp [edreiHApprox, hA0, hC0]

theorem differentiable_edreiH {α β : ℕ → ℝ} (hα : Summable fun i ↦ |α i|)
    (hβ : Summable fun j ↦ |β j|) (γ : ℝ) (z : ℂ) : Differentiable ℂ (edreiH γ α β z) :=
  fun t => (((differentiable_edreiC hβ) t).const_mul _).add
    (((differentiable_edreiA hα γ) t).const_mul _)

theorem differentiable_edreiHApprox (γ : ℝ) (α β : ℕ → ℝ) (N : ℕ) (z : ℂ) :
    Differentiable ℂ (edreiHApprox γ α β N z) :=
  fun t => (((differentiable_edreiCApprox β N) t).const_mul _).add
    (((differentiable_edreiAApprox γ α N) t).const_mul _)

/-- **The hypothesis of `lem:app-root-convergence`, discharged for the pencil.**  A contour that
carries no zero of `H_z` is all that is needed: the packet, the cofactor and the factorization
come from `exists_packetFactor`. -/
theorem exists_packetFactor_edreiH {α β : ℕ → ℝ} (hα : Summable fun i ↦ |α i|)
    (hβ : Summable fun j ↦ |β j|) (γ : ℝ) (z : ℂ) {r : ℝ} (hr : 0 < r)
    (hsphere : ∀ t : ℂ, ‖t‖ = r → edreiH γ α β z t ≠ 0) :
    ∃ k : ℕ, Nonempty (PacketFactor (edreiH γ α β z) r k) := by
  refine exists_packetFactor (differentiable_edreiH hα hβ γ z) ?_ hr hsphere
  intro h
  have := edreiH_zero γ α β z
  rw [h] at this
  simp at this

/-- The same for the approximants `H_{N,z}`, which is the other side of the limit in
`eq:app-Weierstrass-convergence`. -/
theorem exists_packetFactor_edreiHApprox (γ : ℝ) (α β : ℕ → ℝ) (N : ℕ) (z : ℂ) {r : ℝ}
    (hr : 0 < r) (hsphere : ∀ t : ℂ, ‖t‖ = r → edreiHApprox γ α β N z t ≠ 0) :
    ∃ k : ℕ, Nonempty (PacketFactor (edreiHApprox γ α β N z) r k) := by
  refine exists_packetFactor (differentiable_edreiHApprox γ α β N z) ?_ hr hsphere
  intro h
  have := edreiHApprox_zero γ α β N z
  rw [h] at this
  simp at this


/-! ### The residue at a simple pole

`Deformation.lean` deforms a contour past a cluster of simple poles without evaluating any
single residue: the principal parts are subtracted and Cauchy--Goursat is applied to the
annulus.  `eq:app-packet-extraction` is written in small circles about the roots, so the value
of one such circle is needed as well.  It is the same two ingredients in a different order:
subtracting the principal part leaves a removable singularity, and what is left integrates to
zero over the disc. -/

/-- **A simple pole on a small circle about itself.**  If `g` is holomorphic on a punctured disc
about `w` and `(z - w) g(z) → b`, then `∮_{|z - w| = ε} g = 2πi b` for every `ε` below the radius
of the disc.  This is the residue evaluation the small circles of `eq:app-packet-extraction`
carry. -/
theorem circleIntegral_of_simplePole {g : ℂ → ℂ} {w b : ℂ} {ε δ : ℝ} (hε : 0 < ε) (hεδ : ε < δ)
    (hg : DifferentiableOn ℂ g (Metric.ball w δ \ {w}))
    (hres : Tendsto (fun z => (z - w) * g z) (𝓝[≠] w) (𝓝 b)) :
    (∮ z in C(w, ε), g z) = 2 * π * I * b := by
  have hδ : 0 < δ := hε.trans hεδ
  have hball : Metric.ball w δ ∈ 𝓝 w := Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ)
  obtain ⟨H, hHdiff, hHval⟩ : ∃ H : ℂ → ℂ, DifferentiableOn ℂ H (Metric.ball w δ) ∧
      ∀ z, z ≠ w → H z = g z - b / (z - w) :=
    ⟨Function.update (fun z => g z - b / (z - w)) w
        (limUnder (𝓝[≠] w) fun z => g z - b / (z - w)),
      differentiableOn_update_sub_principalPart hball hg hres,
      fun z hz => Function.update_of_ne hz _ _⟩
  have hHat : ∀ z ∈ Metric.ball w δ, DifferentiableAt ℂ H z := fun z hz =>
    hHdiff.differentiableAt (Metric.isOpen_ball.mem_nhds hz)
  have hsub : Metric.closedBall w ε ⊆ Metric.ball w δ := Metric.closedBall_subset_ball hεδ
  have hHcont : ContinuousOn H (Metric.closedBall w ε) := fun z hz =>
    ((hHat z (hsub hz)).continuousAt).continuousWithinAt
  have hHzero : (∮ z in C(w, ε), H z) = 0 :=
    Complex.circleIntegral_eq_zero_of_differentiable_on_off_countable hε.le Set.countable_empty
      hHcont fun z hz => hHat z (hsub (Metric.ball_subset_closedBall hz.1))
  have hne : ∀ z ∈ Metric.sphere w ε, z ≠ w := by
    intro z hz hzw
    rw [Metric.mem_sphere, hzw, dist_self] at hz
    exact hε.ne hz
  have hEq : EqOn g (fun z => H z + b / (z - w)) (Metric.sphere w ε) := by
    intro z hz
    change g z = H z + b / (z - w)
    rw [hHval z (hne z hz)]
    ring
  have hint1 : CircleIntegrable H w ε :=
    (hHcont.mono Metric.sphere_subset_closedBall).circleIntegrable hε.le
  have hint2 : CircleIntegrable (fun z => b / (z - w)) w ε := by
    refine ContinuousOn.circleIntegrable hε.le
      (continuousOn_const.div (continuousOn_id.sub continuousOn_const) fun z hz => ?_)
    exact sub_ne_zero.2 (hne z hz)
  rw [circleIntegral.integral_congr hε.le hEq, circleIntegral.integral_add hint1 hint2, hHzero,
    zero_add,
    show (fun z : ℂ => b / (z - w)) = fun z : ℂ => b • (z - w)⁻¹ from
      funext fun z => by rw [smul_eq_mul, div_eq_mul_inv],
    circleIntegral.integral_smul,
    circleIntegral.integral_sub_inv_of_mem_ball (Metric.mem_ball_self hε), smul_eq_mul]
  ring

/-! ### Summing over assignments of variables to roots

The all-residue term of `torusIntegral_deform_split` runs over every assignment
`v : Fin k → Fin N` of contour variables to marked points.  An assignment that repeats a point
contributes nothing, and the remaining ones fall into orbits of `k!` under permuting the
variables, one orbit per `k`-subset, which is the `k!` of `eq:app-andreief`. -/

/-- The injective assignments. -/
def injSelections (k N : ℕ) : Finset (Fin k → Fin N) :=
  Finset.univ.filter fun v => Function.Injective v

@[simp] theorem mem_injSelections {k N : ℕ} {v : Fin k → Fin N} :
    v ∈ injSelections k N ↔ Function.Injective v := by
  simp [injSelections]

/-- Every injective assignment is an increasing one composed with a permutation, uniquely, and
`Tuple.sort` produces the factorization. -/
theorem sum_injSelections_eq {k N : ℕ} (Ψ : (Fin k → Fin N) → ℂ) :
    (∑ v ∈ injSelections k N, Ψ v)
      = ∑ q ∈ (increasingSelections k N) ×ˢ (Finset.univ : Finset (Equiv.Perm (Fin k))),
          Ψ (q.1 ∘ ⇑q.2) := by
  have hcancel : ∀ (u : Fin k → Fin N) (σ : Equiv.Perm (Fin k)), (u ∘ ⇑σ) ∘ ⇑σ⁻¹ = u := by
    intro u σ
    rw [Function.comp_assoc, ← Equiv.Perm.coe_mul, mul_inv_cancel, Equiv.Perm.coe_one,
      Function.comp_id]
  refine Finset.sum_nbij'
    (fun v => (v ∘ ⇑(Tuple.sort v), (Tuple.sort v)⁻¹))
    (fun q => q.1 ∘ ⇑q.2) ?_ ?_ ?_ ?_ ?_
  · intro v hv
    rw [mem_injSelections] at hv
    rw [Finset.mem_product]
    exact ⟨mem_increasingSelections.mpr ((Tuple.monotone_sort v).strictMono_of_injective
      (hv.comp (Tuple.sort v).injective)), Finset.mem_univ _⟩
  · rintro ⟨s, τ⟩ hq
    rw [Finset.mem_product, mem_increasingSelections] at hq
    exact mem_injSelections.mpr (hq.1.injective.comp τ.injective)
  · intro v _
    exact hcancel v (Tuple.sort v)
  · rintro ⟨s, τ⟩ hq
    rw [Finset.mem_product, mem_increasingSelections] at hq
    have hs : StrictMono s := hq.1
    have h1 : (s ∘ ⇑τ) ∘ ⇑(Tuple.sort (s ∘ ⇑τ)) = s := by
      rw [Tuple.comp_perm_comp_sort_eq_comp_sort,
        Tuple.sort_eq_refl_iff_monotone.mpr hs.monotone, Equiv.coe_refl, Function.comp_id]
    have h2 : (s ∘ ⇑τ) ∘ ⇑τ⁻¹ = s := hcancel s τ
    have hinj : Function.Injective (s ∘ ⇑τ) := hs.injective.comp τ.injective
    have hsort : Tuple.sort (s ∘ ⇑τ) = τ⁻¹ :=
      Equiv.ext fun a => hinj (congrFun (h1.trans h2.symm) a)
    rw [hsort, h2, inv_inv]
  · intro v _
    rw [hcancel v (Tuple.sort v)]

/-- **The `k!` of `eq:app-andreief`.**  A term that vanishes on repeated assignments and is
invariant under permuting the variables sums over all assignments to `k!` times its sum over the
increasing ones. -/
theorem sum_eq_factorial_mul_sum_increasing {k N : ℕ} (Ψ : (Fin k → Fin N) → ℂ)
    (hvanish : ∀ v : Fin k → Fin N, ¬ Function.Injective v → Ψ v = 0)
    (hinv : ∀ (v : Fin k → Fin N) (τ : Equiv.Perm (Fin k)), Ψ (v ∘ ⇑τ) = Ψ v) :
    (∑ v : Fin k → Fin N, Ψ v)
      = (Nat.factorial k : ℂ) * ∑ s ∈ increasingSelections k N, Ψ s := by
  calc (∑ v : Fin k → Fin N, Ψ v)
      = ∑ v ∈ injSelections k N, Ψ v := by
        refine (Finset.sum_subset (Finset.subset_univ _) ?_).symm
        intro v _ hv
        rw [mem_injSelections] at hv
        exact hvanish v hv
    _ = ∑ q ∈ (increasingSelections k N) ×ˢ (Finset.univ : Finset (Equiv.Perm (Fin k))),
          Ψ (q.1 ∘ ⇑q.2) := sum_injSelections_eq Ψ
    _ = ∑ s ∈ increasingSelections k N, ∑ τ : Equiv.Perm (Fin k), Ψ (s ∘ ⇑τ) :=
        Finset.sum_product _ _ _
    _ = ∑ s ∈ increasingSelections k N, (Nat.factorial k : ℂ) * Ψ s := by
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [Finset.sum_congr rfl fun τ (_ : τ ∈ Finset.univ) => hinv s τ, Finset.sum_const,
          Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
    _ = (Nat.factorial k : ℂ) * ∑ s ∈ increasingSelections k N, Ψ s :=
        (Finset.mul_sum _ _ _).symm

/-! ### The residue term of `eq:app-packet-extraction` -/

/-- The value the all-residue term of `eq:app-packet-extraction` carries at the assignment `v`:
`Δ(ζ ∘ v)^2` times the product of the one-variable residues. -/
noncomputable def rootTerm {k N : ℕ} (n : ℤ) (p : ℂ) (A C : Polynomial ℂ) (ζ : Fin N → ℂ)
    (v : Fin k → Fin N) : ℂ :=
  vandermondeProd (ζ ∘ v) ^ 2 * ∏ ν, ζ (v ν) ^ (-n - (k : ℤ)) / (p * symbolDeriv A C (ζ (v ν)))

/-- An assignment that uses one root twice contributes nothing: `Δ(ζ ∘ v)^2` vanishes. -/
theorem rootTerm_of_not_injective {k N : ℕ} (n : ℤ) (p : ℂ) (A C : Polynomial ℂ)
    (ζ : Fin N → ℂ) {v : Fin k → Fin N} (hv : ¬ Function.Injective v) :
    rootTerm n p A C ζ v = 0 := by
  have hcomp : ¬ Function.Injective (ζ ∘ v) := fun h =>
    hv fun x y hxy => h (by simp only [Function.comp_apply, hxy])
  rw [rootTerm, vandermondeProd_comp_eq_zero_of_not_injective ζ hcomp]
  simp

/-- Permuting the variables leaves the residue term unchanged: `Δ^2` is symmetric and the
one-variable residues are multiplied in any order. -/
theorem rootTerm_comp_perm {k N : ℕ} (n : ℤ) (p : ℂ) (A C : Polynomial ℂ) (ζ : Fin N → ℂ)
    (v : Fin k → Fin N) (τ : Equiv.Perm (Fin k)) :
    rootTerm n p A C ζ (v ∘ ⇑τ) = rootTerm n p A C ζ v := by
  have hV : vandermondeProd (ζ ∘ (v ∘ ⇑τ)) ^ 2 = vandermondeProd (ζ ∘ v) ^ 2 := by
    rw [show ζ ∘ (v ∘ ⇑τ) = (ζ ∘ v) ∘ ⇑τ from rfl, vandermondeProd_comp_perm]
    rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with h | h <;>
      simp only [h, Units.val_one, Units.val_neg, Int.cast_one, Int.cast_neg] <;> ring
  have hP : (∏ ν, ζ ((v ∘ ⇑τ) ν) ^ (-n - (k : ℤ)) / (p * symbolDeriv A C (ζ ((v ∘ ⇑τ) ν))))
      = ∏ ν, ζ (v ν) ^ (-n - (k : ℤ)) / (p * symbolDeriv A C (ζ (v ν))) := by
    simpa [Function.comp] using
      Equiv.prod_comp τ fun ν => ζ (v ν) ^ (-n - (k : ℤ)) / (p * symbolDeriv A C (ζ (v ν)))
  rw [rootTerm, rootTerm, hV, hP]

/-! ### `hres` reduced to the small circles

`AndreiefRep.det_staircase_eq_root_subset` consumes the residue evaluation `hres` of
`prop:root-subset` as a hypothesis.  What follows derives it from the `k` deformations of
`Closures.torusIntegral_deform_split`, one small-circle evaluation per assignment of variables
to roots, and the vanishing of the outer terms as the enlarged contour grows. -/

/-- **The all-residue term evaluates the `k`-subset sum.**  Three inputs: the one-variable
deformation at all large enough outer radii, the value of the `k`-fold small-circle integral at
each assignment, and the outer remainder tending to zero.  The `k!` appears because each
`k`-subset is met once per assignment of its roots to the variables, and a repeated root
contributes nothing.

The deformation is asked for eventually in `R` rather than at every `R`, which is all the
`atTop` limit consumes: at a radius below the packet the enlarged contour separates none of
the roots from the origin, and `eq:app-packet-extraction` asserts nothing there. -/
theorem circleIntegralPow_eq_rootTerm_sum {k N : ℕ} {n : ℤ} {p : ℂ} {A C : Polynomial ℂ}
    {ρ ε : ℝ} {ζ : Fin N → ℂ} {G : (Fin k → ℂ) → ℂ}
    (hdef : ∀ᶠ R : ℝ in atTop, Closures.DeformStep G ζ ρ R ε)
    (hsmall : ∀ v : Fin k → Fin N,
      (∯ t in T(fun a => ζ (v a), fun _ => ε), G t) = (2 * π * I) ^ k * rootTerm n p A C ζ v)
    (htail : Tendsto (fun R : ℝ =>
        ∑ s ∈ Finset.univ \ Finset.univ.map (Closures.allResidueEmbedding k N),
          Closures.mixSign s * ∯ t in T(Closures.mixCentre ζ s, Closures.mixRadius ρ R ε s), G t)
      atTop (𝓝 0)) :
    circleIntegralPow k ρ G
      = (-1) ^ k * (2 * π * I) ^ k * (Nat.factorial k : ℂ)
        * ∑ s ∈ increasingSelections k N, rootTerm n p A C ζ s := by
  set S : ℂ := (-1) ^ k * (2 * π * I) ^ k * (Nat.factorial k : ℂ)
    * ∑ s ∈ increasingSelections k N, rootTerm n p A C ζ s with hSdef
  have hhead : ((-1 : ℂ) ^ k * ∑ v : Fin k → Fin N,
      ∯ t in T(fun a => ζ (v a), fun _ => ε), G t) = S := by
    rw [hSdef, Finset.sum_congr rfl fun v (_ : v ∈ Finset.univ) => hsmall v, ← Finset.mul_sum,
      sum_eq_factorial_mul_sum_increasing (rootTerm n p A C ζ)
        (fun v hv => rootTerm_of_not_injective n p A C ζ hv)
        (fun v τ => rootTerm_comp_perm n p A C ζ v τ)]
    ring
  have hconst : ∀ᶠ R : ℝ in atTop,
      (∑ s ∈ Finset.univ \ Finset.univ.map (Closures.allResidueEmbedding k N),
        Closures.mixSign s * ∯ t in T(Closures.mixCentre ζ s, Closures.mixRadius ρ R ε s), G t)
        = circleIntegralPow k ρ G - S := by
    filter_upwards [hdef] with R hR
    rw [circleIntegralPow_eq_torusIntegral, Closures.torusIntegral_deform_split hR, ← hhead]
    ring
  have hzero : (0 : ℂ) = circleIntegralPow k ρ G - S :=
    tendsto_nhds_unique (Filter.Tendsto.congr' hconst htail) tendsto_const_nhds
  rw [← sub_eq_zero]
  exact hzero.symm

/-- **`eq:root-subset` from the deformation.**  `det_staircase_eq_root_subset` with its residue
hypothesis discharged: the staircase minor is the sum over `k`-subsets of `𝒜_S ℜ_S^{-n}` once
the small circles are evaluated and the outer terms vanish. -/
theorem det_staircase_eq_root_subset_of_deformation {k N : ℕ} (n : ℤ) {p : ℂ}
    {A C : Polynomial ℂ} {ρ ε : ℝ} {ζ : Fin N → ℂ} {D : ℂ}
    (hζ0 : ∀ ν, ζ ν ≠ 0)
    (hand : D = (-1) ^ (k * (k - 1) / 2) / ((Nat.factorial k : ℂ) * (2 * π * I) ^ k)
        * circleIntegralPow k ρ (fun t => vandermondeProd t ^ 2
            * ∏ a, t a ^ (-n - (k : ℤ)) * pencilSymbol p A C (t a)))
    (hdef : ∀ᶠ R : ℝ in atTop, Closures.DeformStep (fun t : Fin k → ℂ => vandermondeProd t ^ 2
        * ∏ a, t a ^ (-n - (k : ℤ)) * pencilSymbol p A C (t a)) ζ ρ R ε)
    (hsmall : ∀ v : Fin k → Fin N,
      (∯ t in T(fun a => ζ (v a), fun _ => ε), vandermondeProd t ^ 2
          * ∏ a, t a ^ (-n - (k : ℤ)) * pencilSymbol p A C (t a))
        = (2 * π * I) ^ k * rootTerm n p A C ζ v)
    (htail : Tendsto (fun R : ℝ =>
        ∑ s ∈ Finset.univ \ Finset.univ.map (Closures.allResidueEmbedding k N),
          Closures.mixSign s * ∯ t in T((Closures.mixCentre ζ s : Fin k → ℂ),
              (Closures.mixRadius ρ R ε s : Fin k → ℝ)),
            vandermondeProd t ^ 2 * ∏ a, t a ^ (-n - (k : ℤ)) * pencilSymbol p A C (t a))
      atTop (𝓝 0)) :
    D = ∑ s ∈ increasingSelections k N,
          amplitude p A C (ζ ∘ s) * packetProduct (ζ ∘ s) ^ (-n) :=
  det_staircase_eq_root_subset n hζ0 hand
    (circleIntegralPow_eq_rootTerm_sum hdef hsmall htail)

/-! ### The one-variable deformation in small-circle form

`Closures.DeformStep` is stated with a small circle about each marked point;
`Deformation.circleIntegral_deform_of_simplePoles` produces `2πi` times the residues instead.
`circleIntegral_of_simplePole` is the bridge, and `torusIntegral_deform_coord` then carries a
single coordinate of `DeformStep`. -/

/-- The deformation of `prop:app-local-extraction` with the residues written as the small
circles `eq:app-packet-extraction` uses. -/
theorem circleIntegral_deform_smallCircles {ι : Type*} {ρ R ε : ℝ}
    (hρ : 0 < ρ) (hρR : ρ ≤ R) (hε : 0 < ε) {g : ℂ → ℂ}
    (S : Finset ι) (a b : ι → ℂ) (hinj : Set.InjOn a (S : Set ι))
    (hin : ∀ i ∈ S, ρ < ‖a i‖ ∧ ‖a i‖ < R)
    (hcont : ContinuousOn g ((Metric.closedBall 0 R \ Metric.ball 0 ρ) \ a '' (S : Set ι)))
    (hdiff : DifferentiableOn ℂ g ((Metric.ball 0 R \ Metric.closedBall 0 ρ) \ a '' (S : Set ι)))
    (hres : ∀ i ∈ S, Tendsto (fun z => (z - a i) * g z) (𝓝[≠] (a i)) (𝓝 (b i)))
    (hpunct : ∀ i ∈ S, ∃ δ > ε, DifferentiableOn ℂ g (Metric.ball (a i) δ \ {a i})) :
    (∮ z in C(0, ρ), g z) = (∮ z in C(0, R), g z) - ∑ i ∈ S, ∮ z in C(a i, ε), g z := by
  classical
  have hsmall : ∀ i ∈ S, (∮ z in C(a i, ε), g z) = 2 * π * I * b i := by
    intro i hi
    obtain ⟨δ, hδε, hgδ⟩ := hpunct i hi
    exact circleIntegral_of_simplePole hε hδε hgδ (hres i hi)
  rw [Finset.sum_congr rfl hsmall, ← Finset.mul_sum,
    circleIntegral_deform_of_simplePoles hρ hρR S a b hinj hin hcont hdiff hres]
  ring

/-- The integrand with every contour but the `a`-th integrated out.  `DeformStep` moves one
contour at a time, and this is the function it moves it in. -/
noncomputable def partialIntegrand {n : ℕ} (G : (Fin (n + 1) → ℂ) → ℂ) (a : Fin (n + 1))
    (c : Fin (n + 1) → ℂ) (r : Fin (n + 1) → ℝ) (x : ℂ) : ℂ :=
  ∯ y in T(c ∘ a.succAbove, r ∘ a.succAbove), G (a.insertNth x y)

/-- **`Closures.DeformStep`, reduced to the partially integrated integrand.**  With every
configuration torus-integrable, and the partially integrated integrand regular on the closed
annulus apart from simple poles at the marked points, the `k`-variable deformation hypothesis
of `eq:app-packet-extraction` holds.  For the Andréief integrand the regularity is what is left
to prove: the poles in one variable are the zeros of the pencil wherever the other contours sit,
because the Vandermonde factor is in the numerator. -/
theorem deformStep_of_partialIntegrand {n N : ℕ} {G : (Fin (n + 1) → ℂ) → ℂ} {ζ : Fin N → ℂ}
    {ρ R ε : ℝ} (hρ : 0 < ρ) (hρR : ρ ≤ R) (hε : 0 < ε) (hζ : Function.Injective ζ)
    (hin : ∀ i : Fin N, ρ < ‖ζ i‖ ∧ ‖ζ i‖ < R)
    (hint : ∀ (c : Fin (n + 1) → ℂ) (r : Fin (n + 1) → ℝ), TorusIntegrable G c r)
    (hcont : ∀ (a : Fin (n + 1)) (c : Fin (n + 1) → ℂ) (r : Fin (n + 1) → ℝ),
      ContinuousOn (partialIntegrand G a c r)
        ((Metric.closedBall 0 R \ Metric.ball 0 ρ) \ Set.range ζ))
    (hdiff : ∀ (a : Fin (n + 1)) (c : Fin (n + 1) → ℂ) (r : Fin (n + 1) → ℝ),
      DifferentiableOn ℂ (partialIntegrand G a c r)
        ((Metric.ball 0 R \ Metric.closedBall 0 ρ) \ Set.range ζ))
    (hpole : ∀ (a : Fin (n + 1)) (c : Fin (n + 1) → ℂ) (r : Fin (n + 1) → ℝ),
      ∃ b : Fin N → ℂ, ∀ i : Fin N,
        Tendsto (fun x => (x - ζ i) * partialIntegrand G a c r x) (𝓝[≠] (ζ i)) (𝓝 (b i)))
    (hpunct : ∀ (a : Fin (n + 1)) (c : Fin (n + 1) → ℂ) (r : Fin (n + 1) → ℝ) (i : Fin N),
      ∃ δ > ε, DifferentiableOn ℂ (partialIntegrand G a c r) (Metric.ball (ζ i) δ \ {ζ i})) :
    Closures.DeformStep G ζ ρ R ε := by
  classical
  intro a c r _ hc hr
  refine Closures.torusIntegral_deform_coord G ζ ρ R ε a c r hc hr (hint c r) (hint c _)
    (fun i => hint _ _) ?_
  obtain ⟨b, hb⟩ := hpole a c r
  have himage : ζ '' ((Finset.univ : Finset (Fin N)) : Set (Fin N)) = Set.range ζ := by
    rw [Finset.coe_univ, Set.image_univ]
  have hkey := circleIntegral_deform_smallCircles hρ hρR hε (Finset.univ : Finset (Fin N)) ζ b
    (by rw [Finset.coe_univ]; exact hζ.injOn) (fun i _ => hin i)
    (by rw [himage]; exact hcont a c r) (by rw [himage]; exact hdiff a c r)
    (fun i _ => hb i) (fun i _ => hpunct a c r i)
  exact hkey

/-! ### The small-circle evaluation at rank one

`hsmall` is a hypothesis of `circleIntegralPow_eq_rootTerm_sum`, so it is worth knowing that it
holds somewhere.  At `k = 1` the torus integral is a circle integral,
`circleIntegral_of_simplePole` evaluates it, and `eq:app-residue-cancellation` turns
`C(ζ)/H_p'(ζ)` into `1/(p f'(ζ))`, which is what `rootTerm` carries. -/

/-- **`hsmall` at rank one.**  The small circle about a simple zero `ζ` of the pencil, isolated
in a disc of radius `δ > ε` that also misses the origin, integrates the Andréief integrand of
`eq:app-andreief` to `2πi` times the residue term of `eq:root-subset`. -/
theorem smallCircle_rank_one {N : ℕ} (n : ℤ) {p : ℂ} {A C : Polynomial ℂ} {ε δ : ℝ}
    {ζ : Fin N → ℂ} (hε : 0 < ε) (hεδ : ε < δ) (v : Fin 1 → Fin N)
    (hζ0 : ζ (v 0) ≠ 0)
    (hroot : (hpPoly p A C).eval (ζ (v 0)) = 0)
    (hC : C.eval (ζ (v 0)) ≠ 0)
    (hd0 : (hpPoly p A C).derivative.eval (ζ (v 0)) ≠ 0)
    (hpunct : ∀ z ∈ Metric.ball (ζ (v 0)) δ, z ≠ ζ (v 0) →
      z ≠ 0 ∧ (hpPoly p A C).eval z ≠ 0) :
    (∯ t in T(fun a => ζ (v a), fun _ => ε), vandermondeProd t ^ 2
        * ∏ a, t a ^ (-n - ((1 : ℕ) : ℤ)) * pencilSymbol p A C (t a))
      = (2 * π * I) ^ (1 : ℕ) * rootTerm n p A C ζ v := by
  set w : ℂ := ζ (v 0) with hw
  set m : ℤ := -n - ((1 : ℕ) : ℤ) with hm
  set g : ℂ → ℂ := fun z => z ^ m * pencilSymbol p A C z with hg
  -- the torus integral is a circle integral, and the Vandermonde factor is empty
  have hdim : (∯ t in T(fun a => ζ (v a), fun _ => ε), vandermondeProd t ^ 2
      * ∏ a, t a ^ m * pencilSymbol p A C (t a)) = ∮ z in C(w, ε), g z := by
    rw [torusIntegral_dim1]
    refine circleIntegral.integral_congr hε.le fun z _ => ?_
    simp [vandermondeProd, hg]
  -- the pencil, as a function, and its derivative at the root
  have hfun : pencilFun (fun x => A.eval x) (fun x => C.eval x) p
      = fun x => (hpPoly p A C).eval x := funext fun x => pencilFun_polynomial p A C x
  have hd : HasDerivAt (pencilFun (fun x => A.eval x) (fun x => C.eval x) p)
      ((hpPoly p A C).derivative.eval w) w := by
    rw [hfun]
    exact (hpPoly p A C).hasDerivAt w
  have hHw : pencilFun (fun x => A.eval x) (fun x => C.eval x) p w = 0 := by
    rw [pencilFun_polynomial]
    exact hroot
  -- a simple pole with residue `ζ^m C(ζ)/H_p'(ζ)`
  have hres : Tendsto (fun z => (z - w) * g z) (𝓝[≠] w)
      (𝓝 (w ^ m * C.eval w / (hpPoly p A C).derivative.eval w)) := by
    have h := tendsto_pencilKernel_residue (A := fun x => A.eval x) (C := fun x => C.eval x)
      (by fun_prop) (z := p) m hζ0 hHw hd hd0
    refine h.congr fun z => ?_
    simp [hg]
  -- regularity on the punctured disc
  have hgdiff : DifferentiableOn ℂ g (Metric.ball w δ \ {w}) := by
    intro z hz
    obtain ⟨hz0, hzH⟩ := hpunct z hz.1 (by simpa using hz.2)
    refine DifferentiableAt.differentiableWithinAt ?_
    refine (differentiableAt_zpow.mpr (Or.inl hz0)).mul ?_
    exact (Polynomial.differentiableAt (p := C) (x := z)).div
      (Polynomial.differentiableAt (p := hpPoly p A C) (x := z)) hzH
  rw [hdim, circleIntegral_of_simplePole hε hεδ hgdiff hres, rootTerm]
  have hV : vandermondeProd (ζ ∘ v) ^ 2 = 1 := by simp [vandermondeProd]
  have hP : (∏ ν, ζ (v ν) ^ m / (p * symbolDeriv A C (ζ (v ν))))
      = w ^ m / (p * symbolDeriv A C w) := by rw [Fin.prod_univ_one]
  rw [hV, hP, mul_div_assoc, eval_div_derivative_hpPoly hroot hC, div_eq_mul_inv]
  ring

end EdreiClass.LocalFactor
