/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johnny Shields
-/
import NewtonBoundary.PacketExpansion
import Shields.Analysis.Complex.ArgumentPrinciple.Analytic
import Shields.Analysis.Complex.WeierstrassPreparation

/-!
# `PacketData` is constructed, not assumed

Formalizes `shields-2026-toeplitz-newton-boundary.tex`, appendix A (`app:Newton-proof`), the
passage from `hyp:appNF-packet` to `eq:appNF-Weierstrass`, `eq:appNF-B` and
`eq:appNF-local-ratio`:

> Put `t = τ(1-x)`.  By Weierstrass preparation, after shrinking `Π` and `V` if necessary,
> `Q(τ(1-x),u) = U(x,u)W(x,u)` where `U(0,0) ≠ 0`.  Absorb the unit into the numerator:
> `B := N/U`.  Then locally `F = B/W`.

`PacketExpansion.PacketData` bundles what that passage *produces* — the zeros and the analytic
numerator `B` — and had been taken as the hypothesis itself.  Here it is derived.
`PacketHypothesis` states clauses (2) and (3) of `hyp:appNF-packet` at a fixed parameter, on a
pair `(N, Q)` of analytic functions, and nothing else; `PacketHypothesis.exists_packetData`
produces a `PacketData` whose `F` **is** `N/Q`.

Nothing several-variable is used, because nothing several-variable is needed: `PacketData`
carries no parameter.  The factorization is `Shields.exists_zeroFactor` on the disc `V`, which
is the analytic Weierstrass preparation of `eq:appNF-Weierstrass` read at one parameter value —
`W` is the monic factor `∏(t - aᵢ)` and `U` is the zero-free `g`.  Clause (2) enters as
`Shields.zeroCount`, the multiplicity-counted zero count, so a packet in collision is covered
with no case split; clause (3) enters as non-vanishing of `Q` on the rest of the closed disc,
which is what makes `g` zero-free there and `B = N/g` analytic.

The ambient set shrinks to `\{z ∈ A : g z ≠ 0\}`, which is the appendix's "after shrinking `Π`
and `V` if necessary" and still contains `\{|t| ≤ R\}`.

Sorry-free.
-/

namespace NewtonBoundary

open Complex Metric Finset

open scoped Real

/-! ### A list helper -/

/-- A product over an index range against `List.getD` is the product over the list. -/
theorem prod_range_getD {α M : Type*} [CommMonoid M] (l : List α) (f : α → M) (d : α) :
    ∏ i ∈ Finset.range l.length, f (l.getD i d) = (l.map f).prod := by
  induction l with
  | nil => simp
  | cons x t ih =>
      rw [List.length_cons, Finset.prod_range_succ', List.map_cons, List.prod_cons]
      simp only [List.getD_cons_zero, List.getD_cons_succ]
      rw [ih, mul_comm]

/-! ### The hypothesis -/

/-- **`hyp:appNF-packet`, clauses (2) and (3), at one parameter value.**

`N` and `Q` are the numerator and denominator of `eq:appNF-F`, analytic on the ambient open set
`A`; `ρ` is the radius of the coefficient contour, `R ≥ ρ` the outer radius, and
`V = ball τ rV` the isolating disc, which sits strictly between the two contours.  Clause (2)
is `hcount`, that `Q` has exactly `r` zeros in `V` counted with multiplicity; clause (3) is
`houter`, that `Q` vanishes nowhere else in `\{|t| ≤ R\}`, so `F = N/Q` is holomorphic there
off `V` and neither boundary carries a pole. -/
structure PacketHypothesis where
  /-- The ambient open set. -/
  A : Set ℂ
  /-- The packet center. -/
  τ : ℂ
  /-- The order of the packet. -/
  r : ℕ
  /-- The radius of the coefficient contour `Γ₀`. -/
  ρ : ℝ
  /-- The outer radius. -/
  R : ℝ
  /-- The radius of the isolating disc `V`. -/
  rV : ℝ
  /-- The numerator of `eq:appNF-F`. -/
  N : ℂ → ℂ
  /-- The denominator of `eq:appNF-F`. -/
  Q : ℂ → ℂ
  hA : IsOpen A
  hρ : 0 < ρ
  hρR : ρ ≤ R
  hrV : 0 < rV
  hN : AnalyticOnNhd ℂ N A
  hQ : AnalyticOnNhd ℂ Q A
  hAsub : closedBall (0 : ℂ) R ⊆ A
  hsmall : closedBall τ rV ⊆ ball (0 : ℂ) R \ closedBall (0 : ℂ) ρ
  /-- Clause (2): exactly `r` zeros in `V`, counted with multiplicity. -/
  hcount : Shields.zeroCount Q τ rV = r
  /-- Clause (3): no other zero of `Q` in the closed outer disc, so no pole of `F` there. -/
  houter : ∀ z ∈ closedBall (0 : ℂ) R, z ∉ ball τ rV → Q z ≠ 0

namespace PacketHypothesis

variable (P : PacketHypothesis)

theorem disc_subset : closedBall P.τ P.rV ⊆ P.A :=
  fun _ hz => P.hAsub (ball_subset_closedBall (P.hsmall hz).1)

theorem ne_zero_on_sphere : ∀ z ∈ sphere P.τ P.rV, P.Q z ≠ 0 := by
  intro z hz
  refine P.houter z (ball_subset_closedBall (P.hsmall (sphere_subset_closedBall hz)).1) ?_
  intro hmem
  rw [mem_sphere] at hz
  exact absurd (mem_ball.mp hmem) (by rw [hz]; exact lt_irrefl _)

/-- **The passage from `hyp:appNF-packet` to `eq:appNF-local-ratio`.**  The packet hypothesis
produces the data `PacketData` bundles, and the local ratio `B/∏(t - aᵢ)` **is** `N/Q` on the
ambient set — an identity, not an approximation, because `g` absorbs the Weierstrass unit and
nothing of the packet is left in it. -/
theorem exists_packetData :
    ∃ D : PacketData, D.τ = P.τ ∧ D.r = P.r ∧ D.ρ = P.ρ ∧ D.R = P.R ∧ D.rV = P.rV ∧
      D.A ⊆ P.A ∧ (∀ t ∈ D.A, D.F t = P.N t / P.Q t) := by
  classical
  obtain ⟨s, g, hsmem, hg, hgne, hfac⟩ :=
    Shields.exists_zeroFactor P.hrV (P.hQ.mono P.disc_subset) P.ne_zero_on_sphere
  -- the count pins the number of factors
  have hcard : Multiset.card s = P.r := by
    rw [← P.hcount, Shields.zeroCount_eq_card hsmem hg hgne hfac]
  -- the zeros, enumerated
  set a : ℕ → ℂ := fun i => s.toList.getD i P.τ with ha
  have hlen : s.toList.length = P.r := by rw [Multiset.length_toList, hcard]
  have hnode : ∀ i, a i ∈ ball P.τ P.rV := by
    intro i
    by_cases hi : i < s.toList.length
    · have hmem := List.getElem_mem hi
      rw [← List.getD_eq_getElem s.toList P.τ hi] at hmem
      exact hsmem _ (Multiset.mem_toList.mp hmem)
    · rw [ha]
      simp only [List.getD_eq_default _ _ (Nat.not_lt.mp hi)]
      exact mem_ball_self P.hrV
  have hprod : ∀ t : ℂ, ∏ i ∈ Finset.range P.r, (t - a i) = Shields.zeroFactor s t := by
    intro t
    rw [Shields.zeroFactor, ← hlen, ha]
    rw [prod_range_getD s.toList (fun u => t - u) P.τ]
    conv_rhs => rw [← Multiset.coe_toList s]
    rw [Multiset.map_coe, Multiset.prod_coe]
  -- the zero-free factor is analytic on all of `A`
  have hgA : AnalyticOnNhd ℂ g P.A := by
    intro z hz
    by_cases hzV : z ∈ closedBall P.τ P.rV
    · exact hg z hzV
    · have hzf : Shields.zeroFactor s z ≠ 0 :=
        Shields.zeroFactor_ne_zero fun u hu h =>
          hzV (ball_subset_closedBall (h ▸ hsmem u hu))
      have hloc : ∀ᶠ w in nhds z, g w = P.Q w / Shields.zeroFactor s w := by
        have hcont : ContinuousAt (Shields.zeroFactor s) z :=
          (Shields.differentiable_zeroFactor s).continuous.continuousAt
        filter_upwards [hcont.eventually_ne hzf] with w hw
        rw [hfac w, mul_comm, mul_div_assoc, div_self hw, mul_one]
      refine AnalyticAt.congr ?_ (Filter.EventuallyEq.symm hloc)
      exact (P.hQ z hz).div ((Shields.differentiable_zeroFactor s).analyticAt z) hzf
  have hgR : ∀ z ∈ closedBall (0 : ℂ) P.R, g z ≠ 0 := by
    intro z hz hzero
    by_cases hzV : z ∈ closedBall P.τ P.rV
    · exact hgne z hzV hzero
    · exact P.houter z hz (fun h => hzV (ball_subset_closedBall h))
        (by rw [hfac z, hzero, mul_zero])
  -- shrink the ambient set to where the unit is invertible
  set A' : Set ℂ := {z ∈ P.A | g z ≠ 0} with hA'
  have hA'open : IsOpen A' := by
    rw [isOpen_iff_mem_nhds]
    intro z hz
    have hcz : ContinuousAt g z := (hgA z hz.1).continuousAt
    filter_upwards [P.hA.mem_nhds hz.1, hcz.eventually_ne hz.2] with w hw hw2
    exact ⟨hw, hw2⟩
  refine ⟨{ A := A', τ := P.τ, r := P.r, ρ := P.ρ, R := P.R, rV := P.rV, a := a,
            B := fun t => P.N t / g t,
            hA := hA'open, hρ := P.hρ, hρR := P.hρR, hrV := P.hrV,
            hB := ?_, hAsub := ?_, hnode := hnode, hsmall := P.hsmall },
          rfl, rfl, rfl, rfl, rfl, fun z hz => hz.1, ?_⟩
  · exact fun z hz => (P.hN z hz.1).div (hgA z hz.1) hz.2
  · exact fun z hz => ⟨P.hAsub hz, hgR z hz⟩
  · intro t ht
    change P.N t / g t / ∏ i ∈ Finset.range P.r, (t - a i) = P.N t / P.Q t
    rw [hprod t, hfac t, div_div]
    ring_nf

/-- **The deformation, from the paper's hypothesis rather than from a bundle.**  Under
`hyp:appNF-packet` alone the coefficient integral of the *given* meromorphic family `N/Q`
splits as `∮_{|t|=R} = ∮_{Γ₀} + ∮_{∂V}`, at every integer weight.  `PacketData.coeff_deform`
proves this for a bundled packet; here nothing but the hypothesis is assumed, and the
integrand is `N/Q` itself. -/
theorem coeff_deform (m : ℤ) :
    (∮ t in C((0 : ℂ), P.R), P.N t / P.Q t * t ^ m)
      = (∮ t in C((0 : ℂ), P.ρ), P.N t / P.Q t * t ^ m)
        + ∮ t in C(P.τ, P.rV), P.N t / P.Q t * t ^ m := by
  obtain ⟨D, hτ, -, hρ, hR, hrV, -, hF⟩ := P.exists_packetData
  rw [← hτ, ← hρ, ← hR, ← hrV]
  have hball : ∀ t : ℂ, ‖t‖ ≤ D.R → t ∈ D.A := fun t ht =>
    D.hAsub (by rw [mem_closedBall, dist_zero_right]; exact ht)
  have hcongr : ∀ (c : ℂ) (rad : ℝ), 0 ≤ rad → sphere c rad ⊆ D.A →
      (∮ t in C(c, rad), P.N t / P.Q t * t ^ m) = ∮ t in C(c, rad), D.integrand m t := by
    intro c rad hrad hs
    refine circleIntegral.integral_congr hrad fun t ht => ?_
    rw [D.integrand_eq, hF t (hs ht)]
  have hsR : sphere (0 : ℂ) D.R ⊆ D.A := fun t ht => by
    rw [Metric.mem_sphere, dist_zero_right] at ht
    exact hball t ht.le
  have hsρ : sphere (0 : ℂ) D.ρ ⊆ D.A := fun t ht => by
    rw [Metric.mem_sphere, dist_zero_right] at ht
    exact hball t (by rw [ht]; exact D.hρR)
  have hsV : sphere D.τ D.rV ⊆ D.A := fun t ht =>
    hball t (le_of_lt (by
      have := (D.hsmall (sphere_subset_closedBall ht)).1
      rwa [mem_ball, dist_zero_right] at this))
  rw [hcongr _ _ (le_trans D.hρ.le D.hρR) hsR, hcongr _ _ D.hρ.le hsρ,
    hcongr _ _ D.hrV.le hsV]
  exact D.coeff_deform m D.hrV D.hnode D.hsmall

end PacketHypothesis

/-! ### The packet across the parameter space -/

/-- A monic polynomial all of whose roots are `τ` is `(X - τ)^r`.  The centered case is
`Shields.eq_X_pow_of_monic_of_roots_eq_zero`; this is the shift of it, which is the form
clause (1) of `hyp:appNF-packet` takes before the substitution `t = τ(1-x)`. -/
theorem eq_X_sub_C_pow_of_monic_of_roots_eq {W : Polynomial ℂ} (hW : W.Monic) {τ : ℂ}
    (hr : ∀ v ∈ W.roots, v = τ) : W = (Polynomial.X - Polynomial.C τ) ^ W.natDegree := by
  have hcard : Multiset.card W.roots = W.natDegree :=
    (Polynomial.splits_iff_card_roots).mp (IsAlgClosed.splits W)
  have hrep : W.roots = Multiset.replicate W.natDegree τ := by
    rw [Multiset.eq_replicate]
    exact ⟨hcard, hr⟩
  conv_lhs => rw [← Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C hcard]
  rw [hW.leadingCoeff, map_one, one_mul, hrep, Multiset.map_replicate, Multiset.prod_replicate]

/-- **`hyp:appNF-packet` across the parameter polydisc.**  The same center, order, radii and
isolating disc serve every parameter — which is what makes the packet *isolated* in the
appendix's sense and what the asymptotics consume.  `hlog` is the regularity of the family along
the contour, the hypothesis under which the Weierstrass coefficients inherit parameter
dependence. -/
structure PacketFamily (X : Type*) [TopologicalSpace X] where
  /-- The ambient open set. -/
  A : Set ℂ
  /-- The packet center. -/
  τ : ℂ
  /-- The order of the packet. -/
  r : ℕ
  /-- The radius of the coefficient contour `Γ₀`. -/
  ρ : ℝ
  /-- The outer radius. -/
  R : ℝ
  /-- The radius of the isolating disc `V`. -/
  rV : ℝ
  /-- The numerators of `eq:appNF-F`. -/
  N : X → ℂ → ℂ
  /-- The denominators of `eq:appNF-F`. -/
  Q : X → ℂ → ℂ
  hA : IsOpen A
  hρ : 0 < ρ
  hρR : ρ ≤ R
  hrV : 0 < rV
  hN : ∀ u, AnalyticOnNhd ℂ (N u) A
  hQ : ∀ u, AnalyticOnNhd ℂ (Q u) A
  hAsub : closedBall (0 : ℂ) R ⊆ A
  hsmall : closedBall τ rV ⊆ ball (0 : ℂ) R \ closedBall (0 : ℂ) ρ
  /-- Clause (2), at every parameter: exactly `r` zeros in `V`. -/
  hcount : ∀ u, Shields.zeroCount (Q u) τ rV = r
  /-- Clause (3), at every parameter. -/
  houter : ∀ u, ∀ z ∈ closedBall (0 : ℂ) R, z ∉ ball τ rV → Q u z ≠ 0
  /-- Regularity of the family along the contour `∂V`. -/
  hlog : Continuous fun p : X × ℝ =>
    deriv (Q p.1) (circleMap τ rV p.2) / Q p.1 (circleMap τ rV p.2)

namespace PacketFamily

variable {X : Type*} [TopologicalSpace X] (F : PacketFamily X)

/-- Every parameter carries the one-variable packet hypothesis, with the geometry unchanged. -/
def toHypothesis (u : X) : PacketHypothesis where
  A := F.A; τ := F.τ; r := F.r; ρ := F.ρ; R := F.R; rV := F.rV
  N := F.N u; Q := F.Q u
  hA := F.hA; hρ := F.hρ; hρR := F.hρR; hrV := F.hrV
  hN := F.hN u; hQ := F.hQ u
  hAsub := F.hAsub; hsmall := F.hsmall
  hcount := F.hcount u; houter := F.houter u

/-- Every parameter carries a `PacketData`, on the same contours. -/
theorem exists_packetData (u : X) :
    ∃ D : PacketData, D.τ = F.τ ∧ D.r = F.r ∧ D.ρ = F.ρ ∧ D.R = F.R ∧ D.rV = F.rV ∧
      D.A ⊆ F.A ∧ (∀ t ∈ D.A, D.F t = F.N u t / F.Q u t) :=
  (F.toHypothesis u).exists_packetData

/-- **`eq:appNF-Weierstrass`, with parameter dependence.**  The denominator factors as a monic
polynomial of the packet's order times a zero-free unit, at every parameter, and the
coefficients of the polynomial are continuous in the parameter.  `W` is the appendix's
Weierstrass polynomial and the unit is what `eq:appNF-B` absorbs into the numerator.

The parameter space is arbitrary, so `X = ℂ^d` is covered: what is *not* supplied is joint
analyticity of the coefficients in several parameters, hence not the monomial expansion
`eq:appNF-W` itself. -/
theorem exists_weierstrass :
    ∃ W : X → Polynomial ℂ, (∀ u, (W u).Monic) ∧ (∀ u, (W u).natDegree = F.r) ∧
      (∀ u, ∃ g : ℂ → ℂ, AnalyticOnNhd ℂ g (closedBall F.τ F.rV) ∧
        (∀ z ∈ closedBall F.τ F.rV, g z ≠ 0) ∧ ∀ z, F.Q u z = (W u).eval z * g z) ∧
      ∀ k : ℕ, Continuous fun u => (W u).coeff k :=
  Shields.exists_continuous_analytic_preparation F.hrV
    (fun u => (F.hQ u).mono (F.toHypothesis u).disc_subset)
    (fun u => (F.toHypothesis u).ne_zero_on_sphere) F.hlog F.hcount

/-- A root of the Weierstrass polynomial that lies in the outer disc lies in the packet disc:
clause (3) leaves it nowhere else to be. -/
theorem roots_mem_ball {W : X → Polynomial ℂ} {u : X} {g : ℂ → ℂ}
    (hfac : ∀ z, F.Q u z = (W u).eval z * g z) {v : ℂ}
    (hv : v ∈ (W u).roots) (hmem : v ∈ closedBall (0 : ℂ) F.R) : v ∈ ball F.τ F.rV := by
  by_contra hout
  refine F.houter u v hmem hout ?_
  rw [hfac v, Polynomial.isRoot_of_mem_roots hv, zero_mul]

end PacketFamily

end NewtonBoundary
