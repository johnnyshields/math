import Shields.Analysis.Complex.CircleDeformation
import NewtonBoundary.Expansion

/-!
# The isolated packet, and the deformation of its coefficient integral

Formalizes `shields-2026-toeplitz-newton-boundary.tex`, appendix A «Finite Newton-face
classification» (`app:Newton-proof`), `hyp:appNF-packet` and the deformation step of
`prop:app-Newton-expansion`.

`hyp:appNF-packet` is a **hypothesis**, so what it asks for here is a definition: `PacketData`
bundles the data the appendix fixes once — the packet center `τ`, its order `r`, the inner and
outer radii, the disc `V`, the zeros, and the analytic numerator `B` that
`eq:appNF-Weierstrass` produces after the unit is absorbed.  `eq:appNF-local-ratio` is then the
*definition* of `F`, not a further assumption: writing `F = B/∏(t - a_i)` is exactly the
statement that the only poles of `F` inside `|t| ≤ R` are the packet's, with multiplicity.

Proved here:

* `PacketData`, `PacketData.F` — the hypothesis and the local ratio.
* `PacketData.coeff_deform` — **the deformation.**  For every integer weight,

      ∮_{Γ₀} F(t)t^m dt = ∮_{|t|=R} F(t)t^m dt - ∮_{C} F(t)t^m dt,

  with `C` any circle enclosing the packet inside `V`.  This is the residue theorem the
  appendix applies "for each variable", and it is `Shields.circleIntegral_cluster_deform`: the
  integrand is `h/∏(t - a_i)` with `h(t) = B(t)t^m` analytic away from the origin, and the
  origin is inside `Γ₀`, hence not between the two contours.
* `PacketData.local_eq_newton_coeff` — **the local term is one divided difference.**  The
  integral over `C` is `2πi` times the last Newton coefficient of `B(t)t^m` at the packet's
  zeros — the `(r-1)`-st divided difference.  At simple zeros that is the sum of residues; at a
  collision it is the Hermite coefficient, and the statement does not change.
* `PacketData.local_indep` — the local circle may be chosen freely: any two circles enclosing
  the packet inside `V` give the same value.

**Scope.**  This is the deformation, not `prop:app-Newton-expansion`.  What remains of that
proposition is the asymptotics of the two pieces as `n → ∞` along a scaling `u_n`: the outer
integral is `O(R^{-n})` by `Expansion.exists_outer_bound`, and the local one is where the
substitution `t = τ(1 - z/n)`, the Vandermonde scaling and `eq:appNF-F-expand` combine to give
`𝒥_k`.  Neither is assembled here.

Sorry-free.
-/

namespace NewtonBoundary

open Complex Metric

open scoped Real

/-! ### The hypothesis -/

/-- **`hyp:appNF-packet`**, in the form the appendix uses it after `eq:appNF-Weierstrass`.

`A` is the ambient open set on which the numerator is analytic; `ρ` is the radius of the
coefficient contour `Γ₀` about the origin, `R > ρ` the outer radius, and `V = ball τ rV` the
disc isolating the packet.  Clause (i) of the hypothesis is `r` together with the nodes,
clause (ii) is that there are exactly `r` of them, clause (iii) is `hsmall` — the packet
disc sits strictly between the two contours, so `F` is holomorphic on `{|t| ≤ R} ∖ V` — and
clause (iv), that no common factor removes the packet, is the assertion that `B` is the
numerator *after* the cancellation, which is what makes `PacketData.F` an identity rather than
an approximation. -/
structure PacketData where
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
  /-- The packet's zeros, listed with multiplicity. -/
  a : ℕ → ℂ
  /-- The numerator of `eq:appNF-B`, the Weierstrass unit absorbed. -/
  B : ℂ → ℂ
  hA : IsOpen A
  hρ : 0 < ρ
  hρR : ρ ≤ R
  hrV : 0 < rV
  hB : AnalyticOnNhd ℂ B A
  hAsub : closedBall (0 : ℂ) R ⊆ A
  hnode : ∀ i, a i ∈ ball τ rV
  hsmall : closedBall τ rV ⊆ ball (0 : ℂ) R \ closedBall (0 : ℂ) ρ

namespace PacketData

variable (P : PacketData)

/-- **`eq:appNF-local-ratio`.**  The meromorphic family, written through its packet: the only
poles inside `|t| ≤ R` are the `r` zeros, with multiplicity. -/
noncomputable def F (t : ℂ) : ℂ := P.B t / ∏ i ∈ Finset.range P.r, (t - P.a i)

/-- The weighted integrand `F(t)t^m` of the coefficient integral. -/
noncomputable def integrand (m : ℤ) (t : ℂ) : ℂ :=
  (P.B t * t ^ m) / ∏ i ∈ Finset.range P.r, (t - P.a i)

theorem integrand_eq (m : ℤ) {t : ℂ} : P.integrand m t = P.F t * t ^ m := by
  rw [integrand, F, div_mul_eq_mul_div]

/-- The numerator with its weight is analytic off the origin, which is where the weight's pole
sits and is inside `Γ₀`. -/
theorem analyticOnNhd_weighted (m : ℤ) :
    AnalyticOnNhd ℂ (fun t => P.B t * t ^ m) (P.A \ {(0 : ℂ)}) := by
  intro t ht
  refine (P.hB t ht.1).mul ?_
  exact analyticAt_id.zpow (by simpa using ht.2)

/-- The closed annulus avoids the origin and lies in the ambient set. -/
theorem annulus_subset :
    closedBall (0 : ℂ) P.R \ ball (0 : ℂ) P.ρ ⊆ P.A \ {(0 : ℂ)} := by
  intro z hz
  refine ⟨P.hAsub hz.1, ?_⟩
  intro h0
  rw [Set.mem_singleton_iff] at h0
  exact hz.2 (by rw [h0]; exact mem_ball_self P.hρ)

/-- The nodes lie in the ambient set and are not the origin: they sit in `V`, which
`hsmall` places strictly between the two contours. -/
theorem node_mem (i : ℕ) : P.a i ∈ P.A \ {(0 : ℂ)} := by
  have hmem := P.hsmall (ball_subset_closedBall (P.hnode i))
  refine ⟨P.hAsub (ball_subset_closedBall hmem.1), ?_⟩
  intro h0
  rw [Set.mem_singleton_iff] at h0
  exact hmem.2 (by rw [h0]; exact mem_closedBall_self P.hρ.le)

/-! ### The deformation -/

/-- **The deformation of the coefficient integral.**  `Γ₀` is a circle about the origin inside
which `F` is holomorphic, so the poles crossed on the way out to `|t| = R` are exactly the
packet's.  For every integer weight,

    ∮_{|t|=R} F(t)t^m dt = ∮_{Γ₀} F(t)t^m dt + ∮_{C} F(t)t^m dt

with `C` any circle enclosing the packet and lying between the two.  The weight's own pole at
the origin sits inside `Γ₀` and is therefore not crossed, which is why an arbitrary integer `m`
is allowed. -/
theorem coeff_deform (m : ℤ) {rr : ℝ} (hrr : 0 < rr)
    (hnode' : ∀ i, P.a i ∈ ball P.τ rr)
    (hsmall' : closedBall P.τ rr ⊆ ball (0 : ℂ) P.R \ closedBall (0 : ℂ) P.ρ) :
    (∮ t in C((0 : ℂ), P.R), P.integrand m t)
      = (∮ t in C((0 : ℂ), P.ρ), P.integrand m t) + ∮ t in C(P.τ, rr), P.integrand m t :=
  Shields.circleIntegral_cluster_deform (P.hA.sdiff isClosed_singleton)
    (P.analyticOnNhd_weighted m) P.r P.a P.hρ P.hρR hrr hnode' P.annulus_subset hsmall'

/-- **The local circle may be chosen freely.**  Any two circles enclosing the packet and lying
inside the region where `B t · t^m` is analytic give the same local contribution — so the
appendix's shrinking `C_n` and a fixed circle about `τ` compute the same thing. -/
theorem local_indep (m : ℤ) {r₁ r₂ : ℝ} (h₁ : 0 < r₁) (h₂ : 0 < r₂)
    (hd₁ : closedBall P.τ r₁ ⊆ P.A \ {(0 : ℂ)}) (hd₂ : closedBall P.τ r₂ ⊆ P.A \ {(0 : ℂ)})
    (hn₁ : ∀ i, P.a i ∈ ball P.τ r₁) (hn₂ : ∀ i, P.a i ∈ ball P.τ r₂) :
    (∮ t in C(P.τ, r₁), P.integrand m t) = ∮ t in C(P.τ, r₂), P.integrand m t :=
  Shields.circleIntegral_prod_indep (P.hA.sdiff isClosed_singleton)
    (P.analyticOnNhd_weighted m) P.r P.a h₁ h₂ hd₁ hd₂ hn₁ hn₂

/-- **The local term is one divided difference.**  The integral over a circle enclosing the
packet is `2πi` times the last Newton coefficient of `B(t)t^m` at the packet's zeros.  At
simple zeros that is the sum of the residues; at a collision it is the Hermite coefficient, and
the statement is the same — which is why the appendix's estimates hold at discriminant
parameters. -/
theorem local_eq_newton_coeff (m : ℤ) (hr : 1 ≤ P.r) {rr : ℝ} (hrr : 0 < rr)
    (hsub : closedBall P.τ rr ⊆ P.A \ {(0 : ℂ)}) (hn : ∀ i, P.a i ∈ ball P.τ rr) :
    ∃ d : ℕ → ℂ, (∮ t in C(P.τ, rr), P.integrand m t) = 2 * π * I * d (P.r - 1) := by
  obtain ⟨d, q, -, -, hval⟩ := Shields.exists_newton_local_value
    (P.hA.sdiff isClosed_singleton) (P.analyticOnNhd_weighted m) P.r P.a hr P.node_mem
    hrr hsub hn
  exact ⟨d, hval⟩

/-! ### `lem:appNF-outer` for a packet, unconditionally -/

/-- The weighted integrand in the shape `Expansion.Dnk_split` consumes: on a circle of positive
radius `z ≠ 0`, so the natural power and the integer power merge. -/
theorem integrand_weight_eq {m : ℕ} {w : ℤ} {z : ℂ} (hz : z ≠ 0) :
    z ^ m * (P.F z * z ^ w) = P.integrand ((m : ℤ) + w) z := by
  rw [integrand, F, zpow_add₀ hz, ← zpow_natCast z m]
  field_simp

/-- **The deformation at the weight `Dnk_split` uses.**  This is `coeff_deform` written for the
integrand `z^m F(z) z^{-n-k}` of `eq:appNF-Andreief`, so it discharges the hypothesis of
`Expansion.Dnk_split` outright: for a packet, `lem:appNF-outer`'s `2^k` expansion of `𝒟_{n,k}`
is not conditional on a deformation, it *has* one. -/
theorem coeff_deform_weight (n k m : ℕ) {rr : ℝ} (hrr : 0 < rr)
    (hnode' : ∀ i, P.a i ∈ ball P.τ rr)
    (hsmall' : closedBall P.τ rr ⊆ ball (0 : ℂ) P.R \ closedBall (0 : ℂ) P.ρ) :
    (∮ z in C((0 : ℂ), P.ρ), z ^ m * (P.F z * z ^ (-(n : ℤ) - k)))
      = (∮ z in C((0 : ℂ), P.R), z ^ m * (P.F z * z ^ (-(n : ℤ) - k)))
        - ∮ z in C(P.τ, rr), z ^ m * (P.F z * z ^ (-(n : ℤ) - k)) := by
  have hRpos : 0 < P.R := lt_of_lt_of_le P.hρ P.hρR
  have hcongr : ∀ (c : ℂ) (sr : ℝ), (∀ z ∈ sphere c sr, z ≠ 0) → 0 ≤ sr →
      (∮ z in C(c, sr), z ^ m * (P.F z * z ^ (-(n : ℤ) - k)))
        = ∮ z in C(c, sr), P.integrand ((m : ℤ) + (-(n : ℤ) - k)) z := by
    intro c sr hz0 hsr
    exact circleIntegral.integral_congr hsr fun z hz => P.integrand_weight_eq (hz0 z hz)
  have hz0R : ∀ z ∈ sphere (0 : ℂ) P.R, z ≠ 0 := by
    intro z hz h0
    rw [mem_sphere, dist_zero_right, h0, norm_zero] at hz
    exact hRpos.ne hz
  have hz0ρ : ∀ z ∈ sphere (0 : ℂ) P.ρ, z ≠ 0 := by
    intro z hz h0
    rw [mem_sphere, dist_zero_right, h0, norm_zero] at hz
    exact P.hρ.ne hz
  have hz0τ : ∀ z ∈ sphere P.τ rr, z ≠ 0 := by
    intro z hz h0
    have hmem : z ∈ closedBall P.τ rr := sphere_subset_closedBall hz
    have := (hsmall' hmem).2
    rw [mem_closedBall, dist_zero_right, h0, norm_zero, not_le] at this
    exact absurd P.hρ (not_lt.mpr this.le)
  rw [hcongr 0 P.R hz0R hRpos.le, hcongr 0 P.ρ hz0ρ P.hρ.le, hcongr P.τ rr hz0τ hrr.le,
    P.coeff_deform ((m : ℤ) + (-(n : ℤ) - k)) hrr hnode' hsmall']
  ring

/-- `F` is continuous on the coefficient contour: the packet's zeros lie outside it. -/
theorem continuousOn_F_sphere : ContinuousOn P.F (sphere (0 : ℂ) P.ρ) := by
  refine ContinuousOn.div (P.hB.continuousOn.mono ?_)
    (continuousOn_finsetProd _ fun i _ => continuousOn_id.sub continuousOn_const) ?_
  · intro z hz
    exact P.hAsub (closedBall_subset_closedBall P.hρR (sphere_subset_closedBall hz))
  · intro z hz
    refine Finset.prod_ne_zero_iff.mpr fun i _ => sub_ne_zero.mpr ?_
    intro hzi
    have hmem := P.hsmall (ball_subset_closedBall (P.hnode i))
    rw [mem_sphere, dist_zero_right] at hz
    refine hmem.2 ?_
    rw [mem_closedBall, dist_zero_right, ← hzi, hz]

/-- **`lem:appNF-outer` for a packet, with nothing assumed.**  `Expansion.Dnk_split` carries the
deformation as a hypothesis; this discharges it.  Composing the two gives the appendix's `2^k`
expansion of `𝒟_{n,k}` outright for a packet: the outer terms are the integrals over
`|t| = R`, the local ones the integrals over a circle about `τ`, and T5 of `Expansion` bounds
every term with at least one outer variable.

The statement is the existence of the outer and local families, which is what `Dnk_split`
consumes; writing the expansion out again here would restate its conclusion verbatim. -/
theorem exists_dnk_split_data (n k : ℕ) {rr : ℝ} (hrr : 0 < rr)
    (hnode' : ∀ i, P.a i ∈ ball P.τ rr)
    (hsmall' : closedBall P.τ rr ⊆ ball (0 : ℂ) P.R \ closedBall (0 : ℂ) P.ρ) :
    ∃ A B : ℕ → ℂ, ∀ m : ℕ,
      (∮ z in C((0 : ℂ), P.ρ), z ^ m * (P.F z * z ^ (-(n : ℤ) - k))) = A m - B m :=
  ⟨fun m => ∮ z in C((0 : ℂ), P.R), z ^ m * (P.F z * z ^ (-(n : ℤ) - k)),
    fun m => ∮ z in C(P.τ, rr), z ^ m * (P.F z * z ^ (-(n : ℤ) - k)),
    fun m => P.coeff_deform_weight n k m hrr hnode' hsmall'⟩

end PacketData

end NewtonBoundary
