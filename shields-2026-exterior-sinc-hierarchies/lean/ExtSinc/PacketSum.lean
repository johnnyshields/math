/-
# The one-packet divided difference

Formalizes `../shields-2026-exterior-sinc-hierarchies.tex`, §6 `sec:exterior`,
`eq:packet-omit-one` — the algebraic core of `lem:packet-regularization` and of
`prop:packet-sum` (i) at one packet:
\[
  \frac{H(\xi_+)}{f'(\xi_+)}+\frac{H(\xi_-)}{f'(\xi_-)}
    =\frac{H(\xi_+)/u(\xi_+)-H(\xi_-)/u(\xi_-)}{\xi_+-\xi_-},
\]
the first divided difference of `H/u` on the two nodes of the packet.

This is what regularizes a colliding pair: the left side has each term blowing up
as `f'(ξ_±) → 0`, while the right side is a divided difference of a function
holomorphic through the collision, so the *sum* stays bounded where the terms do
not.  The paper uses it to show `𝒯_n` extends holomorphically through a double
collision.

The identity is pure algebra once the packet factorization
`f(t) - c = u(t)(t - ξ_+)(t - ξ_-)` is differentiated at the two nodes, giving
`eq:packet-residue-derivative`:
`f'(ξ_+) = u(ξ_+)(ξ_+ - ξ_-)` and `f'(ξ_-) = u(ξ_-)(ξ_- - ξ_+)`.
Those two are the hypotheses below; deriving them from the factorization is the
analytic step, and `Morse.exists_quadratic_factor` is the same maneuver at a
critical point.

Sorry-free and axiom-clean.  The relation to Mathlib's `dslope` — the first
divided difference with its removable singularity filled in — is recorded in
`packet_omit_one_dslope`.
-/
import Mathlib

namespace ExtSinc

variable {K : Type*} [Field K]

/-- **Paper §6 `eq:packet-omit-one`.**  Summing the two branch contributions of a
packet turns the pair of residues into a single divided difference of `H/u`.

`hfp` and `hfm` are `eq:packet-residue-derivative`, the derivative of the packet
factorization at each node.  Stated over any field: the collapse is algebraic. -/
theorem packet_omit_one (H u : K → K) (fp fm ξp ξm : K)
    (hne : ξp ≠ ξm) (hup : u ξp ≠ 0) (hum : u ξm ≠ 0)
    (hfp : fp = u ξp * (ξp - ξm)) (hfm : fm = u ξm * (ξm - ξp)) :
    H ξp / fp + H ξm / fm
      = (H ξp / u ξp - H ξm / u ξm) / (ξp - ξm) := by
  have hd : ξp - ξm ≠ 0 := sub_ne_zero.mpr hne
  have hd' : ξm - ξp ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
  rw [hfp, hfm]
  field_simp
  ring

section Dslope

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]

/-- The right-hand side of `eq:packet-omit-one` is Mathlib's `dslope` of `H/u` at
the two nodes — the first divided difference with the removable singularity
filled in.  That is what makes the paper's "with value `∂_t(H/u)(σ)` at `c_*`"
clause the *definition* of the extension rather than an extra claim: `dslope` is
already the continuous filling. -/
theorem packet_omit_one_dslope (g : 𝕜 → 𝕜) (ξp ξm : 𝕜) (hne : ξp ≠ ξm) :
    (g ξp - g ξm) / (ξp - ξm) = dslope g ξm ξp := by
  rw [dslope_of_ne g hne, slope_def_field]

/-- **Paper §6 `eq:packet-omit-one`, packaged.**  The two-node residue sum equals
`dslope (H/u)` at the nodes — a quantity that stays defined as `ξ_+ → ξ_-`, which
is the regularization the proposition needs. -/
theorem packet_omit_one_eq_dslope (H u : 𝕜 → 𝕜) (fp fm ξp ξm : 𝕜)
    (hne : ξp ≠ ξm) (hup : u ξp ≠ 0) (hum : u ξm ≠ 0)
    (hfp : fp = u ξp * (ξp - ξm)) (hfm : fm = u ξm * (ξm - ξp)) :
    H ξp / fp + H ξm / fm = dslope (fun t => H t / u t) ξm ξp := by
  rw [packet_omit_one H u fp fm ξp ξm hne hup hum hfp hfm]
  exact packet_omit_one_dslope (fun t => H t / u t) ξp ξm hne

end Dslope

end ExtSinc
