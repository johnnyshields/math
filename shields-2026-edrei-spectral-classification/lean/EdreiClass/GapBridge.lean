import EdreiClass.GapDischarge
import EdreiClass.PacketGap

/-!
# `PacketGap`'s erase-swap and the gap hypothesis of `eq:app-local-error`

Formalizes `shields-2026-edrei-spectral-classification.tex`, Appendix A
(`lem:app-subset-gap`, `eq:app-gap-ratio`) and §12 (`eq:packet-gaps`).

`PacketGap.prod_erase_le_mul_prod_erase` says that omitting a packet member of larger modulus
gives a smaller product, by the ratio of the two moduli.  `GapDischarge.hgap_of_pointwise`
says that a mixed configuration satisfies the product hypothesis of
`MixedRatio.norm_mixed_le_gap_mul_rootTerm`.  This module records exactly how far the two
agree, because the answer is not "entirely" and the difference is where the work is.

* **At one outer variable they are the same statement.**  `prod_le_mul_prod_update` is the
  erase-swap written over `Fin k` with the contour radius adjoined through `Function.update`
  rather than as a member of the modulus family, and `hgap_one_eq_pointwise` identifies it with
  the `ℓ = 1` case of `GapDischarge.hgap_of_pointwise`.  So `eq:app-gap-ratio` at one outer
  variable is `eq:packet-gaps` arithmetic, reached independently.

* **Beyond one they part company.**  `PacketGap`'s lemma erases exactly one index on each
  side, so `ℓ ≥ 2` would need an iterated form over an `ℓ`-element difference, which is not
  what it proves.  `GapDischarge.hgap_of_pointwise` covers every `ℓ` in one step because it
  never erases: it bounds each variable separately and multiplies.

* **The comparison value is not a packet modulus.**  `prod_erase_lt_of_gap` hardwires the ratio
  to `m i / m s` with both indices *in* the family, which is right for `prop:two-cluster`,
  where two packet members compete.  Here the competitor is the contour radius `R`, which is
  not a root modulus, so the general `prod_erase_le_mul_prod_erase` with its free `q` is the
  form that matches and the specialization is one step too far.

What neither supplies is the modulus gap itself.  `GapDischarge.exists_radius_separating`
carries `M < μ` as a hypothesis, and `PacketGap.switchingSetAt` is precisely the locus where it
fails; `PacketGap.lt_of_notMem_switchingSetAt` is the same condition under another name.  So
the remaining hypothesis of `eq:app-local-error` is not the gap *ratio* — that is discharged —
but membership of `Ω_k^{fin}`.

`scripts/verify_lean_gap_bridge.py` checks the `ℓ = 1` agreement numerically on the pencil, and
exhibits a compact parameter set on which a pointwise gap holds everywhere yet **no single
radius separates** — which is why `lem:app-subset-gap` covers `K` by finitely many `U_j` with
their own `R_j` rather than choosing one radius.

Sorry-free.
-/

open scoped BigOperators
open Set Filter Topology

namespace EdreiClass.GapBridge

/-! ## The erase-swap at one outer variable -/

/-- **`PacketGap`'s erase-swap, over `Fin k` with the contour radius adjoined.**  Replacing the
`a₀`-th packet modulus by the contour radius `R` costs the factor `q` whenever that modulus is
at most `q·R`.  This is `PacketGap.prod_erase_le_mul_prod_erase` with the competitor supplied
by `Function.update` rather than by a further member of the modulus family. -/
theorem prod_le_mul_prod_update {k : ℕ} (y : Fin k → ℝ) (a₀ : Fin k) {R q : ℝ}
    (hy : ∀ a, 0 ≤ y a) (hq : y a₀ ≤ q * R) :
    (∏ a, y a) ≤ q * ∏ a, Function.update y a₀ R a := by
  classical
  have hrest : (0 : ℝ) ≤ ∏ a ∈ Finset.univ.erase a₀, y a :=
    Finset.prod_nonneg fun a _ => hy a
  rw [Finset.prod_update_of_mem (Finset.mem_univ a₀), Finset.sdiff_singleton_eq_erase,
    ← Finset.mul_prod_erase Finset.univ y (Finset.mem_univ a₀)]
  calc y a₀ * ∏ a ∈ Finset.univ.erase a₀, y a
      ≤ (q * R) * ∏ a ∈ Finset.univ.erase a₀, y a :=
        mul_le_mul_of_nonneg_right hq hrest
    _ = q * (R * ∏ a ∈ Finset.univ.erase a₀, y a) := by ring

/-- **It is the `ℓ = 1` case of the general discharge.**  With the outer predicate true at
exactly one position, `GapDischarge.hgap_of_pointwise` produces the same inequality, so the
erase-swap route adds no strength — and the general route needs no induction to pass it. -/
theorem hgap_one_eq_pointwise {k N : ℕ} {ζ : Fin N → ℂ} {v : Fin k → Fin N}
    {R q : ℝ} (a₀ : Fin k) (hgapζ : ∀ i, ‖ζ i‖ ≤ q * R) :
    (∏ ν, ‖ζ (v ν)‖)
      ≤ q ^ (Finset.univ.filter (fun a => a = a₀)).card
        * ∏ a, Function.update (fun a => ‖ζ (v a)‖) a₀ R a := by
  classical
  refine GapDischarge.hgap_of_pointwise (fun a => a = a₀) hgapζ ?_ ?_
  · intro a ha
    rw [ha, Function.update_self]
  · intro a ha
    rw [Function.update_of_ne ha]

/-- The outer count really is `1`, so the exponent above is `q^1`. -/
theorem card_filter_eq_one {k : ℕ} (a₀ : Fin k) :
    (Finset.univ.filter (fun a : Fin k => a = a₀)).card = 1 := by
  classical
  rw [Finset.filter_eq' Finset.univ a₀, ite_eq_left (Finset.mem_univ a₀), Finset.card_singleton]

/-! ## Axiom-footprint guards -/

/-- info: 'EdreiClass.GapBridge.prod_le_mul_prod_update' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms prod_le_mul_prod_update

/-- info: 'EdreiClass.GapBridge.hgap_one_eq_pointwise' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms hgap_one_eq_pointwise

end EdreiClass.GapBridge
