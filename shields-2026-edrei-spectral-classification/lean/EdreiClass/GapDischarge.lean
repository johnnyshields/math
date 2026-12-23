import EdreiClass.MixedRatio

/-!
# Discharging the gap hypothesis of `eq:app-local-error`

Formalizes `shields-2026-edrei-spectral-classification.tex`, Appendix A
(`lem:app-subset-gap` clauses (1) and (2), `eq:app-gap-ratio`).

`MixedRatio.norm_mixed_le_gap_mul_rootTerm` carries one hypothesis,

  `hgap : (∏ ν, ‖ζ (v ν)‖) ≤ q ^ ℓ * ∏ a, x a`,

and it is the last link between item 5 and the modulus-minimal packet.  What this module
records is that **the link is shorter than the ledger says**.

`hgap` does not mention minimality.  `ζ` is an arbitrary finite family and the inequality is a
product bound; it is discharged by *any* packet lying inside `q·R`, selected however one likes.
So clause (2) of `lem:app-subset-gap` is independent of the selection object, and
`hgap_of_pointwise` below discharges it from the pointwise gap `‖ζ i‖ ≤ q·R` alone.

Clause (1) — that the circle separates the packet from every remaining root — does need the
remaining roots, but on the polynomial pencil `hpPoly p A C` that set is finite, and
`exists_radius_separating` produces the circle from an upper bound on the packet and a lower
bound on the rest, with no minimality and no analysis.  The infinite-parameter model is what
the *Schoenberg–Edrei* statement needs, where `H_z` is entire with infinitely many zeros and
"the `k` smallest moduli" first has to be shown to exist; that is a different statement from
either clause on the pencil.

The selection primitive itself is also present: `Switching.orderStat` is the `k`-th smallest of
finitely many reals, with monotonicity, the Lipschitz bound and continuity already proved.  It
has simply never been pointed at a root modulus.

`scripts/verify_lean_gap_discharge.py` checks the separating radius against the pencil's own
roots, the pointwise-to-product step, and that `hgap` genuinely fails when the gap does — so
the hypothesis is not idle.

Sorry-free.
-/

open scoped Real BigOperators
open Set Filter Topology

namespace EdreiClass.GapDischarge

/-! ## The separating circle -/

/-- **`lem:app-subset-gap` clause (1), with no minimality.**  A packet bounded above in modulus
by `M` and a remainder bounded below by `μ > M` are separated by a circle, and the packet sits
inside `q·R` with `q < 1`.  Only the two bounds are used, so this holds for any packet, whether
or not it is the modulus-minimal one. -/
theorem exists_radius_separating {N : ℕ} {ζ : Fin N → ℂ} {S : Set ℂ} {M μ : ℝ}
    (hM : 0 < M) (hMμ : M < μ)
    (hup : ∀ i, ‖ζ i‖ ≤ M) (hlow : ∀ w ∈ S, μ ≤ ‖w‖) :
    ∃ R q : ℝ, 0 < R ∧ 0 < q ∧ q < 1 ∧
      (∀ i, ‖ζ i‖ ≤ q * R) ∧ ∀ w ∈ S, R < ‖w‖ := by
  refine ⟨(M + μ) / 2, M / ((M + μ) / 2), by linarith, ?_, ?_, ?_, ?_⟩
  · exact div_pos hM (by linarith)
  · rw [div_lt_one (by linarith)]
    linarith
  · intro i
    rw [div_mul_cancel₀ _ (by linarith : ((M + μ) / 2 : ℝ) ≠ 0)]
    exact hup i
  · intro w hw
    have := hlow w hw
    linarith

/-! ## From a pointwise gap to the product form -/

/-- A product of pointwise bounds. -/
theorem prod_le_prod_mul {k : ℕ} {y c x : Fin k → ℝ}
    (hy0 : ∀ a, 0 ≤ y a) (h : ∀ a, y a ≤ c a * x a) :
    (∏ a, y a) ≤ (∏ a, c a) * ∏ a, x a := by
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_le_prod₀ (fun a _ => hy0 a) fun a _ => h a

/-- The outer positions contribute one factor `q` each. -/
theorem prod_ite_eq_pow_card {k : ℕ} (P : Fin k → Prop) [DecidablePred P] (q : ℝ) :
    (∏ a, if P a then q else (1 : ℝ)) = q ^ (Finset.univ.filter P).card := by
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]

/-- **`hgap` from the pointwise gap alone.**  A configuration whose outer positions sit on the
circle of radius `R` and whose inner positions sit at their own roots satisfies the product
hypothesis of `MixedRatio.norm_mixed_le_gap_mul_rootTerm`, with `ℓ` the number of outer
positions.  The only input is `‖ζ i‖ ≤ q·R`, which is `eq:app-gap-ratio`. -/
theorem hgap_of_pointwise {k N : ℕ} {ζ : Fin N → ℂ} {v : Fin k → Fin N} {x : Fin k → ℝ}
    {q R : ℝ} (outer : Fin k → Prop) [DecidablePred outer]
    (hgapζ : ∀ i, ‖ζ i‖ ≤ q * R)
    (hxout : ∀ a, outer a → x a = R) (hxin : ∀ a, ¬ outer a → x a = ‖ζ (v a)‖) :
    (∏ ν, ‖ζ (v ν)‖)
      ≤ q ^ (Finset.univ.filter outer).card * ∏ a, x a := by
  classical
  rw [← prod_ite_eq_pow_card outer q]
  refine prod_le_prod_mul (fun a => norm_nonneg _) fun a => ?_
  by_cases h : outer a
  · rw [ite_eq_left h, hxout a h]
    exact hgapζ (v a)
  · rw [ite_eq_right h, hxin a h, one_mul]

/-! ## The two together -/

/-- **Clauses (1) and (2) of `lem:app-subset-gap`, on the polynomial pencil.**  From a modulus
gap between a packet and the remaining roots, the separating circle exists and the gap
hypothesis of `eq:app-local-error` holds at every configuration built from it.  No selection
object and no infinite-parameter model appear. -/
theorem exists_radius_and_hgap {k N : ℕ} {ζ : Fin N → ℂ} {S : Set ℂ} {M μ : ℝ}
    (hM : 0 < M) (hMμ : M < μ)
    (hup : ∀ i, ‖ζ i‖ ≤ M) (hlow : ∀ w ∈ S, μ ≤ ‖w‖) :
    ∃ R q : ℝ, 0 < R ∧ 0 < q ∧ q < 1 ∧ (∀ w ∈ S, R < ‖w‖) ∧
      ∀ (v : Fin k → Fin N) (x : Fin k → ℝ) (outer : Fin k → Prop),
        ∀ _ : DecidablePred outer,
        (∀ a, outer a → x a = R) → (∀ a, ¬ outer a → x a = ‖ζ (v a)‖) →
        (∏ ν, ‖ζ (v ν)‖) ≤ q ^ (Finset.univ.filter outer).card * ∏ a, x a := by
  obtain ⟨R, q, hR, hq, hq1, hin, hout⟩ := exists_radius_separating hM hMμ hup hlow
  refine ⟨R, q, hR, hq, hq1, hout, fun v x outer _ hxout hxin => ?_⟩
  exact hgap_of_pointwise outer hin hxout hxin

/-! ## Axiom-footprint guards -/

/-- info: 'EdreiClass.GapDischarge.exists_radius_separating' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms exists_radius_separating

/-- info: 'EdreiClass.GapDischarge.hgap_of_pointwise' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms hgap_of_pointwise

/-- info: 'EdreiClass.GapDischarge.exists_radius_and_hgap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms exists_radius_and_hgap

end EdreiClass.GapDischarge
