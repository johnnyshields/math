/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
-/
import EdreiRecon.Terminal

/-!
# `eq:delta1` is the endpoint multiplicity at `p = 1`

`cor:atomic-compactification` carries two atoms.  `EdreiRecon.EndpointMultiplicity`
proves that the closed form `eq:delta0` is the multiplicity of `p = 0` as a zero of
`P_{n,k}` on the numerator-dominant stratum `b ≤ a`, and `EdreiRecon.Terminal` gives
its density `θ₀`.  This module is the other atom: on the denominator-dominant
stratum `a ≤ b`, `eq:delta1` is the multiplicity of `p = 1`, with density `θ₁`.

Nothing in the endpoint count is re-proved.  `eq:reflection` sends the symbol
`eq:rational-f` with parameters `(β, α)` to the one with the two alphabets
exchanged, `EdreiRecon.Reflection` already transports `P_{n,k}` along it
(`normP_comp_one_sub`) and reads multiplicities across the substitution `p ↦ 1-p`
(`rootMultiplicity_comp_one_sub`), and `eq:delta1` is `eq:delta0` at exchanged
parameters by definition.

What is new is the arithmetic step those need.  `edreiRefl_hSeries` identifies the
reflected symbol as the symbol of the exchanged alphabets, which is the power-series
identity `D(z)·D^∨(-z) = 1` for `D(z) = ∏(1+α_i z)/∏(1-β_j z)`.  It is proved factor
by factor from `convCoeff_rootSeq_geomSeq`, so it is an identity of the coefficient
sequences themselves and no formal inverse of a product appears.

Re-derived independently in `scripts/check_rational_factor.py` § 4: the exact
valuation of `𝒟_{n,k}` at `p = 1` against the valuation of the reflected determinant
at `p = 0`, over a sweep of `(a,b,k,n)` with explicit roots.

Sorry-free.
-/

open scoped BigOperators
open PowerSeries

namespace EdreiRecon

namespace EndpointDual

/-! ## The Edrei reflection of a finite rational symbol

`eq:reflection` reads `f^∨(t) = 1/f(-t)`, so on the coefficient sequence of
`eq:SE-symbol` it is the inverse of `D(z)` composed with `z ↦ -z`.  For the finite
rational symbol that inverse is again a finite rational symbol, with the numerator
and denominator alphabets exchanged.  The whole content is one factorwise
cancellation, `(1 + x z)·(1/(1 + x z)) = 1`. -/

section Symbol

theorem rescale_neg_one_mk_rootSeq (x : ℝ) :
    rescale (-1 : ℝ) (PowerSeries.mk (rootSeq x)) = PowerSeries.mk (rootSeq (-x)) := by
  ext n
  rw [coeff_rescale, coeff_mk, coeff_mk]
  match n with
  | 0 => simp [rootSeq]
  | 1 => simp [rootSeq]
  | (m + 2) =>
      rw [rootSeq_of_two_le (by omega), rootSeq_of_two_le (by omega), mul_zero]

theorem rescale_neg_one_mk_geomSeq (x : ℝ) :
    rescale (-1 : ℝ) (PowerSeries.mk (geomSeq x)) = PowerSeries.mk (geomSeq (-x)) := by
  ext n
  rw [coeff_rescale, coeff_mk, coeff_mk, geomSeq_apply, geomSeq_apply]
  exact (neg_pow x n).symm

/-- `(1 + x z)·(1/(1 + x z)) = 1`: the root factor against the reflected geometric
factor. -/
theorem mk_rootSeq_mul_rescale_geomSeq (x : ℝ) :
    PowerSeries.mk (rootSeq x) * rescale (-1 : ℝ) (PowerSeries.mk (geomSeq x)) = 1 := by
  rw [rescale_neg_one_mk_geomSeq, ← mk_convCoeff, convCoeff_rootSeq_geomSeq, mk_rootSeq]
  simp

/-- The same cancellation with the two factors exchanged. -/
theorem mk_geomSeq_mul_rescale_rootSeq (x : ℝ) :
    PowerSeries.mk (geomSeq x) * rescale (-1 : ℝ) (PowerSeries.mk (rootSeq x)) = 1 := by
  have h := convCoeff_rootSeq_geomSeq (-x)
  rw [neg_neg] at h
  rw [rescale_neg_one_mk_rootSeq, mul_comm, ← mk_convCoeff, h, mk_rootSeq]
  simp

/-- `∏(1 + α_i z) · ∏(1 + α_i z)⁻¹ = 1`: the numerator alphabet against its own
reflected denominator. -/
theorem mk_elemSeq_mul_rescale_homSeq (α : ℕ → ℝ) (a : ℕ) :
    PowerSeries.mk (elemSeq α a) * rescale (-1 : ℝ) (PowerSeries.mk (homSeq α a)) = 1 := by
  induction a with
  | zero => simp [elemSeq_zero, homSeq_zero, mk_rootSeq]
  | succ a ih =>
      rw [elemSeq_succ, homSeq_succ, mk_convCoeff, mk_convCoeff, map_mul]
      calc PowerSeries.mk (rootSeq (α a)) * PowerSeries.mk (elemSeq α a)
              * (rescale (-1 : ℝ) (PowerSeries.mk (geomSeq (α a)))
                * rescale (-1 : ℝ) (PowerSeries.mk (homSeq α a)))
          = (PowerSeries.mk (rootSeq (α a))
                * rescale (-1 : ℝ) (PowerSeries.mk (geomSeq (α a))))
              * (PowerSeries.mk (elemSeq α a)
                * rescale (-1 : ℝ) (PowerSeries.mk (homSeq α a))) := by ring
        _ = 1 := by rw [mk_rootSeq_mul_rescale_geomSeq, ih, mul_one]

/-- The denominator alphabet against its own reflected numerator. -/
theorem mk_homSeq_mul_rescale_elemSeq (β : ℕ → ℝ) (b : ℕ) :
    PowerSeries.mk (homSeq β b) * rescale (-1 : ℝ) (PowerSeries.mk (elemSeq β b)) = 1 := by
  induction b with
  | zero => simp [elemSeq_zero, homSeq_zero, mk_rootSeq]
  | succ b ih =>
      rw [elemSeq_succ, homSeq_succ, mk_convCoeff, mk_convCoeff, map_mul]
      calc PowerSeries.mk (geomSeq (β b)) * PowerSeries.mk (homSeq β b)
              * (rescale (-1 : ℝ) (PowerSeries.mk (rootSeq (β b)))
                * rescale (-1 : ℝ) (PowerSeries.mk (elemSeq β b)))
          = (PowerSeries.mk (geomSeq (β b))
                * rescale (-1 : ℝ) (PowerSeries.mk (rootSeq (β b))))
              * (PowerSeries.mk (homSeq β b)
                * rescale (-1 : ℝ) (PowerSeries.mk (elemSeq β b))) := by ring
        _ = 1 := by rw [mk_geomSeq_mul_rescale_rootSeq, ih, mul_one]

/-- **`D(z)·D^∨(-z) = 1`.**  The generating function of `eq:rational-f` and the one
with its two alphabets exchanged are reciprocal after `z ↦ -z`. -/
theorem mk_superSeq_mul_rescale (β α : ℕ → ℝ) (b a : ℕ) :
    PowerSeries.mk (superSeq β α b a)
        * rescale (-1 : ℝ) (PowerSeries.mk (superSeq α β a b)) = 1 := by
  rw [superSeq, superSeq, mk_convCoeff, mk_convCoeff, map_mul]
  calc PowerSeries.mk (elemSeq α a) * PowerSeries.mk (homSeq β b)
          * (rescale (-1 : ℝ) (PowerSeries.mk (elemSeq β b))
            * rescale (-1 : ℝ) (PowerSeries.mk (homSeq α a)))
      = (PowerSeries.mk (elemSeq α a) * rescale (-1 : ℝ) (PowerSeries.mk (homSeq α a)))
          * (PowerSeries.mk (homSeq β b)
            * rescale (-1 : ℝ) (PowerSeries.mk (elemSeq β b))) := by ring
    _ = 1 := by rw [mk_elemSeq_mul_rescale_homSeq, mk_homSeq_mul_rescale_elemSeq, mul_one]

/-- The same identity for the coefficient sequences named as `Shields.superHom`. -/
theorem mk_mul_rescale_mk {d d' : ℕ → ℝ} {b a : ℕ} {β α : ℕ → ℝ}
    (hd : ∀ j, d j = Shields.superHom b a j β α)
    (hd' : ∀ j, d' j = Shields.superHom a b j α β) :
    PowerSeries.mk d * rescale (-1 : ℝ) (PowerSeries.mk d') = 1 := by
  have h1 : d = superSeq β α b a := funext fun j => by rw [hd j, superHom_eq_superSeq]
  have h2 : d' = superSeq α β a b := funext fun j => by rw [hd' j, superHom_eq_superSeq]
  rw [h1, h2, mk_superSeq_mul_rescale]

/-- `f = 1 - h` is `D` after `z ↦ -z`, which is the sign convention of `eq:fAC`. -/
theorem one_sub_hSeries_eq {d : ℕ → ℝ} (hd0 : d 0 = 1) :
    1 - hSeries d = rescale (-1 : ℝ) (PowerSeries.mk d) := by
  ext n
  rw [map_sub, coeff_one, coeff_hSeries, coeff_rescale, coeff_mk]
  match n with
  | 0 => rw [ite_eq_left rfl, ite_eq_left rfl, hd0]; norm_num
  | (m + 1) =>
      rw [ite_eq_right (Nat.succ_ne_zero m), ite_eq_right (Nat.succ_ne_zero m), zero_sub, pow_succ]
      ring

/-- **`eq:reflection` on a finite rational symbol.**  The Edrei reflection of the
symbol `eq:rational-f` with denominator parameters `β` and numerator parameters `α`
is the symbol with the two alphabets exchanged. -/
theorem edreiRefl_hSeries {d d' : ℕ → ℝ} {b a : ℕ} {β α : ℕ → ℝ}
    (hd : ∀ j, d j = Shields.superHom b a j β α)
    (hd' : ∀ j, d' j = Shields.superHom a b j α β) :
    edreiRefl (hSeries d) = hSeries d' := by
  have hd0 : d 0 = 1 := by rw [hd 0, Shields.superHom_zero]
  have hd0' : d' 0 = 1 := by rw [hd' 0, Shields.superHom_zero]
  have hkey : rescale (-1 : ℝ) (1 - hSeries d) * (1 - hSeries d') = 1 := by
    rw [one_sub_hSeries_eq hd0, one_sub_hSeries_eq hd0', rescale_rescale, neg_mul_neg,
      one_mul, rescale_one, RingHom.id_apply]
    exact mk_mul_rescale_mk hd hd'
  have h1 : reflSymbol (hSeries d) = 1 - hSeries d' :=
    (eq_unitInv (constantCoeff_reflSymbol (constantCoeff_hSeries d)) hkey).symm
  rw [edreiRefl, h1]
  ring

/-- A ring map on the coefficients commutes with `h = 1 - f`. -/
theorem map_hSeries {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (d : ℕ → R) :
    PowerSeries.map φ (hSeries d) = hSeries fun j => φ (d j) := by
  ext n
  rw [coeff_map, coeff_hSeries, coeff_hSeries]
  match n with
  | 0 => rw [ite_eq_left rfl, ite_eq_left rfl, map_zero]
  | (m + 1) =>
      rw [ite_eq_right (Nat.succ_ne_zero m), ite_eq_right (Nat.succ_ne_zero m), map_mul, map_pow,
        map_neg, map_one]

/-- The symbol over the parameter ring `ℝ[p]` is the symbol of the constant
coefficients. -/
theorem constSeries_hSeries (d : ℕ → ℝ) :
    constSeries (hSeries d) = hSeries fun j => Polynomial.C (d j) :=
  map_hSeries _ d

end Symbol

/-! ## The multiplicity at `p = 1`

`normP_comp_one_sub` is `eq:Pnk-reflection` as an identity of polynomials in the
spectral parameter, and `rootMultiplicity_comp_one_sub` reads a multiplicity across
it.  Composing with `edreiRefl_hSeries` puts the reflected symbol in the form
`EndpointMultiplicity` accepts, and the count at `p = 1` on the denominator-dominant
stratum becomes the count at `p = 0` on the numerator-dominant one. -/

section Multiplicity

variable {d d' : ℕ → ℝ} {b a : ℕ} {β α : ℕ → ℝ}

/-- `eq:delta1` is `eq:delta0` at exchanged parameters, by definition. -/
theorem delta1_eq_delta0_swap (n k a b : ℕ) :
    Packing.delta1 n k a b = Packing.delta0 n k b a := by
  rw [Packing.delta0, Packing.delta1]

/-- The reflected symbol over `ℝ[p]`. -/
theorem edreiRefl_constSeries (hd : ∀ j, d j = Shields.superHom b a j β α)
    (hd' : ∀ j, d' j = Shields.superHom a b j α β) :
    edreiRefl (constSeries (hSeries d')) = constSeries (hSeries d) := by
  rw [constSeries, constSeries,
    ← map_edreiRefl (Polynomial.C : ℝ →+* Polynomial ℝ) (constantCoeff_hSeries d'),
    edreiRefl_hSeries hd' hd]

/-- **`eq:Pnk-reflection` between the two strata.**  `P_{n,k}` of the
denominator-dominant symbol, composed with `p ↦ 1-p`, is a nonzero constant times
`P_{n,k}` of the numerator-dominant one. -/
theorem staircaseReduced_comp_one_sub (hd : ∀ j, d j = Shields.superHom b a j β α)
    (hd' : ∀ j, d' j = Shields.superHom a b j α β) {n k : ℕ} (hkn : k ≤ n) :
    (staircaseReduced d k n).comp (1 - Polynomial.X)
      = Polynomial.C ((-1 : ℝ) ^ (k * (n + 1))) * staircaseReduced d' k n := by
  have h := normP_comp_one_sub (h := hSeries d') (constantCoeff_hSeries d') hkn
  rw [edreiRefl_constSeries hd hd', constSeries_hSeries, constSeries_hSeries] at h
  exact h

theorem staircaseReduced_ne_zero_of_numeratorDominant
    (hd' : ∀ j, d' j = Shields.superHom a b j α β)
    {n k : ℕ} (hkn : k ≤ n) (hab : a ≤ b) (hkb : k ≤ b)
    (hβ : ∀ i, i < b → 0 < β i) (hα : ∀ i, i < a → 0 < α i) :
    staircaseReduced d' k n ≠ 0 := by
  have hd0' : d' 0 = 1 := by rw [hd' 0, Shields.superHom_zero]
  obtain ⟨hne, -⟩ := EndpointMultiplicity.coeff_zero_delta0 hd' hd0' (Lk := n) (L := n + k)
    (by omega) hkn le_rfl hab hkb hα hβ
  have hcp : EndpointMultiplicity.candPoly d' k n ≠ 0 := fun h => hne (by
    rw [h, Polynomial.coeff_zero])
  intro h0
  exact hcp (by rw [show EndpointMultiplicity.candPoly d' k n = candPoly d' k n from rfl,
    candPoly_eq d' k n hkn, h0, mul_zero])

/-- **`eq:delta1` is the multiplicity of `p = 1` as a zero of `P_{n,k}`.**  For a
finite rational symbol `eq:rational-f` of denominator-dominant type and rank
`k ≤ b`, the normalized staircase polynomial of `eq:Pnk` vanishes at `p = 1` to
order exactly `δ₁(n,k)`. -/
theorem rootMultiplicity_one_staircaseReduced
    (hd : ∀ j, d j = Shields.superHom b a j β α)
    (hd' : ∀ j, d' j = Shields.superHom a b j α β)
    {n k : ℕ} (hkn : k ≤ n) (hab : a ≤ b) (hkb : k ≤ b)
    (hβ : ∀ i, i < b → 0 < β i) (hα : ∀ i, i < a → 0 < α i) :
    (staircaseReduced d k n).rootMultiplicity 1 = (Packing.delta1 n k a b).toNat := by
  have hd0' : d' 0 = 1 := by rw [hd' 0, Shields.superHom_zero]
  have hc : ((-1 : ℝ) ^ (k * (n + 1))) ≠ 0 := pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)
  have hmul := rootMultiplicity_comp_one_sub hc
    (staircaseReduced_comp_one_sub hd hd' hkn) (1 : ℝ)
  rw [sub_self] at hmul
  rw [hmul, EndpointMultiplicity.rootMultiplicity_of_eq_X_pow_mul hd' hd0' hkn hab hkb hα hβ
    (show EndpointMultiplicity.candPoly d' k n
      = Polynomial.X ^ k * staircaseReduced d' k n from candPoly_eq d' k n hkn),
    delta1_eq_delta0_swap]

/-- The multiplicity of `p = 1` as a zero of `P_{n,k}`, stated for whichever cofactor
of `p^k` is at hand.  `X^k` is a nonzerodivisor, so the quotient of `eq:Pnk` is
unique. -/
theorem rootMultiplicity_one_of_eq_X_pow_mul
    (hd : ∀ j, d j = Shields.superHom b a j β α)
    (hd' : ∀ j, d' j = Shields.superHom a b j α β)
    {n k : ℕ} (hkn : k ≤ n) (hab : a ≤ b) (hkb : k ≤ b)
    (hβ : ∀ i, i < b → 0 < β i) (hα : ∀ i, i < a → 0 < α i)
    {Q : Polynomial ℝ} (hQ : EndpointMultiplicity.candPoly d k n = Polynomial.X ^ k * Q) :
    Q.rootMultiplicity 1 = (Packing.delta1 n k a b).toNat := by
  have hX : (Polynomial.X : Polynomial ℝ) ^ k ≠ 0 := pow_ne_zero _ Polynomial.X_ne_zero
  have heq : Q = staircaseReduced d k n :=
    mul_left_cancel₀ hX (hQ ▸ (show EndpointMultiplicity.candPoly d k n
      = Polynomial.X ^ k * staircaseReduced d k n from candPoly_eq d k n hkn))
  rw [heq]
  exact rootMultiplicity_one_staircaseReduced hd hd' hkn hab hkb hβ hα

/-- **`ord_{p=1} 𝒟_{n,k} = δ₁(n,k)`.**  The undivided determinant of `eq:candD` has
the same multiplicity at `p = 1`: the factor `p^k` of `eq:Pnk` does not vanish
there. -/
theorem rootMultiplicity_one_candPoly
    (hd : ∀ j, d j = Shields.superHom b a j β α)
    (hd' : ∀ j, d' j = Shields.superHom a b j α β)
    {n k : ℕ} (hkn : k ≤ n) (hab : a ≤ b) (hkb : k ≤ b)
    (hβ : ∀ i, i < b → 0 < β i) (hα : ∀ i, i < a → 0 < α i) :
    (EndpointMultiplicity.candPoly d k n).rootMultiplicity 1
      = (Packing.delta1 n k a b).toNat := by
  have hc : ((-1 : ℝ) ^ (k * (n + 1))) ≠ 0 := pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)
  have hB : staircaseReduced d' k n ≠ 0 :=
    staircaseReduced_ne_zero_of_numeratorDominant hd' hkn hab hkb hβ hα
  have hA : staircaseReduced d k n ≠ 0 := by
    intro h0
    have h := staircaseReduced_comp_one_sub hd hd' hkn
    rw [h0, Polynomial.zero_comp] at h
    exact hB (by
      rcases mul_eq_zero.1 h.symm with hcz | hbz
      · exact absurd (Polynomial.C_eq_zero.1 hcz) hc
      · exact hbz)
  have hX : ¬ ((Polynomial.X : Polynomial ℝ) ^ k).IsRoot 1 := by
    simp [Polynomial.IsRoot]
  have hprod : (Polynomial.X : Polynomial ℝ) ^ k * staircaseReduced d k n ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ Polynomial.X_ne_zero) hA
  rw [show EndpointMultiplicity.candPoly d k n = candPoly d k n from rfl,
    candPoly_eq d k n hkn, Polynomial.rootMultiplicity_mul hprod,
    Polynomial.rootMultiplicity_eq_zero hX, zero_add]
  exact rootMultiplicity_one_staircaseReduced hd hd' hkn hab hkb hβ hα

end Multiplicity

/-! ## The `θ₁` atom of `cor:atomic-compactification` -/

section Density

open Filter Topology

variable {d d' : ℕ → ℝ} {b a k : ℕ} {β α : ℕ → ℝ}

/-- **`cor:atomic-compactification`, the `θ₁` weight, on the order of vanishing of
`P_{n,k}` at `p = 1`.**  For a finite symbol `eq:SE-symbol` of denominator-dominant
type with `k ≤ b`, the multiplicity of `p = 1` as a zero of the normalized staircase
polynomial `eq:Pnk`, divided by `n - k`, converges to `θ₁ = (k-a)/(b-a)`.  The count
is `rootMultiplicity_one_of_eq_X_pow_mul` and the density is
`tendsto_delta1_density`. -/
theorem tendsto_normPoly_rootMultiplicity_one_density
    (hd : ∀ j, d j = Shields.superHom b a j β α)
    (hd' : ∀ j, d' j = Shields.superHom a b j α β)
    (hab : a < b) (hak : a ≤ k) (hkb : k ≤ b)
    (hβ : ∀ i, i < b → 0 < β i) (hα : ∀ i, i < a → 0 < α i)
    (Q : ℕ → Polynomial ℝ)
    (hQ : ∀ n, EndpointMultiplicity.candPoly d k n = Polynomial.X ^ k * Q n) :
    Tendsto (fun n : ℕ => (((Q n).rootMultiplicity 1 : ℕ) : ℝ) / ((n : ℝ) - k))
      atTop (𝓝 (theta1 a b k)) := by
  refine (tendsto_delta1_density hab hak).congr' ?_
  filter_upwards [eventually_ge_atTop k] with n hn
  have hmul : (Q n).rootMultiplicity 1 = (Packing.delta1 n k a b).toNat :=
    rootMultiplicity_one_of_eq_X_pow_mul hd hd' hn hab.le hkb hβ hα (hQ n)
  rw [hmul]
  congr 1
  rw [← Int.cast_natCast, Int.toNat_of_nonneg (Packing.delta1_nonneg n k a b hn)]

end Density

/-! ## Axiom footprints -/

section AxiomGuards

/-- info: 'EdreiRecon.EndpointDual.edreiRefl_hSeries' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms edreiRefl_hSeries

/--
info: 'EdreiRecon.EndpointDual.rootMultiplicity_one_staircaseReduced' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms rootMultiplicity_one_staircaseReduced

/-- info: 'EdreiRecon.EndpointDual.rootMultiplicity_one_candPoly' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rootMultiplicity_one_candPoly

/--
info: 'EdreiRecon.EndpointDual.tendsto_normPoly_rootMultiplicity_one_density' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tendsto_normPoly_rootMultiplicity_one_density

end AxiomGuards

end EndpointDual

end EdreiRecon
