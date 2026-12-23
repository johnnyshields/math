/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Operators/ResidueConj.lean (private-count and pole-threshold route for the ribbon private words)
import SkewRestorationClock.Operators.Residue

/-!
# The residue of a conjugated bordered inverse

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`sec:heads`, `lem:span-head`): the `𝒦`-block is a bordered inverse conjugated by the exterior
multipliers, `𝒦 = P (L + χ⁻¹ u ⊗ w) Q`, and its residue at `χ = 0` is the outer product of
`P u` and `w Q` evaluated at the pole.

If the entries of `P`, `Q`, `L`, `u`, `w` expand to power series in the pole coordinate and
`ι(χ) = T γ` with `γ(0) ≠ 0`, then `ι(𝒦_{ij})` is a power series plus
`T⁻¹ γ⁻¹ (∑_k π_{ik} υ_k)(∑_l ω_l q_{lj})` (`residue_conj`).

Sorry-free.
-/

namespace SkewRestorationClock.Operators

open Matrix HahnSeries PowerSeries Finset

variable {K : Type*} [Field K] {n : Type*} [Fintype n] [DecidableEq n] (M L : Matrix n n K)
  (a b : n) {F : Type*} [Field F]

theorem sum_conj_identity {R : Type*} [CommRing R] (pi q : n → R) (lam : n → n → R) (s : R)
    (υ ω : n → R) :
    ∑ l, (∑ k, pi k * (lam k l + s * υ k * ω l)) * q l =
      ∑ k, ∑ l, pi k * lam k l * q l + s * ((∑ k, pi k * υ k) * (∑ l, ω l * q l)) := by
  have h1 : ∀ l, (∑ k, pi k * (lam k l + s * υ k * ω l)) * q l =
      ∑ k, (pi k * lam k l * q l + s * ((pi k * υ k) * (ω l * q l))) := by
    intro l
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ => by ring
  simp only [h1, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [Finset.sum_comm (f := fun l k => pi k * lam k l * q l), Finset.sum_comm
    (f := fun l k => (pi k * υ k) * (ω l * q l)), Finset.sum_mul_sum]

theorem residue_conj (ι : K →+* LaurentSeries F) (P Q : Matrix n n K)
    (π q lam : n → n → PowerSeries F) (υ ω : n → PowerSeries F) (γ : PowerSeries F)
    (hP : ∀ i k, ι (P i k) = ofPowerSeries ℤ F (π i k))
    (hQ : ∀ l j, ι (Q l j) = ofPowerSeries ℤ F (q l j))
    (hL : ∀ k l, ι (L k l) = ofPowerSeries ℤ F (lam k l))
    (hu : ∀ k, ι (borderU M L a k) = ofPowerSeries ℤ F (υ k))
    (hw : ∀ l, ι (borderW M L b l) = ofPowerSeries ℤ F (ω l))
    (hχ : ι (borderChi M L a b) = single (1 : ℤ) (1 : F) * ofPowerSeries ℤ F γ)
    (hγ : constantCoeff γ ≠ 0) (i j : n) :
    ι ((P * borderInv M L a b * Q) i j) =
      ofPowerSeries ℤ F (∑ k, ∑ l, π i k * lam k l * q l j) +
        single (-1 : ℤ) (1 : F) * ofPowerSeries ℤ F
          (γ⁻¹ * (∑ k, π i k * υ k) * (∑ l, ω l * q l j)) := by
  have hB := fun k l => residue_borderInv M L a b ι k l (lam k l) (υ k) (ω l) γ (hL k l) (hu k)
    (hw l) hχ hγ
  have e1 : ι ((P * borderInv M L a b * Q) i j) =
      ∑ l, (∑ k, ofPowerSeries ℤ F (π i k) * (ofPowerSeries ℤ F (lam k l) +
        (single (-1 : ℤ) (1 : F) * ofPowerSeries ℤ F γ⁻¹) * ofPowerSeries ℤ F (υ k) *
          ofPowerSeries ℤ F (ω l))) * ofPowerSeries ℤ F (q l j) := by
    simp only [Matrix.mul_apply, map_sum, map_mul, hP, hQ, hB]
    refine Finset.sum_congr rfl fun l _ => ?_
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  rw [e1, sum_conj_identity (fun k => ofPowerSeries ℤ F (π i k))
    (fun l => ofPowerSeries ℤ F (q l j)) (fun k l => ofPowerSeries ℤ F (lam k l))
    (single (-1 : ℤ) (1 : F) * ofPowerSeries ℤ F γ⁻¹) (fun k => ofPowerSeries ℤ F (υ k))
    (fun l => ofPowerSeries ℤ F (ω l))]
  simp only [map_sum, map_mul]
  ring

end SkewRestorationClock.Operators
