/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Operators/Residue.lean (private-count and pole-threshold route for the ribbon private words)
import SkewRestorationClock.Operators.Border
import Mathlib.RingTheory.LaurentSeries

/-!
# The residue of the bordered inverse

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`sec:heads`, `lem:span-head`): "Take the residue of the entire principal `𝒦`-block at `χ_C = 0`.
By `eq:border` it is the outer product of `U_C/U^+` and the reversed `U_{C^*}/U^-`."

Let `ι` be a field map into Laurent series in the pole coordinate `T`.  If the entries of `L`, `u`,
`w` expand to power series (are regular at `T = 0`) and `ι(χ) = T γ` with `γ(0) ≠ 0`, then
`ι(L + χ⁻¹ u ⊗ w) = ι(L) + T⁻¹ (γ⁻¹ ι(u) ι(w))`: the whole bordered inverse has a simple pole whose
residue is `γ(0)⁻¹ ι(u)(0) ⊗ ι(w)(0)`, an outer product (`residue_borderInv`, `coeff_neg_one`).

Sorry-free.
-/

namespace SkewRestorationClock.Operators

open Matrix HahnSeries PowerSeries

variable {K : Type*} [Field K] {n : Type*} [Fintype n] [DecidableEq n] (M L : Matrix n n K)
  (a b : n) {F : Type*} [Field F]

/-- The expansion of the bordered inverse at a simple pole of `χ`. -/
theorem residue_borderInv (ι : K →+* LaurentSeries F) (c i : n) (lam υ ω γ : PowerSeries F)
    (hL : ι (L c i) = ofPowerSeries ℤ F lam) (hu : ι (borderU M L a c) = ofPowerSeries ℤ F υ)
    (hw : ι (borderW M L b i) = ofPowerSeries ℤ F ω)
    (hχ : ι (borderChi M L a b) = single (1 : ℤ) (1 : F) * ofPowerSeries ℤ F γ)
    (hγ : constantCoeff γ ≠ 0) :
    ι (borderInv M L a b c i) =
      ofPowerSeries ℤ F lam + single (-1 : ℤ) (1 : F) * ofPowerSeries ℤ F (γ⁻¹ * υ * ω) := by
  have hγ1 : γ⁻¹ * γ = 1 := PowerSeries.inv_mul_cancel γ hγ
  have h1 : (ofPowerSeries ℤ F γ)⁻¹ = ofPowerSeries ℤ F γ⁻¹ := by
    symm
    apply eq_inv_of_mul_eq_one_left
    rw [← map_mul, hγ1, map_one]
  have h2 : (single (1 : ℤ) (1 : F))⁻¹ = single (-1 : ℤ) (1 : F) := by
    symm
    apply eq_inv_of_mul_eq_one_left
    rw [single_mul_single]; simp
  have hinv : (ι (borderChi M L a b))⁻¹ = single (-1 : ℤ) (1 : F) * ofPowerSeries ℤ F γ⁻¹ := by
    rw [hχ, mul_inv, h1, h2]
  have hne : borderChi M L a b ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hχ
    have hg : ofPowerSeries ℤ F γ ≠ 0 := by
      intro hz
      have := congrArg (fun f => f.coeff 0) hz
      have h3 : (ofPowerSeries ℤ F γ).coeff 0 = constantCoeff γ := by
        simpa using HahnSeries.ofPowerSeries_apply_coeff (Γ := ℤ) γ 0
      simp only [h3, HahnSeries.coeff_zero] at this
      exact hγ this
    exact (mul_ne_zero (by simp) hg) hχ.symm
  have : borderInv M L a b c i = L c i + (borderChi M L a b)⁻¹ * borderU M L a c *
      borderW M L b i := by simp [borderInv]
  rw [this, map_add, map_mul, map_mul, map_inv₀, hinv, hL, hu, hw]
  simp only [map_mul]
  ring

/-- The coefficient of `T⁻¹`: the residue is `γ(0)⁻¹ υ(0) ω(0)`. -/
theorem coeff_neg_one (lam ρ : PowerSeries F) :
    (ofPowerSeries ℤ F lam + single (-1 : ℤ) (1 : F) * ofPowerSeries ℤ F ρ).coeff (-1) =
      constantCoeff ρ := by
  have h1 := HahnSeries.coeff_single_mul_add (r := (1 : F)) (b := (-1 : ℤ))
    (x := ofPowerSeries ℤ F ρ) (a := 0)
  rw [zero_add] at h1
  rw [HahnSeries.coeff_add, h1]
  have h2 : (ofPowerSeries ℤ F lam).coeff (-1) = 0 := by
    rw [HahnSeries.ofPowerSeries_apply]
    refine HahnSeries.embDomain_of_notMem_range ?_
    rintro ⟨m, hm⟩
    have : (0 : ℤ) ≤ -1 := by rw [← hm]; exact Int.natCast_nonneg m
    omega
  rw [h2, zero_add, one_mul]
  simpa using HahnSeries.ofPowerSeries_apply_coeff (Γ := ℤ) ρ 0

end SkewRestorationClock.Operators
