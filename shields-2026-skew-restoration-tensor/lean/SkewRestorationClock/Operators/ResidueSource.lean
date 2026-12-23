/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Operators/ResidueSource.lean (private-count and pole-threshold route for the ribbon private words)
import SkewRestorationClock.Operators.PoleRegular
import SkewRestorationClock.Operators.HeadBlocks

/-!
# The source residue and the extreme entry

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`sec:heads`, `lem:span-head`): "On the source the residue is `e e_w^t`, by subtracting the other
neutral choice, regular there", and the extreme entry of `eq:border`.

* `residue_extreme`: the extreme entry of a bordered inverse is `χ⁻¹`, so with `ι(χ) = T γ` its
  expansion is `T⁻¹ γ⁻¹`: the extreme residue is determined by `χ` alone.
* `residue_head_difference`: if two heads differ by `e ⊗ f` (`lem_include`), the first row `f` of
  the larger is regular except its last entry, which is `T⁻¹` plus a regular series, and the smaller
  head is regular, then the larger head is regular except for the entry `(0, w)`, which is `T⁻¹`
  plus a regular series: its residue is `e ⊗ e_w^T`.

Sorry-free.
-/

namespace SkewRestorationClock.Operators

open Matrix HahnSeries PowerSeries SkewRestorationClock.Ribbon

section Border

variable {K : Type*} [Field K] {n : Type*} [Fintype n] [DecidableEq n] (M L : Matrix n n K)
  (a b : n) {F : Type*} [Field F] {C I : Finset n}

/-- The extreme entry of the bordered inverse is `χ⁻¹`. -/
theorem borderInv_extreme (hL : IsPaddedInverse M L C I) (ha : a ∉ C) (hb : b ∉ I) :
    borderInv M L a b a b = (borderChi M L a b)⁻¹ := by
  have h1 : L a b = 0 := hL.row_eq_zero a ha b
  have h2 : borderU M L a a = 1 := borderU_a a hL.row_eq_zero ha
  have h3 : borderW M L b b = 1 := borderW_b b hL.col_eq_zero hb
  simp [borderInv, h1, h2, h3]

theorem residue_extreme (ι : K →+* LaurentSeries F) (hL : IsPaddedInverse M L C I) (ha : a ∉ C)
    (hb : b ∉ I) (γ : PowerSeries F)
    (hχ : ι (borderChi M L a b) = single (1 : ℤ) (1 : F) * ofPowerSeries ℤ F γ)
    (hγ : constantCoeff γ ≠ 0) :
    ι (borderInv M L a b a b) = single (-1 : ℤ) (1 : F) * ofPowerSeries ℤ F γ⁻¹ := by
  have hne : borderChi M L a b ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hχ
    have h3 : (ofPowerSeries ℤ F γ).coeff 0 = constantCoeff γ := by
      simpa using HahnSeries.ofPowerSeries_apply_coeff (Γ := ℤ) γ 0
    have hg : ofPowerSeries ℤ F γ ≠ 0 := fun hz => hγ (by rw [← h3, hz]; rfl)
    exact (mul_ne_zero (by simp) hg) hχ.symm
  have hγ1 : γ⁻¹ * γ = 1 := PowerSeries.inv_mul_cancel γ hγ
  have h1 : (ofPowerSeries ℤ F γ)⁻¹ = ofPowerSeries ℤ F γ⁻¹ := by
    symm
    apply eq_inv_of_mul_eq_one_left
    rw [← map_mul, hγ1, map_one]
  have h2 : (single (1 : ℤ) (1 : F))⁻¹ = single (-1 : ℤ) (1 : F) := by
    symm
    apply eq_inv_of_mul_eq_one_left
    rw [single_mul_single]; simp
  rw [borderInv_extreme M L a b hL ha hb, map_inv₀, hχ, mul_inv, h1, h2]

end Border

variable {K : Type*} [Field K] {w : ℕ}

/-- **The source residue.**  `PB - PA = e ⊗ f`; `PA` regular; the first row `f` of `PB` regular
except in the last place, `T⁻¹` plus a regular series.  Then every entry of `PB` is regular except
`(0, w)`, which is `T⁻¹` plus a regular series. -/
theorem residue_head_difference (ι : K →+* LaurentSeries KK)
    (PA PB : Matrix (Fin (w + 1)) (Fin (w + 1)) K)
    (hdiff : PB - PA = Matrix.vecMulVec (coeffVec w (1 : K⟦X⟧)) (PB 0))
    (hA : ∀ i j, Regular (ι (PA i j)))
    (hf : ∀ j, j ≠ Fin.last w → Regular (ι (PB 0 j)))
    (hfw : ∃ φ : PowerSeries KK, ι (PB 0 (Fin.last w)) = single (-1 : ℤ) (1 : KK) +
      ofPowerSeries ℤ KK φ) (i j : Fin (w + 1)) :
    ∃ φ : PowerSeries KK, ι (PB i j) = ofPowerSeries ℤ KK φ +
      (if i = 0 ∧ j = Fin.last w then single (-1 : ℤ) (1 : KK) else 0) := by
  have h1 : PB i j = PA i j + coeffVec w (1 : K⟦X⟧) i * PB 0 j := by
    have := congrFun (congrFun hdiff i) j
    simp only [Matrix.sub_apply, Matrix.vecMulVec_apply] at this
    linear_combination this
  have he : coeffVec w (1 : K⟦X⟧) i = if i = 0 then 1 else 0 := by
    simp only [coeffVec_apply, PowerSeries.coeff_one]
    by_cases h : i = 0
    · simp [h]
    · have : (i : ℕ) ≠ 0 := fun h' => h (Fin.ext (by rw [h', Fin.val_zero]))
      simp [h, this]
  obtain ⟨φA, hφA⟩ := hA i j
  rw [h1, he, map_add]
  by_cases hi : i = 0
  · subst hi
    by_cases hj : j = Fin.last w
    · subst hj
      obtain ⟨φ, hφ⟩ := hfw
      refine ⟨φA + φ, ?_⟩
      rw [if_pos rfl, if_pos ⟨rfl, rfl⟩, map_mul, map_one, one_mul, hφ, ← hφA, map_add]
      ring
    · obtain ⟨φ, hφ⟩ := hf j hj
      refine ⟨φA + φ, ?_⟩
      rw [if_pos rfl, if_neg (fun h => hj h.2), map_mul, map_one, one_mul, ← hφA, map_add, add_zero]
      have : ι (PB 0 j) = ofPowerSeries ℤ KK φ := hφ.symm
      rw [this]
  · exact ⟨φA, by rw [if_neg hi, if_neg (fun h => hi h.1), map_mul, map_zero, zero_mul,
      add_zero, add_zero, ← hφA]⟩

/-- **`lem:span-head`, the source residue from `lem:include`.**  With the selections of
`lem:include` (`I_A ⊆ I_B`, `C_B ⊆ C_A ∪ {0}`, `0 ∉ C_A`), the head `P_B` of the internal
selection differs from the initial head `P_A` by `e ⊗ f` (`lem_include`); if `P_A` is regular and
the first row of `P_B` is regular except `T⁻¹ + regular` in the corner, the residue of `P_B` is
`e ⊗ e_w^T`. -/
theorem residue_of_include {H : K⟦X⟧} {LA LB : Matrix (Fin (w + 1)) (Fin (w + 1)) K}
    {CA IA CB IB : Finset (Fin (w + 1))} (hA : IsPaddedInverse (mulMat w H) LA CA IA)
    (hB : IsPaddedInverse (mulMat w H) LB CB IB) (hI : IA ⊆ IB) (hC : CB ⊆ insert 0 CA)
    (h0 : 0 ∉ CA) (ι : K →+* LaurentSeries KK)
    (hReg : ∀ i j, Regular (ι (projOpOf LA H (unitU w LA H) i j)))
    (hf : ∀ j, j ≠ Fin.last w → Regular (ι (projOpOf LB H (unitU w LA H) 0 j)))
    (hfw : ∃ φ : PowerSeries KK, ι (projOpOf LB H (unitU w LA H) 0 (Fin.last w)) =
      single (-1 : ℤ) (1 : KK) + ofPowerSeries ℤ KK φ) (i j : Fin (w + 1)) :
    ∃ φ : PowerSeries KK, ι (projOpOf LB H (unitU w LA H) i j) = ofPowerSeries ℤ KK φ +
      (if i = 0 ∧ j = Fin.last w then single (-1 : ℤ) (1 : KK) else 0) :=
  residue_head_difference ι _ _ (lem_include hA hB hI hC h0) hReg hf hfw i j

end SkewRestorationClock.Operators
