-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Poles/EndFilter/TopSupport.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Poles/EndFilter/TopSupport.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Poles/EndFilter/TopSupport.lean (dependency closure of the cell admission)
import Mathlib.LinearAlgebra.Matrix.Block
import SkewRibbonPeriod.Response.FirstResponse
import SkewRibbonPeriod.Poles.EndFilter.LocalForcing

/-!
# The top column of the core inverse lives on the highest component

Formalizes `shields-2026-skew-ribbon-period.tex`, section "Endpoint poles and outward boundary
defects" (`sec:poles`, the paragraph before `eq:end-pole-expansion`): "If the highest component
has support `[b, c)`, then `A₀⁻¹ e_c` is supported on that component.  Rows below `b` are negative
against its columns."

For a return setup `S` whose core equivalence `e` keeps the labels at or above `b` on both sides,
the core block `A = (h⁺_{i - e i'})` is block triangular for the split `{< b}`, `{≥ b}`, since a row
below `b` against a column at or above `b` has a negative index.  Hence its inverse is block
triangular as well, and the column `c ≥ b` of `A⁻¹` vanishes on every index below `b`
(`inv_top_support`).

Writing the highest component through its core rows `ρ`, core columns `κ`, top row `c` and bottom
column `ibot`, the column `A⁻¹ e_c` restricted to it solves the full component system against the
top unit vector, so `top_row_projection` reads every unit row `z` as `f_z / F_D`
(`yinv_top_projection`).  With `phiSum_coeff_zero` this gives the constant coefficient of the
limiting numerator `∑_u G_u φ_u` as `-∑_u G_u f_u / F_D` (`phiSum_coeff_zero_top`), and with the
forcings `G_u = g_u - F_D U_u` of `eq:cap-pole-regular` as the endpoint expansion
`∑_u (-f_u g_u / F_D + U_u f_u)` of `eq:end-pole-expansion` (`phiSum_coeff_zero_end`).

Sorry-free.
-/

namespace SkewRibbonPeriod.Response

open Matrix

namespace ProjSetup

variable (S : ProjSetup)

theorem hK_of_nonpos {z : ℤ} (hz : z ≤ 0) : hK z = 0 := by
  unfold hK; simp only [show ¬ (0 < z) by omega, ↓reduceIte]

/-- The core block is block triangular for the split at `b`: a row below `b` against a column at
or above `b` has a negative index. -/
theorem A_blockTriangular (b : ℤ) (he : ∀ i : S.I₀, b ≤ (S.e i : ℤ) ↔ b ≤ (i : ℤ)) :
    S.A.BlockTriangular fun i : S.I₀ => decide ((i : ℤ) < b) := by
  intro i j hij
  dsimp only at hij
  have hj : ¬ ((j : ℤ) < b) := by
    intro h; rw [decide_eq_true h] at hij; revert hij; cases decide ((i : ℤ) < b) <;> decide
  have hi : (i : ℤ) < b := by
    by_contra h; rw [decide_eq_false h] at hij; revert hij; cases decide ((j : ℤ) < b) <;> decide
  have hej : b ≤ (S.e j : ℤ) := (he j).mpr (by omega)
  simp only [A, of_apply]
  exact hK_of_nonpos (by omega)

/-- **`A₀⁻¹ e_c` is supported on the highest component.**  For `c ≥ b`, the column `c` of the
inverse core block vanishes on every index below `b`. -/
theorem inv_top_support (b : ℤ) (he : ∀ i : S.I₀, b ≤ (S.e i : ℤ) ↔ b ≤ (i : ℤ))
    (hdet : S.A.det ≠ 0) {c i' : S.I₀} (hc : b ≤ (c : ℤ)) (hi : (i' : ℤ) < b) :
    S.A⁻¹ i' c = 0 := by
  let _ : Invertible S.A := invertibleOfIsUnitDet _ (isUnit_iff_ne_zero.mpr hdet)
  have h := blockTriangular_inv_of_blockTriangular (S.A_blockTriangular b he)
  apply h
  have : ¬ ((c : ℤ) < b) := by omega
  change decide ((c : ℤ) < b) < decide ((i' : ℤ) < b)
  rw [decide_eq_false this, decide_eq_true hi]
  decide

section Component

variable {b : ℤ} (he : ∀ i : S.I₀, b ≤ (S.e i : ℤ) ↔ b ≤ (i : ℤ)) (hdet : S.A.det ≠ 0)
  {c ibot : S.I₀} (hc : b ≤ (c : ℤ))
  {n : Type*} [Fintype n] [DecidableEq n] (ρ κ : n → S.I₀)
  (hκ : Function.Injective κ) (hbot : ∀ k, κ k ≠ ibot)
  (hcol : ∀ i' : S.I₀, b ≤ (i' : ℤ) → i' = ibot ∨ ∃ k, κ k = i')
  (hρc : ∀ j, ρ j ≠ c)

omit [DecidableEq n] in
include he hdet hc hκ hbot hcol in
/-- A row against the column `A⁻¹ e_c` reads only the bottom column and the core columns of the
highest component. -/
theorem sum_inv_top (w : S.I₀ → LamK) :
    ∑ i', w i' * S.A⁻¹ i' c = w ibot * S.A⁻¹ ibot c + ∑ k, w (κ k) * S.A⁻¹ (κ k) c := by
  classical
  have hsub : insert ibot (Finset.univ.image κ) ⊆ Finset.univ := Finset.subset_univ _
  rw [← Finset.sum_subset hsub]
  · rw [Finset.sum_insert, Finset.sum_image fun x _ y _ h => hκ h]
    simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
    exact fun k => hbot k
  · intro i' _ hi'
    have hlt : (i' : ℤ) < b := by
      by_contra hge
      rcases hcol i' (by omega) with h | ⟨k, hk⟩
      · exact hi' (Finset.mem_insert.mpr (Or.inl h))
      · exact hi' (Finset.mem_insert.mpr (Or.inr (Finset.mem_image.mpr ⟨k, Finset.mem_univ _, hk⟩)))
    rw [S.inv_top_support b he hdet hc hlt, mul_zero]

/-- The core matrix `K` of the highest component: its core rows against its core columns. -/
noncomputable def compK : Matrix n n LamK := Matrix.of fun j k => S.A (ρ j) (κ k)

/-- The top entries `a₀` of the highest component. -/
noncomputable def compA0 (c : S.I₀) : n → LamK := fun k => S.A c (κ k)

/-- The bottom entries `b` of the highest component. -/
noncomputable def compB (ibot : S.I₀) : n → LamK := fun j => S.A (ρ j) ibot

/-- The entries `M(z, C)` of a row `z` against the core columns of the highest component. -/
noncomputable def compM (z : ℤ) : n → LamK := fun k => hK (z - (S.e (κ k) : ℤ))

include he hdet hc hκ hbot hcol hρc in
/-- **The exact top-row projection of the highest component.**  The row `z` against the column
`A⁻¹ e_c` of the full core inverse is `f_z / F_D` of the highest component. -/
theorem yinv_top_projection (hKu : IsUnit (S.compK ρ κ).det)
    (hFD : LocalForcing.localFD (S.compK ρ κ) (S.compA0 κ c) (S.compB ρ ibot) (S.A c ibot) ≠ 0)
    (z : ℤ) :
    ∑ i', hK (z - (S.e i' : ℤ)) * S.A⁻¹ i' c =
      LocalForcing.freshF (S.compK ρ κ) (S.compB ρ ibot) (S.compM κ z) (hK (z - (S.e ibot : ℤ))) /
        LocalForcing.localFD (S.compK ρ κ) (S.compA0 κ c) (S.compB ρ ibot) (S.A c ibot) := by
  have hmul : S.A * S.A⁻¹ = 1 := mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet)
  have hrow : ∀ i, ∑ i', S.A i i' * S.A⁻¹ i' c = if i = c then 1 else 0 := by
    intro i
    have := congrFun (congrFun hmul i) c
    rw [mul_apply] at this
    rw [this, one_apply]
  have hsum := S.sum_inv_top he hdet hc κ hκ hbot hcol
  rw [hsum]
  have htop : S.compA0 κ c ⬝ᵥ (fun k => S.A⁻¹ (κ k) c) + S.A c ibot * S.A⁻¹ ibot c = 1 := by
    have := hrow c
    simp only [hsum, ↓reduceIte] at this
    simp only [dotProduct, compA0]
    linear_combination this
  have hcore : S.compK ρ κ *ᵥ (fun k => S.A⁻¹ (κ k) c) + S.A⁻¹ ibot c • S.compB ρ ibot = 0 := by
    ext j
    have := hrow (ρ j)
    simp only [hsum, hρc j, ↓reduceIte] at this
    simp only [Pi.add_apply, mulVec, dotProduct, compK, compB, of_apply, Pi.smul_apply,
      smul_eq_mul, Pi.zero_apply]
    linear_combination this
  rw [← LocalForcing.top_row_projection hKu hFD htop hcore]
  simp only [dotProduct, compM]
  ring

include he hdet hc hκ hbot hcol hρc in
/-- **The constant coefficient of the limiting numerator on the highest component.**  With every
unit below the top `c`, every core row at most `c`, and the highest component carrying the column
`A⁻¹ e_c`, `[z⁰] ∑_u G_u φ_u = -∑_u G_u f_u / F_D`. -/
theorem phiSum_coeff_zero_top (G : S.Z → LamK) (hZ : ∀ z ∈ S.Z, z < c)
    (hI : ∀ i ∈ S.I₀, i ≤ c) (hKu : IsUnit (S.compK ρ κ).det)
    (hFD : LocalForcing.localFD (S.compK ρ κ) (S.compA0 κ c) (S.compB ρ ibot) (S.A c ibot) ≠ 0) :
    PowerSeries.coeff 0 (S.phiSum c G) =
      -∑ z : S.Z, G z *
        (LocalForcing.freshF (S.compK ρ κ) (S.compB ρ ibot) (S.compM κ z)
            (hK ((z : ℤ) - (S.e ibot : ℤ))) /
          LocalForcing.localFD (S.compK ρ κ) (S.compA0 κ c) (S.compB ρ ibot) (S.A c ibot)) := by
  rw [S.phiSum_coeff_zero c G hZ hI c.2]
  congr 1
  refine Finset.sum_congr rfl fun z _ => ?_
  congr 1
  rw [← S.yinv_top_projection he hdet hc ρ κ hκ hbot hcol hρc hKu hFD z]
  simp only [mul_apply, Y, of_apply]

include he hdet hc hκ hbot hcol hρc in
/-- **`eq:end-pole-expansion` on the highest component.**  If moreover every forcing has the form
`G_u = g_u - F_D U_u` of `eq:cap-pole-regular`, the constant coefficient of the limiting numerator
is the endpoint expansion `∑_u (-f_u g_u / F_D + U_u f_u)`: a pole part with the endpoint products
`P_u = f_u g_u` over the monic factor `F_D`, and a regular part. -/
theorem phiSum_coeff_zero_end (G g U : S.Z → LamK) (hZ : ∀ z ∈ S.Z, z < c)
    (hI : ∀ i ∈ S.I₀, i ≤ c) (hKu : IsUnit (S.compK ρ κ).det)
    (hFD : LocalForcing.localFD (S.compK ρ κ) (S.compA0 κ c) (S.compB ρ ibot) (S.A c ibot) ≠ 0)
    (hG : ∀ z, G z = g z -
      LocalForcing.localFD (S.compK ρ κ) (S.compA0 κ c) (S.compB ρ ibot) (S.A c ibot) * U z) :
    PowerSeries.coeff 0 (S.phiSum c G) =
      ∑ z : S.Z,
        (-(LocalForcing.freshF (S.compK ρ κ) (S.compB ρ ibot) (S.compM κ z)
              (hK ((z : ℤ) - (S.e ibot : ℤ))) * g z /
            LocalForcing.localFD (S.compK ρ κ) (S.compA0 κ c) (S.compB ρ ibot) (S.A c ibot)) +
          U z * LocalForcing.freshF (S.compK ρ κ) (S.compB ρ ibot) (S.compM κ z)
              (hK ((z : ℤ) - (S.e ibot : ℤ)))) := by
  rw [S.phiSum_coeff_zero_top he hdet hc ρ κ hκ hbot hcol hρc G hZ hI hKu hFD,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [← LocalForcing.endpoint_summand hFD (hG z)]
  ring

end Component

end ProjSetup

end SkewRibbonPeriod.Response
