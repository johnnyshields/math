/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonPeriod.Response.CapInstance
import SkewRibbonPeriod.Poles.EndFilter.LocalForcing

/-!
# The limiting cap forcing is the endpoint forcing of its core

Formalizes `shields-2026-skew-ribbon-period.tex`, section "Endpoint poles and outward boundary
defects" (`sec:poles`, the forcing `G_u = ∑_i ℓ_i^∞ h_{i-u}` of `lem:first-response` and the
endpoint value `g_z` of `eq:local-pole-data`).

For a cap setup `S` with top row `c`, the limit `ℓ_∞` of the cap vector is `(1, -a₀ A⁻¹)` on the
rows `(c, I₀)` with `a₀ = h_{c - C₀}`, and zero on the units.  Its forcing at a column `j` is
therefore the endpoint value of `lem:local-forcing` for the core `K = A`:
`G_j = h_{c-j} - a₀ A⁻¹ M(I₀, j) = g_j` (`capG_eq_localG`).  This is the anchor case of
`eq:cap-pole-regular` with `U_j = 0`, read off the projection setup of `lem:first-response`.

Sorry-free.
-/

namespace SkewRibbonPeriod.Response

open Matrix

namespace ProjSetup

variable (S : ProjSetup)

/-- The top-row entries `a₀ = (h_{c - e k})_k` of the cap on the core columns. -/
noncomputable def capA0 (c : ℤ) : S.I₀ → LamK := fun k => hK (c - (S.e k : ℤ))

/-- The core rows of a column `j`: `M(I₀, j) = (h_{i - j})_i`. -/
noncomputable def colM (j : ℤ) : S.I₀ → LamK := fun i => hK ((i : ℤ) - j)

/-- **The limiting cap forcing is the endpoint forcing.**  `G_j = g_j` for the core `K = A`, top
entries `a₀ = h_{c - C₀}`, `h_{s-z} = h_{c-j}` and `M(I, z) = M(I₀, j)`. -/
theorem capG_eq_localG (c j : ℤ) :
    S.capG c j = LocalForcing.localG S.A (S.capA0 c) (hK (c - j)) (S.colM j) := by
  unfold capG LocalForcing.localG
  congr 1
  -- the units carry `ℓ_∞ = 0`, so the sum runs over the core rows
  have hsplit : ∑ i ∈ S.I₀ ∪ S.Z, S.capLim c i * hK (i - j)
      = ∑ i ∈ S.I₀, S.capLim c i * hK (i - j) := by
    rw [Finset.sum_union S.hIZ]
    have : ∑ i ∈ S.Z, S.capLim c i * hK (i - j) = 0 := by
      refine Finset.sum_eq_zero fun z hz => ?_
      have hzI : z ∉ S.I₀ := fun h => Finset.disjoint_left.mp S.hIZ h hz
      simp [capLim, hzI]
    rw [this, add_zero]
  rw [hsplit, ← Finset.sum_coe_sort S.I₀]
  have hl : ∀ i : S.I₀, S.capLim c i
      = -∑ k : S.I₀, S.capA0 c k * S.A⁻¹ k i := by
    intro i
    simp only [capLim, dif_pos i.2, capA0]
  simp only [hl, dotProduct, mulVec, colM, Finset.mul_sum, Finset.sum_mul, neg_mul,
    Finset.sum_neg_distrib, sub_eq_add_neg]
  rw [Finset.sum_comm]
  refine congrArg _ (Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => ?_)
  ring

end ProjSetup

end SkewRibbonPeriod.Response
