-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Response/FirstResponse.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Response/FirstResponse.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Response/FirstResponse.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Response.SeriesQuotient

/-!
# The first complete projection defect

Formalizes `shields-2026-skew-ribbon-period.tex`, section "Endpoint poles and outward boundary
defects" (`sec:poles`, `lem:first-response`, `eq:first-response`).

For a return setup `S` with invertible core, a cap residual `v` vanishing on the core columns and
equal to `G_u + O(ν⁻¹)` on the unit `u`, and `l = l_∞ + O(ν⁻¹)` with unit constant term, the
quotient `T = x_R / l` of the projected numerator `x_R = ∑ y_i z^{c-i}` by `l` satisfies, through
every degree,
`T = ν⁻¹ ∑_u G_u φ_u / l_∞ + O(ν⁻²)` with
`φ_u(z) = z^{c-u} - ∑_i (Y A⁻¹)_{u i} z^{c-i}`.

Sorry-free.
-/

namespace SkewRibbonPeriod.Response

open PowerSeries HahnSeries

namespace ProjSetup

variable (S : ProjSetup)

/-- The numerator polynomial `x_R(z) = ∑_{i ∈ I₀ ∪ Z} y_i z^{c-i}`. -/
noncomputable def numer (c : ℤ) (y : ℤ → HahnSeries ℤ LamK) : PowerSeries (HahnSeries ℤ LamK) :=
  ∑ i : S.I₀, PowerSeries.monomial (c - (i : ℤ)).toNat (y i)
    + ∑ z : S.Z, PowerSeries.monomial (c - (z : ℤ)).toNat (y z)

/-- The limiting numerator `∑_u G_u φ_u`. -/
noncomputable def phiSum (c : ℤ) (G : S.Z → LamK) : PowerSeries LamK :=
  ∑ z : S.Z, PowerSeries.monomial (c - (z : ℤ)).toNat (G z)
    - ∑ i : S.I₀, PowerSeries.monomial (c - (i : ℤ)).toNat
        (∑ z : S.Z, G z * (S.Y * S.A⁻¹) z i)

theorem smallPS_monomial {s : ℤ} (n : ℕ) {a : HahnSeries ℤ LamK} (h : Small s a) :
    SmallPS s (PowerSeries.monomial n a) := fun k => by
  rw [PowerSeries.coeff_monomial]
  split_ifs
  · exact h
  · exact Small.zero s

theorem smallPS_sum {ι : Type*} (t : Finset ι) {s : ℤ} {f : ι → PowerSeries (HahnSeries ℤ LamK)}
    (h : ∀ i ∈ t, SmallPS s (f i)) : SmallPS s (∑ i ∈ t, f i) := fun k => by
  rw [map_sum]; exact Small.sum _ fun i hi => h i hi k

theorem C_mul_monomial' (n : ℕ) (b a : HahnSeries ℤ LamK) :
    PowerSeries.C b * PowerSeries.monomial n a = PowerSeries.monomial n (b * a) := by
  ext k
  simp [PowerSeries.coeff_C_mul, PowerSeries.coeff_monomial]

theorem map_monomial_cK (n : ℕ) (g : LamK) :
    PowerSeries.map cK (PowerSeries.monomial n g) = PowerSeries.monomial n (cK g) := by
  ext k
  simp [PowerSeries.coeff_map, PowerSeries.coeff_monomial]
  split_ifs <;> simp

theorem numer_expansion (hdet : S.A.det ≠ 0) (c : ℤ) (v y : ℤ → HahnSeries ℤ LamK)
    (G : S.Z → LamK)
    (hvG : ∀ z : S.Z, Small 1 (v z - cK (G z)))
    (hy : ∀ z : S.Z, Small 2 (y z - tinv * v z))
    (hyi : ∀ i : S.I₀, Small 2 (y i + tinv * ∑ z : S.Z, v z * (S.Y * S.A⁻¹).map cK z i)) :
    SmallPS 2 (S.numer c y - PowerSeries.C tinv * PowerSeries.map cK (S.phiSum c G)) := by
  have hz : ∀ z : S.Z, Small 2 (y z - tinv * cK (G z)) := fun z => by
    have e : y z - tinv * cK (G z) = (y z - tinv * v z) + tinv * (v z - cK (G z)) := by ring
    rw [e]
    exact (hy z).add (by simpa using small_tinv.mul (hvG z))
  have hi : ∀ i : S.I₀, Small 2
      (y i + tinv * cK (∑ z : S.Z, G z * (S.Y * S.A⁻¹) z i)) := fun i => by
    have e : y i + tinv * cK (∑ z : S.Z, G z * (S.Y * S.A⁻¹) z i)
        = (y i + tinv * ∑ z : S.Z, v z * (S.Y * S.A⁻¹).map cK z i)
          - tinv * ∑ z : S.Z, (v z - cK (G z)) * (S.Y * S.A⁻¹).map cK z i := by
      simp only [map_sum, map_mul, Matrix.map_apply, sub_mul, Finset.sum_sub_distrib]
      ring
    rw [e]
    refine (hyi i).sub ?_
    have : Small 1 (∑ z : S.Z, (v z - cK (G z)) * (S.Y * S.A⁻¹).map cK z i) :=
      Small.sum _ fun z _ => by simpa using (hvG z).mul (small_const ((S.Y * S.A⁻¹) z i))
    simpa using small_tinv.mul this
  have e : S.numer c y - PowerSeries.C tinv * PowerSeries.map cK (S.phiSum c G)
      = ∑ i : S.I₀, PowerSeries.monomial (c - (i : ℤ)).toNat
          (y i + tinv * cK (∑ z : S.Z, G z * (S.Y * S.A⁻¹) z i))
        + ∑ z : S.Z, PowerSeries.monomial (c - (z : ℤ)).toNat (y z - tinv * cK (G z)) := by
    unfold numer phiSum
    simp only [map_sub, map_add, map_sum, mul_sub, mul_add, Finset.mul_sum, map_monomial_cK,
      C_mul_monomial', Finset.sum_add_distrib, Finset.sum_sub_distrib]
    abel
  rw [e]
  exact (smallPS_sum _ fun i _ => smallPS_monomial _ (hi i)).add
    (smallPS_sum _ fun z _ => smallPS_monomial _ (hz z))

/-- The constant coefficient of the limiting numerator: with every unit below the top `c`, every
core row at most `c`, and `c` a core row, `[z⁰] ∑_u G_u φ_u = -∑_u G_u (Y A⁻¹)_{u c}`; this is where the column `A₀⁻¹ e_c` of
`eq:end-pole-expansion` enters. -/
theorem phiSum_coeff_zero (c : ℤ) (G : S.Z → LamK) (hZ : ∀ z ∈ S.Z, z < c)
    (hI : ∀ i ∈ S.I₀, i ≤ c) (hc : c ∈ S.I₀) :
    PowerSeries.coeff 0 (S.phiSum c G) = -∑ z : S.Z, G z * (S.Y * S.A⁻¹) z ⟨c, hc⟩ := by
  unfold phiSum
  simp only [map_sub, map_sum, PowerSeries.coeff_monomial]
  have h1 : ∑ z : S.Z, (if 0 = (c - (z : ℤ)).toNat then G z else 0) = 0 :=
    Finset.sum_eq_zero fun z _ => by
      have := hZ z z.2
      rw [if_neg (by omega)]
  have h2 : ∑ i : S.I₀, (if 0 = (c - (i : ℤ)).toNat then
      ∑ z : S.Z, G z * (S.Y * S.A⁻¹) z i else 0) = ∑ z : S.Z, G z * (S.Y * S.A⁻¹) z ⟨c, hc⟩ := by
    rw [Finset.sum_eq_single ⟨c, hc⟩]
    · simp
    · intro i _ hi
      rw [if_neg]
      intro h0
      apply hi
      ext
      have := hI i i.2
      simp only; omega
    · simp
  rw [h1, zero_sub, ← h2]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs <;> simp

/-- **`lem:first-response` (generic form).**  Let `v` be the cap residual on the return columns,
zero on the core columns and `G_u + O(ν⁻¹)` on the unit `u`.  Then the projection `y = v B_R⁻¹`
exists uniquely, and for every `l = l_∞ + O(ν⁻¹)` with unit constant term, the quotient `T` of
`x_R = ∑ y_i z^{c-i}` by `l` (`T l = x_R`) satisfies `T = ν⁻¹ ∑_u G_u φ_u / l_∞ + O(ν⁻²)`,
coefficientwise. -/
theorem first_response (hdet : S.A.det ≠ 0) (c : ℤ) (v : ℤ → HahnSeries ℤ LamK) (G : S.Z → LamK)
    (hv0 : ∀ k : S.I₀, v (S.e k) = 0) (hvG : ∀ z : S.Z, Small 1 (v z - cK (G z)))
    {l : PowerSeries (HahnSeries ℤ LamK)} {lInf : PowerSeries LamK}
    (hl0 : PowerSeries.constantCoeff l = 1) (hlInf0 : PowerSeries.constantCoeff lInf = 1)
    (hl : SmallPS 1 (l - PowerSeries.map cK lInf)) :
    ∃ y : ℤ → HahnSeries ℤ LamK, S.IsProj v y ∧ (∀ y', S.IsProj v y' → y' = y) ∧
      ∀ T : PowerSeries (HahnSeries ℤ LamK), T * l = S.numer c y →
        SmallPS 2 (T - PowerSeries.C tinv *
          PowerSeries.map cK (S.phiSum c G * lInf⁻¹)) := by
  have hv : ∀ z : S.Z, Small 0 (v z) := fun z => by
    have e : v z = (v z - cK (G z)) + cK (G z) := by ring
    rw [e]; exact ((hvG z).mono (by norm_num)).add (small_const _)
  obtain ⟨y, hp, hu, hz, hi⟩ := S.proj_first_order_setup hdet v hv0 hv
  refine ⟨y, hp, hu, fun T hT => ?_⟩
  exact first_order_quotient hl0 hlInf0 hl
    (S.numer_expansion hdet c v y G hvG hz hi) hT

end ProjSetup

/-- The conclusion of `lem:boolean` for one end: the coefficientwise limit of the cap response
`T = x / l` as `ν → ∞` is a constant series `e ∈ {0, 1}`. -/
def BooleanLimit (T : PowerSeries (HahnSeries ℤ LamK)) : Prop :=
  ∃ e : LamK, (e = 0 ∨ e = 1) ∧ SmallPS 1 (T - PowerSeries.C (cK e))

/-- The weighted limit of `lem:boolean`: `x⁰ → a` coefficientwise, for a series `a` over `LamK`
(`(c - σ) l_∞ - Θ_z l_∞` in the paper). -/
def WeightedLimit (x : PowerSeries (HahnSeries ℤ LamK)) (a : PowerSeries LamK) : Prop :=
  SmallPS 1 (x - PowerSeries.map cK a)

end SkewRibbonPeriod.Response
