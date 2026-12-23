-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Response/RowExpansion.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Response/RowExpansion.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Response/RowExpansion.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Response.RowRepresentation

/-!
# The first-order response when the return rows lie in the cap rows

Formalizes `shields-2026-skew-ribbon-period.tex`, section "Endpoint poles and outward boundary
defects" (`sec:poles`, `lem:first-response`, `eq:first-response`, the case `e_R = 1`).

When the return rows contain the top row `c` and lie in the cap rows `U`, the exact row
representation (`row_representation`) writes `x_R - l` as a sum over the missing cap rows `u`.
With `ℓ_u = -ν⁻¹ G_u + O(ν⁻²)` and `ρ_u → ρ_u^∞`, the quotient `T = x_R / l` satisfies
`T = 1 + ν⁻¹ ∑_u G_u φ_u / l_∞ + O(ν⁻²)`, `φ_u(z) = z^{c-u} - ∑_i (ρ_u^∞)_i z^{c-i}`.

Sorry-free.
-/

namespace SkewRibbonPeriod.Response

open PowerSeries HahnSeries

/-- `∑_{i ∈ t} f_i z^{c-i}` over the Laurent series. -/
noncomputable def lin (t : Finset ℤ) (f : ℤ → HahnSeries ℤ LamK) (c : ℤ) :
    PowerSeries (HahnSeries ℤ LamK) :=
  ∑ i ∈ t, PowerSeries.monomial (c - i).toNat (f i)

/-- `∑_{i ∈ t} f_i z^{c-i}` over `LamK`. -/
noncomputable def linK (t : Finset ℤ) (f : ℤ → LamK) (c : ℤ) : PowerSeries LamK :=
  ∑ i ∈ t, PowerSeries.monomial (c - i).toNat (f i)

theorem map_linK (t : Finset ℤ) (f : ℤ → LamK) (c : ℤ) :
    PowerSeries.map cK (linK t f c) = lin t (fun i => cK (f i)) c := by
  unfold linK lin
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ => ProjSetup.map_monomial_cK _ _

theorem lin_add (t : Finset ℤ) (f g : ℤ → HahnSeries ℤ LamK) (c : ℤ) :
    lin t (fun i => f i + g i) c = lin t f c + lin t g c := by
  unfold lin; simp only [map_add, Finset.sum_add_distrib]

theorem lin_sub (t : Finset ℤ) (f g : ℤ → HahnSeries ℤ LamK) (c : ℤ) :
    lin t (fun i => f i - g i) c = lin t f c - lin t g c := by
  unfold lin; simp only [map_sub, Finset.sum_sub_distrib]

theorem lin_mul (t : Finset ℤ) (b : HahnSeries ℤ LamK) (f : ℤ → HahnSeries ℤ LamK) (c : ℤ) :
    PowerSeries.C b * lin t f c = lin t (fun i => b * f i) c := by
  unfold lin; rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => ProjSetup.C_mul_monomial' _ _ _

theorem smallPS_lin {t : Finset ℤ} {f : ℤ → HahnSeries ℤ LamK} {s : ℤ} (c : ℤ)
    (h : ∀ i ∈ t, Small s (f i)) : SmallPS s (lin t f c) :=
  ProjSetup.smallPS_sum _ fun i hi => ProjSetup.smallPS_monomial _ (h i hi)

theorem lin_sdiff (U t : Finset ℤ) (h : t ⊆ U) (f : ℤ → HahnSeries ℤ LamK) (c : ℤ) :
    lin U f c = lin t f c + lin (U \ t) f c := by
  unfold lin
  rw [← Finset.sum_sdiff h]; ring

theorem lin_congr (t : Finset ℤ) {f g : ℤ → HahnSeries ℤ LamK} (h : ∀ i ∈ t, f i = g i)
    (c : ℤ) : lin t f c = lin t g c := by
  unfold lin; exact Finset.sum_congr rfl fun i hi => by rw [h i hi]

theorem term_identity {ℓu f : HahnSeries ℤ LamK} {G : LamK}
    (hℓ : ℓu = -(tinv * cK G) + f) (P : PowerSeries LamK)
    (E B : PowerSeries (HahnSeries ℤ LamK)) (hB : B = -PowerSeries.map cK P + E) :
    PowerSeries.C ℓu * B - PowerSeries.C tinv * PowerSeries.map cK (PowerSeries.C G * P)
      = -(PowerSeries.C (tinv * cK G) * E) + PowerSeries.C f * B := by
  have h1 : PowerSeries.map cK (PowerSeries.C G * P)
      = PowerSeries.C (cK G) * PowerSeries.map cK P := by
    rw [map_mul, PowerSeries.map_C]
  have h2 : PowerSeries.C (tinv * cK G) = PowerSeries.C tinv * PowerSeries.C (cK G) := by
    rw [map_mul]
  rw [h1, hℓ, map_add, map_neg, h2, hB]
  ring

theorem smallPS_C {s : ℤ} {a : HahnSeries ℤ LamK} (h : Small s a) :
    SmallPS s (PowerSeries.C a) := fun k => by
  rw [PowerSeries.coeff_C]; split_ifs
  · exact h
  · exact Small.zero s

namespace ProjSetup

/-- The limiting profile `φ_u^∞(z) = z^{c-u} - ∑_i (ρ_u^∞)_i z^{c-i}`. -/
noncomputable def phiInf (R : ProjSetup) (c u : ℤ) : PowerSeries LamK :=
  PowerSeries.monomial (c - u).toNat 1 - linK (R.I₀ ∪ R.Z) (R.limA fun j => hK (u - j)) c

/-- The limiting numerator `∑_{u} G_u φ_u^∞` over the missing cap rows. -/
noncomputable def Ninf (R : ProjSetup) (M : Finset ℤ) (G : ℤ → LamK) (c : ℤ) : PowerSeries LamK :=
  ∑ u ∈ M, PowerSeries.C (G u) * R.phiInf c u

/-- **`lem:first-response`, case `e_R = 1`.**  The return rows lie in the cap rows `U` and contain
the top row `c`.  Then `T = x_R / l = 1 + ν⁻¹ ∑_u G_u φ_u^∞ / l_∞ + O(ν⁻²)`, the sum running over
the missing cap rows `u ∈ U ∖ rows`, which are not return columns and have `ℓ_u = -ν⁻¹ G_u +
O(ν⁻²)`. -/
theorem row_first_response (R : ProjSetup) (hdet : R.A.det ≠ 0) (U : Finset ℤ)
    (hU : R.I₀ ∪ R.Z ⊆ U) (c : ℤ) (ℓ v y : ℤ → HahnSeries ℤ LamK)
    (hv : ∀ j ∈ R.C₀ ∪ R.Z, v j = ∑ i ∈ U, ℓ i * hnu (i - j)) (hy : R.IsProj v y)
    (G : ℤ → LamK)
    (hmiss : ∀ u ∈ U \ (R.I₀ ∪ R.Z), u ∉ R.C₀ ∪ R.Z ∧ Small 2 (ℓ u + tinv * cK (G u)))
    {lInf : PowerSeries LamK} (hl0 : PowerSeries.constantCoeff (lin U ℓ c) = 1)
    (hlInf0 : PowerSeries.constantCoeff lInf = 1)
    (hl : SmallPS 1 (lin U ℓ c - PowerSeries.map cK lInf)) :
    ∀ T : PowerSeries (HahnSeries ℤ LamK), T * lin U ℓ c = lin (R.I₀ ∪ R.Z) y c →
      SmallPS 2 (T - 1 - PowerSeries.C tinv *
        PowerSeries.map cK (R.Ninf (U \ (R.I₀ ∪ R.Z)) G c * lInf⁻¹)) := by
  classical
  intro T hT
  set rows := R.I₀ ∪ R.Z with hrows
  set M := U \ rows with hM
  obtain ⟨ρ, hρ, hyrep⟩ := R.row_representation hdet U hU ℓ v hv hy
  -- the profile of each missing row
  have hrho : ∀ u ∈ M, ∀ i ∈ rows, Small 1 (ρ u i - cK (R.limA (fun j => hK (u - j)) i)) := by
    intro u hu i hi
    obtain ⟨hu1, -⟩ := hmiss u hu
    obtain ⟨y0, hp0, hun, hlim⟩ := R.proj_const_limit hdet (fun j => hK (u - j))
    have hpρ : R.IsProj (fun j => cK (hK (u - j))) (ρ u) := by
      refine ⟨(hρ u).1, fun j hj => ?_⟩
      have h := (hρ u).2 j hj
      have hne : u - j ≠ 0 := fun h => hu1 (by
        have : u = j := by omega
        exact this ▸ hj)
      exact h.trans (hnu_of_ne hne)
    have := hun (ρ u) hpρ
    rw [this]; exact hlim i hi
  have hlinY : lin rows y c = lin rows ℓ c + ∑ u ∈ M, PowerSeries.C (ℓ u) * lin rows (ρ u) c := by
    have e1 : lin rows y c = lin rows (fun i => ℓ i + ∑ u ∈ M, ℓ u * ρ u i) c :=
      lin_congr rows hyrep c
    have e2 : lin rows (fun i => ∑ u ∈ M, ℓ u * ρ u i) c
        = ∑ u ∈ M, PowerSeries.C (ℓ u) * lin rows (ρ u) c := by
      unfold lin
      simp only [map_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => (ProjSetup.C_mul_monomial' _ _ _).symm
    rw [e1, lin_add, e2]
  have hlinU : lin U ℓ c = lin rows ℓ c
      + ∑ u ∈ M, PowerSeries.C (ℓ u) * PowerSeries.monomial (c - u).toNat 1 := by
    rw [lin_sdiff U rows hU]
    congr 1
    unfold lin
    exact Finset.sum_congr rfl fun u _ => by rw [C_mul_monomial', mul_one]
  set D := lin rows y c - lin U ℓ c with hD
  have hDsum : D = ∑ u ∈ M, PowerSeries.C (ℓ u) *
      (lin rows (ρ u) c - PowerSeries.monomial (c - u).toNat 1) := by
    rw [hD, hlinY, hlinU]
    simp only [mul_sub, Finset.sum_sub_distrib]
    ring
  have hterm : ∀ u ∈ M, SmallPS 2 (PowerSeries.C (ℓ u) *
        (lin rows (ρ u) c - PowerSeries.monomial (c - u).toNat 1)
      - PowerSeries.C tinv * PowerSeries.map cK (PowerSeries.C (G u) * R.phiInf c u)) := by
    intro u hu
    obtain ⟨-, hf⟩ := hmiss u hu
    set Eρ : ℤ → HahnSeries ℤ LamK := fun i => ρ u i - cK (R.limA (fun j => hK (u - j)) i) with hE
    have hEs : ∀ i ∈ rows, Small 1 (Eρ i) := hrho u hu
    set E := lin rows Eρ c with hEdef
    have hES : SmallPS 1 E := smallPS_lin c hEs
    have hlinρ : lin rows (ρ u) c
        = PowerSeries.map cK (linK rows (R.limA fun j => hK (u - j)) c) + E := by
      rw [map_linK, hEdef, ← lin_add]
      exact lin_congr rows (fun i _ => by simp only [hE]; ring) c
    have hB : lin rows (ρ u) c - PowerSeries.monomial (c - u).toNat 1
        = -PowerSeries.map cK (R.phiInf c u) + E := by
      unfold phiInf
      rw [map_sub, ProjSetup.map_monomial_cK, map_one cK, hlinρ]
      ring
    rw [hB]
    have hℓ : ℓ u = -(tinv * cK (G u)) + (ℓ u + tinv * cK (G u)) := by ring
    rw [term_identity hℓ (R.phiInf c u) E _ rfl]
    refine SmallPS.add ?_ ?_
    · have h1 : SmallPS 1 (PowerSeries.C (tinv * cK (G u))) :=
        smallPS_C (by simpa using small_tinv.mul (small_const (G u)))
      simpa using (h1.mul hES).neg
    · have hB0 : SmallPS 0 (-PowerSeries.map cK (R.phiInf c u) + E) :=
        (smallPS_map 0 _).neg.add (hES.mono (by norm_num))
      simpa using (smallPS_C hf).mul hB0
  have hDN : SmallPS 2 (D - PowerSeries.C tinv *
      PowerSeries.map cK (R.Ninf M G c)) := by
    have e : D - PowerSeries.C tinv * PowerSeries.map cK (R.Ninf M G c)
        = ∑ u ∈ M, (PowerSeries.C (ℓ u) *
            (lin rows (ρ u) c - PowerSeries.monomial (c - u).toNat 1)
          - PowerSeries.C tinv * PowerSeries.map cK (PowerSeries.C (G u) * R.phiInf c u)) := by
      rw [hDsum]
      unfold Ninf
      simp only [map_sum, Finset.mul_sum, Finset.sum_sub_distrib]
    rw [e]
    exact ProjSetup.smallPS_sum _ hterm
  have hT' : (T - 1) * lin U ℓ c = D := by rw [hD, sub_mul, hT, one_mul]
  exact first_order_quotient hl0 hlInf0 hl hDN hT'

end ProjSetup

end SkewRibbonPeriod.Response
