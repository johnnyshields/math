-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Main/FilterMixed/PresentTemplate.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Main/FilterMixed/PresentTemplate.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Main/FilterMixed/PresentTemplate.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Main.FilterMixed.PresentCap
import SkewRibbonPeriod.Main.FilterMixed.ModeEnd

/-!
# The first response of a present end on an actual template

Formalizes `shields-2026-skew-ribbon-period.tex`, section "Endpoint poles and outward boundary
defects" (`sec:poles`, `lem:first-response` with `e_R = 1`, `eq:first-response`).

For an upper cap template of column or mixed kind whose active index is a core column or a return
unit (`σ ∈ Zref → σ ∈ Zr`), the return projection of the cap residual over the actual return units
`Zr`, divided by the cap series, is `1 + ν⁻¹ φ_M / l_∞ + O(ν⁻²)`.  The constant `z`-coefficient of
`φ_M` is that of the limiting numerator of the setup with units `M = Zref ∖ Zr`, the missing cap
units, with the forcing `capG` (`present_phi_small`).

Sorry-free.
-/

namespace SkewRibbonPeriod.Response

open CapTemplate PowerSeries HahnSeries

namespace ProjSetup

/-- The constant coefficient of the limiting numerator over the missing cap rows. -/
theorem Ninf_coeff_zero (R : ProjSetup) (M : Finset ℤ) (G : ℤ → LamK) (c : ℤ)
    (hM : ∀ u ∈ M, u < c) (hI : ∀ i ∈ R.I₀ ∪ R.Z, i ≤ c) (hc : c ∈ R.I₀) :
    PowerSeries.coeff 0 (R.Ninf M G c)
      = -∑ u ∈ M, G u * R.limA (fun j => hK (u - j)) c := by
  classical
  unfold Ninf phiInf
  rw [map_sum]
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun u hu => ?_
  rw [PowerSeries.coeff_C_mul, map_sub]
  have h1 : PowerSeries.coeff 0 (PowerSeries.monomial (c - u).toNat (1 : LamK)) = 0 := by
    rw [PowerSeries.coeff_monomial, if_neg]
    have := hM u hu; omega
  have h2 : PowerSeries.coeff 0 (linK (R.I₀ ∪ R.Z) (R.limA fun j => hK (u - j)) c)
      = R.limA (fun j => hK (u - j)) c := by
    unfold linK
    rw [map_sum]
    simp only [PowerSeries.coeff_monomial]
    rw [Finset.sum_eq_single c]
    · simp
    · intro i hi hne
      have := hI i hi
      rw [if_neg]
      omega
    · intro h; exact absurd (Finset.mem_union_left _ hc) h
  rw [h1, h2]; ring

end ProjSetup

theorem zrefDiff_disjoint_I (T : CapTemplate) (X : Finset ℤ) : Disjoint T.I₀ (T.Zref \ X) :=
  Finset.disjoint_left.mpr fun x hx hz => (T.zref_vacant x (Finset.mem_sdiff.mp hz).1).2.2.1 hx

theorem zrefDiff_disjoint_C (T : CapTemplate) (X : Finset ℤ) : Disjoint T.C₀ (T.Zref \ X) :=
  Finset.disjoint_left.mpr fun x hx hz => (T.zref_vacant x (Finset.mem_sdiff.mp hz).1).2.2.2 hx

/-- The constant coefficient of the limiting numerator over a set `M` of units, in the two setups
over the same core. -/
theorem ninf_phiSum_coeff (T : CapTemplate) (hA : T.ActiveUp) (hc : T.c ∈ T.I₀) (Zr : Finset ℤ)
    (hIZ : Disjoint T.I₀ Zr) (hCZ : Disjoint T.C₀ Zr) (M : Finset ℤ)
    (hI : Disjoint T.I₀ M) (hC : Disjoint T.C₀ M) (hM : ∀ u ∈ M, u < T.c) :
    -∑ u ∈ M, (capSetup T hA hc).capG T.c u *
        (coreSetup T Zr hIZ hCZ).limA (fun j => hK (u - j)) T.c =
      PowerSeries.coeff 0 ((coreSetup T M hI hC).phiSum T.c
        (fun z => cutM true T hA hc (z : ℤ))) := by
  classical
  rw [(coreSetup T M hI hC).phiSum_coeff_zero T.c _ (fun z hz => hM z hz)
    (fun i hi => (T.core_range i (Finset.mem_union_left _ hi)).2) hc]
  congr 1
  rw [← Finset.sum_coe_sort M]
  refine Finset.sum_congr rfl fun z _ => ?_
  congr 1
  unfold ProjSetup.limA
  rw [dif_pos (show T.c ∈ (coreSetup T Zr hIZ hCZ).I₀ from hc)]
  simp only [ProjSetup.Y, Matrix.mul_apply, Matrix.of_apply]
  rfl

/-- **`lem:first-response`, `e_R = 1`, on an upper cap template.** -/
theorem present_phi_small (T : CapTemplate) (hA : T.ActiveUp) (hk : T.kind ≠ .ordinaryRow)
    (hU : ∀ u, 0 ≤ u → u < T.c → 1 ≤ T.upperHeight u) (hc : T.c ∈ T.I₀)
    (Zr : Finset ℤ) (hIZ : Disjoint T.I₀ Zr) (hCZ : Disjoint T.C₀ Zr)
    (hZr : ∀ z ∈ Zr, z ≤ T.c) (hσ : T.σ ∈ T.Zref → T.σ ∈ Zr) :
    ∃ y yR : ℤ → HahnSeries ℤ LamK,
      (capSetup T hA hc).IsProj (ProjSetup.capRhs T.c) y ∧
      (coreSetup T Zr hIZ hCZ).IsProj ((capSetup T hA hc).capResidual T.c y) yR ∧
      ∀ TT : PowerSeries (HahnSeries ℤ LamK),
        TT * (capSetup T hA hc).capL T.c y = (coreSetup T Zr hIZ hCZ).numer T.c yR →
        ∃ Φ : PowerSeries LamK,
          PowerSeries.coeff 0 Φ = PowerSeries.coeff 0
            ((coreSetup T (T.Zref \ Zr) (zrefDiff_disjoint_I T Zr) (zrefDiff_disjoint_C T Zr)).phiSum
              T.c (fun z => cutM true T hA hc (z : ℤ))) ∧
          SmallPS 2 (TT - 1 - PowerSeries.C tinv * PowerSeries.map cK
            (Φ * ((capSetup T hA hc).capLInf T.c)⁻¹)) := by
  classical
  have hdet := capSetup_det_ne_zero T hA hc hU
  have hRdet : (coreSetup T Zr hIZ hCZ).A.det ≠ 0 :=
    projA_det_ne_zero _ (coreSetup_e_mono T Zr hIZ hCZ)
      (coreSetup_e_le T (T.feas_core hA hU) Zr hIZ hCZ)
  have hcc : T.c ∉ (coreSetup T Zr hIZ hCZ).C₀ ∪ (coreSetup T Zr hIZ hCZ).Z := by
    intro h
    rcases Finset.mem_union.mp h with h | h
    · exact Finset.disjoint_left.mp T.core_disjoint hc h
    · exact Finset.disjoint_left.mp hIZ hc h
  have hM : ∀ u ∈ (capSetup T hA hc).I₀ ∪ (capSetup T hA hc).Z,
      u ∉ (coreSetup T Zr hIZ hCZ).I₀ ∪ (coreSetup T Zr hIZ hCZ).Z →
      u ∈ (capSetup T hA hc).Z ∧ u ∉ (coreSetup T Zr hIZ hCZ).C₀ ∪ (coreSetup T Zr hIZ hCZ).Z := by
    intro u hu huR
    have huR' : u ∉ T.I₀ ∧ u ∉ Zr := by
      refine ⟨fun h => huR (Finset.mem_union_left _ h), fun h => huR (Finset.mem_union_right _ h)⟩
    have hZu : u ∈ T.Zref ∧ u ∉ T.I₀ ∧ u ∉ T.C₀ → u ∈ T.Zref ∧ u ∉ T.C₀ ∪ Zr := fun h =>
      ⟨h.1, fun h' => by
        rcases Finset.mem_union.mp h' with h' | h'
        · exact h.2.2 h'
        · exact huR'.2 h'⟩
    have hu' : u ∈ T.unitSet := by
      rcases Finset.mem_union.mp hu with h | h
      · exfalso
        have h' := CapTemplate.mem_capCoreRows.mp h
        rcases CapTemplate.mem_capRows.mp h'.2.1 with h1 | h1 | ⟨h1, -⟩
        · exact huR'.1 h1
        · have hneσ : u = T.σ := by
            by_contra hne
            exact h'.2.2 (CapTemplate.mem_unitSet.mpr (Or.inl ⟨h1, hne⟩))
          exact huR'.2 (hσ (hneσ ▸ h1) |> fun h => hneσ ▸ h)
        · exact hk h1
      · exact h
    refine ⟨hu', ?_⟩
    have hz : u ∈ T.Zref := (CapTemplate.mem_unitSet.mp hu').elim (fun h => h.1) fun h =>
      absurd h.2.1 hk
    exact (hZu ⟨hz, huR'.1, (fun h => (T.zref_vacant u hz).2.2.2 h)⟩).2
  obtain ⟨y, hp, yR, hpR, hT⟩ := (capSetup T hA hc).present_first_response hdet T.c
    (capSetup_rows_lt T hA hc) (coreSetup T Zr hIZ hCZ) hRdet hc hcc hM
  refine ⟨y, yR, hp, hpR, fun TT hTT => ?_⟩
  refine ⟨(coreSetup T Zr hIZ hCZ).Ninf (((capSetup T hA hc).I₀ ∪ (capSetup T hA hc).Z) \
      ((coreSetup T Zr hIZ hCZ).I₀ ∪ (coreSetup T Zr hIZ hCZ).Z)) ((capSetup T hA hc).capG T.c)
      T.c, ?_, hT TT hTT⟩
  -- the constant coefficients agree
  set M := ((capSetup T hA hc).I₀ ∪ (capSetup T hA hc).Z) \
      ((coreSetup T Zr hIZ hCZ).I₀ ∪ (coreSetup T Zr hIZ hCZ).Z) with hMdef
  have hMeq : M = T.Zref \ Zr := by
    ext u
    constructor
    · intro hu
      obtain ⟨hu1, hu2⟩ := Finset.mem_sdiff.mp hu
      obtain ⟨hZ, -⟩ := hM u hu1 hu2
      have hz : u ∈ T.Zref := (CapTemplate.mem_unitSet.mp hZ).elim (fun h => h.1) fun h =>
        absurd h.2.1 hk
      exact Finset.mem_sdiff.mpr ⟨hz, fun h => hu2 (Finset.mem_union_right _ h)⟩
    · intro hu
      obtain ⟨hz, hzr⟩ := Finset.mem_sdiff.mp hu
      have hv := T.zref_vacant u hz
      have hne : u ≠ T.σ := fun h => hzr (h ▸ hσ (h ▸ hz))
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ ?_, ?_⟩
      · exact CapTemplate.mem_unitSet.mpr (Or.inl ⟨hz, hne⟩)
      · intro h
        rcases Finset.mem_union.mp h with h | h
        · exact hv.2.2.1 h
        · exact hzr h
  have hlt : ∀ u ∈ M, u < T.c := by
    intro u hu
    rw [hMeq] at hu
    have hz := (Finset.mem_sdiff.mp hu).1
    have hv := T.zref_vacant u hz
    exact lt_of_le_of_ne hv.2.1 fun e => hv.2.2.1 (e ▸ hc)
  have hIle : ∀ i ∈ (coreSetup T Zr hIZ hCZ).I₀ ∪ (coreSetup T Zr hIZ hCZ).Z, i ≤ T.c := by
    intro i hi
    rcases Finset.mem_union.mp hi with h | h
    · exact (T.core_range i (Finset.mem_union_left _ h)).2
    · exact hZr i h
  rw [(coreSetup T Zr hIZ hCZ).Ninf_coeff_zero M _ T.c hlt hIle hc, hMeq]
  exact ninf_phiSum_coeff T hA hc Zr hIZ hCZ (T.Zref \ Zr) (zrefDiff_disjoint_I T Zr)
    (zrefDiff_disjoint_C T Zr) (fun u hu => by
      have hv := T.zref_vacant u (Finset.mem_sdiff.mp hu).1
      exact lt_of_le_of_ne hv.2.1 fun e => hv.2.2.1 (e ▸ hc))

end SkewRibbonPeriod.Response
