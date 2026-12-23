-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Main/FilterMixed/MixedBPresent.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Main/FilterMixed/MixedBPresent.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Main/FilterMixed/MixedBPresent.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Main.FilterMixed.PresentTemplate
import SkewRibbonPeriod.Main.FilterMixed.ObserverQuotients

/-!
# The present end of a row-kind frame

Formalizes `shields-2026-skew-ribbon-period.tex`, section "Endpoint poles and outward boundary
defects" (`sec:poles`, `lem:first-response` with `e = 1`, `eq:first-response`) and the lower vacancy
rows of the table following `tab:cap-signs` (`e_L = 1`, cap pair `(0,1)`, return pair `(1,1)`).

A row-kind upper frame has its active index `σ` as an extra cap row.  When `σ` is a unit of the
return, the return projection of the cap residual divided by the cap series is again
`1 + ν⁻¹ φ_M / l_∞ + O(ν⁻²)` with the missing cap units `M = Zref ∖ Zr`: the active row is a cap row
that is a return row, so it is not missing.  `present_phi_small_row` is `present_phi_small` with the
hypothesis `hk : T.kind ≠ .ordinaryRow` replaced by `T.kind = .ordinaryRow → T.σ ∈ Zr`, and
`end_exp_true_row` the expansion of the quotient.

Sorry-free.
-/

namespace SkewRibbonPeriod.Response

open CapTemplate PowerSeries HahnSeries

/-- **`lem:first-response`, a present end on an upper cap template of any kind.**  A row-kind
template needs its active row to be a unit of the return. -/
theorem present_phi_small_row (T : CapTemplate) (hA : T.ActiveUp) 
    (hU : ∀ u, 0 ≤ u → u < T.c → 1 ≤ T.upperHeight u) (hc : T.c ∈ T.I₀)
    (Zr : Finset ℤ) (hIZ : Disjoint T.I₀ Zr) (hCZ : Disjoint T.C₀ Zr)
    (hZr : ∀ z ∈ Zr, z ≤ T.c) (hσ : T.σ ∈ T.Zref → T.σ ∈ Zr) (hkσ : T.kind = .ordinaryRow → T.σ ∈ Zr) :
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
  have hσC : T.kind = .ordinaryRow → T.σ ∉ T.C₀ := fun hr h =>
    Finset.disjoint_left.mp hCZ h (hkσ hr)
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
        rcases CapTemplate.mem_capRows.mp h'.2.1 with h1 | h1 | h1
        · exact huR'.1 h1
        · have hneσ : u = T.σ := by
            by_contra hne
            exact h'.2.2 (CapTemplate.mem_unitSet.mpr (Or.inl ⟨h1, hne⟩))
          exact huR'.2 (hσ (hneσ ▸ h1) |> fun h => hneσ ▸ h)
        · exact huR'.2 (h1.2 ▸ hkσ h1.1)
      · exact h
    refine ⟨hu', ?_⟩
    have hz : u ∈ T.Zref := (CapTemplate.mem_unitSet.mp hu').elim (fun h => h.1) fun h =>
      absurd h.2.2 (hσC h.2.1)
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
        absurd h.2.2 (hσC h.2.1)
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


/-- **The present end**, for a template of any kind whose active row (row kind) is a return unit. -/
theorem end_exp_true_row (T : CapTemplate) (hA : T.ActiveUp)
    (hU : ∀ u, 0 ≤ u → u < T.c → 1 ≤ T.upperHeight u) (hc : T.c ∈ T.I₀)
    (Zr : Finset ℤ) (hIZ : Disjoint T.I₀ Zr) (hCZ : Disjoint T.C₀ Zr)
    (hZr : ∀ z ∈ Zr, z ≤ T.c) (hσ : T.σ ∈ T.Zref → T.σ ∈ Zr)
    (hkσ : T.kind = .ordinaryRow → T.σ ∈ Zr) :
    EndExp true T hA hc Zr hIZ hCZ (T.Zref \ Zr) (zrefDiff_disjoint_I T Zr)
      (zrefDiff_disjoint_C T Zr) := by
  obtain ⟨y, yR, hy, hyR, hT⟩ := present_phi_small_row T hA hU hc Zr hIZ hCZ hZr hσ hkσ
  refine ⟨y, yR, hy, hyR, fun TT hTT => ?_⟩
  obtain ⟨Φ, h1, h2⟩ := hT TT hTT
  exact ⟨Φ, h1, by simpa [eps] using h2⟩

end SkewRibbonPeriod.Response
