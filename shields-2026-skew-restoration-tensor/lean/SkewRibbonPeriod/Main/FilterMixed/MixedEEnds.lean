-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Main/FilterMixed/MixedEEnds.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Main/FilterMixed/MixedEEnds.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Main/FilterMixed/MixedEEnds.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Main.FilterWindows.BooleanLimitMain
import SkewRibbonPeriod.Main.FilterMixed.MixedEHallTop

/-!
# The limits at the ends of a frame pair

Formalizes `shields-2026-skew-ribbon-period.tex`, section "The complete scalar and its second
channel" (`sec:response`, `lem:boolean`).

`upper_end_dataU` and `lower_end_dataW` are `upper_end_data` and `lower_end_data'` for an upper-type
frame and for the reflected lower frame of a template, stated by the facts about the cap lists they
consume (`ActiveUp`, the heights, the cap lists) rather than by an actual template, so that they
apply to the frame pairs `(T.rowTop σ, T.reflectT.colTop (c - τ))` of state `01`.  `upperU_resid`
and `lowerW_resid` give the shape of the cap residuals for every projection of the cap system.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing SkewMarkedFactor Response CapTemplate

section Ends

variable {S : Diagram} {r : ℕ}

/-- **The upper end of an upper-type frame** (`lem:boolean`). -/
theorem upper_end_dataU (hSc : IsConnectedSkew S) (hcS : (r : ℤ) ≤ span S) (hr0 : 0 < r)
    (T : CapTemplate) (hA : T.ActiveUp) (hc : T.c = r) (h1 : T.capRows = Ucap S r)
    (h2 : T.capCols = Cplus S r) (hU : ∀ u, 0 ≤ u → u < T.c → 1 ≤ T.upperHeight u)
    (hσr : T.σ ≤ r) (astar : ℤ)
    (hca : (r : ℤ) < astar) (ZR : Finset ℤ) (hIZ : Disjoint T.I₀ ZR) (hCZ : Disjoint T.C₀ ZR)
    (hZR : ∀ z ∈ ZR, 0 ≤ z ∧ z ≤ T.c) :
    ∃ yR : ℤ → HahnSeries ℤ LamK, (coreSetup T ZR hIZ hCZ).IsProj (fun x => readNu
        ((leftBase (srcRows S) (srcCols S) (span S : ℤ) astar).map nuScaleK) (T.c - x)) yR ∧
      ∀ xr0 : ℤ → HahnSeries ℤ LamK, (coreSetup T ZR hIZ hCZ).IsProj (fun x => obsReadNu 0
          ((leftBase (srcRows S) (srcCols S) (span S : ℤ) astar).map nuScaleK) (T.c - x)) xr0 →
        Small 1 (xr0 T.c - cK (((T.c - T.σ : ℤ) : LamK))) ∧
        Small 1 (PowerSeries.coeff 0 ((coreSetup T ZR hIZ hCZ).numer T.c yR) -
          cK (if T.σ ∈ T.C₀ ∪ ZR ∧ T.σ ∉ T.capCols then (1 : LamK) else 0)) := by
  have hcr : T.c = r := hc
  have hcS' : T.c ≤ span S := by rw [hcr]; exact hcS
  have hca' : T.c < astar := by rw [hcr]; exact hca
  have hrows : T.capRows = Ucap S T.c := h1.trans (congrArg (Ucap S) hcr.symm)
  have hcols : T.capCols = Cplus S T.c := h2.trans (congrArg (Cplus S) hcr.symm)
  have hcI : T.c ∉ Iplus S T.c := fun h => absurd (Iplus_range hcS' h).2 (lt_irrefl _)
  have hrange : ∀ j ∈ T.C₀ ∪ ZR, 0 ≤ j ∧ j ≤ T.c := fun j hj => by
    rcases Finset.mem_union.mp hj with h | h
    · exact T.core_range j (Finset.mem_union_right _ h)
    · exact hZR j h
  refine end_limits T hA hU (by rw [hcr]; exact_mod_cast hr0) (by rw [hcr]; exact hσr)
    ZR hIZ hCZ hrange _ _ ?_ ?_ ?_ ?_
  · intro hc y hp j hj
    have hrg := core_cols_range T ZR hZR hc hIZ j hj
    obtain ⟨y0, -, hu0, -⟩ := (capSetup T hA hc).capVector_limit (capSetup_det_ne_zero T hA hc hU)
      T.c
    have hy : y = leftCapVec S T.c :=
      (hu0 y hp).trans (hu0 _ (leftCapVec_isProj hSc T hA hc hrows hcols hcS' astar hca')).symm
    subst hy
    exact capResidual_leftCap hSc T hA hc hrows hcS' astar hca' hrg.1 hrg.2
  · intro hc y hp j hj
    have hrg := core_cols_range T ZR hZR hc hIZ j hj
    obtain ⟨y0, -, hu0, -⟩ := (capSetup T hA hc).capVector_limit (capSetup_det_ne_zero T hA hc hU)
      T.c
    have hy : y = leftCapVec S T.c :=
      (hu0 y hp).trans (hu0 _ (leftCapVec_isProj hSc T hA hc hrows hcols hcS' astar hca')).symm
    subst hy
    exact weightedResidual_leftCap hSc T hA hc hrows hcS' astar hca' hrg.1 hrg.2
  · intro P hdet hE hF y hp j hj
    have hE' : P.I₀ ∪ P.Z = Iplus S T.c := by
      rw [hE, hrows, Ucap, Finset.erase_insert hcI]
    have hF' : P.C₀ ∪ P.Z = Cplus S T.c := hF.trans hcols
    obtain ⟨y0, -, hu0, -⟩ := P.capVector_limit hdet T.c
    have hy : y = leftCapVec S T.c :=
      (hu0 y hp).trans (hu0 _ (leftCapVec_isProj_of hSc P T.c hE' hF' hcS' astar hca')).symm
    subst hy
    exact fullResidual_leftCap_of hSc P T.c hE' hcS' astar hca' (hrange j hj).1 (hrange j hj).2
  · intro P hdet hE hF y hp j hj
    have hE' : P.I₀ ∪ P.Z = Iplus S T.c := by
      rw [hE, hrows, Ucap, Finset.erase_insert hcI]
    have hF' : P.C₀ ∪ P.Z = Cplus S T.c := hF.trans hcols
    obtain ⟨y0, -, hu0, -⟩ := P.capVector_limit hdet T.c
    have hy : y = leftCapVec S T.c :=
      (hu0 y hp).trans (hu0 _ (leftCapVec_isProj_of hSc P T.c hE' hF' hcS' astar hca')).symm
    subst hy
    exact weightedResidual_leftCap_of hSc P T.c hE' hcS' astar hca' (hrange j hj).1
      (hrange j hj).2

/-- **The lower end of a frame**, read on the reflected template. -/
theorem lower_end_dataW (hSc : IsConnectedSkew S) (hr0 : 0 < r) (T : CapTemplate)
    (hA : T.reflectT.ActiveUp) (hc : T.c = r)
    (hU : ∀ u, 0 ≤ u → u < T.c → 1 ≤ T.reflectT.upperHeight u) (h3 : T.lowCapRows = Iminus S r)
    (h4 : T.lowCapCols = Vcap S r) (hτ0 : 0 ≤ T.τ) (astar : ℤ) (hca : (r : ℤ) < astar)
    (ZL : Finset ℤ) (hIZ' : Disjoint T.I₀ ZL) (hCZ' : Disjoint T.C₀ ZL)
    (hZL : ∀ z ∈ ZL, 0 ≤ z ∧ z ≤ T.c) :
    ∃ yLR : ℤ → HahnSeries ℤ LamK,
      (coreSetup T.reflectT (ZL.map (ProjSetup.refl T.c)) (Finset.disjoint_map _ |>.mpr hCZ')
        (Finset.disjoint_map _ |>.mpr hIZ')).IsProj (fun x => readNu
        ((rightBase (srcRows S) (srcCols S) astar).map nuScaleK) (T.c - x)) yLR ∧
      ∀ yr0 : ℤ → HahnSeries ℤ LamK,
        (coreSetup T.reflectT (ZL.map (ProjSetup.refl T.c)) (Finset.disjoint_map _ |>.mpr hCZ')
          (Finset.disjoint_map _ |>.mpr hIZ')).IsProj (fun x => obsReadNu 0
          ((rightBase (srcRows S) (srcCols S) astar).map nuScaleK) (T.c - x)) yr0 →
        Small 1 (yr0 T.c - cK (((T.c - T.reflectT.σ : ℤ) : LamK))) ∧
        Small 1 (PowerSeries.coeff 0 ((coreSetup T.reflectT (ZL.map (ProjSetup.refl T.c))
            (Finset.disjoint_map _ |>.mpr hCZ') (Finset.disjoint_map _ |>.mpr hIZ')).numer
            T.c yLR) -
          cK (if T.reflectT.σ ∈ T.reflectT.C₀ ∪ ZL.map (ProjSetup.refl T.c) ∧
              T.reflectT.σ ∉ T.reflectT.capCols then (1 : LamK) else 0)) := by
  have hcr : T.c = r := hc
  have hcc : T.reflectT.c = T.c := rfl
  have hca' : T.c < astar := by rw [hcr]; exact hca
  have hcols : T.lowCapCols = Vcap S T.c := h4.trans (congrArg (Vcap S) hcr.symm)
  have hrows : T.lowCapRows = Iminus S T.c := h3.trans (congrArg (Iminus S) hcr.symm)
  have hcI : T.c ∉ (Cminus S T.c).map (ProjSetup.refl T.c) := by
    rw [ProjSetup.mem_map_refl]
    intro h
    have := (mem_flagC.mp (mem_window.mp h).1).1
    simp at this
  have hZ' : ∀ z ∈ ZL.map (ProjSetup.refl T.c), 0 ≤ z ∧ z ≤ T.reflectT.c := by
    intro z hz
    obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hz
    have := hZL i hi
    simp only [ProjSetup.refl_apply]
    change 0 ≤ T.c - i ∧ T.c - i ≤ T.c
    omega
  have hrange : ∀ j ∈ T.reflectT.C₀ ∪ ZL.map (ProjSetup.refl T.c), 0 ≤ j ∧ j ≤ T.reflectT.c :=
    fun j hj => by
      rcases Finset.mem_union.mp hj with h | h
      · exact T.reflectT.core_range j (Finset.mem_union_right _ h)
      · exact hZ' j h
  refine end_limits T.reflectT hA hU (by change 0 < T.c; rw [hcr]; exact_mod_cast hr0)
    (by change T.c - T.τ ≤ T.c; omega) (ZL.map (ProjSetup.refl T.c))
    (Finset.disjoint_map _ |>.mpr hCZ') (Finset.disjoint_map _ |>.mpr hIZ') hrange _ _ ?_ ?_ ?_ ?_
  · intro hc y hp j hj
    have hrg := core_cols_range T.reflectT _ hZ' hc (Finset.disjoint_map _ |>.mpr hCZ') j hj
    obtain ⟨y0, -, hu0, -⟩ := (capSetup T.reflectT hA hc).capVector_limit
      (capSetup_det_ne_zero T.reflectT hA hc hU) T.reflectT.c
    have hy : y = rightCapVec S T.c :=
      (hu0 y hp).trans (hu0 _ (rightCapVec_isProj hSc T hA hc hcols hrows astar hca')).symm
    subst hy
    exact capResidual_rightCap hSc T hA hc hcols astar hca' hrg.1 hrg.2
  · intro hc y hp j hj
    have hrg := core_cols_range T.reflectT _ hZ' hc (Finset.disjoint_map _ |>.mpr hCZ') j hj
    obtain ⟨y0, -, hu0, -⟩ := (capSetup T.reflectT hA hc).capVector_limit
      (capSetup_det_ne_zero T.reflectT hA hc hU) T.reflectT.c
    have hy : y = rightCapVec S T.c :=
      (hu0 y hp).trans (hu0 _ (rightCapVec_isProj hSc T hA hc hcols hrows astar hca')).symm
    subst hy
    exact weightedResidual_rightCap hSc T hA hc hcols astar hca' hrg.1 hrg.2
  · intro P hdet hE hF y hp j hj
    have hE' : P.I₀ ∪ P.Z = (Cminus S T.c).map (ProjSetup.refl T.c) := by
      rw [hE, reflectT_capRows, hcols, Vcap, Finset.map_insert, ProjSetup.refl_apply, sub_zero]
      exact Finset.erase_insert hcI
    have hF' : P.C₀ ∪ P.Z = (Iminus S T.c).map (ProjSetup.refl T.c) :=
      hF.trans (by rw [reflectT_capCols, hrows])
    obtain ⟨y0, -, hu0, -⟩ := P.capVector_limit hdet T.reflectT.c
    have hy : y = rightCapVec S T.c :=
      (hu0 y hp).trans (hu0 _ (rightCapVec_isProj_of hSc P T.c hE' hF' astar hca')).symm
    subst hy
    exact fullResidual_rightCap_of hSc P T.c hE' astar hca' (hrange j hj).1 (hrange j hj).2
  · intro P hdet hE hF y hp j hj
    have hE' : P.I₀ ∪ P.Z = (Cminus S T.c).map (ProjSetup.refl T.c) := by
      rw [hE, reflectT_capRows, hcols, Vcap, Finset.map_insert, ProjSetup.refl_apply, sub_zero]
      exact Finset.erase_insert hcI
    have hF' : P.C₀ ∪ P.Z = (Iminus S T.c).map (ProjSetup.refl T.c) :=
      hF.trans (by rw [reflectT_capCols, hrows])
    obtain ⟨y0, -, hu0, -⟩ := P.capVector_limit hdet T.reflectT.c
    have hy : y = rightCapVec S T.c :=
      (hu0 y hp).trans (hu0 _ (rightCapVec_isProj_of hSc P T.c hE' hF' astar hca')).symm
    subst hy
    exact weightedResidual_rightCap_of hSc P T.c hE' astar hca' (hrange j hj).1 (hrange j hj).2

/-- **The cap residual of every projection of the upper cap system** is the reading of the first
window left coframe, on the return columns. -/
theorem upperU_resid (hSc : IsConnectedSkew S) (hcS : (r : ℤ) ≤ span S)
    (T : CapTemplate) (hA : T.ActiveUp) (hc : T.c = r) (h1 : T.capRows = Ucap S r)
    (h2 : T.capCols = Cplus S r) (hU : ∀ u, 0 ≤ u → u < T.c → 1 ≤ T.upperHeight u)
    (astar : ℤ) (hca : (r : ℤ) < astar) (ZR : Finset ℤ) (hIZ : Disjoint T.I₀ ZR)
    (hZR : ∀ z ∈ ZR, 0 ≤ z ∧ z ≤ T.c) (hc0 : T.c ∈ T.I₀) (y : ℤ → HahnSeries ℤ LamK)
    (hp : (capSetup T hA hc0).IsProj (ProjSetup.capRhs T.c) y) (j : ℤ) (hj : j ∈ T.C₀ ∪ ZR) :
    (capSetup T hA hc0).capResidual T.c y j =
      readNu ((leftBase (srcRows S) (srcCols S) (span S : ℤ) astar).map nuScaleK) (T.c - j) := by
  have hcr : T.c = r := hc
  have hcS' : T.c ≤ span S := by rw [hcr]; exact hcS
  have hca' : T.c < astar := by rw [hcr]; exact hca
  have hrows : T.capRows = Ucap S T.c := h1.trans (congrArg (Ucap S) hcr.symm)
  have hcols : T.capCols = Cplus S T.c := h2.trans (congrArg (Cplus S) hcr.symm)
  have hrg := core_cols_range T ZR hZR hc0 hIZ j hj
  obtain ⟨y0, -, hu0, -⟩ := (capSetup T hA hc0).capVector_limit (capSetup_det_ne_zero T hA hc0 hU)
    T.c
  have hy : y = leftCapVec S T.c :=
    (hu0 y hp).trans (hu0 _ (leftCapVec_isProj hSc T hA hc0 hrows hcols hcS' astar hca')).symm
  subst hy
  exact capResidual_leftCap hSc T hA hc0 hrows hcS' astar hca' hrg.1 hrg.2

/-- **The cap residual of every projection of the lower cap system**, on the reflected template. -/
theorem lowerW_resid (hSc : IsConnectedSkew S) (T : CapTemplate)
    (hA : T.reflectT.ActiveUp) (hc : T.c = r)
    (hU : ∀ u, 0 ≤ u → u < T.c → 1 ≤ T.reflectT.upperHeight u) (h3 : T.lowCapRows = Iminus S r)
    (h4 : T.lowCapCols = Vcap S r) (astar : ℤ) (hca : (r : ℤ) < astar) (ZR : Finset ℤ)
    (hCZ : Disjoint T.reflectT.I₀ ZR) (hZ' : ∀ z ∈ ZR, 0 ≤ z ∧ z ≤ T.reflectT.c)
    (hc0 : T.reflectT.c ∈ T.reflectT.I₀) (y : ℤ → HahnSeries ℤ LamK)
    (hp : (capSetup T.reflectT hA hc0).IsProj (ProjSetup.capRhs T.reflectT.c) y) (j : ℤ)
    (hj : j ∈ T.reflectT.C₀ ∪ ZR) :
    (capSetup T.reflectT hA hc0).capResidual T.reflectT.c y j =
      readNu ((rightBase (srcRows S) (srcCols S) astar).map nuScaleK) (T.c - j) := by
  have hcr : T.c = r := hc
  have hca' : T.c < astar := by rw [hcr]; exact hca
  have hcols : T.lowCapCols = Vcap S T.c := h4.trans (congrArg (Vcap S) hcr.symm)
  have hrows : T.lowCapRows = Iminus S T.c := h3.trans (congrArg (Iminus S) hcr.symm)
  have hrg := core_cols_range T.reflectT ZR hZ' hc0 hCZ j hj
  obtain ⟨y0, -, hu0, -⟩ := (capSetup T.reflectT hA hc0).capVector_limit
    (capSetup_det_ne_zero T.reflectT hA hc0 hU) T.reflectT.c
  have hy : y = rightCapVec S T.c :=
    (hu0 y hp).trans (hu0 _ (rightCapVec_isProj hSc T hA hc0 hcols hrows astar hca')).symm
  subst hy
  exact capResidual_rightCap hSc T hA hc0 hcols astar hca' hrg.1 hrg.2

end Ends

end SkewRibbonPeriod
