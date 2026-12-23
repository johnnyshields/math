-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Main/FilterWindows/BooleanLimitMain.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Main/FilterWindows/BooleanLimitMain.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Main/FilterWindows/BooleanLimitMain.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Main.FilterWindows.BooleanLimitEnd
import SkewRibbonPeriod.Main.FilterWindows.BooleanLimitBridge
import SkewRibbonPeriod.Main.FilterWindows.ClockLimits
import SkewRibbonPeriod.Main.FilterWindows.HorizonSum

/-!
# The Boolean limit of `lem:boolean` for an actual template

Formalizes `shields-2026-skew-ribbon-period.tex`, section "The complete scalar and its second
channel" (`sec:response`, `lem:boolean`, `eq:clock-infinity`, `eq:cap-high`) and section "Type and
clock compatibility" (`prop:clocks`).

`upper_end_data` and `lower_end_data'` give the two limits of `lem:boolean` at the upper and the
lower end of an actual template of `S`, for the projections of the first-window readings over the
return setups carrying the lists of `S` at the horizon `q`: the weighted projection tends to
`c - σ` (respectively `τ`) at the top row, and the constant coefficient of the unweighted numerator
tends to `e_R` (respectively `e_L`), which is `1` exactly when the active index is a return column
(row) outside the cap columns (rows).  The constant coefficient of `eq:cap-high` at the horizon `q`
(`horizon_top_identity`) then reads `λ (1 - e_R - e_L) = a + σ - τ` (`ord_boolean_limit_ctx`).
`ordBooleanLimit` is `OrdBooleanLimit` for a comparison whose chart types agree (`TypeCompat`), the
only input about the template that is taken as a hypothesis.

**Differs from the paper's route.**  The paper reads the two reference-core cases off the block
inverse of the return system; here the limits are those of the cap vector restricted to the rows of
the return setup (`proj_of_approx`), the case distinction being only which rows of the cap lie
outside the return setup.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing SkewMarkedFactor Response CapTemplate

section Ends

variable {S : Diagram} {r A g : ℕ} {σ τ : ℤ}

/-- **The upper end of an actual template** (`lem:boolean`). -/
theorem upper_end_data (hSc : IsConnectedSkew S) (hcS : (r : ℤ) ≤ span S) (hr0 : 0 < r)
    (T : CapTemplate) (d : ActualBase S r A g σ τ T) (hσr : σ ≤ r) (astar : ℤ)
    (hca : (r : ℤ) < astar) (ZR : Finset ℤ) (hIZ : Disjoint T.I₀ ZR) (hCZ : Disjoint T.C₀ ZR)
    (hZR : ∀ z ∈ ZR, 0 ≤ z ∧ z ≤ T.c) :
    ∃ yR : ℤ → HahnSeries ℤ LamK, (coreSetup T ZR hIZ hCZ).IsProj (fun x => readNu
        ((leftBase (srcRows S) (srcCols S) (span S : ℤ) astar).map nuScaleK) (T.c - x)) yR ∧
      ∀ xr0 : ℤ → HahnSeries ℤ LamK, (coreSetup T ZR hIZ hCZ).IsProj (fun x => obsReadNu 0
          ((leftBase (srcRows S) (srcCols S) (span S : ℤ) astar).map nuScaleK) (T.c - x)) xr0 →
        Small 1 (xr0 T.c - cK (((T.c - T.σ : ℤ) : LamK))) ∧
        Small 1 (PowerSeries.coeff 0 ((coreSetup T ZR hIZ hCZ).numer T.c yR) -
          cK (if T.σ ∈ T.C₀ ∪ ZR ∧ T.σ ∉ T.capCols then (1 : LamK) else 0)) := by
  have hcr : T.c = r := d.hc
  have hcS' : T.c ≤ span S := by rw [hcr]; exact hcS
  have hca' : T.c < astar := by rw [hcr]; exact hca
  have hrows : T.capRows = Ucap S T.c := d.h1.trans (congrArg (Ucap S) hcr.symm)
  have hcols : T.capCols = Cplus S T.c := d.h2.trans (congrArg (Cplus S) hcr.symm)
  have hcI : T.c ∉ Iplus S T.c := fun h => absurd (Iplus_range hcS' h).2 (lt_irrefl _)
  have hA := d.hA.up
  have hrange : ∀ j ∈ T.C₀ ∪ ZR, 0 ≤ j ∧ j ≤ T.c := fun j hj => by
    rcases Finset.mem_union.mp hj with h | h
    · exact T.core_range j (Finset.mem_union_right _ h)
    · exact hZR j h
  refine end_limits T hA d.hU (by rw [hcr]; exact_mod_cast hr0) (by rw [d.hσ, hcr]; exact hσr)
    ZR hIZ hCZ hrange _ _ ?_ ?_ ?_ ?_
  · intro hc y hp j hj
    have hrg := core_cols_range T ZR hZR hc hIZ j hj
    obtain ⟨y0, -, hu0, -⟩ := (capSetup T hA hc).capVector_limit (capSetup_det_ne_zero T hA hc d.hU)
      T.c
    have hy : y = leftCapVec S T.c :=
      (hu0 y hp).trans (hu0 _ (leftCapVec_isProj hSc T hA hc hrows hcols hcS' astar hca')).symm
    subst hy
    exact capResidual_leftCap hSc T hA hc hrows hcS' astar hca' hrg.1 hrg.2
  · intro hc y hp j hj
    have hrg := core_cols_range T ZR hZR hc hIZ j hj
    obtain ⟨y0, -, hu0, -⟩ := (capSetup T hA hc).capVector_limit (capSetup_det_ne_zero T hA hc d.hU)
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

/-- **The lower end of an actual template** (`lem:boolean`), read on the reflected template. -/
theorem lower_end_data' (hSc : IsConnectedSkew S) (hr0 : 0 < r) (T : CapTemplate)
    (d : ActualBase S r A g σ τ T) (hτ0 : 0 ≤ τ) (astar : ℤ) (hca : (r : ℤ) < astar)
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
  have hcr : T.c = r := d.hc
  have hcc : T.reflectT.c = T.c := rfl
  have hca' : T.c < astar := by rw [hcr]; exact hca
  have hcols : T.lowCapCols = Vcap S T.c := d.h4.trans (congrArg (Vcap S) hcr.symm)
  have hrows : T.lowCapRows = Iminus S T.c := d.h3.trans (congrArg (Iminus S) hcr.symm)
  have hA := T.reflectT_activeUp d.hA
  have hU := reflectT_upperHeight_pos T d.hL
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
    (by change T.c - T.τ ≤ T.c; rw [d.hτ]; omega) (ZL.map (ProjSetup.refl T.c))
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

end Ends

section Ctx

variable {n : ℕ} {F H : Diagram} {χ χ' : Chart} {c : Comparison n F H χ χ'} {A B g L r : ℕ}
  {σ τ : ℤ}

theorem hint_ratHS (z : ℤ) : ((z : ℤ) : HahnSeries ℤ LamK) = ratHS ((z : ℤ) : ℚ) := by
  simp [ratHS]

theorem cK_ratHS (q : ℚ) : cK (algebraMap ℚ LamK q) = ratHS q := rfl

/-- **`lem:boolean` for an ordinary zero at any clock**, for the actual template of `S`.  The
constant coefficient of the cap-high equations at the horizon `q`, with the limits of the two ends,
reads `λ (1 - e_R - e_L) = a + σ - τ`. -/
theorem ord_boolean_limit_ctx (x : CapCtx c A B g L r σ τ) (hord : ¬ χ.ω.case.IsMixed)
    (S : Diagram) (hS : S = F ∨ S = antitranspose F) (lam : ℚ)
    (hW : clockDer (B * g) lam (cellProfile S).2.schur = 0) :
    ∃ eR eL : ℚ, (eR = 0 ∨ eR = 1) ∧ (eL = 0 ∨ eL = 1) ∧
      lam * (1 - eR - eL) = capClock B g L σ τ ∧
      (eR = 0 → σ ∈ refColsOf S ((B * g : ℕ) : ℤ) r → σ ∈ Cplus S r) ∧
      (eL = 0 → τ ∈ lowRowsOf S ((B * g : ℕ) : ℤ) r → τ ∈ Iminus S r) := by
  classical
  obtain ⟨T, d, hk⟩ := exists_ordinary_template x hord S hS
  obtain ⟨hSc, hPS, hspS⟩ := source_data x S hS
  have hAL := hAL_source x
  have hB1 : 1 ≤ B := by have := x.hB2; omega
  have hcr : T.c = r := d.hc
  obtain ⟨hIZ, hCZ⟩ := upper_disjoint x S hS T d
  obtain ⟨hIZ', hCZ'⟩ := lower_disjoint x S hS T d
  obtain ⟨a1, a2, a3, a4⟩ := qReturn_strict hSc hPS hspS x.hr0 x.hrg x.hBA hAL hB1 d.hc d.e1 d.e2
    d.e3 d.e4
  have e2 := (return_eq_core_union ⟨a1, a2⟩).2
  have e3 := (return_eq_core_union ⟨a3, a4⟩).1
  have hTl := template_lists hSc hPS hspS x.hr0 x.hrg x.hBA hAL hB1 (horizon_lists_pair x S hS) d
    hIZ hCZ hIZ' hCZ' B (Or.inl rfl)
  have hg : 0 < g := by have := x.hr0; have := x.hrg; omega
  have hLB : B + 1 ≤ L := by have := x.hBA; omega
  have hast : (r : ℤ) < ((L * g : ℕ) : ℤ) - (B * g : ℕ) := by
    have h1 : (B + 1) * g ≤ L * g := Nat.mul_le_mul_right _ hLB
    have h2 : (r : ℤ) < g := by exact_mod_cast x.hrg
    have h3 : (((B + 1) * g : ℕ) : ℤ) ≤ ((L * g : ℕ) : ℤ) := by exact_mod_cast h1
    push_cast at h3 ⊢
    nlinarith
  have hcS : (r : ℤ) ≤ span S := by rw [hspS]; push_cast; have := x.hr0; omega
  have hZR : ∀ z ∈ refRowsOf S ((B * g : ℕ) : ℤ) r ∩ refColsOf S ((B * g : ℕ) : ℤ) r,
      0 ≤ z ∧ z ≤ T.c := fun z hz => by
    have := refColsOf_range (Finset.mem_inter.mp hz).2
    omega
  have hZL : ∀ z ∈ lowRowsOf S ((B * g : ℕ) : ℤ) r ∩ lowColsOf S ((B * g : ℕ) : ℤ) r,
      0 ≤ z ∧ z ≤ T.c := fun z hz => by
    have := lowRowsOf_range (Finset.mem_inter.mp hz).1
    omega
  obtain ⟨yR, hyR, hup⟩ := upper_end_data hSc hcS x.hr0 T d x.hσc _ hast _ hIZ hCZ hZR
  obtain ⟨yLR, hyLR, hlow⟩ := lower_end_data' hSc x.hr0 T d x.hτ0 _ hast _ hIZ' hCZ' hZL
  have eR' : (fun x : ℤ => readNu ((leftBase (srcRows S) (srcCols S) (span S : ℤ)
      (((L * g : ℕ) : ℤ) - (B * g : ℕ))).map nuScaleK) (T.c - x)) = fun x : ℤ => readNu
      ((leftBase (srcRows S) (srcCols S) (span S : ℤ)
        (((L * g : ℕ) : ℤ) - (B * g : ℕ))).map nuScaleK) ((r : ℤ) - x) := by rw [hcr]
  have eL' : (fun x : ℤ => readNu ((rightBase (srcRows S) (srcCols S)
      (((L * g : ℕ) : ℤ) - (B * g : ℕ))).map nuScaleK) (T.c - x)) = fun x : ℤ => readNu
      ((rightBase (srcRows S) (srcCols S)
        (((L * g : ℕ) : ℤ) - (B * g : ℕ))).map nuScaleK) ((r : ℤ) - x) := by rw [hcr]
  have eR0 : (fun x : ℤ => obsReadNu 0 ((leftBase (srcRows S) (srcCols S) (span S : ℤ)
      (((L * g : ℕ) : ℤ) - (B * g : ℕ))).map nuScaleK) (T.c - x)) = fun x : ℤ => obsReadNu 0
      ((leftBase (srcRows S) (srcCols S) (span S : ℤ)
        (((L * g : ℕ) : ℤ) - (B * g : ℕ))).map nuScaleK) ((r : ℤ) - x) := by rw [hcr]
  have eL0 : (fun x : ℤ => obsReadNu 0 ((rightBase (srcRows S) (srcCols S)
      (((L * g : ℕ) : ℤ) - (B * g : ℕ))).map nuScaleK) (T.c - x)) = fun x : ℤ => obsReadNu 0
      ((rightBase (srcRows S) (srcCols S)
        (((L * g : ℕ) : ℤ) - (B * g : ℕ))).map nuScaleK) ((r : ℤ) - x) := by rw [hcr]
  obtain ⟨xr0, yr0, hxr0, hyr0, hid⟩ := horizon_top_identity hSc hPS hspS x.hr0 x.hrg hB1
    (by omega) lam hW _ _ _ hast hTl.1.1 hTl.1.2 hTl.2.1 hTl.2.2 yR yLR (by rw [← eR']; exact hyR)
    (by rw [← eL']; exact hyLR)
  obtain ⟨hx1, hx2⟩ := hup xr0 (by rw [eR0]; exact hxr0)
  obtain ⟨hy1, hy2⟩ := hlow yr0 (by rw [eL0]; exact hyr0)
  -- the two Boolean limits
  set eR : ℚ := if σ ∈ refColsOf S ((B * g : ℕ) : ℤ) r ∧ σ ∉ Cplus S r then 1 else 0 with heR
  set eL : ℚ := if τ ∈ lowRowsOf S ((B * g : ℕ) : ℤ) r ∧ τ ∉ Iminus S r then 1 else 0 with heL
  have hEU : (T.σ ∈ T.C₀ ∪ refRowsOf S ((B * g : ℕ) : ℤ) r ∩ refColsOf S ((B * g : ℕ) : ℤ) r ∧
      T.σ ∉ T.capCols) ↔ (σ ∈ refColsOf S ((B * g : ℕ) : ℤ) r ∧ σ ∉ Cplus S r) := by
    rw [d.hσ, d.h2, ← e2]
  have hEL : (T.reflectT.σ ∈ T.reflectT.C₀ ∪ (lowRowsOf S ((B * g : ℕ) : ℤ) r ∩
        lowColsOf S ((B * g : ℕ) : ℤ) r).map (ProjSetup.refl T.c) ∧
      T.reflectT.σ ∉ T.reflectT.capCols) ↔
      (τ ∈ lowRowsOf S ((B * g : ℕ) : ℤ) r ∧ τ ∉ Iminus S r) := by
    have e : T.c - T.reflectT.σ = τ := by
      change T.c - (T.c - T.τ) = τ
      rw [d.hτ]; ring
    have h1 : T.reflectT.σ ∈ T.reflectT.C₀ ∪ (lowRowsOf S ((B * g : ℕ) : ℤ) r ∩
        lowColsOf S ((B * g : ℕ) : ℤ) r).map (ProjSetup.refl T.c) ↔
        τ ∈ lowRowsOf S ((B * g : ℕ) : ℤ) r := by
      change T.reflectT.σ ∈ T.I₀.map (ProjSetup.refl T.c) ∪ _ ↔ _
      rw [← Finset.map_union, ProjSetup.mem_map_refl, e]
      exact (Iff.of_eq (congrArg (fun A => τ ∈ A) e3)).symm
    have h2 : T.reflectT.σ ∈ T.reflectT.capCols ↔ τ ∈ Iminus S r := by
      rw [reflectT_capCols, ProjSetup.mem_map_refl, e, d.h3]
    rw [h1, h2]
  have nR : (coreSetup T (refRowsOf S ((B * g : ℕ) : ℤ) r ∩ refColsOf S ((B * g : ℕ) : ℤ) r) hIZ
      hCZ).numer T.c yR = (coreSetup T (refRowsOf S ((B * g : ℕ) : ℤ) r ∩
        refColsOf S ((B * g : ℕ) : ℤ) r) hIZ hCZ).numer r yR :=
    congrArg (fun c' => ProjSetup.numer _ c' yR) hcr
  have nL : (coreSetup T.reflectT ((lowRowsOf S ((B * g : ℕ) : ℤ) r ∩
        lowColsOf S ((B * g : ℕ) : ℤ) r).map (ProjSetup.refl T.c))
        (Finset.disjoint_map _ |>.mpr hCZ') (Finset.disjoint_map _ |>.mpr hIZ')).numer
        T.c yLR = (coreSetup T.reflectT ((lowRowsOf S ((B * g : ℕ) : ℤ) r ∩
        lowColsOf S ((B * g : ℕ) : ℤ) r).map (ProjSetup.refl T.c))
        (Finset.disjoint_map _ |>.mpr hCZ') (Finset.disjoint_map _ |>.mpr hIZ')).numer
        r yLR :=
    congrArg (fun c' => ProjSetup.numer _ c' yLR) hcr
  have hXu : Small 1 (PowerSeries.coeff 0 ((coreSetup T
      (refRowsOf S ((B * g : ℕ) : ℤ) r ∩ refColsOf S ((B * g : ℕ) : ℤ) r) hIZ hCZ).numer r yR) -
      cK (algebraMap ℚ LamK eR)) := by
    rw [← nR]
    convert hx2 using 3
    by_cases hE : σ ∈ refColsOf S ((B * g : ℕ) : ℤ) r ∧ σ ∉ Cplus S r
    · rw [heR, if_pos hE, if_pos (hEU.mpr hE)]; simp
    · rw [heR, if_neg hE, if_neg (fun h => hE (hEU.mp h))]; simp
  have hXl : Small 1 (PowerSeries.coeff 0 ((coreSetup T.reflectT
      ((lowRowsOf S ((B * g : ℕ) : ℤ) r ∩ lowColsOf S ((B * g : ℕ) : ℤ) r).map
        (ProjSetup.refl T.c)) (Finset.disjoint_map _ |>.mpr hCZ')
      (Finset.disjoint_map _ |>.mpr hIZ')).numer r yLR) - cK (algebraMap ℚ LamK eL)) := by
    rw [← nL]
    convert hy2 using 3
    by_cases hE : τ ∈ lowRowsOf S ((B * g : ℕ) : ℤ) r ∧ τ ∉ Iminus S r
    · rw [heL, if_pos hE, if_pos (hEL.mpr hE)]; simp
    · rw [heL, if_neg hE, if_neg (fun h => hE (hEL.mp h))]; simp
  have hx1' : Small 1 (xr0 r - cK (algebraMap ℚ LamK (((r - σ : ℤ) : ℤ) : ℚ))) := by
    have e : T.c - T.σ = (r : ℤ) - σ := by rw [hcr, d.hσ]
    rw [e, hcr] at hx1
    simpa using hx1
  have hy1' : Small 1 (yr0 r - cK (algebraMap ℚ LamK ((τ : ℤ) : ℚ))) := by
    have e : T.c - T.reflectT.σ = τ := by
      change T.c - (T.c - T.τ) = τ
      rw [d.hτ]; ring
    rw [e, hcr] at hy1
    simpa using hy1
  -- the constant coefficient of `eq:cap-high`
  have hN : (((span S : ℤ) - ((B * g : ℕ) : ℤ) : ℤ) : ℚ) =
      (L : ℚ) * g + r - (B : ℚ) * g := by
    rw [hspS]; push_cast; ring
  set ρ : ℚ := (((span S : ℤ) - ((B * g : ℕ) : ℤ) : ℤ) : ℚ) - lam -
    ((((r - σ : ℤ) : ℤ) : ℚ) - lam * eR + ((τ : ℤ) : ℚ) - lam * eL) with hρdef
  have key : ratHS ρ = (xr0 r - cK (algebraMap ℚ LamK (((r - σ : ℤ) : ℤ) : ℚ))) -
      ratHS lam * (PowerSeries.coeff 0 ((coreSetup T
        (refRowsOf S ((B * g : ℕ) : ℤ) r ∩ refColsOf S ((B * g : ℕ) : ℤ) r) hIZ hCZ).numer r yR) -
        cK (algebraMap ℚ LamK eR)) +
      (yr0 r - cK (algebraMap ℚ LamK ((τ : ℤ) : ℚ))) -
      ratHS lam * (PowerSeries.coeff 0 ((coreSetup T.reflectT
        ((lowRowsOf S ((B * g : ℕ) : ℤ) r ∩ lowColsOf S ((B * g : ℕ) : ℤ) r).map
          (ProjSetup.refl T.c)) (Finset.disjoint_map _ |>.mpr hCZ')
        (Finset.disjoint_map _ |>.mpr hIZ')).numer r yLR) - cK (algebraMap ℚ LamK eL)) := by
    have h := hid
    rw [ratCast_eq, hint_ratHS] at h
    simp only [hρdef, map_sub, map_add, map_mul, cK_ratHS]
    linear_combination h
  have hsm : Small 1 (ratHS ρ) := by
    rw [key]
    have hl : Small 0 (ratHS lam) := small_const _
    have t1 := (hl.mul hXu)
    have t2 := (hl.mul hXl)
    rw [zero_add] at t1 t2
    exact ((hx1'.sub t1).add hy1').sub t2
  have h0 := hsm 0 (by norm_num)
  rw [coeff_zero_ratHS] at h0
  have hρ : ρ = 0 := (map_eq_zero_iff _ (algebraMap ℚ LamK).injective).mp h0
  refine ⟨eR, eL, ?_, ?_, ?_, ?_, ?_⟩
  · rw [heR]; split_ifs <;> simp
  · rw [heL]; split_ifs <;> simp
  · unfold capClock
    rw [hρdef, hN] at hρ
    push_cast at hρ ⊢
    linarith
  · intro h0' hm
    by_contra hn
    rw [heR, if_pos ⟨hm, hn⟩] at h0'
    exact one_ne_zero h0'
  · intro h0' hm
    by_contra hn
    rw [heL, if_pos ⟨hm, hn⟩] at h0'
    exact one_ne_zero h0'

end Ctx

/-- **`lem:boolean` for an ordinary zero at any clock** (`eq:clock-infinity`), for a comparison whose
chart types agree (`prop:clocks`, first sentence). -/
theorem ordBooleanLimit (hT : TypeCompat) : OrdBooleanLimit := by
  intro n F H χ χ' c A B g L r σ τ x hm S hS lam hz
  exact ord_boolean_limit_ctx x (fun h => hm ((hT c x).mpr h)) S hS lam hz

/-- **`ClockIdentity`** from `TypeCompat`. -/
theorem clockIdentity_of_typeCompat (hT : TypeCompat) : ClockIdentity :=
  clockIdentity_of_limit (ordBooleanLimit hT)

/-- **`BooleanQState`** from `TypeCompat`. -/
theorem booleanQState_of_typeCompat (hT : TypeCompat) : BooleanQState :=
  booleanQState_of_limit (ordBooleanLimit hT)

end SkewRibbonPeriod
