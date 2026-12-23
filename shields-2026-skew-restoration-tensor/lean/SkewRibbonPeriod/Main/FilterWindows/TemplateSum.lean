-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Main/FilterWindows/TemplateSum.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Main/FilterWindows/TemplateSum.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Main/FilterWindows/TemplateSum.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Main.FilterWindows.TemplateReading
import SkewRibbonPeriod.Main.FilterWindows.OrdinaryBranch
import SkewRibbonPeriod.Main.FilterWindows.CapCtxHigh
import SkewRibbonPeriod.Main.FilterWindows.HorizonLists

/-!
# The sum of the constant coefficients of an actual template

Formalizes `shields-2026-skew-ribbon-period.tex`, section "The complete scalar and its second
channel" (`sec:response`, `prop:clocks`, `eq:complementary`, `eq:cap-high`).

For an actual ordinary template `T` of `S ∈ {F, AT F}` with the zero of `S` at the clock `λ` at
`q = B g` and a zero of `S` at the clock `α` at `p = A g`, the projections `yR`, `yLR` of the cap
residuals over the return setups `coreSetup T Z_R`, `coreSetup T.reflectT Z_L` are projections of the
first-window readings (`upper_isProj_reading`, `lower_isProj_reading`), and the return setups carry
the lists of `S` at the horizons `q` and `p + q` (`template_lists`).  So
`source_sum_zero` applies: the constant coefficients `X^u`, `Y^u` of the return numerators satisfy
`X^u + Y^u = 0` as soon as their sum is `O(ν⁻¹)` (`template_sum_zero`).  Since the cap series have
constant coefficient one, the quotients `T_R`, `T_L` of `ConstHighBoth` exist with the same
constant coefficients (`constHighBoth_of_small`).

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing SkewMarkedFactor Response CapTemplate

section Data

variable {n : ℕ} {F H : Diagram} {χ χ' : Chart} {c : Comparison n F H χ χ'} {A B g L r : ℕ}
  {σ τ : ℤ}

/-- The geometric data of `S ∈ {F, AT F}`. -/
theorem source_data (x : CapCtx c A B g L r σ τ) (S : Diagram) (hS : S = F ∨ S = antitranspose F) :
    IsConnectedSkew S ∧ HasPHeights S g r ∧ span S = L * g + r := by
  have hFc := connected_source x
  have hPF := hasPHeights_source x
  rcases hS with rfl | rfl
  · exact ⟨hFc, hPF, x.hspan⟩
  · exact ⟨isConnectedSkew_antitranspose hFc, hPF.antitranspose_of, by
      rw [span_antitranspose]; exact x.hspan⟩

/-- The reference lists at the two horizons `B g` and `(A + B) g` agree. -/
theorem horizon_lists_pair (x : CapCtx c A B g L r σ τ) (S : Diagram)
    (hS : S = F ∨ S = antitranspose F) :
    ∀ k : ℕ, k = B ∨ k = A + B →
      refRowsOf S ((k * g : ℕ) : ℤ) r = refRowsOf S ((B * g : ℕ) : ℤ) r ∧
      refColsOf S ((k * g : ℕ) : ℤ) r = refColsOf S ((B * g : ℕ) : ℤ) r ∧
      lowRowsOf S ((k * g : ℕ) : ℤ) r = lowRowsOf S ((B * g : ℕ) : ℤ) r ∧
      lowColsOf S ((k * g : ℕ) : ℤ) r = lowColsOf S ((B * g : ℕ) : ℤ) r := by
  intro k hk
  rcases hk with rfl | rfl
  · exact ⟨rfl, rfl, rfl, rfl⟩
  · exact horizon_lists x S hS

end Data

/-- The relative columns of a core setup with the top row in the core are below the top. -/
theorem core_cols_range (T : CapTemplate) (Z : Finset ℤ) (hZ : ∀ z ∈ Z, 0 ≤ z ∧ z ≤ T.c)
    (hc : T.c ∈ T.I₀) (hIZ : Disjoint T.I₀ Z) :
    ∀ j ∈ T.C₀ ∪ Z, 0 ≤ j ∧ j < T.c := by
  intro j hj
  rcases Finset.mem_union.mp hj with h | h
  · have h1 := T.core_range j (Finset.mem_union_right _ h)
    refine ⟨h1.1, lt_of_le_of_ne h1.2 fun e => ?_⟩
    subst e
    exact Finset.disjoint_left.mp T.core_disjoint hc h
  · have h1 := hZ j h
    refine ⟨h1.1, lt_of_le_of_ne h1.2 fun e => ?_⟩
    subst e
    exact Finset.disjoint_left.mp hIZ hc h

/-- The cap heights of the reflected template are positive on `[0, c)`. -/
theorem reflectT_upperHeight_pos (T : CapTemplate)
    (hL : ∀ u, 0 ≤ u → u < T.c → 1 ≤ T.lowerHeight u) :
    ∀ u, 0 ≤ u → u < T.reflectT.c → 1 ≤ T.reflectT.upperHeight u := fun u h1 h2 => by
  rw [T.reflectT_upperHeight]
  exact hL _ (by change 0 ≤ u at h1; change u < T.c at h2; omega)
    (by change u < T.c at h2; omega)

/-- The core setup of an actual template has nonvanishing core determinant. -/
theorem coreSetup_det_ne_zero (T : CapTemplate) (hA : T.ActiveUp)
    (hU : ∀ u, 0 ≤ u → u < T.c → 1 ≤ T.upperHeight u) (Z : Finset ℤ) (hIZ : Disjoint T.I₀ Z)
    (hCZ : Disjoint T.C₀ Z) : (coreSetup T Z hIZ hCZ).A.det ≠ 0 :=
  projA_det_ne_zero _ (coreSetup_e_mono T Z hIZ hCZ) (coreSetup_e_le T (T.feas_core hA hU) Z hIZ hCZ)

section Sum

variable {n : ℕ} {F H : Diagram} {χ χ' : Chart} {c : Comparison n F H χ χ'} {A B g L r : ℕ}
  {σ τ : ℤ}

/-- **The sum of the constant coefficients of the return numerators vanishes** when it is
`O(ν⁻¹)` (`prop:clocks`, `eq:complementary`), for an actual template with both ends present. -/
theorem template_sum_zero (x : CapCtx c A B g L r σ τ) (S : Diagram)
    (hS : S = F ∨ S = antitranspose F) (lam alp : ℚ)
    (hW : clockDer (B * g) lam (cellProfile S).2.schur = 0)
    (hWp : clockDer (A * g) alp (cellProfile S).2.schur = 0)
    (T : CapTemplate) (d : ActualBase S r A g σ τ T) {hc : T.c ∈ T.I₀}
    {hc' : T.reflectT.c ∈ T.reflectT.I₀}
    (hIZ : Disjoint T.I₀ (refRowsOf S ((B * g : ℕ) : ℤ) r ∩ refColsOf S ((B * g : ℕ) : ℤ) r))
    (hCZ : Disjoint T.C₀ (refRowsOf S ((B * g : ℕ) : ℤ) r ∩ refColsOf S ((B * g : ℕ) : ℤ) r))
    (hIZ' : Disjoint T.I₀ (lowRowsOf S ((B * g : ℕ) : ℤ) r ∩ lowColsOf S ((B * g : ℕ) : ℤ) r))
    (hCZ' : Disjoint T.C₀ (lowRowsOf S ((B * g : ℕ) : ℤ) r ∩ lowColsOf S ((B * g : ℕ) : ℤ) r))
    (y yR yL yLR : ℤ → HahnSeries ℤ LamK)
    (hy : (capSetup T d.hA.up hc).IsProj (ProjSetup.capRhs T.c) y)
    (hyR : (coreSetup T (refRowsOf S ((B * g : ℕ) : ℤ) r ∩ refColsOf S ((B * g : ℕ) : ℤ) r) hIZ hCZ).IsProj
      ((capSetup T d.hA.up hc).capResidual T.c y) yR)
    (hyL : (capSetup T.reflectT (T.reflectT_activeUp d.hA) hc').IsProj
      (ProjSetup.capRhs T.reflectT.c) yL)
    (hyLR : (coreSetup T.reflectT
        ((lowRowsOf S ((B * g : ℕ) : ℤ) r ∩ lowColsOf S ((B * g : ℕ) : ℤ) r).map
          (ProjSetup.refl T.c))
        (Finset.disjoint_map _ |>.mpr hCZ') (Finset.disjoint_map _ |>.mpr hIZ')).IsProj
      ((capSetup T.reflectT (T.reflectT_activeUp d.hA) hc').capResidual T.reflectT.c yL) yLR)
    (hsmall : Small 1 (PowerSeries.coeff 0 ((coreSetup T
          (refRowsOf S ((B * g : ℕ) : ℤ) r ∩ refColsOf S ((B * g : ℕ) : ℤ) r) hIZ hCZ).numer
          T.c yR) +
      PowerSeries.coeff 0 ((coreSetup T.reflectT
        ((lowRowsOf S ((B * g : ℕ) : ℤ) r ∩ lowColsOf S ((B * g : ℕ) : ℤ) r).map
          (ProjSetup.refl T.c))
        (Finset.disjoint_map _ |>.mpr hCZ') (Finset.disjoint_map _ |>.mpr hIZ')).numer
        T.reflectT.c yLR))) :
    PowerSeries.coeff 0 ((coreSetup T
          (refRowsOf S ((B * g : ℕ) : ℤ) r ∩ refColsOf S ((B * g : ℕ) : ℤ) r) hIZ hCZ).numer
          T.c yR) +
      PowerSeries.coeff 0 ((coreSetup T.reflectT
        ((lowRowsOf S ((B * g : ℕ) : ℤ) r ∩ lowColsOf S ((B * g : ℕ) : ℤ) r).map
          (ProjSetup.refl T.c))
        (Finset.disjoint_map _ |>.mpr hCZ') (Finset.disjoint_map _ |>.mpr hIZ')).numer
        T.reflectT.c yLR) = 0 := by
  obtain ⟨hSc, hPS, hspS⟩ := source_data x S hS
  have hAL := hAL_source x
  have hB1 : 1 ≤ B := by have := x.hB2; omega
  have hcr : T.c = r := d.hc
  have hTl := template_lists hSc hPS hspS x.hr0 x.hrg x.hBA hAL hB1 (horizon_lists_pair x S hS) d
    hIZ hCZ hIZ' hCZ'
  have hdu := coreSetup_det_ne_zero T d.hA.up d.hU _ hIZ hCZ
  have hdl := coreSetup_det_ne_zero T.reflectT (T.reflectT_activeUp d.hA)
    (reflectT_upperHeight_pos T d.hL) _ (Finset.disjoint_map _ |>.mpr hCZ')
    (Finset.disjoint_map _ |>.mpr hIZ')
  have hg : 0 < g := by have := x.hr0; have := x.hrg; omega
  have hLB : B + 1 ≤ L := by have := x.hBA; omega
  have hast : (r : ℤ) < ((L * g : ℕ) : ℤ) - (B * g : ℕ) := by
    have h1 : (B + 1) * g ≤ L * g := Nat.mul_le_mul_right _ hLB
    have h2 : (r : ℤ) < g := by exact_mod_cast x.hrg
    have h3 : (((B + 1) * g : ℕ) : ℤ) ≤ ((L * g : ℕ) : ℤ) := by exact_mod_cast h1
    push_cast at h3 ⊢
    nlinarith
  have hcS : T.c ≤ span S := by
    rw [hcr, hspS]; have := x.hr0; omega
  have hca : T.c < ((L * g : ℕ) : ℤ) - (B * g : ℕ) := by rw [hcr]; exact hast
  have hRR := upper_isProj_reading (S := S) hSc T d.hA.up hc d.hU (d.h1.trans (congrArg (Ucap S) hcr.symm))
    (d.h2.trans (congrArg (Cplus S) hcr.symm)) hcS (((L * g : ℕ) : ℤ) - (B * g : ℕ)) hca
    (refRowsOf S ((B * g : ℕ) : ℤ) r ∩ refColsOf S ((B * g : ℕ) : ℤ) r) hIZ hCZ
    (core_cols_range T _ (fun z hz => by
      have := refColsOf_range (Finset.mem_inter.mp hz).2
      omega) hc hIZ)
    y yR hy hyR
  have hZL : ∀ z ∈ (lowRowsOf S ((B * g : ℕ) : ℤ) r ∩ lowColsOf S ((B * g : ℕ) : ℤ) r).map
      (ProjSetup.refl T.c), 0 ≤ z ∧ z ≤ T.reflectT.c := by
    intro z hz
    obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hz
    have := lowRowsOf_range (Finset.mem_inter.mp hi).1
    simp only [ProjSetup.refl_apply]
    change 0 ≤ T.c - i ∧ T.c - i ≤ T.c
    rw [hcr]; omega
  have hRL := lower_isProj_reading hSc T (T.reflectT_activeUp d.hA) hc'
    (reflectT_upperHeight_pos T d.hL) (d.h4.trans (congrArg (Vcap S) hcr.symm)) (d.h3.trans (congrArg (Iminus S) hcr.symm)) _ hca _
    (Finset.disjoint_map _ |>.mpr hCZ') (Finset.disjoint_map _ |>.mpr hIZ')
    (core_cols_range T.reflectT _ hZL hc' (Finset.disjoint_map _ |>.mpr hCZ')) yL yLR hyL hyLR
  have eR : (fun x : ℤ => readNu
      ((leftBase (srcRows S) (srcCols S) (span S : ℤ)
        (((L * g : ℕ) : ℤ) - (B * g : ℕ))).map nuScaleK) (T.c - x)) = fun x : ℤ => readNu
      ((leftBase (srcRows S) (srcCols S) (span S : ℤ)
        (((L * g : ℕ) : ℤ) - (B * g : ℕ))).map nuScaleK) ((r : ℤ) - x) := by rw [hcr]
  have eL : (fun x : ℤ => readNu
      ((rightBase (srcRows S) (srcCols S)
        (((L * g : ℕ) : ℤ) - (B * g : ℕ))).map nuScaleK) (T.c - x)) = fun x : ℤ => readNu
      ((rightBase (srcRows S) (srcCols S)
        (((L * g : ℕ) : ℤ) - (B * g : ℕ))).map nuScaleK) ((r : ℤ) - x) := by rw [hcr]
  rw [eR] at hRR
  rw [eL] at hRL
  have e1 : (coreSetup T (refRowsOf S ((B * g : ℕ) : ℤ) r ∩ refColsOf S ((B * g : ℕ) : ℤ) r) hIZ
      hCZ).numer T.c yR = (coreSetup T (refRowsOf S ((B * g : ℕ) : ℤ) r ∩
        refColsOf S ((B * g : ℕ) : ℤ) r) hIZ hCZ).numer r yR :=
    congrArg (fun c' => ProjSetup.numer _ c' yR) hcr
  have e2 : (coreSetup T.reflectT ((lowRowsOf S ((B * g : ℕ) : ℤ) r ∩
        lowColsOf S ((B * g : ℕ) : ℤ) r).map (ProjSetup.refl T.c))
        (Finset.disjoint_map _ |>.mpr hCZ') (Finset.disjoint_map _ |>.mpr hIZ')).numer
        T.reflectT.c yLR = (coreSetup T.reflectT ((lowRowsOf S ((B * g : ℕ) : ℤ) r ∩
        lowColsOf S ((B * g : ℕ) : ℤ) r).map (ProjSetup.refl T.c))
        (Finset.disjoint_map _ |>.mpr hCZ') (Finset.disjoint_map _ |>.mpr hIZ')).numer
        r yLR := by
    exact congrArg (fun c' => ProjSetup.numer _ c' yLR) hcr
  rw [e1, e2] at hsmall ⊢
  exact source_sum_zero hSc hPS hspS x.hr0 x.hrg x.hBA hB1 hAL lam alp hW hWp _ _ hdu hdl _ hast
    (fun k hk => (hTl k hk).1.1) (fun k hk => (hTl k hk).1.2) (fun k hk => (hTl k hk).2.1)
    (fun k hk => (hTl k hk).2.2) yR yLR hRR hRL hsmall

end Sum

end SkewRibbonPeriod
