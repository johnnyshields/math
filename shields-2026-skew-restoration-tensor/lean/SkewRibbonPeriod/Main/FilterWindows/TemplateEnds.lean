-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Main/FilterWindows/TemplateEnds.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Main/FilterWindows/TemplateEnds.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Main/FilterWindows/TemplateEnds.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Main.FilterWindows.TemplateSmall
import SkewRibbonPeriod.Main.FilterColumn.ColumnReduction

/-!
# The scalar high equations at the three end configurations

Formalizes `shields-2026-skew-ribbon-period.tex`, section "The complete scalar and its second
channel" (`sec:response`, `prop:clocks`, `eq:cap-high`, `eq:complementary`) and the vacancy cases of
the end ledger (`sec:poles`).

* `scalarHigh_of_sum_zero`: `ScalarHigh a b` holds exactly when `a + b = 0`.
* `template_reading_sum_zero`: the sum identity of `source_sum_zero` for the two return setups of an
  actual template and arbitrary projections of the two first-window readings; no cap vector enters.
* `constHighUpper_of_boolean`, `constHighLower_of_boolean`: at `τ = 0` (respectively `σ = c`) the
  lower (upper) numerator has no constant term, since the bottom column `0` is neither a lower
  return column (`BooleanQState`) nor a core column (`Active`) and the top `c` is neither a core row
  nor an upper return column; the sum identity then gives that the constant coefficient of the
  remaining numerator vanishes.
* `ordHighEq_of_boolean`: `OrdHighEq` for an ordinary actual template, and `rowCapHighEqs_of_type`,
  `columnCapHighEqs_of_type`: the Props `RowCapHighEqs`, `ColumnCapHighEqs` from `TypeCompat` and
  `BooleanQState`.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing SkewMarkedFactor Response CapTemplate

section SumReading

variable {n : ℕ} {F H : Diagram} {χ χ' : Chart} {c : Comparison n F H χ χ'} {A B g L r : ℕ}
  {σ τ : ℤ}

/-- **The sum identity for arbitrary projections of the readings.**  The statement of
`template_sum_zero` with the cap vectors replaced by the projections `yR`, `yLR` of the readings
of the first-window coframes themselves over the return setups. -/
theorem template_reading_sum_zero (x : CapCtx c A B g L r σ τ) (S : Diagram)
    (hS : S = F ∨ S = antitranspose F) (lam alp : ℚ)
    (hW : clockDer (B * g) lam (cellProfile S).2.schur = 0)
    (hWp : clockDer (A * g) alp (cellProfile S).2.schur = 0)
    (T : CapTemplate) (d : ActualBase S r A g σ τ T)
    (hIZ : Disjoint T.I₀ (refRowsOf S ((B * g : ℕ) : ℤ) r ∩ refColsOf S ((B * g : ℕ) : ℤ) r))
    (hCZ : Disjoint T.C₀ (refRowsOf S ((B * g : ℕ) : ℤ) r ∩ refColsOf S ((B * g : ℕ) : ℤ) r))
    (hIZ' : Disjoint T.I₀ (lowRowsOf S ((B * g : ℕ) : ℤ) r ∩ lowColsOf S ((B * g : ℕ) : ℤ) r))
    (hCZ' : Disjoint T.C₀ (lowRowsOf S ((B * g : ℕ) : ℤ) r ∩ lowColsOf S ((B * g : ℕ) : ℤ) r))
    (yR yLR : ℤ → HahnSeries ℤ LamK)
    (hRR : (coreSetup T (refRowsOf S ((B * g : ℕ) : ℤ) r ∩ refColsOf S ((B * g : ℕ) : ℤ) r) hIZ
        hCZ).IsProj (fun x : ℤ => readNu
      ((leftBase (srcRows S) (srcCols S) (span S : ℤ)
        (((L * g : ℕ) : ℤ) - (B * g : ℕ))).map nuScaleK) (T.c - x)) yR)
    (hRL : (coreSetup T.reflectT
        ((lowRowsOf S ((B * g : ℕ) : ℤ) r ∩ lowColsOf S ((B * g : ℕ) : ℤ) r).map
          (ProjSetup.refl T.c))
        (Finset.disjoint_map _ |>.mpr hCZ') (Finset.disjoint_map _ |>.mpr hIZ')).IsProj
      (fun x : ℤ => readNu
      ((rightBase (srcRows S) (srcCols S)
        (((L * g : ℕ) : ℤ) - (B * g : ℕ))).map nuScaleK) (T.c - x)) yLR)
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


end SumReading

section Pieces

/-- With no row at or above `c` the numerator has no constant term. -/
theorem numer_coeff_zero_of_lt (R : ProjSetup) (c : ℤ) (y : ℤ → HahnSeries ℤ LamK)
    (h : ∀ i ∈ R.I₀ ∪ R.Z, i < c) : PowerSeries.coeff 0 (R.numer c y) = 0 := by
  unfold ProjSetup.numer
  simp only [map_add, map_sum, PowerSeries.coeff_monomial]
  rw [Finset.sum_eq_zero, Finset.sum_eq_zero, add_zero]
  · intro z _
    rw [if_neg]
    have := h z (Finset.mem_union_right _ z.2)
    omega
  · intro i _
    rw [if_neg]
    have := h i (Finset.mem_union_left _ i.2)
    omega

theorem top_not_mem_I₀ {T : CapTemplate} (hA : T.Active) (h : T.σ = T.c) : T.c ∉ T.I₀ := by
  intro hc
  by_cases hk : T.kind = .ordinaryRow
  · have := (hA.sigma_row hk).1
    rw [h] at this
    exact this (Finset.mem_union_left _ hc)
  · have := hA.sigma_col hk
    rw [h] at this
    rcases Finset.mem_union.mp this with h1 | h1
    · exact Finset.disjoint_left.mp T.core_disjoint hc h1
    · exact (T.zref_vacant _ h1).2.2.1 hc

theorem zero_not_mem_C₀ {T : CapTemplate} (hA : T.Active) (h : T.τ = 0) : (0 : ℤ) ∉ T.C₀ := by
  intro hc
  by_cases hk : T.kind = .ordinaryColumn
  · have := hA.tau_col hk
    rw [h] at this
    rcases Finset.mem_union.mp this with h1 | h1
    · exact Finset.disjoint_left.mp T.core_disjoint h1 hc
    · exact (T.zrefL_vacant _ h1).2.2.2 hc
  · have := (hA.tau_row hk).1
    rw [h] at this
    exact this (Finset.mem_union_left _ hc)

end Pieces

section Ends

variable {n : ℕ} {F H : Diagram} {χ χ' : Chart} {c : Comparison n F H χ χ'} {A B g L r : ℕ}
  {σ τ : ℤ}

/-- The lower return lists are disjoint from the strict core. -/
theorem lower_disjoint (x : CapCtx c A B g L r σ τ) (S : Diagram) (hS : S = F ∨ S = antitranspose F)
    (T : CapTemplate) (d : ActualBase S r A g σ τ T) :
    Disjoint T.I₀ (lowRowsOf S ((B * g : ℕ) : ℤ) r ∩ lowColsOf S ((B * g : ℕ) : ℤ) r) ∧
      Disjoint T.C₀ (lowRowsOf S ((B * g : ℕ) : ℤ) r ∩ lowColsOf S ((B * g : ℕ) : ℤ) r) := by
  obtain ⟨hSc, hPS, hspS⟩ := source_data x S hS
  have hB1 : 1 ≤ B := by have := x.hB2; omega
  have hAL := hAL_source x
  obtain ⟨a1, a2, a3, a4⟩ := qReturn_strict hSc hPS hspS x.hr0 x.hrg x.hBA hAL hB1 d.hc d.e1 d.e2
    d.e3 d.e4
  constructor
  · rw [Finset.disjoint_left]
    intro i hi hm
    rw [← a3] at hi
    exact (Finset.mem_sdiff.mp hi).2 (Finset.mem_inter.mp hm).2
  · rw [Finset.disjoint_left]
    intro i hi hm
    rw [← a4] at hi
    exact (Finset.mem_sdiff.mp hi).2 (Finset.mem_inter.mp hm).1

end Ends

/-- **The scalar high equations are the sum equation.** -/
theorem scalarHigh_of_sum_zero {a b : HahnSeries ℤ LamK} (h : a + b = 0) : ScalarHigh a b := by
  have hb : b = -a := by linear_combination h
  subst hb
  refine ⟨1, 2, 1, 0, -1, 1, 1, 1, 1, 1, 0, ?_, ?_, ?_, ?_, ?_, ?_, rfl, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_⟩
  all_goals first | norm_num | (simp; done) | ring

section Readings

variable {n : ℕ} {F H : Diagram} {χ χ' : Chart} {c : Comparison n F H χ χ'} {A B g L r : ℕ}
  {σ τ : ℤ}

/-- The cap residual projection of the upper cap is a projection of the upper reading. -/
theorem template_upper_reading (x : CapCtx c A B g L r σ τ) (S : Diagram)
    (hS : S = F ∨ S = antitranspose F) (T : CapTemplate) (d : ActualBase S r A g σ τ T)
    {hc : T.c ∈ T.I₀}
    (hIZ : Disjoint T.I₀ (refRowsOf S ((B * g : ℕ) : ℤ) r ∩ refColsOf S ((B * g : ℕ) : ℤ) r))
    (hCZ : Disjoint T.C₀ (refRowsOf S ((B * g : ℕ) : ℤ) r ∩ refColsOf S ((B * g : ℕ) : ℤ) r))
    (y yR : ℤ → HahnSeries ℤ LamK)
    (hy : (capSetup T d.hA.up hc).IsProj (ProjSetup.capRhs T.c) y)
    (hyR : (coreSetup T (refRowsOf S ((B * g : ℕ) : ℤ) r ∩ refColsOf S ((B * g : ℕ) : ℤ) r) hIZ
        hCZ).IsProj ((capSetup T d.hA.up hc).capResidual T.c y) yR) :
    (coreSetup T (refRowsOf S ((B * g : ℕ) : ℤ) r ∩ refColsOf S ((B * g : ℕ) : ℤ) r) hIZ
        hCZ).IsProj (fun x : ℤ => readNu
      ((leftBase (srcRows S) (srcCols S) (span S : ℤ)
        (((L * g : ℕ) : ℤ) - (B * g : ℕ))).map nuScaleK) (T.c - x)) yR := by
  obtain ⟨hSc, hPS, hspS⟩ := source_data x S hS
  have hcr : T.c = r := d.hc
  have hast : (r : ℤ) < ((L * g : ℕ) : ℤ) - (B * g : ℕ) := by
    have hAL := hAL_source x
    have hLB : B + 1 ≤ L := by have := x.hBA; omega
    have h1 : (B + 1) * g ≤ L * g := Nat.mul_le_mul_right _ hLB
    have h2 : (r : ℤ) < g := by exact_mod_cast x.hrg
    have h3 : (((B + 1) * g : ℕ) : ℤ) ≤ ((L * g : ℕ) : ℤ) := by exact_mod_cast h1
    push_cast at h3 ⊢
    nlinarith
  have hcS : T.c ≤ span S := by
    rw [hcr, hspS]; have := x.hr0; omega
  have hca : T.c < ((L * g : ℕ) : ℤ) - (B * g : ℕ) := by rw [hcr]; exact hast
  exact upper_isProj_reading (S := S) hSc T d.hA.up hc d.hU
    (d.h1.trans (congrArg (Ucap S) hcr.symm)) (d.h2.trans (congrArg (Cplus S) hcr.symm)) hcS
    (((L * g : ℕ) : ℤ) - (B * g : ℕ)) hca
    (refRowsOf S ((B * g : ℕ) : ℤ) r ∩ refColsOf S ((B * g : ℕ) : ℤ) r) hIZ hCZ
    (core_cols_range T _ (fun z hz => by
      have := refColsOf_range (Finset.mem_inter.mp hz).2
      omega) hc hIZ)
    y yR hy hyR

/-- The cap residual projection of the lower cap is a projection of the lower reading. -/
theorem template_lower_reading (x : CapCtx c A B g L r σ τ) (S : Diagram)
    (hS : S = F ∨ S = antitranspose F) (T : CapTemplate) (d : ActualBase S r A g σ τ T)
    {hc' : T.reflectT.c ∈ T.reflectT.I₀}
    (hIZ' : Disjoint T.I₀ (lowRowsOf S ((B * g : ℕ) : ℤ) r ∩ lowColsOf S ((B * g : ℕ) : ℤ) r))
    (hCZ' : Disjoint T.C₀ (lowRowsOf S ((B * g : ℕ) : ℤ) r ∩ lowColsOf S ((B * g : ℕ) : ℤ) r))
    (yL yLR : ℤ → HahnSeries ℤ LamK)
    (hyL : (capSetup T.reflectT (T.reflectT_activeUp d.hA) hc').IsProj
      (ProjSetup.capRhs T.reflectT.c) yL)
    (hyLR : (coreSetup T.reflectT
        ((lowRowsOf S ((B * g : ℕ) : ℤ) r ∩ lowColsOf S ((B * g : ℕ) : ℤ) r).map
          (ProjSetup.refl T.c))
        (Finset.disjoint_map _ |>.mpr hCZ') (Finset.disjoint_map _ |>.mpr hIZ')).IsProj
      ((capSetup T.reflectT (T.reflectT_activeUp d.hA) hc').capResidual T.reflectT.c yL) yLR) :
    (coreSetup T.reflectT
        ((lowRowsOf S ((B * g : ℕ) : ℤ) r ∩ lowColsOf S ((B * g : ℕ) : ℤ) r).map
          (ProjSetup.refl T.c))
        (Finset.disjoint_map _ |>.mpr hCZ') (Finset.disjoint_map _ |>.mpr hIZ')).IsProj
      (fun x : ℤ => readNu
      ((rightBase (srcRows S) (srcCols S)
        (((L * g : ℕ) : ℤ) - (B * g : ℕ))).map nuScaleK) (T.c - x)) yLR := by
  obtain ⟨hSc, hPS, hspS⟩ := source_data x S hS
  have hcr : T.c = r := d.hc
  have hast : (r : ℤ) < ((L * g : ℕ) : ℤ) - (B * g : ℕ) := by
    have hAL := hAL_source x
    have hLB : B + 1 ≤ L := by have := x.hBA; omega
    have h1 : (B + 1) * g ≤ L * g := Nat.mul_le_mul_right _ hLB
    have h2 : (r : ℤ) < g := by exact_mod_cast x.hrg
    have h3 : (((B + 1) * g : ℕ) : ℤ) ≤ ((L * g : ℕ) : ℤ) := by exact_mod_cast h1
    push_cast at h3 ⊢
    nlinarith
  have hca : T.c < ((L * g : ℕ) : ℤ) - (B * g : ℕ) := by rw [hcr]; exact hast
  have hZL : ∀ z ∈ (lowRowsOf S ((B * g : ℕ) : ℤ) r ∩ lowColsOf S ((B * g : ℕ) : ℤ) r).map
      (ProjSetup.refl T.c), 0 ≤ z ∧ z ≤ T.reflectT.c := by
    intro z hz
    obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hz
    have := lowRowsOf_range (Finset.mem_inter.mp hi).1
    simp only [ProjSetup.refl_apply]
    change 0 ≤ T.c - i ∧ T.c - i ≤ T.c
    rw [hcr]; omega
  exact lower_isProj_reading hSc T (T.reflectT_activeUp d.hA) hc'
    (reflectT_upperHeight_pos T d.hL) (d.h4.trans (congrArg (Vcap S) hcr.symm))
    (d.h3.trans (congrArg (Iminus S) hcr.symm)) _ hca _
    (Finset.disjoint_map _ |>.mpr hCZ') (Finset.disjoint_map _ |>.mpr hIZ')
    (core_cols_range T.reflectT _ hZL hc' (Finset.disjoint_map _ |>.mpr hCZ')) yL yLR hyL hyLR

end Readings

section Single

variable {n : ℕ} {F H : Diagram} {χ χ' : Chart} {c : Comparison n F H χ χ'} {A B g L r : ℕ}
  {σ τ : ℤ}

/-- The upper numerator constant is `O(ν⁻¹)` at the Boolean state. -/
theorem upper_small_of_boolean (x : CapCtx c A B g L r σ τ) (S : Diagram)
    (hS : S = F ∨ S = antitranspose F)
    (hbs : σ ∈ refColsOf S ((B * g : ℕ) : ℤ) r → σ ∈ Cplus S r)
    (T : CapTemplate) (d : ActualBase S r A g σ τ T) {hc : T.c ∈ T.I₀}
    (hIZ : Disjoint T.I₀ (refRowsOf S ((B * g : ℕ) : ℤ) r ∩ refColsOf S ((B * g : ℕ) : ℤ) r))
    (hCZ : Disjoint T.C₀ (refRowsOf S ((B * g : ℕ) : ℤ) r ∩ refColsOf S ((B * g : ℕ) : ℤ) r))
    (y yR : ℤ → HahnSeries ℤ LamK)
    (h1 : (capSetup T d.hA.up hc).IsProj (ProjSetup.capRhs T.c) y)
    (h2 : (coreSetup T (refRowsOf S ((B * g : ℕ) : ℤ) r ∩ refColsOf S ((B * g : ℕ) : ℤ) r) hIZ
      hCZ).IsProj ((capSetup T d.hA.up hc).capResidual T.c y) yR) :
    Small 1 (PowerSeries.coeff 0 ((coreSetup T
          (refRowsOf S ((B * g : ℕ) : ℤ) r ∩ refColsOf S ((B * g : ℕ) : ℤ) r) hIZ hCZ).numer
          T.c yR)) := by
  obtain ⟨hSc, hPS, hspS⟩ := source_data x S hS
  have hB1 : 1 ≤ B := by have := x.hB2; omega
  have hAL := hAL_source x
  obtain ⟨a1, a2, a3, a4⟩ := qReturn_strict hSc hPS hspS x.hr0 x.hrg x.hBA hAL hB1 d.hc d.e1 d.e2
    d.e3 d.e4
  have e2 := (return_eq_core_union ⟨a1, a2⟩).2
  exact template_upper_small d.hA.up hc d.hU _ hIZ hCZ (fun hm => by
    have : T.σ ∈ refColsOf S ((B * g : ℕ) : ℤ) r := by rw [e2]; exact hm
    rw [d.hσ] at this
    rw [d.h2, d.hσ]; exact hbs this) y yR h1 h2

/-- The lower numerator constant is `O(ν⁻¹)` at the Boolean state. -/
theorem lower_small_of_boolean (x : CapCtx c A B g L r σ τ) (S : Diagram)
    (hS : S = F ∨ S = antitranspose F)
    (hbs : τ ∈ lowRowsOf S ((B * g : ℕ) : ℤ) r → τ ∈ Iminus S r)
    (T : CapTemplate) (d : ActualBase S r A g σ τ T) {hc' : T.reflectT.c ∈ T.reflectT.I₀}
    (hIZ' : Disjoint T.I₀ (lowRowsOf S ((B * g : ℕ) : ℤ) r ∩ lowColsOf S ((B * g : ℕ) : ℤ) r))
    (hCZ' : Disjoint T.C₀ (lowRowsOf S ((B * g : ℕ) : ℤ) r ∩ lowColsOf S ((B * g : ℕ) : ℤ) r))
    (yL yLR : ℤ → HahnSeries ℤ LamK)
    (h3 : (capSetup T.reflectT (T.reflectT_activeUp d.hA) hc').IsProj
      (ProjSetup.capRhs T.reflectT.c) yL)
    (h4 : (coreSetup T.reflectT
        ((lowRowsOf S ((B * g : ℕ) : ℤ) r ∩ lowColsOf S ((B * g : ℕ) : ℤ) r).map
          (ProjSetup.refl T.c))
        (Finset.disjoint_map _ |>.mpr hCZ') (Finset.disjoint_map _ |>.mpr hIZ')).IsProj
      ((capSetup T.reflectT (T.reflectT_activeUp d.hA) hc').capResidual T.reflectT.c yL) yLR) :
    Small 1 (PowerSeries.coeff 0 ((coreSetup T.reflectT
        ((lowRowsOf S ((B * g : ℕ) : ℤ) r ∩ lowColsOf S ((B * g : ℕ) : ℤ) r).map
          (ProjSetup.refl T.c))
        (Finset.disjoint_map _ |>.mpr hCZ') (Finset.disjoint_map _ |>.mpr hIZ')).numer
        T.reflectT.c yLR)) := by
  obtain ⟨hSc, hPS, hspS⟩ := source_data x S hS
  have hB1 : 1 ≤ B := by have := x.hB2; omega
  have hAL := hAL_source x
  obtain ⟨a1, a2, a3, a4⟩ := qReturn_strict hSc hPS hspS x.hr0 x.hrg x.hBA hAL hB1 d.hc d.e1 d.e2
    d.e3 d.e4
  have e3 := (return_eq_core_union ⟨a3, a4⟩).1
  exact template_upper_small (T.reflectT_activeUp d.hA) hc' (reflectT_upperHeight_pos T d.hL) _
    (Finset.disjoint_map _ |>.mpr hCZ') (Finset.disjoint_map _ |>.mpr hIZ') (fun hm => by
    have hm' : T.c - T.reflectT.σ ∈ T.I₀ ∪ (lowRowsOf S ((B * g : ℕ) : ℤ) r ∩
        lowColsOf S ((B * g : ℕ) : ℤ) r) := by
      have := hm
      change T.reflectT.σ ∈ T.I₀.map (ProjSetup.refl T.c) ∪ _ at this
      rw [← Finset.map_union, ProjSetup.mem_map_refl] at this
      exact this
    have e : T.c - T.reflectT.σ = T.τ := by change T.c - (T.c - T.τ) = T.τ; ring
    have hτ' : T.τ ∈ lowRowsOf S ((B * g : ℕ) : ℤ) r := by
      rw [e3]
      rwa [e] at hm'
    rw [d.hτ] at hτ'
    have := hbs hτ'
    rw [CapTemplate.reflectT_capCols, ProjSetup.mem_map_refl]
    rw [e, d.h3, d.hτ]
    exact this) yL yLR h3 h4

end Single

section Missing

variable {n : ℕ} {F H : Diagram} {χ χ' : Chart} {c : Comparison n F H χ χ'} {A B g L r : ℕ}
  {σ τ : ℤ}

/-- The upper return lists are disjoint from the strict core. -/
theorem upper_disjoint (x : CapCtx c A B g L r σ τ) (S : Diagram) (hS : S = F ∨ S = antitranspose F)
    (T : CapTemplate) (d : ActualBase S r A g σ τ T) :
    Disjoint T.I₀ (refRowsOf S ((B * g : ℕ) : ℤ) r ∩ refColsOf S ((B * g : ℕ) : ℤ) r) ∧
      Disjoint T.C₀ (refRowsOf S ((B * g : ℕ) : ℤ) r ∩ refColsOf S ((B * g : ℕ) : ℤ) r) := by
  obtain ⟨hSc, hPS, hspS⟩ := source_data x S hS
  have hB1 : 1 ≤ B := by have := x.hB2; omega
  have hAL := hAL_source x
  obtain ⟨a1, a2, a3, a4⟩ := qReturn_strict hSc hPS hspS x.hr0 x.hrg x.hBA hAL hB1 d.hc d.e1 d.e2
    d.e3 d.e4
  constructor
  · rw [Finset.disjoint_left]
    intro i hi hm
    rw [← a1] at hi
    exact (Finset.mem_sdiff.mp hi).2 (Finset.mem_inter.mp hm).2
  · rw [Finset.disjoint_left]
    intro i hi hm
    rw [← a2] at hi
    exact (Finset.mem_sdiff.mp hi).2 (Finset.mem_inter.mp hm).1

/-- **Upper end alone** (`τ = 0`): the lower numerator has no constant term, and the sum identity
gives that the upper one has none either. -/
theorem constHighUpper_of_boolean (x : CapCtx c A B g L r σ τ) (hχ : ¬ χ.ω.case.IsMixed)
    (S : Diagram) (hS : S = F ∨ S = antitranspose F) (hz : ClockZero S B g L σ τ)
    (hbs : (σ ∈ refColsOf S ((B * g : ℕ) : ℤ) r → σ ∈ Cplus S r) ∧
      (τ ∈ lowRowsOf S ((B * g : ℕ) : ℤ) r → τ ∈ Iminus S r))
    (T : CapTemplate) (d : ActualBase S r A g σ τ T) {hc : T.c ∈ T.I₀} (hτ0 : T.τ = 0)
    (hIZ : Disjoint T.I₀ (refRowsOf S ((B * g : ℕ) : ℤ) r ∩ refColsOf S ((B * g : ℕ) : ℤ) r))
    (hCZ : Disjoint T.C₀ (refRowsOf S ((B * g : ℕ) : ℤ) r ∩ refColsOf S ((B * g : ℕ) : ℤ) r)) :
    ConstHighUpper T d.hA.up hc
      (refRowsOf S ((B * g : ℕ) : ℤ) r ∩ refColsOf S ((B * g : ℕ) : ℤ) r) hIZ hCZ := by
  intro y yR h1 h2
  obtain ⟨hIZ', hCZ'⟩ := lower_disjoint x S hS T d
  obtain ⟨alp, hWp⟩ := zero_at_p_source c hχ x.hDl S hS
  rw [x.hpA] at hWp
  obtain ⟨TR, hTR, hTR0⟩ := exists_quotient _ _ ((capSetup T d.hA.up hc).capL_const y
    (capSetup_rows_lt T d.hA.up hc))
  refine ⟨TR, hTR, ?_⟩
  have hdl := coreSetup_det_ne_zero T.reflectT (T.reflectT_activeUp d.hA)
    (reflectT_upperHeight_pos T d.hL) _ (Finset.disjoint_map _ |>.mpr hCZ')
    (Finset.disjoint_map _ |>.mpr hIZ')
  obtain ⟨yLR, _, hyLR, _⟩ := (coreSetup T.reflectT
    ((lowRowsOf S ((B * g : ℕ) : ℤ) r ∩ lowColsOf S ((B * g : ℕ) : ℤ) r).map
      (ProjSetup.refl T.c))
    (Finset.disjoint_map _ |>.mpr hCZ') (Finset.disjoint_map _ |>.mpr hIZ')).proj_exists hdl
    (fun x : ℤ => readNu
      ((rightBase (srcRows S) (srcCols S)
        (((L * g : ℕ) : ℤ) - (B * g : ℕ))).map nuScaleK) (T.c - x))
  have hY : PowerSeries.coeff 0 ((coreSetup T.reflectT
        ((lowRowsOf S ((B * g : ℕ) : ℤ) r ∩ lowColsOf S ((B * g : ℕ) : ℤ) r).map
          (ProjSetup.refl T.c))
        (Finset.disjoint_map _ |>.mpr hCZ') (Finset.disjoint_map _ |>.mpr hIZ')).numer
        T.reflectT.c yLR) = 0 := by
    refine numer_coeff_zero_of_lt _ _ yLR (fun i hi => ?_)
    change i ∈ T.C₀.map (ProjSetup.refl T.c) ∪ (lowRowsOf S ((B * g : ℕ) : ℤ) r ∩
      lowColsOf S ((B * g : ℕ) : ℤ) r).map (ProjSetup.refl T.c) at hi
    rw [← Finset.map_union, ProjSetup.mem_map_refl] at hi
    change i < T.c
    rcases Finset.mem_union.mp hi with h | h
    · have := (T.core_range _ (Finset.mem_union_right _ h)).1
      have : T.c - i ≠ 0 := fun e => zero_not_mem_C₀ d.hA hτ0 (e ▸ h)
      omega
    · have h0 := (lowRowsOf_range (Finset.mem_inter.mp h).1).1
      have hτ : τ = 0 := d.hτ.symm.trans hτ0
      have : T.c - i ≠ 0 := fun e => by
        have h' := (Finset.mem_inter.mp h).1
        rw [e] at h'
        have := Iminus_range (hbs.2 (by rw [hτ]; exact h'))
        omega
      omega
  have hX := upper_small_of_boolean x S hS hbs.1 T d hIZ hCZ y yR h1 h2
  have hsum := template_reading_sum_zero x S hS _ alp hz hWp T d hIZ hCZ hIZ' hCZ' yR yLR
    (template_upper_reading x S hS T d hIZ hCZ y yR h1 h2) hyLR (by rw [hY, add_zero]; exact hX)
  rw [hY, add_zero] at hsum
  rw [hTR0]
  exact scalarHigh_of_sum_zero (by rw [hsum, add_zero])

/-- **Lower end alone** (`σ = c`): the upper numerator has no constant term. -/
theorem constHighLower_of_boolean (x : CapCtx c A B g L r σ τ) (hχ : ¬ χ.ω.case.IsMixed)
    (S : Diagram) (hS : S = F ∨ S = antitranspose F) (hz : ClockZero S B g L σ τ)
    (hbs : (σ ∈ refColsOf S ((B * g : ℕ) : ℤ) r → σ ∈ Cplus S r) ∧
      (τ ∈ lowRowsOf S ((B * g : ℕ) : ℤ) r → τ ∈ Iminus S r))
    (T : CapTemplate) (d : ActualBase S r A g σ τ T) {hc' : T.reflectT.c ∈ T.reflectT.I₀}
    (hσc : T.σ = T.c)
    (hIZ' : Disjoint T.I₀ (lowRowsOf S ((B * g : ℕ) : ℤ) r ∩ lowColsOf S ((B * g : ℕ) : ℤ) r))
    (hCZ' : Disjoint T.C₀ (lowRowsOf S ((B * g : ℕ) : ℤ) r ∩ lowColsOf S ((B * g : ℕ) : ℤ) r)) :
    ConstHighLower T.reflectT (T.reflectT_activeUp d.hA) hc'
      ((lowRowsOf S ((B * g : ℕ) : ℤ) r ∩ lowColsOf S ((B * g : ℕ) : ℤ) r).map
        (ProjSetup.refl T.c))
      (Finset.disjoint_map _ |>.mpr hCZ') (Finset.disjoint_map _ |>.mpr hIZ') := by
  intro yL yLR h3 h4
  obtain ⟨hIZ, hCZ⟩ := upper_disjoint x S hS T d
  obtain ⟨alp, hWp⟩ := zero_at_p_source c hχ x.hDl S hS
  rw [x.hpA] at hWp
  obtain ⟨TL, hTL, hTL0⟩ := exists_quotient _ _
    ((capSetup T.reflectT (T.reflectT_activeUp d.hA) hc').capL_const yL
      (capSetup_rows_lt T.reflectT (T.reflectT_activeUp d.hA) hc'))
  refine ⟨TL, hTL, ?_⟩
  have hdu := coreSetup_det_ne_zero T d.hA.up d.hU _ hIZ hCZ
  obtain ⟨yR, _, hyR, _⟩ := (coreSetup T
    (refRowsOf S ((B * g : ℕ) : ℤ) r ∩ refColsOf S ((B * g : ℕ) : ℤ) r) hIZ hCZ).proj_exists hdu
    (fun x : ℤ => readNu
      ((leftBase (srcRows S) (srcCols S) (span S : ℤ)
        (((L * g : ℕ) : ℤ) - (B * g : ℕ))).map nuScaleK) (T.c - x))
  have hX : PowerSeries.coeff 0 ((coreSetup T
          (refRowsOf S ((B * g : ℕ) : ℤ) r ∩ refColsOf S ((B * g : ℕ) : ℤ) r) hIZ hCZ).numer
          T.c yR) = 0 := by
    refine numer_coeff_zero_of_lt _ _ yR (fun i hi => ?_)
    change i ∈ T.I₀ ∪ (refRowsOf S ((B * g : ℕ) : ℤ) r ∩ refColsOf S ((B * g : ℕ) : ℤ) r) at hi
    rcases Finset.mem_union.mp hi with h | h
    · have := (T.core_range _ (Finset.mem_union_left _ h)).2
      have : i ≠ T.c := fun e => top_not_mem_I₀ d.hA hσc (e ▸ h)
      omega
    · have h0 := (refRowsOf_range (Finset.mem_inter.mp h).1).2
      have hσ : σ = T.c := d.hσ.symm.trans hσc
      have hσr : σ = (r : ℤ) := hσ.trans d.hc
      have hrs : (r : ℤ) ≤ (span S : ℤ) := by
        have := (source_data x S hS).2.2
        have : r ≤ span S := by omega
        exact_mod_cast this
      have : i ≠ T.c := fun e => by
        have h' := (Finset.mem_inter.mp h).2
        have hσi : σ = i := hσ.trans e.symm
        have := Cplus_range hrs (hbs.1 (by rw [hσi]; exact h'))
        omega
      omega
  have hY := lower_small_of_boolean x S hS hbs.2 T d hIZ' hCZ' yL yLR h3 h4
  have hsum := template_reading_sum_zero x S hS _ alp hz hWp T d hIZ hCZ hIZ' hCZ' yR yLR hyR
    (template_lower_reading x S hS T d hIZ' hCZ' yL yLR h3 h4) (by rw [hX, zero_add]; exact hY)
  rw [hX, zero_add] at hsum
  rw [hTL0]
  exact scalarHigh_of_sum_zero (by rw [hsum, zero_add])

end Missing

section Assembly

variable {n : ℕ} {F H : Diagram} {χ χ' : Chart} {c : Comparison n F H χ χ'} {A B g L r : ℕ}
  {σ τ : ℤ}

/-- **The scalar high equations of an ordinary actual template** at the three end configurations,
from the Boolean state. -/
theorem ordHighEq_of_boolean (x : CapCtx c A B g L r σ τ) (hχ : ¬ χ.ω.case.IsMixed)
    (S : Diagram) (hS : S = F ∨ S = antitranspose F) (hz : ClockZero S B g L σ τ)
    (hbs : (σ ∈ refColsOf S ((B * g : ℕ) : ℤ) r → σ ∈ Cplus S r) ∧
      (τ ∈ lowRowsOf S ((B * g : ℕ) : ℤ) r → τ ∈ Iminus S r))
    (T : CapTemplate) (d : ActualBase S r A g σ τ T) (hτT : T.τ ≤ T.c) :
    OrdHighEq (B := B) d hτT := by
  refine ⟨fun h1' h2' hIZ hCZ hIZ' hCZ' => ?_, fun h1' h0 hIZ hCZ => ?_,
    fun hσc h2' hIZ' hCZ' => ?_⟩
  · exact constHighBoth_of_boolean x hχ S hS hz hbs T d hIZ hCZ hIZ' hCZ'
  · exact constHighUpper_of_boolean x hχ S hS hz hbs T d h0 hIZ hCZ
  · exact constHighLower_of_boolean x hχ S hS hz hbs T d hσc hIZ' hCZ'

end Assembly

/-- **`RowCapHighEqs` from type compatibility and the Boolean state.** -/
theorem rowCapHighEqs_of_type (hT : TypeCompat) (hB : BooleanQState) : RowCapHighEqs := by
  intro n F H χ χ' c A B g L r σ τ x hord S hS hz T d _ hτT
  have hχ : ¬ χ.ω.case.IsMixed := fun h => hord ((hT c x).mpr h)
  exact ordHighEq_of_boolean x hχ S hS hz (hB c x hord S hS hz) T d hτT

/-- **`ColumnCapHighEqs` from type compatibility and the Boolean state.** -/
theorem columnCapHighEqs_of_type (hT : TypeCompat) (hB : BooleanQState) : ColumnCapHighEqs := by
  intro n F H χ χ' c A B g L r σ τ x hord S hS hz T d _ hτT
  have hχ : ¬ χ.ω.case.IsMixed := fun h => hord ((hT c x).mpr h)
  exact ordHighEq_of_boolean x hχ S hS hz (hB c x hord S hS hz) T d hτT

end SkewRibbonPeriod
