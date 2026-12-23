-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Main/FilterMixed/MixedBObs.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Main/FilterMixed/MixedBObs.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Main/FilterMixed/MixedBObs.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Main.FilterMixed.MixedBPresent
import SkewRibbonPeriod.Main.FilterMixed.MixedFromObs

/-!
# The response equations of the crossed mixed states

Formalizes `shields-2026-skew-ribbon-period.tex`, section "The complete scalar and its second
channel" (`sec:response`, `lem:boolean`, `prop:clocks`: "for mixed/mixed charts the genuine relation
is `T_R + T_L = 1`") and section "Endpoint poles and outward boundary defects" (`sec:poles`,
`lem:first-response`, `thm:end-filter`, input), with the table following `tab:cap-signs`.

The Hall relation `e_R + e_L = 1` leaves both states `10` and `01` open for either shape of the
actual cap lists.  `RowObs`, `RowRespM` treat the frame of a mixed template (upper column removed,
lower column added) in state `10`; here the same frame in state `01` (`RowObs01`, `rowResp01_of_obs`),
where the upper end is absent and the lower end is present: the lower active index is a return unit
that is not a reference unit, so the present end is a row-kind frame whose active row is a unit of
the return (`end_exp_true_row`).  Dually the frame pair of the lists of `ColBase` in state `10`
(`ColObs10`, `colResp10_of_obs`): the upper present end is a row-kind frame with its active row a
return unit, the lower absent end a column-kind frame whose active index is not a core row.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing SkewMarkedFactor Response CapTemplate

section Obs

variable {S : Diagram} {g r A B : ℕ} {σ τ : ℤ} {T : CapTemplate}

/-- The exact observer constants of the frame of a mixed template in state `01`: upper end absent
(`e = 0`), lower end present (`e = 1`). -/
def RowObs01 (d : RowBase S g r A σ τ T) : Prop :=
  let F := Frame2.ofTemplate T d.hA (by rw [d.hc]; exact_mod_cast d.hr0) d.hU d.hL d.hcap d.hcols
    (by rw [d.hσ, d.hc]; exact d.hσc) (by rw [d.hτ]; exact d.hτ0)
  let Zru := refRowsOf S ((B * g : ℕ) : ℤ) r ∩ refColsOf S ((B * g : ℕ) : ℤ) r
  let Zrv := (lowColsOf S ((B * g : ℕ) : ℤ) r).map (ProjSetup.refl T.c) ∩
    (lowRowsOf S ((B * g : ℕ) : ℤ) r).map (ProjSetup.refl T.c)
  (∀ (h1 : T.σ < T.c) (h2 : T.reflectT.σ < T.reflectT.c) (hIru : Disjoint T.I₀ Zru)
      (hCru : Disjoint T.C₀ Zru) (hIrv : Disjoint T.reflectT.I₀ Zrv)
      (hCrv : Disjoint T.reflectT.C₀ Zrv),
    ObsPair T T.reflectT F.hu F.hv (T.top_mem_core F.hcapu F.hcolsu h1)
      (T.reflectT.top_mem_core F.hcapv F.hcolsv h2) Zru Zrv hIru hCru hIrv hCrv 1) ∧
  (∀ (h1 : T.σ < T.c), T.reflectT.σ = T.reflectT.c → ∀ (hIru : Disjoint T.I₀ Zru)
      (hCru : Disjoint T.C₀ Zru),
    ObsOne T F.hu (T.top_mem_core F.hcapu F.hcolsu h1) Zru hIru hCru (epsH false)) ∧
  (T.σ = T.c → ∀ (h2 : T.reflectT.σ < T.reflectT.c) (hIrv : Disjoint T.reflectT.I₀ Zrv)
      (hCrv : Disjoint T.reflectT.C₀ Zrv),
    ObsOne T.reflectT F.hv (T.reflectT.top_mem_core F.hcapv F.hcolsv h2) Zrv hIrv hCrv
      (epsH true))

/-- The response equation of the frame of a mixed template in state `01`: upper end absent, lower
end present. -/
def RowResp01 {S : Diagram} {g r A B : ℕ} {σ τ : ℤ} {T : CapTemplate} (d : RowBase S g r A σ τ T) :
    Prop :=
  FrameRespM (Frame2.ofTemplate T d.hA (by rw [d.hc]; exact_mod_cast d.hr0) d.hU d.hL d.hcap d.hcols
        (by rw [d.hσ, d.hc]; exact d.hσc) (by rw [d.hτ]; exact d.hτ0)) false true
      (refRowsOf S ((B * g : ℕ) : ℤ) r ∩ refColsOf S ((B * g : ℕ) : ℤ) r)
      (T.reflectT.Zref \ ((lowColsOf S ((B * g : ℕ) : ℤ) r).map (ProjSetup.refl T.c) ∩
        (lowRowsOf S ((B * g : ℕ) : ℤ) r).map (ProjSetup.refl T.c)))

/-- **The response equations of the mixed frame in state `01`** from the exact observer constants,
the upper active column not being a column of the `q`-return, and the lower active index being a
unit of the `q`-return. -/
theorem rowResp01_of_obs (d : RowBase S g r A σ τ T) (hk : T.kind = .mixed)
    (hσq : σ ∉ refColsOf S ((B * g : ℕ) : ℤ) r)
    (hτr : τ ∈ lowRowsOf S ((B * g : ℕ) : ℤ) r ∩ lowColsOf S ((B * g : ℕ) : ℤ) r)
    (a1 : refRowsOf S ((B * g : ℕ) : ℤ) r \ refColsOf S ((B * g : ℕ) : ℤ) r = T.I₀)
    (a2 : refColsOf S ((B * g : ℕ) : ℤ) r \ refRowsOf S ((B * g : ℕ) : ℤ) r = T.C₀)
    (a3 : lowRowsOf S ((B * g : ℕ) : ℤ) r \ lowColsOf S ((B * g : ℕ) : ℤ) r = T.I₀)
    (a4 : lowColsOf S ((B * g : ℕ) : ℤ) r \ lowRowsOf S ((B * g : ℕ) : ℤ) r = T.C₀)
    (hobs : RowObs01 (B := B) d) : RowResp01 (B := B) d := by
  classical
  obtain ⟨o1, o2, o3⟩ := hobs
  have hkc : T.kind ≠ .ordinaryColumn := by rw [hk]; decide
  obtain ⟨b3, b4⟩ := reflect_strict (T := T) a3 a4
  obtain ⟨hIru, hCru⟩ := inter_disjoint_strict (X := refRowsOf S ((B * g : ℕ) : ℤ) r)
    (Y := refColsOf S ((B * g : ℕ) : ℤ) r) ⟨a1, a2⟩
  obtain ⟨hIrv, hCrv⟩ := inter_disjoint_strict
    (X := (lowColsOf S ((B * g : ℕ) : ℤ) r).map (ProjSetup.refl T.c))
    (Y := (lowRowsOf S ((B * g : ℕ) : ℤ) r).map (ProjSetup.refl T.c)) ⟨b3, b4⟩
  have hσC : T.σ ∉ T.C₀ := by
    intro h
    have : T.σ ∈ refColsOf S ((B * g : ℕ) : ℤ) r \ refRowsOf S ((B * g : ℕ) : ℤ) r := by
      rw [a2]; exact h
    exact hσq (d.hσ ▸ (Finset.mem_sdiff.mp this).1)
  refine frameRespM_of_exp _ false true _ _ _ _ (κ := 1) (by simp [epsH]) hIru hCru hIrv hCrv
    ?_ ?_ (fun h1 h2 => o1 h1 h2 hIru hCru hIrv hCrv) ?_ ?_
  · intro h1 hI hC
    refine end_exp_false T _ (Or.inr hσC) d.hU _ _ hIru hCru (fun z hz => ?_)
    obtain ⟨hzR, hzC⟩ := Finset.mem_inter.mp hz
    by_cases hzc : z ∈ T.capRows
    · left
      rw [capCols_of_ne (by rw [hk]; decide), Finset.mem_erase]
      refine ⟨fun hzs => hσq ((hzs.trans d.hσ) ▸ hzC), ?_⟩
      rw [capRows_of_ne (by rw [hk]; decide)] at hzc
      have hzc' : z ∈ T.I₀ ∪ T.Zref := hzc
      rcases Finset.mem_union.mp hzc' with h | h
      · exfalso
        have : z ∈ refRowsOf S ((B * g : ℕ) : ℤ) r \ refColsOf S ((B * g : ℕ) : ℤ) r := by
          rw [a1]; exact h
        exact (Finset.mem_sdiff.mp this).2 hzC
      · exact (Finset.mem_union_right _ h : z ∈ T.C₀ ∪ T.Zref)
    · right; exact hzc
  · intro h2 hI hC
    refine end_exp_true_row T.reflectT _ ?_ _ _ hIrv hCrv (fun z hz => ?_) (fun h => ?_)
      (fun _ => ?_)
    · intro u h0 hu
      rw [T.reflectT_upperHeight]
      exact d.hL _ (by change u < T.c at hu; omega) (by change 0 ≤ u at h0; omega)
    · obtain ⟨hz1, -⟩ := Finset.mem_inter.mp hz
      have h0 := (lowColsOf_range (ProjSetup.mem_map_refl.mp hz1)).1
      change z ≤ T.c
      omega
    · exfalso
      have h' := ProjSetup.mem_map_refl.mp (show T.c - T.τ ∈ T.ZrefL.map (ProjSetup.refl T.c) from
        h)
      rw [show T.c - (T.c - T.τ) = T.τ by ring] at h'
      exact (d.hA.tau_row hkc).1 (Finset.mem_union_right _ h')
    · change T.c - T.τ ∈ (lowColsOf S ((B * g : ℕ) : ℤ) r).map (ProjSetup.refl T.c) ∩
        (lowRowsOf S ((B * g : ℕ) : ℤ) r).map (ProjSetup.refl T.c)
      refine Finset.mem_inter.mpr ⟨ProjSetup.mem_map_refl.mpr ?_, ProjSetup.mem_map_refl.mpr ?_⟩
      · rw [show T.c - (T.c - T.τ) = T.τ by ring, d.hτ]; exact (Finset.mem_inter.mp hτr).2
      · rw [show T.c - (T.c - T.τ) = T.τ by ring, d.hτ]; exact (Finset.mem_inter.mp hτr).1
  · intro h1 h2
    exact o2 h1 h2 hIru hCru
  · intro h1 h2
    exact o3 h1 h2 hIrv hCrv

/-- The exact observer constants of the frame pair of `ColBase` in state `10`: upper end present,
lower end absent. -/
def ColObs10 (d : ColBase S g r A σ τ T) : Prop :=
  let F := colFrame_of_lists d.hr0 d.hc d.e1 d.e2 d.e3 d.e4 d.h1 d.h2 d.h3 d.h4 d.hσrow d.hσ0
    d.hσc d.hτrow d.hτ0 d.hU d.hL
  let Zru := refRowsOf S ((B * g : ℕ) : ℤ) r ∩ refColsOf S ((B * g : ℕ) : ℤ) r
  let Zrv := (lowColsOf S ((B * g : ℕ) : ℤ) r).map (ProjSetup.refl T.c) ∩
    (lowRowsOf S ((B * g : ℕ) : ℤ) r).map (ProjSetup.refl T.c)
  (∀ (h1 : (T.rowTop σ).σ < (T.rowTop σ).c)
      (h2 : (T.reflectT.colTop (T.c - τ)).σ < (T.reflectT.colTop (T.c - τ)).c)
      (hIru : Disjoint (T.rowTop σ).I₀ Zru) (hCru : Disjoint (T.rowTop σ).C₀ Zru)
      (hIrv : Disjoint (T.reflectT.colTop (T.c - τ)).I₀ Zrv)
      (hCrv : Disjoint (T.reflectT.colTop (T.c - τ)).C₀ Zrv),
    ObsPair (T.rowTop σ) (T.reflectT.colTop (T.c - τ)) F.hu F.hv
      ((T.rowTop σ).top_mem_core F.hcapu F.hcolsu h1)
      ((T.reflectT.colTop (T.c - τ)).top_mem_core F.hcapv F.hcolsv h2) Zru Zrv hIru hCru hIrv
      hCrv 1) ∧
  (∀ (h1 : (T.rowTop σ).σ < (T.rowTop σ).c),
      (T.reflectT.colTop (T.c - τ)).σ = (T.reflectT.colTop (T.c - τ)).c →
      ∀ (hIru : Disjoint (T.rowTop σ).I₀ Zru) (hCru : Disjoint (T.rowTop σ).C₀ Zru),
    ObsOne (T.rowTop σ) F.hu ((T.rowTop σ).top_mem_core F.hcapu F.hcolsu h1) Zru hIru hCru
      (epsH true)) ∧
  ((T.rowTop σ).σ = (T.rowTop σ).c →
    ∀ (h2 : (T.reflectT.colTop (T.c - τ)).σ < (T.reflectT.colTop (T.c - τ)).c)
      (hIrv : Disjoint (T.reflectT.colTop (T.c - τ)).I₀ Zrv)
      (hCrv : Disjoint (T.reflectT.colTop (T.c - τ)).C₀ Zrv),
    ObsOne (T.reflectT.colTop (T.c - τ)) F.hv
      ((T.reflectT.colTop (T.c - τ)).top_mem_core F.hcapv F.hcolsv h2) Zrv hIrv hCrv
      (epsH false))

/-- The response equation of the frame pair of `ColBase` in state `10`: upper end present, lower end
absent. -/
def ColResp10 {S : Diagram} {g r A B : ℕ} {σ τ : ℤ} {T : CapTemplate} (d : ColBase S g r A σ τ T) :
    Prop :=
  FrameRespM (colFrame_of_lists d.hr0 d.hc d.e1 d.e2 d.e3 d.e4 d.h1 d.h2 d.h3 d.h4 d.hσrow d.hσ0
        d.hσc d.hτrow d.hτ0 d.hU d.hL) true false
      ((T.rowTop σ).Zref \ (refRowsOf S ((B * g : ℕ) : ℤ) r ∩ refColsOf S ((B * g : ℕ) : ℤ) r))
      ((lowColsOf S ((B * g : ℕ) : ℤ) r).map (ProjSetup.refl T.c) ∩
        (lowRowsOf S ((B * g : ℕ) : ℤ) r).map (ProjSetup.refl T.c))

/-- **The response equations of the frame pair of `ColBase` in state `10`** from the exact observer
constants, the upper active index being a unit of the `q`-return and the lower active index not a
row of it. -/
theorem colResp10_of_obs (d : ColBase S g r A σ τ T)
    (hσr : σ ∈ refRowsOf S ((B * g : ℕ) : ℤ) r ∩ refColsOf S ((B * g : ℕ) : ℤ) r)
    (hτq : τ ∉ lowRowsOf S ((B * g : ℕ) : ℤ) r)
    (a1 : refRowsOf S ((B * g : ℕ) : ℤ) r \ refColsOf S ((B * g : ℕ) : ℤ) r = T.I₀)
    (a2 : refColsOf S ((B * g : ℕ) : ℤ) r \ refRowsOf S ((B * g : ℕ) : ℤ) r = T.C₀)
    (a3 : lowRowsOf S ((B * g : ℕ) : ℤ) r \ lowColsOf S ((B * g : ℕ) : ℤ) r = T.I₀)
    (a4 : lowColsOf S ((B * g : ℕ) : ℤ) r \ lowRowsOf S ((B * g : ℕ) : ℤ) r = T.C₀)
    (hobs : ColObs10 (B := B) d) : ColResp10 (B := B) d := by
  classical
  obtain ⟨o1, o2, o3⟩ := hobs
  obtain ⟨b3, b4⟩ := reflect_strict (T := T) a3 a4
  obtain ⟨hIru, hCru⟩ := inter_disjoint_strict (X := refRowsOf S ((B * g : ℕ) : ℤ) r)
    (Y := refColsOf S ((B * g : ℕ) : ℤ) r) ⟨a1, a2⟩
  obtain ⟨hIrv, hCrv⟩ := inter_disjoint_strict
    (X := (lowColsOf S ((B * g : ℕ) : ℤ) r).map (ProjSetup.refl T.c))
    (Y := (lowRowsOf S ((B * g : ℕ) : ℤ) r).map (ProjSetup.refl T.c)) ⟨b3, b4⟩
  set F := colFrame_of_lists d.hr0 d.hc d.e1 d.e2 d.e3 d.e4 d.h1 d.h2 d.h3 d.h4 d.hσrow d.hσ0
    d.hσc d.hτrow d.hτ0 d.hU d.hL with hF
  have hτC : T.c - τ ∉ T.reflectT.C₀ := by
    intro h
    have h' : T.c - τ ∈ T.I₀.map (ProjSetup.refl T.c) := h
    have h'' := ProjSetup.mem_map_refl.mp h'
    rw [show T.c - (T.c - τ) = τ by ring] at h''
    have : τ ∈ lowRowsOf S ((B * g : ℕ) : ℤ) r \ lowColsOf S ((B * g : ℕ) : ℤ) r := by
      rw [a3]; exact h''
    exact hτq (Finset.mem_sdiff.mp this).1
  refine frameRespM_of_exp F true false _ _ _ _ (κ := 1) (by simp [epsH]) hIru hCru hIrv hCrv
    ?_ ?_ (fun h1 h2 => o1 h1 h2 hIru hCru hIrv hCrv) ?_ ?_
  · intro h1 hI hC
    refine end_exp_true_row (T.rowTop σ) _ F.hUu _ _ hIru hCru (fun z hz => ?_)
      (fun h => ?_) (fun _ => hσr)
    · have := (refColsOf_range (Finset.mem_inter.mp hz).2).2
      change z ≤ T.c
      rw [d.hc]; exact this
    · exfalso
      have h' : σ ∈ T.Zref := h
      exact d.hσrow (by rw [← d.e1]; exact Finset.mem_union_right _ h')
  · intro h2 hI hC
    refine end_exp_false (T.reflectT.colTop (T.c - τ)) _ (Or.inr hτC) F.hUv _ _ hIrv hCrv ?_
    intro z hz
    obtain ⟨hz1, hz2⟩ := Finset.mem_inter.mp hz
    by_cases hzc : z ∈ (T.reflectT.colTop (T.c - τ)).capRows
    · left
      rw [colTop_capCols, Finset.mem_erase, mem_reflectT_refCols]
      rw [colTop_capRows, mem_reflectT_refRows] at hzc
      have hw := ProjSetup.mem_map_refl.mp hz2
      refine ⟨fun hzs => hτq (by
        have : T.c - z = τ := by omega
        rw [← this]; exact hw), ?_⟩
      have hzc' : T.c - z ∈ T.C₀ ∪ T.ZrefL := hzc
      rcases Finset.mem_union.mp hzc' with h | h
      · exfalso
        have : T.c - z ∈ lowColsOf S ((B * g : ℕ) : ℤ) r \ lowRowsOf S ((B * g : ℕ) : ℤ) r := by
          rw [a4]; exact h
        exact (Finset.mem_sdiff.mp this).2 hw
      · exact (Finset.mem_union_right _ h : T.c - z ∈ T.I₀ ∪ T.ZrefL)
    · right; exact hzc
  · intro h1 h2
    exact o2 h1 h2 hIru hCru
  · intro h1 h2
    exact o3 h1 h2 hIrv hCrv

end Obs

end SkewRibbonPeriod
