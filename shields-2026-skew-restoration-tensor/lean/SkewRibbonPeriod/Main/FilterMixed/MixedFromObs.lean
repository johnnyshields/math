-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Main/FilterMixed/MixedFromObs.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Main/FilterMixed/MixedFromObs.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Main/FilterMixed/MixedFromObs.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Main.FilterMixed.ObserverQuotients
import SkewRibbonPeriod.Main.FilterMixed.MixedBranchM

/-!
# The mixed response equations from the exact observer quotients

Formalizes `shields-2026-skew-ribbon-period.tex`, section "The complete scalar and its second
channel" (`sec:response`, `lem:boolean`, `prop:clocks`: "for mixed/mixed charts the genuine relation
is `T_R + T_L = 1`") and section "Endpoint poles and outward boundary defects" (`sec:poles`,
`lem:first-response`, `thm:end-filter`, input).

In state `10` the upper end is present and the lower end absent; in state `01` the upper end is
absent and the lower end present.  `RowObs`, `ColObs` are the exact observer constants of the two
states, `[z⁰] T_R + [z⁰] T_L = 1` for the quotients of the actual return numerators by the cap series
(`ObsPair`), and `[z⁰] T = e` when one end is degenerate (`ObsOne`).  `MixedBooleanE` is the value
`e_R = 1` of the present upper end of state `10` in list form: an active index that is a vacancy of
the cap lists is a return unit.  In state `01` in state `01` the lower end is present
and the condition is the same for the lower lists.

`mixedResponseK_of_obs`: `MixedResponseK` from `MixedQuotients` and `MixedBooleanE`.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing SkewMarkedFactor Response CapTemplate

section Obs

variable {S : Diagram} {g r A B : ℕ} {σ τ : ℤ} {T : CapTemplate}

/-- The exact observer constants of state `10`: upper end present (`e = 1`), lower end absent. -/
def RowObs (d : RowBase S g r A σ τ T) : Prop :=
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
    ObsOne T F.hu (T.top_mem_core F.hcapu F.hcolsu h1) Zru hIru hCru (epsH true)) ∧
  (T.σ = T.c → ∀ (h2 : T.reflectT.σ < T.reflectT.c) (hIrv : Disjoint T.reflectT.I₀ Zrv)
      (hCrv : Disjoint T.reflectT.C₀ Zrv),
    ObsOne T.reflectT F.hv (T.reflectT.top_mem_core F.hcapv F.hcolsv h2) Zrv hIrv hCrv
      (epsH false))

/-- The exact observer constants of state `01`: upper end absent, lower end present. -/
def ColObs (d : ColBase S g r A σ τ T) : Prop :=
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
      (epsH false)) ∧
  ((T.rowTop σ).σ = (T.rowTop σ).c →
    ∀ (h2 : (T.reflectT.colTop (T.c - τ)).σ < (T.reflectT.colTop (T.c - τ)).c)
      (hIrv : Disjoint (T.reflectT.colTop (T.c - τ)).I₀ Zrv)
      (hCrv : Disjoint (T.reflectT.colTop (T.c - τ)).C₀ Zrv),
    ObsOne (T.reflectT.colTop (T.c - τ)) F.hv
      ((T.reflectT.colTop (T.c - τ)).top_mem_core F.hcapv F.hcolsv h2) Zrv hIrv hCrv
      (epsH true))

/-- **The response equations of state `10`** from the exact observer constants, the Boolean state
at `τ` and the value `e_R = 1`. -/
theorem rowRespM_of_obs (d : RowBase S g r A σ τ T) (hk : T.kind = .mixed)
    (hτs : τ ∈ lowRowsOf S ((B * g : ℕ) : ℤ) r → τ ∈ Iminus S r)
    (a1 : refRowsOf S ((B * g : ℕ) : ℤ) r \ refColsOf S ((B * g : ℕ) : ℤ) r = T.I₀)
    (a2 : refColsOf S ((B * g : ℕ) : ℤ) r \ refRowsOf S ((B * g : ℕ) : ℤ) r = T.C₀)
    (a3 : lowRowsOf S ((B * g : ℕ) : ℤ) r \ lowColsOf S ((B * g : ℕ) : ℤ) r = T.I₀)
    (a4 : lowColsOf S ((B * g : ℕ) : ℤ) r \ lowRowsOf S ((B * g : ℕ) : ℤ) r = T.C₀)
    (hE : T.σ ∈ T.Zref →
      T.σ ∈ refRowsOf S ((B * g : ℕ) : ℤ) r ∩ refColsOf S ((B * g : ℕ) : ℤ) r)
    (hobs : RowObs (B := B) d) : RowRespM (B := B) d := by
  classical
  obtain ⟨o1, o2, o3⟩ := hobs
  have hkc : T.kind ≠ .ordinaryColumn := by rw [hk]; decide
  have hkr : T.kind ≠ .ordinaryRow := by rw [hk]; decide
  obtain ⟨b3, b4⟩ := reflect_strict (T := T) a3 a4
  obtain ⟨hIru, hCru⟩ := inter_disjoint_strict (X := refRowsOf S ((B * g : ℕ) : ℤ) r)
    (Y := refColsOf S ((B * g : ℕ) : ℤ) r) ⟨a1, a2⟩
  obtain ⟨hIrv, hCrv⟩ := inter_disjoint_strict
    (X := (lowColsOf S ((B * g : ℕ) : ℤ) r).map (ProjSetup.refl T.c))
    (Y := (lowRowsOf S ((B * g : ℕ) : ℤ) r).map (ProjSetup.refl T.c)) ⟨b3, b4⟩
  refine frameRespM_of_exp _ true false _ _ _ _ (κ := 1) (by simp [epsH]) hIru hCru hIrv hCrv
    ?_ ?_ (fun h1 h2 => o1 h1 h2 hIru hCru hIrv hCrv) ?_ ?_
  · intro h1 hI hC
    refine end_exp_true T _ hkr d.hU _ _ hIru hCru (fun z hz => ?_) hE
    rw [d.hc]; exact (refRowsOf_range (Finset.mem_inter.mp hz).1).2
  · intro h2 hI hC
    refine end_exp_false T.reflectT _ (NoCoreAnchor.row (reflectT_kind_row hkc)) ?_ _ _ hIrv hCrv
      ?_
    · intro u h0 hu
      rw [T.reflectT_upperHeight]
      exact d.hL _ (by change u < T.c at hu; omega) (by change 0 ≤ u at h0; omega)
    · intro x hx
      obtain ⟨hzC, hzR⟩ := Finset.mem_inter.mp hx
      have hzR' := ProjSetup.mem_map_refl.mp hzR
      have hzC' := ProjSetup.mem_map_refl.mp hzC
      rw [reflectT_capCols, reflectT_capRows, ProjSetup.mem_map_refl, ProjSetup.mem_map_refl,
        lowCapRows_of_ne hkc, lowCapCols_of_ne hkc]
      by_cases hzs : T.c - x = τ
      · left
        have h1 : τ ∈ T.lowRefRows := by
          have := hτs (hzs ▸ hzR')
          rw [← d.h3, lowCapRows_of_ne hkc] at this
          exact this
        rw [hzs]; exact h1
      · by_cases hzp : T.c - x ∈ T.lowRefCols
        · left
          have hzp' : T.c - x ∈ T.C₀ ∪ T.ZrefL := hzp
          rcases Finset.mem_union.mp hzp' with h | h
          · exfalso
            have : T.c - x ∈ lowColsOf S ((B * g : ℕ) : ℤ) r \ lowRowsOf S ((B * g : ℕ) : ℤ) r := by
              rw [a4]; exact h
            exact (Finset.mem_sdiff.mp this).2 hzR'
          · exact (Finset.mem_union_right _ h : T.c - x ∈ T.I₀ ∪ T.ZrefL)
        · right
          intro hm
          rcases Finset.mem_insert.mp hm with h | h
          · exact hzs (h.trans d.hτ)
          · exact hzp h
  · intro h1 h2
    exact o2 h1 h2 hIru hCru
  · intro h1 h2
    exact o3 h1 h2 hIrv hCrv

/-- **The response equations of state `01`** from the exact observer constants and the Boolean
state at `σ` and the value `e_L = 1` of the present lower end. -/
theorem colRespM_of_obs (d : ColBase S g r A σ τ T)
    (hEL : τ ∈ T.ZrefL →
      τ ∈ lowRowsOf S ((B * g : ℕ) : ℤ) r ∩ lowColsOf S ((B * g : ℕ) : ℤ) r)
    (hσs : σ ∈ refColsOf S ((B * g : ℕ) : ℤ) r → σ ∈ Cplus S r)
    (a1 : refRowsOf S ((B * g : ℕ) : ℤ) r \ refColsOf S ((B * g : ℕ) : ℤ) r = T.I₀)
    (a2 : refColsOf S ((B * g : ℕ) : ℤ) r \ refRowsOf S ((B * g : ℕ) : ℤ) r = T.C₀)
    (a3 : lowRowsOf S ((B * g : ℕ) : ℤ) r \ lowColsOf S ((B * g : ℕ) : ℤ) r = T.I₀)
    (a4 : lowColsOf S ((B * g : ℕ) : ℤ) r \ lowRowsOf S ((B * g : ℕ) : ℤ) r = T.C₀)
    (hobs : ColObs (B := B) d) : ColRespM (B := B) d := by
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
  refine frameRespM_of_exp F false true _ _ _ _ (κ := 1) (by simp [epsH]) hIru hCru hIrv hCrv
    ?_ ?_ (fun h1 h2 => o1 h1 h2 hIru hCru hIrv hCrv) ?_ ?_
  · intro h1 hI hC
    refine end_exp_false (T.rowTop σ) _ (NoCoreAnchor.row rfl) F.hUu _ _ hIru hCru ?_
    intro z hz
    obtain ⟨hzR, hzC⟩ := Finset.mem_inter.mp hz
    by_cases hzs : z = σ
    · left
      rw [rowTop_capCols, d.e2, ← d.h2]
      exact hzs ▸ hσs (hzs ▸ hzC)
    · by_cases hzp : z ∈ (T.rowTop σ).capRows
      · left
        rw [rowTop_capRows] at hzp
        rcases Finset.mem_insert.mp hzp with h | h
        · exact absurd h hzs
        · rw [rowTop_capCols]
          have h' : z ∈ T.I₀ ∪ T.Zref := h
          rcases Finset.mem_union.mp h' with h | h
          · exfalso
            have : z ∈ refRowsOf S ((B * g : ℕ) : ℤ) r \ refColsOf S ((B * g : ℕ) : ℤ) r := by
              rw [a1]; exact h
            exact (Finset.mem_sdiff.mp this).2 hzC
          · exact (Finset.mem_union_right _ h : z ∈ T.C₀ ∪ T.Zref)
      · right; exact hzp
  · intro h2 hI hC
    refine end_exp_true (T.reflectT.colTop (T.c - τ)) _ (fun h => by cases h) F.hUv _ _ hIrv hCrv
      (fun z hz => ?_) (fun h => ?_)
    · obtain ⟨hz1, -⟩ := Finset.mem_inter.mp hz
      have h0 := (lowColsOf_range (ProjSetup.mem_map_refl.mp hz1)).1
      change z ≤ T.c
      omega
    · change T.c - τ ∈ T.ZrefL.map (ProjSetup.refl T.c) at h
      have hτ := hEL (by
        have := ProjSetup.mem_map_refl.mp h
        rwa [show T.c - (T.c - τ) = τ by ring] at this)
      change T.c - τ ∈ (lowColsOf S ((B * g : ℕ) : ℤ) r).map (ProjSetup.refl T.c) ∩
        (lowRowsOf S ((B * g : ℕ) : ℤ) r).map (ProjSetup.refl T.c)
      refine Finset.mem_inter.mpr ⟨ProjSetup.mem_map_refl.mpr ?_, ProjSetup.mem_map_refl.mpr ?_⟩
      · rw [show T.c - (T.c - τ) = τ by ring]; exact (Finset.mem_inter.mp hτ).2
      · rw [show T.c - (T.c - τ) = τ by ring]; exact (Finset.mem_inter.mp hτ).1
  · intro h1 h2
    exact o2 h1 h2 hIru hCru
  · intro h1 h2
    exact o3 h1 h2 hIrv hCrv

end Obs

end SkewRibbonPeriod
