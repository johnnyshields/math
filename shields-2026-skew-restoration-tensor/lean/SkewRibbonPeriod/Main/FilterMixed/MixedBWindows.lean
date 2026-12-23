-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Main/FilterMixed/MixedBWindows.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Main/FilterMixed/MixedBWindows.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Main/FilterMixed/MixedBWindows.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Main.FilterMixed.MixedBObs

/-!
# The windows of the crossed mixed states

Formalizes `shields-2026-skew-ribbon-period.tex`, section "Endpoint poles and outward boundary
defects" (`sec:poles`, `lem:first-response`, `thm:end-filter`) and the cap table following
`tab:cap-signs`.

`colWindows_of_rowResp01`: the frame of a mixed template in state `01`.  The lower end is present, so
its filter on the missing cap units puts every missing lower cap column at or above `τ`; the upper
end is absent and not a column of the `q`-return, so its filter puts every added upper column below
`σ`.  `rowWindows_of_colResp10` is the mirror: the frame pair of `ColBase` in state `10`.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing Response CapTemplate

/-- **The state-`01` windows of a mixed template.** -/
theorem colWindows_of_rowResp01 {S : Diagram} (hS : IsConnectedSkew S) {g r L A B : ℕ}
    (hP : HasPHeights S g r) (hspan : span S = L * g + r) (hr0 : 0 < r) (hrg : r < g)
    (hBA : B < A) (hAL : 2 * A ≤ L) (hB : 1 ≤ B) {σ τ : ℤ} {T : CapTemplate}
    (d : RowBase S g r A σ τ T) (hk : T.kind = .mixed)
    (hσq : σ ∉ refColsOf S ((B * g : ℕ) : ℤ) r) (hresp : RowResp01 (B := B) d) :
    ColWindows S (B * g) r σ τ := by
  obtain ⟨a1, a2, a3, a4⟩ := qReturn_strict hS hP hspan hr0 hrg hBA hAL hB d.hc d.e1 d.e2 d.e3 d.e4
  obtain ⟨b3, b4⟩ := reflect_strict (T := T) a3 a4
  obtain ⟨hIru, hCru⟩ := inter_disjoint_strict (X := refRowsOf S ((B * g : ℕ) : ℤ) r)
    (Y := refColsOf S ((B * g : ℕ) : ℤ) r) ⟨a1, a2⟩
  have e2 := (return_eq_core_union ⟨a1, a2⟩).2
  obtain ⟨hIrv, hCrv⟩ := inter_disjoint_strict
    (X := (lowColsOf S ((B * g : ℕ) : ℤ) r).map (ProjSetup.refl T.c))
    (Y := (lowRowsOf S ((B * g : ℕ) : ℤ) r).map (ProjSetup.refl T.c)) ⟨b3, b4⟩
  have hr1 : ∀ x ∈ refRowsOf S ((B * g : ℕ) : ℤ) r, 0 ≤ x ∧ x ≤ T.c := fun x hx => by
    rw [d.hc]; exact refRowsOf_range hx
  have hr2 : ∀ x ∈ lowColsOf S ((B * g : ℕ) : ℤ) r, 0 ≤ x ∧ x ≤ T.c := fun x hx => by
    rw [d.hc]; exact lowColsOf_range hx
  have hIv : Disjoint T.reflectT.I₀ (T.reflectT.Zref \
      ((lowColsOf S ((B * g : ℕ) : ℤ) r).map (ProjSetup.refl T.c) ∩
        (lowRowsOf S ((B * g : ℕ) : ℤ) r).map (ProjSetup.refl T.c))) := zrefDiff_disjoint_I _ _
  have hCv : Disjoint T.reflectT.C₀ (T.reflectT.Zref \
      ((lowColsOf S ((B * g : ℕ) : ℤ) r).map (ProjSetup.refl T.c) ∩
        (lowRowsOf S ((B * g : ℕ) : ℤ) r).map (ProjSetup.refl T.c))) := zrefDiff_disjoint_C _ _
  obtain ⟨hou, hmv⟩ := Frame2.filterM
    (Frame2.ofTemplate T d.hA (by rw [d.hc]; exact_mod_cast d.hr0) d.hU d.hL d.hcap d.hcols
      (by rw [d.hσ, d.hc]; exact d.hσc) (by rw [d.hτ]; exact d.hτ0)) hIru hCru hIv hCv
    (fun z hz => (hr1 z (Finset.mem_inter.mp hz).1).2)
    (fun z hz => (T.reflectT.zref_vacant z (Finset.mem_sdiff.mp hz).1).2.1) hresp
  have hkc : T.kind ≠ .ordinaryColumn := by rw [hk]; decide
  have hkr : T.kind ≠ .ordinaryRow := by rw [hk]; decide
  constructor
  · intro v hv hvn
    have key := missing_claim_of_filter T.reflectT
      (R := (lowColsOf S ((B * g : ℕ) : ℤ) r).map (ProjSetup.refl T.c))
      (C := (lowRowsOf S ((B * g : ℕ) : ℤ) r).map (ProjSetup.refl T.c)) b3 hmv
      (T.c - v) (by
        rw [reflectT_capRows, ProjSetup.mem_map_refl, show T.c - (T.c - v) = v by ring, d.h4]
        exact hv)
      (by
        rw [ProjSetup.mem_map_refl, show T.c - (T.c - v) = v by ring]
        exact hvn)
    change T.c - v ≤ T.c - T.τ at key
    rw [d.hτ] at key
    omega
  · intro v hv hvn
    obtain ⟨b, hb, hf⟩ := hou
    have hvm : v ∈ T.C₀ ∪ (refRowsOf S ((B * g : ℕ) : ℤ) r ∩ refColsOf S ((B * g : ℕ) : ℤ) r) := by
      exact (Finset.ext_iff.mp e2 v).mp hv
    have hvσ : v ≠ σ := fun h => hσq (h ▸ hv)
    rcases Finset.mem_union.mp hvm with h | h
    · exfalso
      apply hvn
      rw [← d.h2, capCols_of_ne hkr, Finset.mem_erase, d.hσ]
      refine ⟨hvσ, ?_⟩
      have : v ∈ T.C₀ ∪ T.Zref := Finset.mem_union_left _ h
      exact this
    · rcases hf v h with ⟨-, h'⟩ | h'
      · exact absurd (d.h2 ▸ h') hvn
      · have : v ≤ σ := by
          have := le_trans h' hb
          rwa [d.hσ] at this
        omega

/-- **The state-`10` windows of the frame pair of `ColBase`.** -/
theorem rowWindows_of_colResp10 {S : Diagram} (hS : IsConnectedSkew S) {g r L A B : ℕ}
    (hP : HasPHeights S g r) (hspan : span S = L * g + r) (hr0 : 0 < r) (hrg : r < g)
    (hBA : B < A) (hAL : 2 * A ≤ L) (hB : 1 ≤ B) {σ τ : ℤ} {T : CapTemplate}
    (d : ColBase S g r A σ τ T)
    (hτq : τ ∉ lowRowsOf S ((B * g : ℕ) : ℤ) r) (hresp : ColResp10 (B := B) d) :
    RowWindows S (B * g) r σ τ := by
  obtain ⟨a1, a2, a3, a4⟩ := qReturn_strict hS hP hspan hr0 hrg hBA hAL hB d.hc d.e1 d.e2 d.e3 d.e4
  obtain ⟨b3, b4⟩ := reflect_strict (T := T) a3 a4
  have e3 := (return_eq_core_union ⟨a3, a4⟩).1
  obtain ⟨hIru, hCru⟩ := inter_disjoint_strict (X := refRowsOf S ((B * g : ℕ) : ℤ) r)
    (Y := refColsOf S ((B * g : ℕ) : ℤ) r) ⟨a1, a2⟩
  obtain ⟨hIrv, hCrv⟩ := inter_disjoint_strict
    (X := (lowColsOf S ((B * g : ℕ) : ℤ) r).map (ProjSetup.refl T.c))
    (Y := (lowRowsOf S ((B * g : ℕ) : ℤ) r).map (ProjSetup.refl T.c)) ⟨b3, b4⟩
  have hIu : Disjoint (T.rowTop σ).I₀ ((T.rowTop σ).Zref \
      (refRowsOf S ((B * g : ℕ) : ℤ) r ∩ refColsOf S ((B * g : ℕ) : ℤ) r)) :=
    zrefDiff_disjoint_I _ _
  have hCu : Disjoint (T.rowTop σ).C₀ ((T.rowTop σ).Zref \
      (refRowsOf S ((B * g : ℕ) : ℤ) r ∩ refColsOf S ((B * g : ℕ) : ℤ) r)) :=
    zrefDiff_disjoint_C _ _
  obtain ⟨hmu, hov⟩ := Frame2.filterM
    (colFrame_of_lists d.hr0 d.hc d.e1 d.e2 d.e3 d.e4 d.h1 d.h2 d.h3 d.h4 d.hσrow d.hσ0 d.hσc
      d.hτrow d.hτ0 d.hU d.hL) hIu hCu hIrv hCrv
    (fun z hz => ((T.rowTop σ).zref_vacant z (Finset.mem_sdiff.mp hz).1).2.1)
    (fun z hz => by
      obtain ⟨hz1, -⟩ := Finset.mem_inter.mp hz
      have h0 := (lowColsOf_range (ProjSetup.mem_map_refl.mp hz1)).1
      change z ≤ T.c
      omega) hresp
  constructor
  · intro v hv hvn
    obtain ⟨b, hb, hf⟩ := hov
    have hvτ : v ≠ τ := fun h => hτq (h ▸ hv)
    have hvm : v ∈ T.I₀ ∪ (lowRowsOf S ((B * g : ℕ) : ℤ) r ∩ lowColsOf S ((B * g : ℕ) : ℤ) r) := by
      exact (Finset.ext_iff.mp e3 v).mp hv
    have hlow : v ∈ lowRowsOf S ((B * g : ℕ) : ℤ) r ∩ lowColsOf S ((B * g : ℕ) : ℤ) r := by
      rcases Finset.mem_union.mp hvm with h | h
      · exfalso
        apply hvn
        rw [d.h3, Finset.mem_erase]
        refine ⟨hvτ, ?_⟩
        rw [← d.e3]
        exact Finset.mem_union_left _ h
      · exact h
    have hz : T.c - v ∈ (lowColsOf S ((B * g : ℕ) : ℤ) r).map (ProjSetup.refl T.c) ∩
        (lowRowsOf S ((B * g : ℕ) : ℤ) r).map (ProjSetup.refl T.c) := by
      refine Finset.mem_inter.mpr ⟨ProjSetup.mem_map_refl.mpr ?_, ProjSetup.mem_map_refl.mpr ?_⟩
      · rw [show T.c - (T.c - v) = v by ring]; exact (Finset.mem_inter.mp hlow).2
      · rw [show T.c - (T.c - v) = v by ring]; exact (Finset.mem_inter.mp hlow).1
    rcases hf _ hz with ⟨-, h'⟩ | h'
    · exfalso
      apply hvn
      change T.c - v ∈ (T.reflectT.colTop (T.c - τ)).capCols at h'
      rw [colTop_capCols, Finset.mem_erase, mem_reflectT_refCols,
        show T.c - (T.c - v) = v by ring] at h'
      rw [d.h3, Finset.mem_erase]
      exact ⟨hvτ, by rw [← d.e3]; exact h'.2⟩
    · have : T.c - v ≤ T.c - τ := le_trans h' hb
      omega
  · intro v hv hvn
    have key := missing_claim_of_filter (T.rowTop σ) (R := refRowsOf S ((B * g : ℕ) : ℤ) r)
      (C := refColsOf S ((B * g : ℕ) : ℤ) r) a1 hmu v (by
        rw [rowTop_capRows, d.e1, ← d.h1]; exact hv) hvn
    exact key

end SkewRibbonPeriod
