-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Main/FilterMixed/MixedBHall.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Main/FilterMixed/MixedBHall.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Main/FilterMixed/MixedBHall.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Main.FilterMixed.MixedBObs
import SkewRibbonPeriod.Main.FilterMixed.MixedEFinal

/-!
# The exact observer constants of the four states of a mixed pair

Formalizes `shields-2026-skew-ribbon-period.tex`, section "The complete scalar and its second
channel" (`sec:response`, `lem:boolean`, `eq:cap-high`: `D(z) = w_c (1 - T_R - T_L)`) and section
"Type and clock compatibility" (`prop:clocks`: "for mixed/mixed charts the genuine relation is
`T_R + T_L = 1`").

The Hall zero gives `e_R + e_L = 1` (`HallPairData.dich`): exactly one of the two ends is present.
For each of the two shapes of the actual cap lists, `RowBase` (mixed template) and `ColBase`
(column frame below a row frame), and each of the two states, the exact observer constants follow
from the Hall zero and the state alone, with no appeal to a tie between the shape and the state:
`rowObs_state10`, `rowObs_state01`, `colObs_state01`, `colObs_state10`.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing SkewMarkedFactor Response CapTemplate

section Hall

variable {n : ℕ} {F H : Diagram} {χ χ' : Chart} {c : Comparison n F H χ χ'} {A B g L r : ℕ}
  {σ τ : ℤ}

/-- **State `10` of a mixed template.**  The upper active column is a column of the `q`-return that
is not a cap column, and the lower active index is not an added row. -/
theorem rowObs_state10 (x : CapCtx c A B g L r σ τ) (hm : χ'.ω.case.IsMixed) {T : CapTemplate}
    (d : RowBase F g r A σ τ T) (hk : T.kind = .mixed)
    (hτs : τ ∈ lowRowsOf F ((B * g : ℕ) : ℤ) r → τ ∈ Iminus F r) : RowObs (B := B) d := by
  have hFc := connected_source x
  have hPF := hasPHeights_source x
  obtain ⟨hB1, hBL, hast⟩ := ctx_numbers x
  have hW := ctx_hall x hm
  have hZv : ∀ (T : CapTemplate), Finset.map (ProjSetup.refl T.c) (lowColsOf F ((B * g : ℕ) : ℤ) r) ∩
      Finset.map (ProjSetup.refl T.c) (lowRowsOf F ((B * g : ℕ) : ℤ) r) =
      (retLow F B g r).map (ProjSetup.refl T.c) := fun T => by
    rw [← Finset.map_inter, Finset.inter_comm]
  have P := hallPair_row x d
  have h := P.dich hFc hPF x.hspan x.hr0 x.hrg hB1 hBL hast hW
  have hnv : ¬ (T.τ ∈ lowRowsOf F ((B * g : ℕ) : ℤ) r ∧ T.τ ∉ Iminus F r) := by
    rintro ⟨h1, h2⟩
    rw [d.hτ] at h1 h2
    exact h2 (hτs h1)
  have hEu : T.σ ∈ refColsOf F ((B * g : ℕ) : ℤ) r ∧ T.σ ∉ Cplus F r := by
    rcases h with ⟨hu, -⟩ | ⟨-, hv⟩
    · exact hu
    · exact absurd hv hnv
  have hkc : T.kind ≠ .ordinaryColumn := by rw [hk]; decide
  have hact := d.hA.tau_row hkc
  unfold RowObs
  dsimp only
  refine ⟨fun h1 h2 hIru hCru hIrv hCrv => ?_, fun h1 hdeg hIru hCru => ?_,
    fun hdeg h2 hIrv hCrv => ?_⟩
  · exact obsPair_of_hall P hFc hPF x.hspan x.hr0 x.hrg hB1 hBL hast hW T.reflectT rfl _ _ _ _ _
      _ rfl (hZv T) hIru hCru hIrv hCrv
  · refine P.obsOne_upper_zero hFc hPF x.hspan x.hr0 x.hrg hB1 hBL hast hW _ _ _ rfl _ _ ?_
    intro hmem
    have hτ0 : T.τ = 0 := by
      change T.c - T.τ = T.c at hdeg
      omega
    rcases Finset.mem_union.mp hmem with h' | h'
    · have h0 : T.c - T.reflectT.c ∈ T.C₀ := ProjSetup.mem_map_refl.mp h'
      change T.c - T.c ∈ T.C₀ at h0
      rw [sub_self] at h0
      exact hact.1 (by rw [hτ0]; exact Finset.mem_union_left _ h0)
    · have h0 : T.c - T.reflectT.c ∈ retLow F B g r := ProjSetup.mem_map_refl.mp h'
      change T.c - T.c ∈ _ at h0
      rw [sub_self] at h0
      have hτ' : τ = 0 := by rw [← d.hτ]; exact hτ0
      have hI : τ ∈ Iminus F r := hτs (by
        rw [hτ']
        exact (Finset.mem_inter.mp h0).1)
      rw [← d.h3, lowCapRows_mixed hk] at hI
      rcases Finset.mem_union.mp hI with h1 | h1
      · rw [hτ'] at h1
        exact Finset.disjoint_left.mp P.disj_v.1 h1 h0
      · exact hact.1 (by rw [d.hτ]; exact Finset.mem_union_right _ h1)
  · have e2 := (return_eq_core_union ⟨P.a1, P.a2⟩).2
    have hmem : T.σ ∈ T.C₀ ∪ retUp F B g r := by rw [← e2]; exact hEu.1
    have hcc : T.c ∈ T.capRows := d.hcap
    have hcI := top_not_mem_I₀_up d.hA.up hdeg
    have hcU : T.c ∈ retUp F B g r := by
      rw [hdeg] at hmem
      rcases Finset.mem_union.mp hmem with h1 | h1
      · exfalso
        have : T.c ∈ T.I₀ ∪ T.Zref := by
          have h2 : T.capRows = T.refRows := by
            unfold CapTemplate.capRows; rw [hk]
          rwa [h2] at hcc
        rcases Finset.mem_union.mp this with h3 | h3
        · exact Finset.disjoint_left.mp T.core_disjoint h3 h1
        · exact (T.zref_vacant _ h3).2.2.2 h1
      · exact h1
    exact P.obsOne_lower_one hFc hPF x.hspan x.hr0 x.hrg hB1 hBL hast hW T.reflectT rfl _ _ _
      (hZv T) hIrv hCrv hcU hcI

/-- **State `01` of a mixed template.**  The upper active column is not a column of the `q`-return,
and the lower active index is a row of it that is not a cap row. -/
theorem rowObs_state01 (x : CapCtx c A B g L r σ τ) (hm : χ'.ω.case.IsMixed) {T : CapTemplate}
    (d : RowBase F g r A σ τ T) (hk : T.kind = .mixed)
    (hσq : σ ∉ refColsOf F ((B * g : ℕ) : ℤ) r)
    (hτr : τ ∈ lowRowsOf F ((B * g : ℕ) : ℤ) r ∩ lowColsOf F ((B * g : ℕ) : ℤ) r) :
    RowObs01 (B := B) d := by
  have hFc := connected_source x
  have hPF := hasPHeights_source x
  obtain ⟨hB1, hBL, hast⟩ := ctx_numbers x
  have hW := ctx_hall x hm
  have hZv : ∀ (T : CapTemplate), Finset.map (ProjSetup.refl T.c) (lowColsOf F ((B * g : ℕ) : ℤ) r) ∩
      Finset.map (ProjSetup.refl T.c) (lowRowsOf F ((B * g : ℕ) : ℤ) r) =
      (retLow F B g r).map (ProjSetup.refl T.c) := fun T => by
    rw [← Finset.map_inter, Finset.inter_comm]
  have P := hallPair_row x d
  have hkc : T.kind ≠ .ordinaryColumn := by rw [hk]; decide
  have hretU : ∀ z, z ∈ retUp F B g r → z ∈ refColsOf F ((B * g : ℕ) : ℤ) r := fun z hz =>
    (Finset.mem_inter.mp hz).2
  unfold RowObs01
  dsimp only
  refine ⟨fun h1 h2 hIru hCru hIrv hCrv => ?_, fun h1 hdeg hIru hCru => ?_,
    fun hdeg h2 hIrv hCrv => ?_⟩
  · exact obsPair_of_hall P hFc hPF x.hspan x.hr0 x.hrg hB1 hBL hast hW T.reflectT rfl _ _ _ _ _
      _ rfl (hZv T) hIru hCru hIrv hCrv
  · have hτ0 : τ = 0 := by
      have : T.c - T.τ = T.c := hdeg
      rw [← d.hτ]
      omega
    have hnotI : T.reflectT.c ∉ T.reflectT.I₀ := top_not_mem_I₀_up (T.reflectT_activeUp d.hA) hdeg
    refine P.obsOne_upper_one hFc hPF x.hspan x.hr0 x.hrg hB1 hBL hast hW _ _ _ rfl _ _ ?_ hnotI
    change T.c ∈ (retLow F B g r).map (ProjSetup.refl T.c)
    rw [ProjSetup.mem_map_refl, sub_self, ← hτ0]
    exact hτr
  · have hcI := top_not_mem_I₀_up d.hA.up hdeg
    have hnot : T.c ∉ T.I₀ ∪ retUp F B g r := by
      intro hmem
      rcases Finset.mem_union.mp hmem with h1 | h1
      · exact hcI h1
      · exact hσq (by rw [← d.hσ, hdeg]; exact hretU _ h1)
    exact P.obsOne_lower_zero hFc hPF x.hspan x.hr0 x.hrg hB1 hBL hast hW T.reflectT rfl _ _ _
      (hZv T) hIrv hCrv hnot

/-- **State `01` of a column frame.**  The upper active row is not an added column of the
`q`-return, and the lower active index is a row of it that is not a cap row. -/
theorem colObs_state01 (x : CapCtx c A B g L r σ τ) (hm : χ'.ω.case.IsMixed) {T : CapTemplate}
    (d : ColBase F g r A σ τ T)
    (hσs : σ ∈ refColsOf F ((B * g : ℕ) : ℤ) r → σ ∈ Cplus F r) : ColObs (B := B) d := by
  have hFc := connected_source x
  have hPF := hasPHeights_source x
  obtain ⟨hB1, hBL, hast⟩ := ctx_numbers x
  have hW := ctx_hall x hm
  have hZv : ∀ (T : CapTemplate), Finset.map (ProjSetup.refl T.c) (lowColsOf F ((B * g : ℕ) : ℤ) r) ∩
      Finset.map (ProjSetup.refl T.c) (lowRowsOf F ((B * g : ℕ) : ℤ) r) =
      (retLow F B g r).map (ProjSetup.refl T.c) := fun T => by
    rw [← Finset.map_inter, Finset.inter_comm]
  have P := hallPair_col x d
  have h := P.dich hFc hPF x.hspan x.hr0 x.hrg hB1 hBL hast hW
  have hnu' : ¬ (σ ∈ refColsOf F ((B * g : ℕ) : ℤ) r ∧ σ ∉ Cplus F r) := by
    rintro ⟨h1, h2⟩
    exact h2 (hσs h1)
  have hEv : τ ∈ lowRowsOf F ((B * g : ℕ) : ℤ) r ∧ τ ∉ Iminus F r := by
    rcases h with ⟨hu, -⟩ | ⟨-, hv⟩
    · exact absurd hu hnu'
    · exact hv
  have hF := colFrame_of_lists d.hr0 d.hc d.e1 d.e2 d.e3 d.e4 d.h1 d.h2 d.h3 d.h4 d.hσrow d.hσ0
    d.hσc d.hτrow d.hτ0 d.hU d.hL
  unfold ColObs
  dsimp only
  refine ⟨fun h1 h2 hIru hCru hIrv hCrv => ?_, fun h1 hdeg hIru hCru => ?_,
    fun hdeg h2 hIrv hCrv => ?_⟩
  · exact obsPair_of_hall P hFc hPF x.hspan x.hr0 x.hrg hB1 hBL hast hW
      (T.reflectT.colTop (T.c - τ)) (lowTop_reflect T τ) _ _ _ _ _ _ rfl (hZv T) hIru hCru hIrv
      hCrv
  · have hnotI : (T.reflectT.colTop (T.c - τ)).c ∉ (T.reflectT.colTop (T.c - τ)).I₀ :=
      top_not_mem_I₀_up hF.hv hdeg
    have hτ0 : τ = 0 := by
      change T.c - τ = T.c at hdeg
      omega
    have hcap : (T.reflectT.colTop (T.c - τ)).c ∈ (T.reflectT.colTop (T.c - τ)).capRows :=
      hF.hcapv
    have h0I : (0 : ℤ) ∉ T.I₀ := by
      intro h0
      rw [colTop_capRows] at hcap
      change T.c ∈ T.reflectT.I₀ ∪ T.reflectT.Zref at hcap
      rcases Finset.mem_union.mp hcap with h1' | h1'
      · exact hnotI h1'
      · refine (T.reflectT.zref_vacant _ h1').2.2.2 ?_
        change T.c ∈ T.I₀.map (ProjSetup.refl T.c)
        rw [ProjSetup.mem_map_refl]
        simpa using h0
    have e3 := (return_eq_core_union ⟨P.a3, P.a4⟩).1
    have h0L : (0 : ℤ) ∈ retLow F B g r := by
      have : τ ∈ T.I₀ ∪ retLow F B g r := by rw [← e3]; exact hEv.1
      rw [hτ0] at this
      rcases Finset.mem_union.mp this with h1' | h1'
      · exact absurd h1' h0I
      · exact h1'
    refine P.obsOne_upper_one hFc hPF x.hspan x.hr0 x.hrg hB1 hBL hast hW _ _ _ rfl _ _ ?_ hnotI
    change T.c ∈ (retLow F B g r).map (ProjSetup.refl T.c)
    rw [ProjSetup.mem_map_refl]
    simpa using h0L
  · have hcI := top_not_mem_I₀_up hF.hu hdeg
    have hnot : (T.rowTop σ).c ∉ (T.rowTop σ).I₀ ∪ retUp F B g r := by
      intro hmem
      rcases Finset.mem_union.mp hmem with h1' | h1'
      · exact hcI h1'
      · have h2' : T.c ∈ refColsOf F ((B * g : ℕ) : ℤ) r := (Finset.mem_inter.mp h1').2
        have hσc' : σ = T.c := hdeg
        rw [← hσc'] at h2'
        have h3 := hσs h2'
        have h4 := hF.hcolsu σ (by rw [rowTop_capCols, d.e2, ← d.h2]; exact h3)
        change σ < T.c at h4
        omega
    exact P.obsOne_lower_zero hFc hPF x.hspan x.hr0 x.hrg hB1 hBL hast hW
      (T.reflectT.colTop (T.c - τ)) (lowTop_reflect T τ) _ _ _ (hZv T) hIrv hCrv hnot

/-- **State `10` of a column frame.**  The upper active row is a unit of the `q`-return, and the
lower active index is not a row of it. -/
theorem colObs_state10 (x : CapCtx c A B g L r σ τ) (hm : χ'.ω.case.IsMixed) {T : CapTemplate}
    (d : ColBase F g r A σ τ T)
    (hσr : σ ∈ refRowsOf F ((B * g : ℕ) : ℤ) r ∩ refColsOf F ((B * g : ℕ) : ℤ) r)
    (hτq : τ ∉ lowRowsOf F ((B * g : ℕ) : ℤ) r) : ColObs10 (B := B) d := by
  have hFc := connected_source x
  have hPF := hasPHeights_source x
  obtain ⟨hB1, hBL, hast⟩ := ctx_numbers x
  have hW := ctx_hall x hm
  have hZv : ∀ (T : CapTemplate), Finset.map (ProjSetup.refl T.c) (lowColsOf F ((B * g : ℕ) : ℤ) r) ∩
      Finset.map (ProjSetup.refl T.c) (lowRowsOf F ((B * g : ℕ) : ℤ) r) =
      (retLow F B g r).map (ProjSetup.refl T.c) := fun T => by
    rw [← Finset.map_inter, Finset.inter_comm]
  have P := hallPair_col x d
  have hF := colFrame_of_lists d.hr0 d.hc d.e1 d.e2 d.e3 d.e4 d.h1 d.h2 d.h3 d.h4 d.hσrow d.hσ0
    d.hσc d.hτrow d.hτ0 d.hU d.hL
  unfold ColObs10
  dsimp only
  refine ⟨fun h1 h2 hIru hCru hIrv hCrv => ?_, fun h1 hdeg hIru hCru => ?_,
    fun hdeg h2 hIrv hCrv => ?_⟩
  · exact obsPair_of_hall P hFc hPF x.hspan x.hr0 x.hrg hB1 hBL hast hW
      (T.reflectT.colTop (T.c - τ)) (lowTop_reflect T τ) _ _ _ _ _ _ rfl (hZv T) hIru hCru hIrv
      hCrv
  · have hnotI : (T.reflectT.colTop (T.c - τ)).c ∉ (T.reflectT.colTop (T.c - τ)).I₀ :=
      top_not_mem_I₀_up hF.hv hdeg
    have hτ0 : τ = 0 := by
      change T.c - τ = T.c at hdeg
      omega
    refine P.obsOne_upper_zero hFc hPF x.hspan x.hr0 x.hrg hB1 hBL hast hW _ _ _ rfl _ _ ?_
    intro hmem
    rcases Finset.mem_union.mp hmem with h' | h'
    · exact hnotI h'
    · have h0 : (lowTop T τ).c - (lowTop T τ).reflectT.c ∈ retLow F B g r :=
        ProjSetup.mem_map_refl.mp h'
      change T.c - T.c ∈ _ at h0
      rw [sub_self] at h0
      exact hτq (by rw [hτ0]; exact (Finset.mem_inter.mp h0).1)
  · have hcI := top_not_mem_I₀_up hF.hu hdeg
    have hσc : σ = T.c := hdeg
    have hunit : (T.rowTop σ).c ∈ retUp F B g r := by
      change T.c ∈ _
      rw [← hσc]; exact hσr
    exact P.obsOne_lower_one hFc hPF x.hspan x.hr0 x.hrg hB1 hBL hast hW
      (T.reflectT.colTop (T.c - τ)) (lowTop_reflect T τ) _ _ _ (hZv T) hIrv hCrv hunit hcI

end Hall

end SkewRibbonPeriod
