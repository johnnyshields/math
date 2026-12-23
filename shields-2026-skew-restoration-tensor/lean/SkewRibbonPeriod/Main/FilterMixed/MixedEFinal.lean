-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Main/FilterMixed/MixedEFinal.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Main/FilterMixed/MixedEFinal.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Main/FilterMixed/MixedEFinal.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Main.FilterMixed.MixedEObs
import SkewRibbonPeriod.Main.FilterMixed.MixedResponseK

/-!
# `MixedQuotients` from the Hall zero and the Boolean state

Formalizes `shields-2026-skew-ribbon-period.tex`, section "The complete scalar and its second
channel" (`sec:response`, `lem:boolean`, `eq:cap-high`) and section "Type and clock compatibility"
(`prop:clocks`: "for mixed/mixed charts the genuine relation is `T_R + T_L = 1`").

`mixedQuotients_of_boolean`: the exact observer constants of states `10` and `01` (`RowObs`,
`ColObs`), the Hall identity `[z⁰] T_R + [z⁰] T_L = 1` and, with one end degenerate, the exact
value of the other, from the Hall zero of the mixed competing chart and the Boolean state
`MixedBoolean` of the absent end.  `mixedResponseK` is then `MixedResponseK` from `MixedBoolean`
alone.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing SkewMarkedFactor Response CapTemplate

theorem lowCapRows_mixed {T : CapTemplate} (hk : T.kind = .mixed) : T.lowCapRows = T.lowRefRows := by
  unfold CapTemplate.lowCapRows
  rw [hk]

/-- **The exact observer quotients of the mixed states** from the Hall zero and the Boolean state
of the absent end. -/
theorem mixedQuotients_of_boolean (hMB : MixedBoolean) : MixedQuotients := by
  intro n F H χ χ' c A B g L r σ τ x hm
  have hFc := connected_source x
  have hPF := hasPHeights_source x
  obtain ⟨hB1, hBL, hast⟩ := ctx_numbers x
  have hW := ctx_hall x hm
  obtain ⟨hbd, hbc⟩ := hMB c x hm
  have hZv : ∀ (T : CapTemplate), Finset.map (ProjSetup.refl T.c) (lowColsOf F ((B * g : ℕ) : ℤ) r) ∩
      Finset.map (ProjSetup.refl T.c) (lowRowsOf F ((B * g : ℕ) : ℤ) r) =
      (retLow F B g r).map (ProjSetup.refl T.c) := fun T => by
    rw [← Finset.map_inter, Finset.inter_comm]
  refine ⟨fun hd T d hk => ?_, fun hc T d => ?_⟩
  · have P := hallPair_row x d
    have h := P.dich hFc hPF x.hspan x.hr0 x.hrg hB1 hBL hast hW
    have hnv : ¬ (T.τ ∈ lowRowsOf F ((B * g : ℕ) : ℤ) r ∧ T.τ ∉ Iminus F r) := by
      rintro ⟨h1, h2⟩
      rw [d.hτ] at h1 h2
      exact h2 (hbd hd h1)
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
        have hI : τ ∈ Iminus F r := hbd hd (by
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
  · have P := hallPair_col x d
    have h := P.dich hFc hPF x.hspan x.hr0 x.hrg hB1 hBL hast hW
    have hnu' : ¬ (σ ∈ refColsOf F ((B * g : ℕ) : ℤ) r ∧ σ ∉ Cplus F r) := by
      rintro ⟨h1, h2⟩
      exact h2 (hbc hc h1)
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
          have h3 := hbc hc h2'
          have h4 := hF.hcolsu σ (by rw [rowTop_capCols, d.e2, ← d.h2]; exact h3)
          change σ < T.c at h4
          omega
      exact P.obsOne_lower_zero hFc hPF x.hspan x.hr0 x.hrg hB1 hBL hast hW
        (T.reflectT.colTop (T.c - τ)) (lowTop_reflect T τ) _ _ _ (hZv T) hIrv hCrv hnot

/-- **`MixedResponseK` from the Boolean state alone.** -/
theorem mixedResponseK_of_boolean (hMB : MixedBoolean) : MixedResponseK :=
  mixedResponseK_of_obs (mixedBooleanE_of_boolean hMB) (mixedQuotients_of_boolean hMB)

/-- **`CapWindowFilter` from type compatibility, the ordinary response and the Boolean state of
the mixed states.**  The clock identity, the ordinary Boolean state, the value `e = 1` of the
present end and the exact observer quotients of the mixed states follow from the Hall zero. -/
theorem capWindowFilter_of_typeCompat (hT : TypeCompat) (hR : OrdResponse)
    (hMB : MixedBoolean) : CapWindowFilter :=
  capWindowFilter_of_clocksK hT (clockIdentity_of_typeCompat hT) (booleanQState_of_typeCompat hT)
    hR hMB (mixedBooleanE_of_boolean hMB) (mixedQuotients_of_boolean hMB)

end SkewRibbonPeriod
