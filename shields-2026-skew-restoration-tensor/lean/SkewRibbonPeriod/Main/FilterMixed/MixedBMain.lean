-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Main/FilterMixed/MixedBMain.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Main/FilterMixed/MixedBMain.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Main/FilterMixed/MixedBMain.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Main.FilterMixed.MixedBHall
import SkewRibbonPeriod.Main.FilterMixed.MixedBWindows

/-!
# The window filter of a mixed comparison without a tie between shape and state

Formalizes `shields-2026-skew-ribbon-period.tex`, section "Type and clock compatibility"
(`prop:clocks`: "for mixed/mixed charts the genuine relation is `T_R + T_L = 1`"), section "The
complete scalar and its second channel" (`sec:response`, `lem:boolean`) and section "Endpoint poles
and outward boundary defects" (`sec:poles`, `thm:end-filter`, `thm:scalar-synchronization`).

The Hall zero of a mixed competing chart gives `e_R + e_L = 1`: exactly one of the states `10`, `01`
holds, whichever of the two shapes (`RowBase`, `ColBase`) the actual cap lists have.
`mixed_windows_of_templateB` proves the row windows in state `10` and the column windows in state
`01` in each shape, and `capWindowFilter_of_typeCompat'` is `CapWindowFilter` from `TypeCompat` and
`OrdResponse` alone.

**Differs from the paper's route.**  Each state is proved from its own present and absent ends, the
present end being a missing-unit sum (`lem:first-response`, `e = 1`); the state of each shape is
read off the Hall dichotomy rather than fixed by the case.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing SkewMarkedFactor Response CapTemplate

section Mixed

variable {n : ℕ} {F H : Diagram} {χ χ' : Chart} {c : Comparison n F H χ χ'} {A B g L r : ℕ}
  {σ τ : ℤ}

/-- **The mixed windows of an actual comparison**, from the Hall zero alone. -/
theorem mixed_windows_of_templateB (hT : TypeCompat)
    (x : CapCtx c A B g L r σ τ) (hm : χ'.ω.case.IsMixed) :
    RowWindows F ((B * g : ℕ)) r σ τ ∨ ColWindows F ((B * g : ℕ)) r σ τ := by
  have hFc := connected_source x
  have hPF := hasPHeights_source x
  have hAL := hAL_source x
  obtain ⟨hB1, hBL, hast⟩ := ctx_numbers x
  have hW := ctx_hall x hm
  have hmχ : χ.ω.case.IsMixed := (hT c x).mp hm
  have hcase : χ.ω.case = .c ∨ χ.ω.case = .d := by
    cases hc : χ.ω.case <;> simp [AttachCase.IsMixed, hc] at hmχ ⊢
  rcases hcase with hc | hd
  · -- case (c): the lists of `F` are those of a column frame below a row frame
    obtain ⟨T', d, -, k2⟩ := actualBase_AT c x.hd1 x.hd2 x.hDl x.hCl x.hpA x.hqB x.hBA x.hB2
      x.hcop x.hspan x.hr0 x.hrg x.hσ0 x.hσc x.hτ0 x.hτc x.hpr (Or.inr hc)
    have hk := k2 hc
    have hspA : span (antitranspose F) = L * g + r := by rw [span_antitranspose]; exact x.hspan
    obtain ⟨n1, n2, n3, n4, n5⟩ := band_numerics hspA x.hr0 x.hrg x.hBA hAL hB1
    obtain ⟨l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11⟩ :=
      hybrid_lists (isConnectedSkew_antitranspose hFc) d hk x.hr0 n5 n1 n2 n3
    rw [antitranspose_antitranspose] at l1 l2 l3 l4 l5 l6 l10 l11
    obtain ⟨e1, e2, e3, e4⟩ := d.dual_ref (isConnectedSkew_antitranspose hFc) hspA x.hr0 x.hrg
      x.hBA hAL hB1
    rw [antitranspose_antitranspose] at e1 e2 e3 e4
    have dB : ColBase F g r A σ τ T'.dual :=
      ⟨x.hr0, d.hc, e1, e2, e3, e4, l1, l2, l3, l4, l5, l7, l8, l6, l9, l10, l11⟩
    obtain ⟨a1, a2, a3, a4⟩ := qReturn_strict hFc hPF x.hspan x.hr0 x.hrg x.hBA hAL hB1 dB.hc
      dB.e1 dB.e2 dB.e3 dB.e4
    have P := hallPair_col x dB
    have h := P.dich hFc hPF x.hspan x.hr0 x.hrg hB1 hBL hast hW
    change ((σ ∈ refColsOf F ((B * g : ℕ) : ℤ) r ∧ σ ∉ Cplus F r) ∧
        ¬ (τ ∈ lowRowsOf F ((B * g : ℕ) : ℤ) r ∧ τ ∉ Iminus F r)) ∨
      (¬ (σ ∈ refColsOf F ((B * g : ℕ) : ℤ) r ∧ σ ∉ Cplus F r) ∧
        (τ ∈ lowRowsOf F ((B * g : ℕ) : ℤ) r ∧ τ ∉ Iminus F r)) at h
    have hτI : τ ∉ Iminus F r := by
      rw [dB.h3]; exact fun h' => (Finset.mem_erase.mp h').1 rfl
    rcases h with ⟨hu, hnv⟩ | ⟨hnu, hv⟩
    · -- state `10`
      left
      have hτq : τ ∉ lowRowsOf F ((B * g : ℕ) : ℤ) r := fun h' => hnv ⟨h', hτI⟩
      have e2' := (return_eq_core_union ⟨a1, a2⟩).2
      have hσr : σ ∈ refRowsOf F ((B * g : ℕ) : ℤ) r ∩ refColsOf F ((B * g : ℕ) : ℤ) r := by
        have hmem : σ ∈ T'.dual.C₀ ∪ retUp F B g r := by rw [← e2']; exact hu.1
        rcases Finset.mem_union.mp hmem with h1 | h1
        · exfalso
          apply hu.2
          rw [dB.h2, ← dB.e2]
          exact Finset.mem_union_left _ h1
        · exact h1
      have resp := colResp10_of_obs dB hσr hτq a1 a2 a3 a4 (colObs_state10 x hm dB hσr hτq)
      exact rowWindows_of_colResp10 hFc hPF x.hspan x.hr0 x.hrg x.hBA hAL hB1 dB hτq resp
    · -- state `01`
      right
      have hσs : σ ∈ refColsOf F ((B * g : ℕ) : ℤ) r → σ ∈ Cplus F r := fun h' => by
        by_contra hn; exact hnu ⟨h', hn⟩
      have e3' := (return_eq_core_union ⟨a3, a4⟩).1
      have hEL : τ ∈ T'.dual.ZrefL →
          τ ∈ lowRowsOf F ((B * g : ℕ) : ℤ) r ∩ lowColsOf F ((B * g : ℕ) : ℤ) r := fun hz => by
        have hmem : τ ∈ T'.dual.I₀ ∪ retLow F B g r := by rw [← e3']; exact hv.1
        rcases Finset.mem_union.mp hmem with h1 | h1
        · exact absurd h1 (T'.dual.zrefL_vacant _ hz).2.2.1
        · exact h1
      have resp := colRespM_of_obs dB hEL hσs a1 a2 a3 a4 (colObs_state01 x hm dB hσs)
      exact colWindows_of_frameM hFc hPF x.hspan x.hr0 x.hrg x.hBA hAL hB1 dB.hc dB.e1 dB.e2
        dB.e3 dB.e4
        (colFrame_of_lists dB.hr0 dB.hc dB.e1 dB.e2 dB.e3 dB.e4 dB.h1 dB.h2 dB.h3 dB.h4 dB.hσrow
          dB.hσ0 dB.hσc dB.hτrow dB.hτ0 dB.hU dB.hL) dB.h2 dB.h4 hσs resp
  · -- case (d): the template is mixed on `F`
    obtain ⟨T, d, -, k2⟩ := actualBase_F c x.hd1 x.hd2 x.hDl x.hCl x.hpA x.hqB x.hBA x.hB2
      x.hcop x.hspan x.hr0 x.hrg x.hσ0 x.hσc x.hτ0 x.hτc x.hpr (Or.inr hd)
    have hk := k2 hd
    have dB : RowBase F g r A σ τ T :=
      ⟨x.hr0, d.hA, d.hc, d.h1, d.h2, d.h3, d.h4, d.hU, d.hL, d.hcap, d.hcols, d.e1, d.e2, d.e3,
        d.e4, d.hσ, d.hτ, x.hσc, x.hτ0⟩
    obtain ⟨a1, a2, a3, a4⟩ := qReturn_strict hFc hPF x.hspan x.hr0 x.hrg x.hBA hAL hB1 dB.hc
      dB.e1 dB.e2 dB.e3 dB.e4
    have P := hallPair_row x dB
    have h := P.dich hFc hPF x.hspan x.hr0 x.hrg hB1 hBL hast hW
    rw [dB.hσ, dB.hτ] at h
    have hkr : T.kind ≠ .ordinaryRow := by rw [hk]; decide
    have hσI : σ ∉ Cplus F r := by
      rw [← dB.h2, capCols_of_ne hkr, Finset.mem_erase, dB.hσ]; exact fun h' => h'.1 rfl
    rcases h with ⟨hu, hnv⟩ | ⟨hnu, hv⟩
    · -- state `10`
      have hτs : τ ∈ lowRowsOf F ((B * g : ℕ) : ℤ) r → τ ∈ Iminus F r := fun h' => by
        by_contra hn; exact hnv ⟨h', hn⟩
      have hE : T.σ ∈ T.Zref → T.σ ∈ refRowsOf F ((B * g : ℕ) : ℤ) r ∩
          refColsOf F ((B * g : ℕ) : ℤ) r := fun hz => by
        have e2' := (return_eq_core_union ⟨a1, a2⟩).2
        have hmem : T.σ ∈ T.C₀ ∪ retUp F B g r := by rw [← e2', dB.hσ]; exact hu.1
        rcases Finset.mem_union.mp hmem with h1 | h1
        · exact absurd h1 (T.zref_vacant _ hz).2.2.2
        · exact h1
      have resp := rowRespM_of_obs dB hk hτs a1 a2 a3 a4 hE (rowObs_state10 x hm dB hk hτs)
      exact mixedStateWindowsM hFc hPF x.hspan x.hr0 x.hrg x.hBA hAL hB1
        (Or.inl ⟨T, x.hr0, d.hA, d.hc, d.h1, d.h2, d.h3, d.h4, d.hU, d.hL, d.hcap, d.hcols, d.e1,
          d.e2, d.e3, d.e4, d.hσ, d.hτ, x.hσc, x.hτ0, hτs, resp⟩)
    · -- state `01`
      right
      have hσq : σ ∉ refColsOf F ((B * g : ℕ) : ℤ) r := fun h' => hnu ⟨h', hσI⟩
      have hτI : τ ∉ Iminus F r := hv.2
      have hτr : τ ∈ lowRowsOf F ((B * g : ℕ) : ℤ) r ∩ lowColsOf F ((B * g : ℕ) : ℤ) r := by
        have e3' := (return_eq_core_union ⟨a3, a4⟩).1
        have hmem : τ ∈ T.I₀ ∪ retLow F B g r := by rw [← e3']; exact hv.1
        rcases Finset.mem_union.mp hmem with h1 | h1
        · exfalso
          apply hτI
          rw [← dB.h3, lowCapRows_mixed hk]
          exact Finset.mem_union_left _ h1
        · exact h1
      have resp := rowResp01_of_obs dB hk hσq hτr a1 a2 a3 a4 (rowObs_state01 x hm dB hk hσq hτr)
      exact colWindows_of_rowResp01 hFc hPF x.hspan x.hr0 x.hrg x.hBA hAL hB1 dB hk hσq resp

end Mixed

/-- **`CapWindowFilter` from type compatibility and the ordinary response alone.**  The Hall zero of
a mixed competing chart gives `e_R + e_L = 1`, which fixes the state of each shape of the cap
lists; no tie between the case of the chart and the Boolean state is assumed. -/
theorem capWindowFilter_of_typeCompat' (hT : TypeCompat) (hR : OrdResponse) : CapWindowFilter := by
  intro n F H χ χ' c A B g L r hd1 hd2 hDl hCl hpA hqB hBA hB2 hcop hspan hr0 hrg σ τ hσ0 hσc hτ0
    hτc hpr
  have x : CapCtx c A B g L r σ τ :=
    ⟨hd1, hd2, hDl, hCl, hpA, hqB, hBA, hB2, hcop, hspan, hr0, hrg, hσ0, hσc, hτ0, hτc, hpr⟩
  have hq : 0 < B * g := Nat.mul_pos (by omega) (by omega)
  have hCI : ClockIdentity := clockIdentity_of_typeCompat hT
  have hB : BooleanQState := booleanQState_of_typeCompat hT
  by_cases hm : χ'.ω.case.IsMixed
  · rcases mixed_windows_of_templateB hT x hm with h | h
    · exact Or.inl ⟨hm, h⟩
    · exact Or.inr (Or.inl ⟨hm, h⟩)
  · have hordχ : ¬ χ.ω.case.IsMixed := fun h => hm ((hT c x).mpr h)
    obtain ⟨lam, hz, -⟩ := ordinary_zero_of_line c hm hCl
    rw [hqB] at hz
    rcases hCI c x hm lam hz with h | h
    · have hz2 : ClockZero F B g L σ τ := by
        unfold ClockZero
        rw [← h]
        exact hz
      exact Or.inr (Or.inr (Or.inl ⟨hz2, ordWindows_of_clock hB hR x hm hordχ F (Or.inl rfl) hz2⟩))
    · have hFc := connected_of_isChartOf c.minF.1 c.minF.2.1
      have hz' : clockDer (B * g) (-capClock B g L σ τ) (cellProfile F).2.schur = 0 := by
        rw [← h]
        exact hz
      have hza := clockZero_anti_of_neg (L := L) (σ := σ) (τ := τ) hq hFc hz'
      exact Or.inr (Or.inr (Or.inr ⟨hza, ordWindows_of_clock hB hR x hm hordχ _ (Or.inr rfl) hza⟩))

end SkewRibbonPeriod
