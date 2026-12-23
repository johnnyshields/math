-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Main/FilterMixed/MixedBranchM.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Main/FilterMixed/MixedBranchM.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Main/FilterMixed/MixedBranchM.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Main.FilterWindows.Assemble
import SkewRibbonPeriod.Main.FilterMixed.MixedStatesM

/-!
# The mixed branch of the window filter, present end in the paper's form

Formalizes `shields-2026-skew-ribbon-period.tex`, section "Endpoint poles and outward boundary
defects" (`sec:poles`, `lem:first-response`, `thm:end-filter`) and section "Type and clock
compatibility" (`prop:clocks`: "for mixed/mixed charts the genuine relation is `T_R + T_L = 1`").

`MixedResponseM` is the input `T_R + T_L = 1` of `thm:end-filter` in the mixed states: in state `10`
the upper end is present and sums over the missing cap units with the forcing `capG`, the lower end
is absent and sums over the added return units with `capCut`; state `01` is the mirror.  It replaces
`MixedResponse`, whose frame equations used the `capCut` sum at the present end.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing SkewMarkedFactor Response CapTemplate

/-- The response equation of the frame of state `10`: upper end present, lower end absent. -/
def RowRespM {S : Diagram} {g r A B : ℕ} {σ τ : ℤ} {T : CapTemplate} (d : RowBase S g r A σ τ T) :
    Prop :=
  FrameRespM (Frame2.ofTemplate T d.hA (by rw [d.hc]; exact_mod_cast d.hr0) d.hU d.hL d.hcap d.hcols
        (by rw [d.hσ, d.hc]; exact d.hσc) (by rw [d.hτ]; exact d.hτ0)) true false
      (T.Zref \ (refRowsOf S ((B * g : ℕ) : ℤ) r ∩ refColsOf S ((B * g : ℕ) : ℤ) r))
      ((lowColsOf S ((B * g : ℕ) : ℤ) r).map (ProjSetup.refl T.c) ∩
        (lowRowsOf S ((B * g : ℕ) : ℤ) r).map (ProjSetup.refl T.c))

/-- The response equation of the frame pair of state `01`: upper end absent, lower end present. -/
def ColRespM {S : Diagram} {g r A B : ℕ} {σ τ : ℤ} {T : CapTemplate} (d : ColBase S g r A σ τ T) :
    Prop :=
  FrameRespM (colFrame_of_lists d.hr0 d.hc d.e1 d.e2 d.e3 d.e4 d.h1 d.h2 d.h3 d.h4 d.hσrow d.hσ0
        d.hσc d.hτrow d.hτ0 d.hU d.hL) false true
      (refRowsOf S ((B * g : ℕ) : ℤ) r ∩ refColsOf S ((B * g : ℕ) : ℤ) r)
      (T.reflectT.Zref \ ((lowColsOf S ((B * g : ℕ) : ℤ) r).map (ProjSetup.refl T.c) ∩
        (lowRowsOf S ((B * g : ℕ) : ℤ) r).map (ProjSetup.refl T.c)))

/-- **The response equations in the mixed states** (`thm:end-filter`, input, `T_R + T_L = 1`), with
the present end summed over the missing cap units (`lem:first-response`, `e_R = 1`). -/
def MixedResponseM : Prop :=
  ∀ {n : ℕ} {F H : Diagram} {χ χ' : Chart} (c : Comparison n F H χ χ') {A B g L r : ℕ}
    {σ τ : ℤ}, CapCtx c A B g L r σ τ → χ'.ω.case.IsMixed →
    (χ.ω.case = .d → ∀ T : CapTemplate, ∀ d : RowBase F g r A σ τ T, RowRespM (B := B) d) ∧
    (χ.ω.case = .c → ∀ T : CapTemplate, ∀ d : ColBase F g r A σ τ T, ColRespM (B := B) d)

section Mixed

variable {n : ℕ} {F H : Diagram} {χ χ' : Chart} {c : Comparison n F H χ χ'} {A B g L r : ℕ}
  {σ τ : ℤ}

/-- **The mixed windows of an actual comparison.** -/
theorem mixed_windows_of_templateM (hT : TypeCompat) (hB : MixedBoolean) (hR : MixedResponseM)
    (x : CapCtx c A B g L r σ τ) (hm : χ'.ω.case.IsMixed) :
    RowWindows F ((B * g : ℕ)) r σ τ ∨ ColWindows F ((B * g : ℕ)) r σ τ := by
  have hFc := connected_source x
  have hPF := hasPHeights_source x
  have hAL := hAL_source x
  have hB1 : 1 ≤ B := by have := x.hB2; omega
  have hmχ : χ.ω.case.IsMixed := (hT c x).mp hm
  have hcase : χ.ω.case = .c ∨ χ.ω.case = .d := by
    cases hc : χ.ω.case <;> simp [AttachCase.IsMixed, hc] at hmχ ⊢
  obtain ⟨hbd, hbc⟩ := hB c x hm
  obtain ⟨hrd, hrc⟩ := hR c x hm
  refine mixedStateWindowsM hFc hPF x.hspan x.hr0 x.hrg x.hBA hAL hB1 ?_
  rcases hcase with hc | hd
  · right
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
    have r1 := hrc hc T'.dual dB
    exact ⟨T'.dual, x.hr0, d.hc, e1, e2, e3, e4, l1, l2, l3, l4, l5, l7, l8, l6, l9, l10, l11,
      hbc hc, r1⟩
  · left
    obtain ⟨T, d, -, k2⟩ := actualBase_F c x.hd1 x.hd2 x.hDl x.hCl x.hpA x.hqB x.hBA x.hB2
      x.hcop x.hspan x.hr0 x.hrg x.hσ0 x.hσc x.hτ0 x.hτc x.hpr (Or.inr hd)
    have dB : RowBase F g r A σ τ T :=
      ⟨x.hr0, d.hA, d.hc, d.h1, d.h2, d.h3, d.h4, d.hU, d.hL, d.hcap, d.hcols, d.e1, d.e2, d.e3,
        d.e4, d.hσ, d.hτ, x.hσc, x.hτ0⟩
    have r1 := hrd hd T dB
    exact ⟨T, x.hr0, d.hA, d.hc, d.h1, d.h2, d.h3, d.h4, d.hU, d.hL, d.hcap, d.hcols, d.e1, d.e2,
      d.e3, d.e4, d.hσ, d.hτ, x.hσc, x.hτ0, hbd hd, r1⟩

end Mixed

/-- **`CapWindowFilter` from the clock identity, the Boolean state and the response equations**,
with the mixed response in the paper's form. -/
theorem capWindowFilter_of_clocksM (hT : TypeCompat) (hCI : ClockIdentity) (hB : BooleanQState)
    (hR : OrdResponse) (hMB : MixedBoolean) (hMR : MixedResponseM) : CapWindowFilter := by
  intro n F H χ χ' c A B g L r hd1 hd2 hDl hCl hpA hqB hBA hB2 hcop hspan hr0 hrg σ τ hσ0 hσc hτ0
    hτc hpr
  have x : CapCtx c A B g L r σ τ :=
    ⟨hd1, hd2, hDl, hCl, hpA, hqB, hBA, hB2, hcop, hspan, hr0, hrg, hσ0, hσc, hτ0, hτc, hpr⟩
  have hq : 0 < B * g := Nat.mul_pos (by omega) (by omega)
  by_cases hm : χ'.ω.case.IsMixed
  · rcases mixed_windows_of_templateM hT hMB hMR x hm with h | h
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

/-- **`CapWindowFilter` from the Boolean limit**, with the mixed response in the paper's form. -/
theorem capWindowFilter_of_limitM (hT : TypeCompat) (hL : OrdBooleanLimit) (hR : OrdResponse)
    (hMB : MixedBoolean) (hMR : MixedResponseM) : CapWindowFilter :=
  capWindowFilter_of_clocksM hT (clockIdentity_of_limit hL) (booleanQState_of_limit hL) hR hMB hMR

end SkewRibbonPeriod
