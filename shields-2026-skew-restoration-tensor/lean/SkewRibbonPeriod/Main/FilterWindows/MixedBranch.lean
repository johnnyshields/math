-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Main/FilterWindows/MixedBranch.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Main/FilterWindows/MixedBranch.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Main/FilterWindows/MixedBranch.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Main.FilterWindows.OrdinaryBranch
import SkewRibbonPeriod.Main.FilterWindows.Hybrid

/-!
# The mixed branch of the window filter

Formalizes `shields-2026-skew-ribbon-period.tex`, section "Endpoint poles and outward boundary
defects" (`sec:poles`, `tab:cap-signs` and the mixed-state paragraph after it) and section "Type
and clock compatibility" (`prop:clocks`: "for mixed/mixed charts the genuine relation is
`T_R + T_L = 1`").

A mixed competing chart pairs with a mixed larger chart (`TypeCompat`).  In case (d) the actual
template of the larger chart is mixed on `F` and the state is `10`: `RowStateData`.  In case (c) the
template is mixed on `AT F`, the lists of `F` are its antitranspose, a row frame above and a column
frame below, and the state is `01`: `ColStateData`, on the complement dual of the template
(`hybrid_lists`).  `RowBase` and `ColBase` are the data of the two states before the Boolean value
and the response equations; `MixedBoolean` and `MixedResponse` supply those, and
`mixed_windows_of_template` hands the result to `mixedStateWindows`.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing SkewMarkedFactor Response CapTemplate

/-- The data of state `10` before the Boolean value and the response equations. -/
structure RowBase (S : Diagram) (g r A : ℕ) (σ τ : ℤ) (T : CapTemplate) : Prop where
  hr0 : 0 < r
  hA : T.Active
  hc : T.c = r
  h1 : T.capRows = Ucap S r
  h2 : T.capCols = Cplus S r
  h3 : T.lowCapRows = Iminus S r
  h4 : T.lowCapCols = Vcap S r
  hU : ∀ u, 0 ≤ u → u < T.c → 1 ≤ T.upperHeight u
  hL : ∀ u, 0 ≤ u → u < T.c → 1 ≤ T.lowerHeight u
  hcap : T.c ∈ T.capRows
  hcols : ∀ y ∈ T.capCols, y < T.c
  e1 : T.refRows = refRowsOf S ((A * g : ℕ) : ℤ) r
  e2 : T.refCols = refColsOf S ((A * g : ℕ) : ℤ) r
  e3 : T.lowRefRows = lowRowsOf S ((A * g : ℕ) : ℤ) r
  e4 : T.lowRefCols = lowColsOf S ((A * g : ℕ) : ℤ) r
  hσ : T.σ = σ
  hτ : T.τ = τ
  hσc : σ ≤ r
  hτ0 : 0 ≤ τ

/-- The response equations of the frame and of its complement dual in state `10`. -/
def RowResp {S : Diagram} {g r A B : ℕ} {σ τ : ℤ} {T : CapTemplate} (d : RowBase S g r A σ τ T) :
    Prop :=
  FrameResp (Frame2.ofTemplate T d.hA (by rw [d.hc]; exact_mod_cast d.hr0) d.hU d.hL d.hcap d.hcols
        (by rw [d.hσ, d.hc]; exact d.hσc) (by rw [d.hτ]; exact d.hτ0))
      (refRowsOf S ((B * g : ℕ) : ℤ) r ∩ refColsOf S ((B * g : ℕ) : ℤ) r)
      ((lowColsOf S ((B * g : ℕ) : ℤ) r).map (ProjSetup.refl T.c) ∩
        (lowRowsOf S ((B * g : ℕ) : ℤ) r).map (ProjSetup.refl T.c)) ∧
  FrameResp (Frame2.ofTemplate T d.hA (by rw [d.hc]; exact_mod_cast d.hr0) d.hU d.hL d.hcap d.hcols
        (by rw [d.hσ, d.hc]; exact d.hσc) (by rw [d.hτ]; exact d.hτ0)).dual
      (dualUnits T.c (refRowsOf S ((B * g : ℕ) : ℤ) r) (refColsOf S ((B * g : ℕ) : ℤ) r))
      (dualUnits T.reflectT.c
        ((lowColsOf S ((B * g : ℕ) : ℤ) r).map (ProjSetup.refl T.c))
        ((lowRowsOf S ((B * g : ℕ) : ℤ) r).map (ProjSetup.refl T.c)))

/-- The data of state `01` before the Boolean value and the response equations. -/
structure ColBase (S : Diagram) (g r A : ℕ) (σ τ : ℤ) (T : CapTemplate) : Prop where
  hr0 : 0 < r
  hc : T.c = r
  e1 : T.refRows = refRowsOf S ((A * g : ℕ) : ℤ) r
  e2 : T.refCols = refColsOf S ((A * g : ℕ) : ℤ) r
  e3 : T.lowRefRows = lowRowsOf S ((A * g : ℕ) : ℤ) r
  e4 : T.lowRefCols = lowColsOf S ((A * g : ℕ) : ℤ) r
  h1 : Ucap S r = insert σ (refRowsOf S ((A * g : ℕ) : ℤ) r)
  h2 : Cplus S r = refColsOf S ((A * g : ℕ) : ℤ) r
  h3 : Iminus S r = (lowRowsOf S ((A * g : ℕ) : ℤ) r).erase τ
  h4 : Vcap S r = lowColsOf S ((A * g : ℕ) : ℤ) r
  hσrow : σ ∉ refRowsOf S ((A * g : ℕ) : ℤ) r
  hσ0 : 0 ≤ σ
  hσc : σ ≤ r
  hτrow : τ ∈ lowRowsOf S ((A * g : ℕ) : ℤ) r
  hτ0 : 0 ≤ τ
  hU : ∀ u : ℤ, 0 ≤ u → u < r →
    1 ≤ (((Ucap S r).filter fun i => u < i).card : ℤ) - ((Cplus S r).filter fun j => u < j).card
  hL : ∀ u : ℤ, 0 ≤ u → u < r →
    1 ≤ (((Vcap S r).filter fun j => j ≤ u).card : ℤ) - ((Iminus S r).filter fun i => i ≤ u).card

/-- The response equations of the frame pair and of its complement dual in state `01`. -/
def ColResp {S : Diagram} {g r A B : ℕ} {σ τ : ℤ} {T : CapTemplate} (d : ColBase S g r A σ τ T) :
    Prop :=
  FrameResp (colFrame_of_lists d.hr0 d.hc d.e1 d.e2 d.e3 d.e4 d.h1 d.h2 d.h3 d.h4 d.hσrow d.hσ0
        d.hσc d.hτrow d.hτ0 d.hU d.hL)
      (refRowsOf S ((B * g : ℕ) : ℤ) r ∩ refColsOf S ((B * g : ℕ) : ℤ) r)
      ((lowColsOf S ((B * g : ℕ) : ℤ) r).map (ProjSetup.refl T.c) ∩
        (lowRowsOf S ((B * g : ℕ) : ℤ) r).map (ProjSetup.refl T.c)) ∧
  FrameResp (colFrame_of_lists d.hr0 d.hc d.e1 d.e2 d.e3 d.e4 d.h1 d.h2 d.h3 d.h4 d.hσrow d.hσ0
        d.hσc d.hτrow d.hτ0 d.hU d.hL).dual
      (dualUnits T.c (refRowsOf S ((B * g : ℕ) : ℤ) r) (refColsOf S ((B * g : ℕ) : ℤ) r))
      (dualUnits T.reflectT.c
        ((lowColsOf S ((B * g : ℕ) : ℤ) r).map (ProjSetup.refl T.c))
        ((lowRowsOf S ((B * g : ℕ) : ℤ) r).map (ProjSetup.refl T.c)))

/-- **The Boolean value in the mixed states** (`lem:boolean`, `e_R + e_L = 1`): in case (d) the
state is `10` and `τ` is not an added lower row of the `q`-returns; in case (c) the state is `01`
and `σ` is not an added upper column. -/
def MixedBoolean : Prop :=
  ∀ {n : ℕ} {F H : Diagram} {χ χ' : Chart} (c : Comparison n F H χ χ') {A B g L r : ℕ}
    {σ τ : ℤ}, CapCtx c A B g L r σ τ → χ'.ω.case.IsMixed →
    (χ.ω.case = .d → τ ∈ lowRowsOf F ((B * g : ℕ) : ℤ) r → τ ∈ Iminus F r) ∧
    (χ.ω.case = .c → σ ∈ refColsOf F ((B * g : ℕ) : ℤ) r → σ ∈ Cplus F r)

/-- **The response equations in the mixed states** (`thm:end-filter`, input, `T_R + T_L = 1`),
on the frame of the actual template and on its complement dual. -/
def MixedResponse : Prop :=
  ∀ {n : ℕ} {F H : Diagram} {χ χ' : Chart} (c : Comparison n F H χ χ') {A B g L r : ℕ}
    {σ τ : ℤ}, CapCtx c A B g L r σ τ → χ'.ω.case.IsMixed →
    (χ.ω.case = .d → ∀ T : CapTemplate, ∀ d : RowBase F g r A σ τ T, RowResp (B := B) d) ∧
    (χ.ω.case = .c → ∀ T : CapTemplate, ∀ d : ColBase F g r A σ τ T, ColResp (B := B) d)

section Mixed

variable {n : ℕ} {F H : Diagram} {χ χ' : Chart} {c : Comparison n F H χ χ'} {A B g L r : ℕ}
  {σ τ : ℤ}

/-- **The mixed windows of an actual comparison.** -/
theorem mixed_windows_of_template (hT : TypeCompat) (hB : MixedBoolean) (hR : MixedResponse)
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
  refine mixedStateWindows hFc hPF x.hspan x.hr0 x.hrg x.hBA hAL hB1 ?_
  rcases hcase with hc | hd
  · -- case (c): the template is mixed on `AT F`, the state is `01`
    right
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
    obtain ⟨r1, r2⟩ := hrc hc T'.dual dB
    exact ⟨T'.dual, x.hr0, d.hc, e1, e2, e3, e4, l1, l2, l3, l4, l5, l7, l8, l6, l9, l10, l11,
      hbc hc, r1, r2⟩
  · -- case (d): the template is mixed on `F`, the state is `10`
    left
    obtain ⟨T, d, -, k2⟩ := actualBase_F c x.hd1 x.hd2 x.hDl x.hCl x.hpA x.hqB x.hBA x.hB2
      x.hcop x.hspan x.hr0 x.hrg x.hσ0 x.hσc x.hτ0 x.hτc x.hpr (Or.inr hd)
    have dB : RowBase F g r A σ τ T :=
      ⟨x.hr0, d.hA, d.hc, d.h1, d.h2, d.h3, d.h4, d.hU, d.hL, d.hcap, d.hcols, d.e1, d.e2, d.e3,
        d.e4, d.hσ, d.hτ, x.hσc, x.hτ0⟩
    obtain ⟨r1, r2⟩ := hrd hd T dB
    exact ⟨T, x.hr0, d.hA, d.hc, d.h1, d.h2, d.h3, d.h4, d.hU, d.hL, d.hcap, d.hcols, d.e1, d.e2,
      d.e3, d.e4, d.hσ, d.hτ, x.hσc, x.hτ0, hbd hd, r1, r2⟩

end Mixed

end SkewRibbonPeriod
