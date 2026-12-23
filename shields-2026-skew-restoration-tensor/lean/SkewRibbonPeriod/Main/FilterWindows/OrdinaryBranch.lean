-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Main/FilterWindows/OrdinaryBranch.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Main/FilterWindows/OrdinaryBranch.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Main/FilterWindows/OrdinaryBranch.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Main.FilterWindows.ClockProps

/-!
# The ordinary branch of the window filter

Formalizes `shields-2026-skew-ribbon-period.tex`, section "Type and clock compatibility"
(`prop:clocks`: "for a negative clock, antitranspose the entire original comparison") and section
"Whole-determinant noncancellation" (`sec:whole-sign`, `thm:scalar-synchronization`).

For an ordinary competing chart the ordinary zero of the source sits at the clock `a + σ - τ` or at
its negative (`ClockIdentity`).  The positive clock is a zero of `F`, and its windows are those of
`OrdWindows F`; the negative clock is a zero of the antitranspose
(`clockDer_schurInvolution`), and its windows are those of `OrdWindows (AT F)`.  The template with
the lists of `F` is the actual template of the larger chart in case (a), and the complement dual of
its template on `AT F` in case (b); symmetrically for `AT F`
(`exists_ordinary_template`).  `ordWindows_of_clock` is the state-`00` window filter of any `S ∈
{F, AT F}` carrying the zero.

**Differs from the paper's route.**  The negative clock is reached through the complement dual of
the template (`ActualBase.dual`), not by antitransposing the comparison, which would need
`JointBelow` invariant under the Schur involution.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing SkewMarkedFactor Response

section Ordinary

variable {n : ℕ} {F H : Diagram} {χ χ' : Chart} {c : Comparison n F H χ χ'} {A B g L r : ℕ}
  {σ τ : ℤ}

/-- The periodic-height property of the source. -/
theorem hasPHeights_source (x : CapCtx c A B g L r σ τ) : HasPHeights F g r := by
  have hP := (wholeParentP_both c x.hd1 x.hd2 x.hDl x.hCl x.hpA x.hqB x.hB2 x.hcop x.hspan x.hr0
    x.hrg).1.hasPHeights
  obtain ⟨t0, hFt⟩ := c.minF.2.1
  rw [hFt]
  exact hP.translate_of t0

theorem connected_source (x : CapCtx c A B g L r σ τ) : IsConnectedSkew F :=
  connected_of_isChartOf c.minF.1 c.minF.2.1

theorem hAL_source (x : CapCtx c A B g L r σ τ) : 2 * A ≤ L :=
  two_A_le_L c x.hpA x.hspan x.hrg

/-- **The templates of an ordinary comparison.**  For each `S ∈ {F, AT F}` there is an actual
ordinary template with the lists of `S`. -/
theorem exists_ordinary_template (x : CapCtx c A B g L r σ τ) (hord : ¬ χ.ω.case.IsMixed)
    (S : Diagram) (hS : S = F ∨ S = antitranspose F) :
    ∃ T : CapTemplate, ActualBase S r A g σ τ T ∧ T.kind ≠ .mixed := by
  have hFc := connected_source x
  have hPF := hasPHeights_source x
  have hAL := hAL_source x
  have hB1 : 1 ≤ B := by have := x.hB2; omega
  have hspA : span (antitranspose F) = L * g + r := by rw [span_antitranspose]; exact x.hspan
  have hcase : χ.ω.case = .a ∨ χ.ω.case = .b := by
    cases hc : χ.ω.case <;> simp [AttachCase.IsMixed, hc] at hord ⊢
  rcases hcase with ha | hb
  · obtain ⟨T, d, k1, -⟩ := actualBase_F c x.hd1 x.hd2 x.hDl x.hCl x.hpA x.hqB x.hBA x.hB2 x.hcop
      x.hspan x.hr0 x.hrg x.hσ0 x.hσc x.hτ0 x.hτc x.hpr (Or.inl ha)
    have hk := k1 ha
    rcases hS with rfl | rfl
    · exact ⟨T, d, hk⟩
    · exact ⟨T.dual, d.dual hFc hk x.hspan x.hr0 x.hrg x.hBA hAL hB1,
        CapTemplate.dual_kind_ne_mixed hk⟩
  · obtain ⟨T, d, k1, -⟩ := actualBase_AT c x.hd1 x.hd2 x.hDl x.hCl x.hpA x.hqB x.hBA x.hB2 x.hcop
      x.hspan x.hr0 x.hrg x.hσ0 x.hσc x.hτ0 x.hτc x.hpr (Or.inl hb)
    have hk := k1 hb
    rcases hS with rfl | rfl
    · have := d.dual (isConnectedSkew_antitranspose hFc) hk hspA x.hr0 x.hrg x.hBA hAL hB1
      rw [antitranspose_antitranspose] at this
      exact ⟨T.dual, this, CapTemplate.dual_kind_ne_mixed hk⟩
    · exact ⟨T, d, hk⟩

/-- **The state-`00` windows of `S ∈ {F, AT F}` carrying the zero.** -/
theorem ordWindows_of_clock (hB : BooleanQState) (hR : OrdResponse) (x : CapCtx c A B g L r σ τ)
    (hord : ¬ χ'.ω.case.IsMixed) (hordχ : ¬ χ.ω.case.IsMixed)
    (S : Diagram) (hS : S = F ∨ S = antitranspose F) (hz : ClockZero S B g L σ τ) :
    OrdWindows S ((B * g : ℕ)) r σ τ := by
  obtain ⟨T, d, hk⟩ := exists_ordinary_template x hordχ S hS
  have hFc := connected_source x
  have hPF := hasPHeights_source x
  have hAL := hAL_source x
  have hB1 : 1 ≤ B := by have := x.hB2; omega
  have hSc : IsConnectedSkew S ∧ HasPHeights S g r ∧ span S = L * g + r := by
    rcases hS with rfl | rfl
    · exact ⟨hFc, hPF, x.hspan⟩
    · exact ⟨isConnectedSkew_antitranspose hFc, hPF.antitranspose_of, by
        rw [span_antitranspose]; exact x.hspan⟩
  obtain ⟨hSc, hPS, hspS⟩ := hSc
  obtain ⟨hσs, hτs⟩ := hB c x hord S hS hz
  have hτT : T.τ ≤ T.c := by rw [d.hτ, d.hc]; exact x.hτc
  obtain ⟨r1, r2, r3⟩ := hR c x hord S hS hz T d hk hτT
  exact ordWindows_of_template hSc hPS hspS x.hr0 x.hrg x.hBA hAL hB1 d.hA d.hc d.h1 d.h2 d.h3 d.h4
    d.hU d.hL d.hcap d.hcols d.e1 d.e2 d.e3 d.e4 d.hσ d.hτ x.hσc x.hτ0 x.hτc hσs hτs r1 r2 r3

/-- The zero of `F` at the negative clock is a zero of `AT F` at the clock. -/
theorem clockZero_anti_of_neg {B g L : ℕ} {σ τ : ℤ} (hq : 0 < B * g) {F : Diagram}
    (hFc : IsConnectedSkew F)
    (h : clockDer (B * g) (-capClock B g L σ τ) (cellProfile F).2.schur = 0) :
    ClockZero (antitranspose F) B g L σ τ := by
  unfold ClockZero
  rw [← cellSchur_of_isConnectedSkew (isConnectedSkew_antitranspose hFc), cellSchur_antitranspose,
    clockDer_schurInvolution hq, cellSchur_of_isConnectedSkew hFc, h]
  simp

end Ordinary

end SkewRibbonPeriod
