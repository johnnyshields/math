-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Main/FilterMixed/MixedResponseK.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Main/FilterMixed/MixedResponseK.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Main/FilterMixed/MixedResponseK.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Main.FilterMixed.MixedFromObs

/-!
# The window filter from the mixed observer quotients

Formalizes `shields-2026-skew-ribbon-period.tex`, section "Type and clock compatibility"
(`prop:clocks`: "for mixed/mixed charts the genuine relation is `T_R + T_L = 1`"), section "The
complete scalar and its second channel" (`sec:response`, `lem:boolean`) and section "Endpoint poles
and outward boundary defects" (`sec:poles`, `lem:first-response`, `thm:end-filter`).

`MixedQuotients` is the exact complementary response of the two mixed states, `MixedBooleanE` the
value `e = 1` of the present end in list form.  `MixedResponseK` is `MixedResponseM` restricted to
the mixed-kind template of state `10` and taken under the Boolean state `MixedBoolean`.

* `mixedResponseK_of_obs`: `MixedResponseK` from `MixedQuotients` and `MixedBooleanE`.
* `capWindowFilter_of_clocksK`: `CapWindowFilter` from the clock inputs, `MixedBoolean`,
  `MixedBooleanE` and `MixedQuotients`.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing SkewMarkedFactor Response CapTemplate

/-- **The exact complementary response of the mixed states** (`T_R + T_L = 1`). -/
def MixedQuotients : Prop :=
  ∀ {n : ℕ} {F H : Diagram} {χ χ' : Chart} (c : Comparison n F H χ χ') {A B g L r : ℕ}
    {σ τ : ℤ}, CapCtx c A B g L r σ τ → χ'.ω.case.IsMixed →
    (χ.ω.case = .d → ∀ T : CapTemplate, ∀ d : RowBase F g r A σ τ T, T.kind = .mixed →
      RowObs (B := B) d) ∧
    (χ.ω.case = .c → ∀ T : CapTemplate, ∀ _d : ColBase F g r A σ τ T, ColObs (B := B) _d)

/-- **The value `e = 1` of the present end** (`lem:boolean`), in list form: in state `10` an upper
active index that is a vacancy of the reference lists is an upper return unit; in state `01` a
lower active index that is a vacancy of the reference lists is a lower return unit. -/
def MixedBooleanE : Prop :=
  ∀ {n : ℕ} {F H : Diagram} {χ χ' : Chart} (c : Comparison n F H χ χ') {A B g L r : ℕ}
    {σ τ : ℤ}, CapCtx c A B g L r σ τ → χ'.ω.case.IsMixed →
    (χ.ω.case = .d → ∀ T : CapTemplate, RowBase F g r A σ τ T → T.kind = .mixed →
      T.σ ∈ T.Zref → T.σ ∈ refRowsOf F ((B * g : ℕ) : ℤ) r ∩ refColsOf F ((B * g : ℕ) : ℤ) r) ∧
    (χ.ω.case = .c → ∀ T : CapTemplate, ColBase F g r A σ τ T →
      τ ∈ T.ZrefL → τ ∈ lowRowsOf F ((B * g : ℕ) : ℤ) r ∩ lowColsOf F ((B * g : ℕ) : ℤ) r)

/-- **The response equations in the mixed states** (`thm:end-filter`, input, `T_R + T_L = 1`), on
the templates of the comparison and under the Boolean state. -/
def MixedResponseK : Prop :=
  ∀ {n : ℕ} {F H : Diagram} {χ χ' : Chart} (c : Comparison n F H χ χ') {A B g L r : ℕ}
    {σ τ : ℤ}, CapCtx c A B g L r σ τ → χ'.ω.case.IsMixed →
    (χ.ω.case = .d → (τ ∈ lowRowsOf F ((B * g : ℕ) : ℤ) r → τ ∈ Iminus F r) →
      ∀ T : CapTemplate, ∀ d : RowBase F g r A σ τ T, T.kind = .mixed → RowRespM (B := B) d) ∧
    (χ.ω.case = .c → (σ ∈ refColsOf F ((B * g : ℕ) : ℤ) r → σ ∈ Cplus F r) →
      ∀ T : CapTemplate, ∀ d : ColBase F g r A σ τ T, ColRespM (B := B) d)

/-- **`MixedResponseK` from the exact observer quotients and the value `e_R = 1`.** -/
theorem mixedResponseK_of_obs (hE : MixedBooleanE) (hQ : MixedQuotients) : MixedResponseK := by
  intro n F H χ χ' c A B g L r σ τ x hm
  have hFc := connected_source x
  have hPF := hasPHeights_source x
  have hAL := hAL_source x
  have hB1 : 1 ≤ B := by have := x.hB2; omega
  obtain ⟨qd, qc⟩ := hQ c x hm
  obtain ⟨ed, ec⟩ := hE c x hm
  refine ⟨fun hd hτs T d hk => ?_, fun hc hσs T d => ?_⟩
  · obtain ⟨a1, a2, a3, a4⟩ := qReturn_strict hFc hPF x.hspan x.hr0 x.hrg x.hBA hAL hB1 d.hc
      d.e1 d.e2 d.e3 d.e4
    exact rowRespM_of_obs d hk hτs a1 a2 a3 a4 (ed hd T d hk) (qd hd T d hk)
  · obtain ⟨a1, a2, a3, a4⟩ := qReturn_strict hFc hPF x.hspan x.hr0 x.hrg x.hBA hAL hB1 d.hc
      d.e1 d.e2 d.e3 d.e4
    exact colRespM_of_obs d (ec hc T d) hσs a1 a2 a3 a4 (qc hc T d)

section Mixed

variable {n : ℕ} {F H : Diagram} {χ χ' : Chart} {c : Comparison n F H χ χ'} {A B g L r : ℕ}
  {σ τ : ℤ}

/-- **The mixed windows of an actual comparison.** -/
theorem mixed_windows_of_templateK (hT : TypeCompat) (hB : MixedBoolean) (hR : MixedResponseK)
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
    have r1 := hrc hc (hbc hc) T'.dual dB
    exact ⟨T'.dual, x.hr0, d.hc, e1, e2, e3, e4, l1, l2, l3, l4, l5, l7, l8, l6, l9, l10, l11,
      hbc hc, r1⟩
  · left
    obtain ⟨T, d, -, k2⟩ := actualBase_F c x.hd1 x.hd2 x.hDl x.hCl x.hpA x.hqB x.hBA x.hB2
      x.hcop x.hspan x.hr0 x.hrg x.hσ0 x.hσc x.hτ0 x.hτc x.hpr (Or.inr hd)
    have dB : RowBase F g r A σ τ T :=
      ⟨x.hr0, d.hA, d.hc, d.h1, d.h2, d.h3, d.h4, d.hU, d.hL, d.hcap, d.hcols, d.e1, d.e2, d.e3,
        d.e4, d.hσ, d.hτ, x.hσc, x.hτ0⟩
    have r1 := hrd hd (hbd hd) T dB (k2 hd)
    exact ⟨T, x.hr0, d.hA, d.hc, d.h1, d.h2, d.h3, d.h4, d.hU, d.hL, d.hcap, d.hcols, d.e1, d.e2,
      d.e3, d.e4, d.hσ, d.hτ, x.hσc, x.hτ0, hbd hd, r1⟩

end Mixed

/-- **`CapWindowFilter` from the clock identity, the Boolean state and the response equations**,
the mixed response from the exact observer quotients. -/
theorem capWindowFilter_of_clocksK (hT : TypeCompat) (hCI : ClockIdentity) (hB : BooleanQState)
    (hR : OrdResponse) (hMB : MixedBoolean) (hE : MixedBooleanE) (hQ : MixedQuotients) :
    CapWindowFilter := by
  intro n F H χ χ' c A B g L r hd1 hd2 hDl hCl hpA hqB hBA hB2 hcop hspan hr0 hrg σ τ hσ0 hσc hτ0
    hτc hpr
  have x : CapCtx c A B g L r σ τ :=
    ⟨hd1, hd2, hDl, hCl, hpA, hqB, hBA, hB2, hcop, hspan, hr0, hrg, hσ0, hσc, hτ0, hτc, hpr⟩
  have hq : 0 < B * g := Nat.mul_pos (by omega) (by omega)
  by_cases hm : χ'.ω.case.IsMixed
  · rcases mixed_windows_of_templateK hT hMB (mixedResponseK_of_obs hE hQ) x hm with h | h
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
