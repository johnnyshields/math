-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Main/FilterWindows/HallDeckMain.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Main/FilterWindows/HallDeckMain.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Main/FilterWindows/HallDeckMain.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Main.FilterWindows.HallDeckBoolean

/-!
# `HallOrdDeck`

Formalizes `shields-2026-skew-ribbon-period.tex`, section "Type and clock compatibility"
(`prop:clocks`, first paragraph of the proof) and section "The complete scalar and its second
channel" (`lem:boolean`, last sentence).

`hallOrdDeck`: an ordinary competing zero `𝔇_q(β) s_F = 0` and the Hall zero `δ_{p+q} s_F = 0`
cannot coexist, whatever the type of the larger chart.  The template of the larger chart lives on
`F` in cases (a) and (d) and on `AT F` in cases (b) and (c); the zeros pass to `AT F` through the
Schur involution (`clockDer_schurInvolution`, `pDeriv_schurInvolution`), the clock changing sign.

`typeCompat_of_rev` and its consequences (`clockIdentity_of_rev`, `booleanQState_of_rev`,
`ordBooleanLimit_of_rev`) leave only the reverse ordered case `HallOrdDeckRev` as input.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing SkewGluing.Plan SkewMarkedFactor Response CapTemplate

/-- **The zeros of `F` pass to `AT F`.**  An ordinary zero at the clock `β` and a Hall zero of `F`
give an ordinary zero at `-β` and a Hall zero of `AT F`. -/
theorem zeros_anti {q p : ℕ} (hq : 0 < q) (hp : 0 < p) {F : Diagram} (hFc : IsConnectedSkew F)
    {β : ℚ} (hβ : clockDer q β (cellProfile F).2.schur = 0)
    (hH : Response.hallDer p (cellProfile F).2.schur = 0) :
    clockDer q (-β) (cellProfile (antitranspose F)).2.schur = 0 ∧
      Response.hallDer p (cellProfile (antitranspose F)).2.schur = 0 := by
  refine ⟨?_, ?_⟩
  · rw [← cellSchur_of_isConnectedSkew (isConnectedSkew_antitranspose hFc), cellSchur_antitranspose,
      clockDer_schurInvolution hq, cellSchur_of_isConnectedSkew hFc, neg_neg, hβ]
    simp
  · rw [← cellSchur_of_isConnectedSkew (isConnectedSkew_antitranspose hFc), cellSchur_antitranspose,
      hallDer_eq_pDeriv, pDeriv_schurInvolution hp, ← hallDer_eq_pDeriv,
      cellSchur_of_isConnectedSkew hFc, hH]
    simp

/-- **A Hall zero at the sum horizon and an ordinary zero at `q` do not coexist** (`lem:boolean`,
last sentence; `prop:clocks`, first paragraph), the mixed larger chart. -/
theorem hallOrdDeck : HallOrdDeck := by
  intro n F H χ χ' c A B g L r σ τ x _ β hβ hH
  have hFc := connected_source x
  have hg : 0 < g := by have := x.hr0; have := x.hrg; omega
  have hB0 : 0 < B * g := Nat.mul_pos (by have := x.hB2; omega) hg
  have hAB : 0 < (A + B) * g := Nat.mul_pos (by have := x.hBA; omega) hg
  have hHn : Response.hallDer ((A + B) * g) (cellProfile F).2.schur = 0 := by
    rw [show (A + B) * g = c.p + c.q by rw [x.hpA, x.hqB]; ring]; exact hH
  have hβ' : clockDer (B * g) β (cellProfile F).2.schur = 0 := by rw [← x.hqB]; exact hβ
  obtain ⟨hβ2, hH2⟩ := zeros_anti hB0 hAB hFc hβ' hHn
  cases hcase : χ.ω.case
  · obtain ⟨T, d, -, -⟩ := actualBase_F c x.hd1 x.hd2 x.hDl x.hCl x.hpA x.hqB x.hBA x.hB2 x.hcop
      x.hspan x.hr0 x.hrg x.hσ0 x.hσc x.hτ0 x.hτc x.hpr (Or.inl hcase)
    exact hall_ord_deck_ctx x F (Or.inl rfl) T d β hβ' hHn
  · obtain ⟨T, d, -, -⟩ := actualBase_AT c x.hd1 x.hd2 x.hDl x.hCl x.hpA x.hqB x.hBA x.hB2 x.hcop
      x.hspan x.hr0 x.hrg x.hσ0 x.hσc x.hτ0 x.hτc x.hpr (Or.inl hcase)
    exact hall_ord_deck_ctx x (antitranspose F) (Or.inr rfl) T d (-β) hβ2 hH2
  · obtain ⟨T, d, -, -⟩ := actualBase_AT c x.hd1 x.hd2 x.hDl x.hCl x.hpA x.hqB x.hBA x.hB2 x.hcop
      x.hspan x.hr0 x.hrg x.hσ0 x.hσc x.hτ0 x.hτc x.hpr (Or.inr hcase)
    exact hall_ord_deck_ctx x (antitranspose F) (Or.inr rfl) T d (-β) hβ2 hH2
  · obtain ⟨T, d, -, -⟩ := actualBase_F c x.hd1 x.hd2 x.hDl x.hCl x.hpA x.hqB x.hBA x.hB2 x.hcop
      x.hspan x.hr0 x.hrg x.hσ0 x.hσc x.hτ0 x.hτc x.hpr (Or.inr hcase)
    exact hall_ord_deck_ctx x F (Or.inl rfl) T d β hβ' hHn

/-- **`TypeCompat` from the reverse ordered exclusion alone** (`prop:clocks`, first sentence). -/
theorem typeCompat_of_rev (hB : HallOrdDeckRev) : TypeCompat :=
  typeCompat_of_deck hallOrdDeck hB

/-- **`ClockIdentity` from the reverse ordered exclusion alone.** -/
theorem clockIdentity_of_rev (hB : HallOrdDeckRev) : ClockIdentity :=
  clockIdentity_of_typeCompat (typeCompat_of_rev hB)

/-- **`BooleanQState` from the reverse ordered exclusion alone.** -/
theorem booleanQState_of_rev (hB : HallOrdDeckRev) : BooleanQState :=
  booleanQState_of_typeCompat (typeCompat_of_rev hB)

/-- **The Boolean limit of `lem:boolean` from the reverse ordered exclusion alone.** -/
theorem ordBooleanLimit_of_rev (hB : HallOrdDeckRev) : OrdBooleanLimit :=
  ordBooleanLimit (typeCompat_of_rev hB)

end SkewRibbonPeriod
