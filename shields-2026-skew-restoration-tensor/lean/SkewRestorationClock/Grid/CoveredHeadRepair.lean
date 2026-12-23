/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Grid/CoveredHeadRepair.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Probes.FreeBetween
import SkewRestorationClock.Grid.CoveredHeadsFromPitch

/-!
# The covered heads with a matched component of smaller area

Formalizes `shields-2026-skew-restoration-clock.tex`, «Whole components and the two end windows»
(`lem:windows`, first paragraph): a large component of span `l p + w`, `l ≥ 2`, has a source
component of the same function with a proper chart of occupied area less than `n`, so that the
induction hypothesis gives it an actual chart of pitch `p`; at `l = 1` it is a realization of `s_E`.

`CoveredHeadAt'` (`Probes/CoveredSplit`) accepts `Y = H`, `a = 0`, `l = M` as soon as `H` has the
sandwich at its heads (`coveredHeadAt'_self`), so the input `NonribbonHeadLayout` carries no
induction content.  `CoveredHeadAtP n E H p w j` asks the matched component to be a
realization of the function of `E` (`l = 1`, with the sandwich of `Y`), or a Schur mate of a
charted diagram of area less than `n` (`l ≥ 2`): the sandwich of `Y` then comes from the
induction hypothesis (`coveredHeadAt'_of_P`).  The component cannot be `H` itself: its area would
be `n` (`not_selfWitness_P`).  `NonribbonHeadLayoutP` is `NonribbonHeadLayout` with this covered
clause; `nonribbonHeadLayout_of_P` shows the old statement is a corollary.

Sorry-free.
-/

namespace SkewRestorationClock.Ribbon

open SkewGluing SkewRestorationClock.Words SkewRestorationClock SkewRestorationClock.Operators

/-- **The trivial witness**: `H` itself, with the sandwich of all its heads, is a covered head
for every `j`. -/
theorem coveredHeadAt'_self {H : Diagram} {p w M j : ℕ} (hH : IsConnectedSkew H) (hM : 1 ≤ M)
    (hN : span H = M * p + w) (hs : HeadSandwich H p w M) (hj : j ≤ M) :
    CoveredHeadAt' H p w j :=
  ⟨H, 0, M, Nat.zero_le _, by omega, hM, hH, hN, hs, ⟨⟨0, by simp [translate_zero]⟩, ⟨0, by
    simp [translate_zero]⟩⟩, by simp⟩

/-- **A covered head with a matched component of smaller area.**  `Y` is a connected diagram of
span `l p + w` whose end windows agree with those of `H`, whose head at `j - a` has the support of
the head `j` of `H`, and (`l = 1`) a realization of the function of `E` with its own sandwich, or
(`l ≥ 2`) a Schur mate of a diagram `F'` of area less than `n` with a proper legal chart of pitch
`p`. -/
def CoveredHeadAtP (n : ℕ) (E H : Diagram) (p w j : ℕ) : Prop :=
  ∃ (Y : Diagram) (a l : ℕ), a ≤ j ∧ j ≤ a + l ∧ 1 ≤ l ∧ IsConnectedSkew Y ∧
    span Y = l * p + w ∧ Windows.WindowsAgree p Y H ∧ headSupp Y p w (j - a) = headSupp H p w j ∧
    ((l = 1 ∧ HeadSandwich Y p w l ∧ cellSchur Y = cellSchur E) ∨
      (2 ≤ l ∧ ∃ (F' : Diagram) (χ' : Chart), IsProperLegalOfPitch χ' p ∧ χ'.IsChartOf F' ∧
        F'.card < n ∧ cellSchur Y = cellSchur F'))

/-- **The sandwich of the matched component from the induction hypothesis.** -/
theorem coveredHeadAt'_of_P {n : ℕ} (ih : ∀ m < n, ThmPitchAt m) {E H : Diagram} {p w j : ℕ}
    (hp : 2 ≤ p) (hw : w < p) (h : CoveredHeadAtP n E H p w j) : CoveredHeadAt' H p w j := by
  obtain ⟨Y, a, l, h1, h2, hl, hY, hN, hwin, hj, hc⟩ := h
  refine ⟨Y, a, l, h1, h2, hl, hY, hN, ?_, hwin, hj⟩
  rcases hc with ⟨rfl, hs, -⟩ | ⟨hl2, F', χ', hχ', hF', hlt, hS⟩
  · exact hs
  · have hpc := ih F'.card hlt F' χ' p hχ' hF' rfl Y hY hS.symm.symm
    exact ySandwich_of_varies_le_two hY hp hl2 hw hN hpc.1.le

/-- **The matched component has area less than `n`**, so it is not `H` when `H` has area `n`. -/
theorem area_lt_of_P {n : ℕ} {E H : Diagram} {p w j : ℕ} (hE : IsConnectedSkew E)
    (hEn : E.card < n) (h : CoveredHeadAtP n E H p w j) :
    ∃ Y : Diagram, Y.card < n ∧ IsConnectedSkew Y := by
  obtain ⟨Y, a, l, -, -, -, hY, -, -, -, hc⟩ := h
  refine ⟨Y, ?_, hY⟩
  rcases hc with ⟨-, -, hS⟩ | ⟨-, F', χ', hχ', hF', hlt, hS⟩
  · rw [card_eq_of_cellSchur_eq hE hY.1 hS]; exact hEn
  · have hFc : IsConnectedSkew F' := by
      obtain ⟨t, ht⟩ := hF'
      rw [ht]; exact isConnectedSkew_translate t (parentConnected hχ'.1)
    rw [card_eq_of_cellSchur_eq hFc hY.1 hS]; exact hlt

/-- **`NonribbonHeadLayout` with the matched components of smaller area.** -/
def NonribbonHeadLayoutP : Prop :=
  ∀ n : ℕ, (∀ m < n, ThmPitchAt m) →
    ∀ (F : Diagram) (χ : Chart) (p : ℕ), IsProperLegalOfPitch χ p → χ.IsChartOf F →
      F.card = n → ¬ IsRibbon χ.D → ∀ H : Diagram, IsConnectedSkew H →
        cellSchur H = cellSchur F →
        ∃ large : ℕ → ℕ → Prop,
          (∀ a l, large a l → ∀ j, a ≤ j → j ≤ a + l → CoveredHeadAtP n χ.ω.E H p χ.ω.width j) ∧
          ∀ j, 1 ≤ j → j < span χ.D → (∀ a l, large a l → ¬ (a ≤ j ∧ j ≤ a + l)) →
            ∀ {r : ℕ} (PH : Profile (r + 1)) (v : ℤ × ℤ), H = translate v PH.cells →
              ∀ (hw0 : 0 + (χ.ω.width + 1) ≤ Prof.span PH + 1)
                (hws : j * p + (χ.ω.width + 1) ≤ Prof.span PH + 1)
                (hbm : span χ.D * p + χ.ω.width = Prof.span PH),
                Cell.FirstHeadBetween (Finset.univ.image (Prof.properCol PH))
                  (Finset.univ.image (Prof.properRow PH)) (j * p) (span χ.D * p) χ.ω.width hbm hw0
                  hws

theorem nonribbonHeadLayout_of_P (h : NonribbonHeadLayoutP) : NonribbonHeadLayout := by
  intro n ih F χ p hχ hF hn hD H hH hS
  obtain ⟨large, hcov, hfree⟩ := h n ih F χ p hχ hF hn hD H hH hS
  obtain ⟨-, -, -, hp, hw⟩ := hχ.span_data hF
  exact ⟨large, fun a l hl j h1 h2 => coveredHeadAt'_of_P ih hp hw (hcov a l hl j h1 h2), hfree⟩

end SkewRestorationClock.Ribbon
