/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Ribbon/Homog/RankWindows.lean (private-count and pole-threshold route for the ribbon private words)
import SkewRestorationClock.Ribbon.Homog.UnitRank
import SkewRestorationClock.Ribbon.DetTrace

/-!
# Equal rank of two cut windows of one board

Formalizes `shields-2026-skew-restoration-clock.tex`, «Ribbon outers and stationary private
intervals» (`lem:private-count`, `lem:threshold`: "both end determinants and ranks agree").

Two cut windows of the same length of a board whose starts of every prime color, and whose units, are
equinumerous have the same number of selected columns (`winSel_card_eq_of_counts`): the local
determinants are associated (`window_det_associated`), hence of the same total degree, and the rank
is the degree plus the number of units (`card_eq_totalDegree_add_units`).

Sorry-free.
-/

namespace SkewRestorationClock.Ribbon.Homog

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Ribbon

theorem totalDegree_eq_of_associated {a b : Lambda} (hab : Associated a b) :
    a.totalDegree = b.totalDegree := by
  by_cases ha : a = 0
  · subst ha
    have : b = 0 := by
      obtain ⟨u, hu⟩ := hab
      simpa using hu.symm
    rw [this]
  · obtain ⟨u, hu⟩ := hab
    obtain ⟨κ, hκu, hκ⟩ :=
      (MvPolynomial.isUnit_iff_eq_C_of_isReduced (P := (u : Lambda))).mp u.isUnit
    rw [← hu, hκ, MvPolynomial.totalDegree_mul_of_isDomain ha
      (MvPolynomial.C_ne_zero.mpr (isUnit_iff_ne_zero.mp hκu)), MvPolynomial.totalDegree_C,
      add_zero]

open Classical in
/-- **Equal counts give equal rank.**  Two cut windows `[a, a + w + 1)`, `[a', a' + w + 1)` of one
board with the same number of starts of every prime color and the same number of units have the same
number of selected columns. -/
theorem winSel_card_eq_of_counts {m : ℕ} {CH IH : Finset (Fin (m + 1))} (eH : CH ≃ IH)
    (heH : ∀ c d : CH, ((c : Fin (m + 1)) : ℕ) < (d : Fin (m + 1)) →
      ((eH c : Fin (m + 1)) : ℕ) < ((eH d : Fin (m + 1)) : ℕ))
    (hwH : ∀ c : CH, ((c : Fin (m + 1)) : ℕ) ≤ ((eH c : Fin (m + 1)) : ℕ)) {a a' w : ℕ}
    (hw : a + (w + 1) ≤ m + 1) (hw' : a' + (w + 1) ≤ m + 1)
    (hb1 : ∀ c : CH, ((c : Fin (m + 1)) : ℕ) < a → ((eH c : Fin (m + 1)) : ℕ) < a)
    (hb2 : ∀ c : CH, ((c : Fin (m + 1)) : ℕ) < a + (w + 1) →
      ((eH c : Fin (m + 1)) : ℕ) < a + (w + 1))
    (hb1' : ∀ c : CH, ((c : Fin (m + 1)) : ℕ) < a' → ((eH c : Fin (m + 1)) : ℕ) < a')
    (hb2' : ∀ c : CH, ((c : Fin (m + 1)) : ℕ) < a' + (w + 1) →
      ((eH c : Fin (m + 1)) : ℕ) < a' + (w + 1))
    (hcountP : ∀ q : Lambda, Prime q →
      ((startsColor eH q).filter fun t => a ≤ t ∧ t < a + (w + 1)).card =
        ((startsColor eH q).filter fun t => a' ≤ t ∧ t < a' + (w + 1)).card)
    (hcountU : ((startsColor eH 1).filter fun t => a ≤ t ∧ t < a + (w + 1)).card =
      ((startsColor eH 1).filter fun t => a' ≤ t ∧ t < a' + (w + 1)).card) :
    (winSel a w hw CH).card = (winSel a' w hw' CH).card := by
  have hwin := hwin_of_balanced hwH hb1 hb2
  have hwin' := hwin_of_balanced hwH hb1' hb2'
  have heW := fun (c d : Finset.univ.filter fun j => winEmb a w hw j ∈ CH)
    (h : ((c : Fin (w + 1)) : ℕ) < (d : Fin (w + 1))) => winPair_mono hw heH hwin c d h
  have hwW := fun (c : Finset.univ.filter fun j => winEmb a w hw j ∈ CH) =>
    winPair_weak hwH hw hwin c
  have heW' := fun (c d : Finset.univ.filter fun j => winEmb a' w hw' j ∈ CH)
    (h : ((c : Fin (w + 1)) : ℕ) < (d : Fin (w + 1))) => winPair_mono hw' heH hwin' c d h
  have hwW' := fun (c : Finset.univ.filter fun j => winEmb a' w hw' j ∈ CH) =>
    winPair_weak hwH hw' hwin' c
  have hne := detΛ_ne_zero heW hwW
  have hne' := detΛ_ne_zero heW' hwW'
  have hass := window_det_associated heH hwH heH hwH hw hw' hb1 hb2 hb1' hb2' hne hne' hcountP
  have hdeg := totalDegree_eq_of_associated hass
  have hrk := card_eq_totalDegree_add_units heW hwW
  have hrk' := card_eq_totalDegree_add_units heW' hwW'
  have hu := card_starts_window hw hwin hb1 hb2 1
  have hu' := card_starts_window hw' hwin' hb1' hb2' 1
  simp only [Fintype.card_coe] at hrk hrk'
  have e1 : (winSel a w hw CH).card = (detΛ (winPair hw eH hwin)).totalDegree +
      ((startsColor eH 1).filter fun t => a ≤ t ∧ t < a + (w + 1)).card := by rw [hu]; exact hrk
  have e2 : (winSel a' w hw' CH).card = (detΛ (winPair hw' eH hwin')).totalDegree +
      ((startsColor eH 1).filter fun t => a' ≤ t ∧ t < a' + (w + 1)).card := by rw [hu']; exact hrk'
  rw [e1, e2, hdeg, hcountU]

end SkewRestorationClock.Ribbon.Homog
