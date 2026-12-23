/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.RibbonOrdinaryAsymOneTail
import SkewRestorationBash.OrdinaryAsymmetricOriginalPrivate

/-!
# Private stationarity of the specified mate at an asymmetric pair

If some reflected pair of coarse source steps differs, every private block of the unchanged mate
repeats the first private block.  This is the stationarity statement the chart assembly needs,
for a legal ordinary mark with any phases.
-/

namespace SkewRestorationBash

open SkewGluing SkewGluing.MarkedInner SkewAreaInduction

/-- With an asymmetric reflected pair, the private residues of the mate are stationary. -/
theorem ordinary_private_stationary_of_asymmetric {F H : Diagram} {χ : Chart}
    (hχ : χ.IsSourceMinimal F) (hW : χ.ω.W.Nonempty) (hHH : χ.ω.case = .a)
    (hI : SkewRibbonPeriod.interior χ.D = ∅) (hH : IsConnectedSkew H)
    (hEq : cellSchur F = cellSchur H) {j : ℕ} (hj : 0 < j) (hjM : j < span χ.D)
    (hAs : ordinarySourceLiveBit χ.D j ≠ ordinarySourceLiveBit (rotate χ.D) j) :
    OrdinaryPrivateStationary H χ.ω.period.toNat χ.ω.width := by
  have hω : χ.ω.IsLegalNonempty := ⟨hχ.1.2.2.2, hW⟩
  have hper : 2 ≤ χ.ω.period := by
    rw [← hω.1.period_toNat_cast]
    exact_mod_cast hχ.1.two_le_period
  obtain ⟨s, t, hph⟩ := hω.exists_phases
  obtain ⟨v, hv⟩ := hχ.2.1
  have hWhole : cellSchur (χ.ω.compose χ.D) = cellSchur H := by
    have : F = translate v (χ.ω.compose χ.D) := hv
    rwa [this, cellSchur_translate] at hEq
  have h := ordinary_asymmetric_private_residue_words_of_original hω hHH hper hχ.1.1 hI hH hWhole
    hph hj hjM hAs
  have hp := hω.1.period_toNat_cast
  intro k hk0 hkN hres
  rw [hp] at hres ⊢
  exact h k hk0 hkN hres

/-- Lower-tail ordinary case with an asymmetric reflected pair: the proper legal chart of the
specified mate follows from the interior pin words alone. -/
theorem ordinary_one_tail_chart_of_pin_words {F H : Diagram} {χ : Chart}
    (hχ : χ.IsSourceMinimal F) (hW : χ.ω.W.Nonempty) (hHH : χ.ω.case = .a)
    (hI : SkewRibbonPeriod.interior χ.D = ∅) (hH : IsConnectedSkew H)
    (hEq : cellSchur F = cellSchur H) {s : ℤ} (hph : χ.ω.IsPhases s 0)
    (hshort : s < χ.ω.widthZ) {j : ℕ} (hj : 0 < j) (hjM : j < span χ.D)
    (hAs : ordinarySourceLiveBit χ.D j ≠ ordinarySourceLiveBit (rotate χ.D) j)
    (hpins : ∀ (U : Diagram) (x y : ℤ), IsConnectedSkew U → span U = χ.ω.width →
      OrdinaryCapCalibratedWords H U (span χ.D) χ.ω.period.toNat χ.ω.width x y →
      OrdinaryPinWords H U (span χ.D) χ.ω.period.toNat χ.ω.width x y) :
    ∃ ψ : Chart, ψ.IsProperLegal ∧ ψ.IsChartOf H :=
  ordinary_one_tail_chart_of_pin_and_private_words hχ hW hHH hI hH hEq hph hshort hj hjM hAs
    hpins (ordinary_private_stationary_of_asymmetric hχ hW hHH hI hH hEq hj hjM hAs)

end SkewRestorationBash
