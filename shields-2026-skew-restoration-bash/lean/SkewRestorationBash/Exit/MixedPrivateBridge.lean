/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.RibbonMixedCovered
import SkewRestorationBash.Exit.MixedPrivateExcludedCovered
import SkewRestorationBash.Exit.AllEastPrivateBirth
import SkewRestorationBash.Exit.AllEastLink
import SkewRestorationBash.TerminalNativeDictionary

/-!
# The balanced branch of the mixed private stationarity on the covered charts

`mixed_private_stationary_of_ordinary` turns the ordinary private stationarity into the mixed one in
either reading.  `MixedPrivateExcluded` is the exclusion of the private gradient on the covered
charts; with it, the generic `ordinary_private_stationary_of_bias` gives
`mixedBalancedStationaryCovered_of_excluded`.  The exclusion itself is
`mixed_private_excluded_covered`, so `mixedBalancedStationaryCovered` and the mixed exit
`ribbonMixedChartExit_of_uncovered` hold with the uncovered charts as their only premise.

Sorry-free.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewGluing MarkedInner SkewAreaInduction

private theorem emod_pos_eq (j y p : ℤ) (h0 : 0 ≤ y) (h1 : y < p) : (j * p + y) % p = y := by
  rw [add_comm, Int.add_mul_emod_self_right, Int.emod_eq_of_lt h0 h1]

/-- **The ordinary private stationarity gives the mixed one**, in either reading. -/
theorem mixed_private_stationary_of_ordinary {H : Diagram} {p w M : ℕ} (hH : IsConnectedSkew H)
    (hsp : span H = M * p + w) (hwp : w < p) (hord : OrdinaryPrivateStationary H p w)
    (turn : Bool) : MixedPrivateStationary (mixedCalibratedRead H turn) p w M := by
  have hpz : (0 : ℤ) < p := by exact_mod_cast (show 0 < p by omega)
  have hspZ : (span H : ℤ) = (M : ℤ) * p + w := by exact_mod_cast hsp
  have fwd : ∀ j y : ℤ, 0 ≤ j → j < M → (w : ℤ) < y → y < p →
      Xw H (j * p + y) = Xw H y ∧ Yw H (j * p + y) = Yw H y := by
    intro j y hj hjM hy1 hy2
    have hk := hord (j * p + y) (by nlinarith) (by
      rw [hspZ]
      have : j * p ≤ ((M : ℤ) - 1) * p := Int.mul_le_mul_of_nonneg_right (by omega) hpz.le
      nlinarith) (by rw [emod_pos_eq j y p (by omega) hy2]; exact hy1)
    rw [emod_pos_eq j y p (by omega) hy2] at hk
    exact hk
  cases turn
  · intro j hj hjM r hr1 hr2
    exact fwd j r hj hjM hr1 hr2
  · intro j hj hjM r hr1 hr2
    change Xw (rotate H) (j * p + r) = Xw (rotate H) r ∧ Yw (rotate H) (j * p + r) = Yw (rotate H) r
    -- reflected positions
    have e1 : (span H : ℤ) - (j * p + r) = ((M : ℤ) - j - 1) * p + (p + w - r) := by
      rw [hspZ]; ring
    have e2 : (span H : ℤ) - r = ((M : ℤ) - 1) * p + (p + w - r) := by
      rw [hspZ]; ring
    have hy1 : (w : ℤ) < p + w - r := by omega
    have hy2 : (p + w - r : ℤ) < p := by omega
    have hrot1 := terminal_closed_words_rotate hH (x := (span H : ℤ) - (j * p + r)) (by
      rw [hspZ]; nlinarith) (by
      rw [hspZ]; nlinarith)
    have hM1 : (1 : ℤ) ≤ M := by omega
    have hMp : (p : ℤ) ≤ M * p := by nlinarith
    have hrot2 := terminal_closed_words_rotate hH (x := (span H : ℤ) - r) (by
      rw [hspZ]; omega) (by rw [hspZ]; omega)
    rw [sub_sub_cancel] at hrot1 hrot2
    rw [e1] at hrot1
    rw [e2] at hrot2
    have a1 := fwd ((M : ℤ) - j - 1) (p + w - r) (by omega) (by omega) hy1 hy2
    have a2 := fwd ((M : ℤ) - 1) (p + w - r) (by omega) (by omega) hy1 hy2
    constructor
    · rw [hrot1.1, hrot2.1, a1.2, a2.2]
    · rw [hrot1.2, hrot2.2, a1.1, a2.1]

/-- **The exclusion of the private gradient on the covered charts.**  The exclusion at the greatest
nonzero index of the average of the two outer-stride coefficients, for the private windows of the
mate: the terminal-prime birth of the private changes. -/
def MixedPrivateExcluded : Prop :=
  ∀ (F H : Diagram) (χ : Chart), χ.IsSourceMinimal F → IsConnectedSkew H →
    cellSchur F = cellSchur H → SkewRibbonPeriod.interior χ.D = ∅ → RibbonMixedCase χ →
    MixedCoveredC χ →
    ∀ {N : ℕ} (hH : IsConnectedSkew H) (hNH : span H = N + 1),
      BalancedGradientExcluded χ.ω χ.D H hH hNH (privateAvgGradient χ H hH hNH)

set_option maxHeartbeats 1600000 in
-- The chart-level facts feeding the ordinary private stationarity are rederived in one proof.
/-- **The balanced branch of the private stationarity on the covered charts, from the exclusion.**
The ordinary private stationarity from the outer-stride bias is not specific to a case, so the one
statement missing is `MixedPrivateExcluded`. -/
theorem mixedBalancedStationaryCovered_of_excluded (hex : MixedPrivateExcluded) :
    MixedBalancedStationaryCovered := by
  classical
  intro F H χ hχ hH hs hI hmix hshape turn s t X Y live _ _
  have hωn : χ.ω.IsLegalNonempty := ⟨hχ.1.2.2.2, hmix.1⟩
  obtain ⟨v, hv⟩ := hχ.2.1
  have hv' : F = translate v (χ.ω.compose χ.D) := hv
  have hχ₀ : χ.IsSourceMinimal (χ.ω.compose χ.D) :=
    isSourceMinimal_of_translate (v := v) (by rwa [← hv'])
  have hF₀ : IsConnectedSkew (χ.ω.compose χ.D) := isConnectedSkew_of_isSourceMinimal hχ₀
  have hEq₀ : cellSchur (χ.ω.compose χ.D) = cellSchur H := by
    have h := hs
    rw [hv', cellSchur_translate] at h
    exact h
  obtain ⟨N, hNF⟩ : ∃ N, span (χ.ω.compose χ.D) = N + 1 :=
    ⟨span (χ.ω.compose χ.D) - 1, by have := span_pos hF₀; omega⟩
  have hNH : span H = N + 1 := (span_eq_of_cellSchur_eq hF₀ hH hEq₀).symm.trans hNF
  obtain ⟨s₀, t₀, hph⟩ := hωn.exists_phases
  have hp : 2 ≤ χ.ω.period := by
    have hpCast := hχ.1.2.2.2.period_toNat_cast
    rw [← hpCast]
    exact_mod_cast hχ.1.two_le_period
  obtain ⟨hM, hw, hwp, hFspan, hHspan, -⟩ := ordinary_one_tail_original_grid hχ hmix.1 hI hH hs
  have hord := ordinary_private_stationary_of_bias hωn hp hph hχ.1.1 hI hM hH hEq₀ hNF hNH
    (privateAvgGradient χ H hH hNH)
    (fun q hq => by
      simp only [privateAvgGradient]
      ring)
    (hex F H χ hχ hH hs hI hmix hshape hH hNH)
  exact mixed_private_stationary_of_ordinary hH hHspan hwp hord turn

/-- **The balanced branch of the private stationarity on the covered charts.** -/
theorem mixedBalancedStationaryCovered : MixedBalancedStationaryCovered :=
  mixedBalancedStationaryCovered_of_excluded
    (fun F H χ hχ hH hs hI hmix hshape {_N} hH' hNH =>
      mixed_private_excluded_covered F H χ hχ hH hs hI hmix hshape hH' hNH)

/-- **The mixed chart exit, with the charts outside the covered shapes as the only premise.** -/
theorem ribbonMixedChartExit_of_uncovered (hunc : RibbonMixedUncoveredExit) :
    RibbonMixedChartExit :=
  ribbonMixedChartExit_of_covered mixedBalancedStationaryCovered hunc

end SkewRestorationBash
