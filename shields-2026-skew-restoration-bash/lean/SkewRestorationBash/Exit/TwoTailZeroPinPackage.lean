/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.RibbonOrdinaryTwoTailBalancedAssembly

/-!
# A two-tail sector in which every interior pin is zero in both readings, from its word package

In any two-tail sector whose source is balanced with no live site, the private stationarity and the
chart of the mate follow from one statement about the words of the mate: a connected overlap `U`
of the width of the mark, with slots `x`, `y`, whose first window deletes the row slot `x`, whose
last window deletes the column slot `y`, and at every interior pin the words of the mate are those
of `U` with the slot pair deleted.  The spanning sector produces that package from its zero head
(`tts_allEast_calibration_zero`); a sector with a split zero board needs only its own package.  The
cap log-gradient route and the chart consumer do not use the spanning hypothesis.

Sorry-free.
-/

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction

/-- **The word package of a zero-pin sector.** -/
def tts_ZeroPinPackage (H : Diagram) (χ : Chart) : Prop :=
  ∃ (U : Diagram) (x y : ℤ), IsConnectedSkew U ∧ span U = χ.ω.width ∧
    0 < x ∧ x ≤ χ.ω.width ∧ 0 ≤ y ∧ y < χ.ω.width ∧
    OrdinaryCapCalibratedWords H U (span χ.D) χ.ω.period.toNat χ.ω.width x y ∧
    ∀ j : ℕ, 0 < j → j < span χ.D → ∀ c : ℕ, c ≤ χ.ω.width →
      Xw H ((j * χ.ω.period.toNat + c : ℕ) : ℤ) =
          Xw U (c : ℤ) - (if (c : ℤ) = x then 1 else 0) ∧
        Yw H ((j * χ.ω.period.toNat + c : ℕ) : ℤ) =
          Yw U (c : ℤ) - (if (c : ℤ) = y then 1 else 0)

/-- **Private stationarity of the mate in a zero-pin sector, from its word package.** -/
theorem tts_zeroPin_private_of_package {H : Diagram} {χ : Chart} {N : ℕ} {s t : ℤ}
    (hχ : χ.IsSourceMinimal (χ.ω.compose χ.D)) (hW : χ.ω.W.Nonempty) (hHH : χ.ω.case = .a)
    (hI : SkewRibbonPeriod.interior χ.D = ∅) (hH : IsConnectedSkew H)
    (hs : cellSchur (χ.ω.compose χ.D) = cellSchur H) (hph : χ.ω.IsPhases s t)
    (hNF : span (χ.ω.compose χ.D) = N + 1) (hNH : span H = N + 1)
    (hz0 : ∀ j : ℕ, 0 < j → j < span χ.D → ordinarySourceLiveBit χ.D j = false)
    (hz1 : ∀ j : ℕ, 0 < j → j < span χ.D → ordinarySourceLiveBit (rotate χ.D) j = false)
    (hpkg : tts_ZeroPinPackage H χ) :
    OrdinaryPrivateStationary H χ.ω.period.toNat χ.ω.width := by
  obtain ⟨U, x, y, hU, hUw, hx0, hxw, hy0, hyw, hcal, hzero⟩ := hpkg
  have hna : ∀ j, 0 < j → j < span χ.D →
      ordinarySourceLiveBit χ.D j = ordinarySourceLiveBit (rotate χ.D) j := fun j hj hjM => by
    rw [hz0 j hj hjM, hz1 j hj hjM]
  obtain ⟨a, t', V, Z, Vo, Zo, hgF, hgR, ha, ht', hxU, hyU, hV, hZr, hZc, hVo, hZo, hVt, hZt, hVt',
      hZt', hbands⟩ :=
    tts_pin_bands_of_words hχ hW hI hH hs hNF hNH hna hU hUw hx0 hxw hy0 hyw hcal
      (fun j hj hjM c hc => ⟨fun h => absurd (hz0 j hj hjM) (by simp [h]),
        fun _ => hzero j hj hjM c hc⟩)
  refine tts_spanning_private_of_bands hχ hW hHH hI hH hs hph hNF hNH V Z Vo Zo hgF hgR hU hUw
    hcal ha ht' hxU hyU hV hZr hZc hVo hZo hZt 0 (fun _ => 0) ?_
  intro k hk hkM
  obtain ⟨b1, b2⟩ := (hbands k hk hkM).2 (hz0 k hk hkM)
  simp only [smul_zero, sub_zero]
  exact ⟨b1, b2⟩

/-- **The chart of the mate in a zero-pin sector, from its word package.** -/
theorem tts_zeroPin_chart_of_package {H : Diagram} {χ : Chart} {N : ℕ} {s t : ℤ}
    (hχ : χ.IsSourceMinimal (χ.ω.compose χ.D)) (hW : χ.ω.W.Nonempty) (hHH : χ.ω.case = .a)
    (hI : SkewRibbonPeriod.interior χ.D = ∅) (hH : IsConnectedSkew H)
    (hs : cellSchur (χ.ω.compose χ.D) = cellSchur H) (hph : χ.ω.IsPhases s t)
    (hNF : span (χ.ω.compose χ.D) = N + 1) (hNH : span H = N + 1)
    (hz0 : ∀ j : ℕ, 0 < j → j < span χ.D → ordinarySourceLiveBit χ.D j = false)
    (hz1 : ∀ j : ℕ, 0 < j → j < span χ.D → ordinarySourceLiveBit (rotate χ.D) j = false)
    (hpkg : tts_ZeroPinPackage H χ) :
    ∃ ψ : Chart, ψ.IsProperLegal ∧ ψ.IsChartOf H ∧ ψ.ω.W.Nonempty ∧
      ψ.period = (χ.ω.period.toNat : ℤ) := by
  have hpriv := tts_zeroPin_private_of_package hχ hW hHH hI hH hs hph hNF hNH hz0 hz1 hpkg
  obtain ⟨U, x, y, hU, hUw, hx0, hxw, hy0, hyw, hcal, hzero⟩ := hpkg
  have hgrid := ordinary_one_tail_original_grid hχ hW hI hH hs
  dsimp only at hgrid
  obtain ⟨hM, hw, hp, -, hN, -, -, hc, -⟩ := hgrid
  have hpins : OrdinaryPinWords H U (span χ.D) χ.ω.period.toNat χ.ω.width x y := by
    intro j hj hjM c hc0 hcw
    lift j to ℕ using hj.le
    lift c to ℕ using hc0
    have hj0 : 0 < j := by exact_mod_cast hj
    have hjM' : j < span χ.D := by exact_mod_cast hjM
    have hc' : c ≤ χ.ω.width := by exact_mod_cast hcw
    right
    have e : (j : ℤ) * (χ.ω.period.toNat : ℤ) + (c : ℤ) =
        ((j * χ.ω.period.toNat + c : ℕ) : ℤ) := by push_cast; ring
    rw [e]
    exact hzero j hj0 hjM' c hc'
  obtain ⟨η, hη, hηH, hper, hWeq, -⟩ := ordinary_chart_of_cap_head_private_words hH hU hM hw hp hN
    hUw hc hx0 hxw hy0 hyw hcal.1 hcal.2 hpins hpriv
  refine ⟨η, hη, hηH, ?_, hper⟩
  rw [hWeq]
  exact hU.2.1.image _

/-- **The word package of the split-zero sector.**  A source with both tails, a nonspanning native
zero board and every interior pin zero in both readings has a mate with the word package of a
zero-pin sector.  This is the statement the split-zero geometry has to prove. -/
def tts_SplitZeroPackageExit : Prop :=
  ∀ (H : Diagram) (χ : Chart) (N : ℕ) (s t : ℤ),
    χ.IsSourceMinimal (χ.ω.compose χ.D) → χ.ω.W.Nonempty → χ.ω.case = .a →
    SkewRibbonPeriod.interior χ.D = ∅ → IsConnectedSkew H →
    cellSchur (χ.ω.compose χ.D) = cellSchur H → χ.ω.IsPhases s t → TwoTailSector χ.ω s t →
    span (χ.ω.compose χ.D) = N + 1 → span H = N + 1 →
    (∀ j : ℕ, 0 < j → j < span χ.D → ordinarySourceLiveBit χ.D j = false) →
    (∀ j : ℕ, 0 < j → j < span χ.D → ordinarySourceLiveBit (rotate χ.D) j = false) →
    tts_ZeroPinPackage H χ

/-- **The split-zero exit from the word package of the split-zero sector.** -/
theorem tts_splitZero_exit_of_package (hpkg : tts_SplitZeroPackageExit) :
    tts_RibbonOrdinarySplitZeroLowerHHExit := by
  intro F H χ s t hχ hH hEq hI hW hHH hph hTT hna hlive
  classical
  have hω : χ.ω.IsLegalNonempty := ⟨hχ.1.2.2.2, hW⟩
  obtain ⟨v, hv⟩ := hχ.2.1
  have htr : F = translate v (χ.ω.compose χ.D) := hv
  have hc : χ.IsSourceMinimal (χ.ω.compose χ.D) :=
    (Chart.isSourceMinimal_translate_iff χ (χ.ω.compose χ.D) v).mp (by rwa [← htr])
  have hEq₀ : cellSchur (χ.ω.compose χ.D) = cellSchur H := by
    rwa [htr, cellSchur_translate] at hEq
  have hF₀ : IsConnectedSkew (χ.ω.compose χ.D) := hω.1.isConnectedSkew_compose hχ.1.1
  have hNH : span H = (span H - 1) + 1 := by have := span_pos hH; omega
  have hNF₀ : span (χ.ω.compose χ.D) = (span H - 1) + 1 := by
    rw [span_eq_of_cellSchur_eq hF₀ hH hEq₀]; exact hNH
  have hz0 : ∀ j : ℕ, 0 < j → j < span χ.D → ordinarySourceLiveBit χ.D j = false := by
    intro j hj hjM
    cases h : ordinarySourceLiveBit χ.D j
    · rfl
    · exact absurd ⟨j, hj, hjM, h⟩ hlive
  have hz1 : ∀ j : ℕ, 0 < j → j < span χ.D →
      ordinarySourceLiveBit (rotate χ.D) j = false := fun j hj hjM => by
    by_contra h
    exact hna ⟨j, hj, hjM, by rw [hz0 j hj hjM]; simpa using Ne.symm h⟩
  obtain ⟨ψ, h1, h2, h3, -⟩ := tts_zeroPin_chart_of_package hc hW hHH hI hH hEq₀ hph hNF₀ hNH hz0
    hz1 (hpkg H χ _ s t hc hW hHH hI hH hEq₀ hph hTT hNF₀ hNH hz0 hz1)
  exact ⟨ψ, h1, h2, h3⟩

/-- **The empty-interior topology exit, from the split-zero word package and the mixed exit.** -/
theorem topologyChartExitAt_empty_of_splitZeroPackage_mixed (n : ℕ)
    (hpkg : tts_SplitZeroPackageExit) (hmix : RibbonMixedChartExit) :
    TopologyChartExitAt n .empty :=
  topologyChartExitAt_empty_of_splitZero_mixed n (tts_splitZero_exit_of_package hpkg) hmix

end SkewRestorationBash
