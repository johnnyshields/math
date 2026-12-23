/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Grid/FreeActionTurnedFinal.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Grid.FreeActionTurnedChild
import SkewRestorationClock.Grid.GriddedQuotient

/-!
# The turned head interior to a component: the gridding from the trial

Formalizes `shields-2026-skew-restoration-clock.tex`, «Compensated inputs and the last column»
(`lem:free-action`, second sentence) with `lem:calibration` and `lem:strip`.

`headDev_turned_interior_of_trial`: `headDev_turned_interior_of_chart` with `hG` replaced by the
calibrated ratio of a trial: the turned ratio `ratioM P (ω ∘ T)` gridded below `k p + w + 1` (given
below `t p + 1` by `lem_calibration_chart_source_ext`), the component's profile `Y` the profile of a
composite `ω ∘ D` (`cellProfile (ω ∘ D) = ⟨_, Y⟩`, the words of `ChildData`), and a row outer `R`
longer than `D` and `T`.

Sorry-free.
-/

namespace SkewRestorationClock.Grid

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Windows
  SkewRestorationClock.Ribbon SkewRestorationClock.Words SkewRestorationClock.Strip
  SkewRestorationClock.Cell SkewRestorationClock.Compensation SkewRestorationClock.Domino
  PowerSeries Matrix

set_option maxHeartbeats 1600000

theorem headDev_turned_interior_of_trial {n p w a g y k : ℕ} (P : Profile n) (hgy : g < y)
    (hy : y ≤ Prof.span P) (hpc : IsPosComp (profRows P, profCols P) g y)
    (hS : g + p ≤ y) (hwp : w < p)
    (cwT : IsCut (antiT (Prof.properPaddedInverse P)) (w + 1))
    (cpT : IsCut (antiT (Prof.properPaddedInverse P)) p)
    (hC : ∀ c, 1 ≤ c → c < p → (c ∈ profCols P ↔ g + c ∈ profCols P))
    (hI : ∀ c, c < p → (c ∈ profRows P ↔ g + c ∈ profRows P))
    (hCT : ∀ c, 1 ≤ c → c < p → (Prof.span P - c ∈ profRows P ↔ y - c ∈ profRows P))
    (hIT : ∀ c, c < p → (Prof.span P - c ∈ profCols P ↔ y - c ∈ profCols P))
    (hk : a * p = (Prof.span P - y) + k * p) (hkw : k * p + w ≤ y - g)
    (χY : Chart) (hχY : IsProperLegalOfPitch χY p) (hchY : χY.IsChartOf (compProfile hpc).cells)
    (hwY : χY.ω.width = w) (hk1 : 1 ≤ k) (hkD : k < span χY.D)
    {ω : MarkedInner} (hω : ω.IsLegal) (hper : ω.period = p) (hf : 2 ≤ p)
    {D T R : Diagram} {l M N : ℕ} (hD : IsConnectedSkew D) (hT : IsConnectedSkew T)
    (hR : IsConnectedSkew R) (hspD : span D = l) (hspT : span T = M) (hspR : span R = N)
    (hlN : l < N) (hMN : M < N) (hRrow : ∀ i, 1 ≤ i → i ≤ N → wordY R i = 0)
    (e : cellProfile (ω.compose D) = ⟨_, compProfile hpc⟩)
    (hn₁ : k * p + w + 1 ≤ l * p) (hn₂ : k * p + w + 1 ≤ M * p)
    (hratio : GriddedBelow p (k * p + w + 1) (ratioM P (ω.compose T))) :
    Cell.headDev (antiT (Prof.properPaddedInverse P)) p w a = 0 := by
  have hgy' := hgy
  set Y := compProfile hpc with hYdef
  have hsY : Prof.span Y = y - g := span_compProfile (h := hpc)
  have hcut := cuts_of_posComp P hgy hy hpc
  have hcomp := compData_of_posComp P hgy hy hpc hcut.1 hcut.2
  have hR' := compData_rev hcomp
  have hrevy : ((⟨y, by omega⟩ : Fin (Prof.span P + 1)).rev : ℕ) = Prof.span P - y := by
    simp only [Fin.val_rev]; omega
  have hblk := blk_antiT (compInv (Prof.properPaddedInverse P) (⟨g, by omega⟩ : Fin (Prof.span P + 1))
      (⟨y, by omega⟩ : Fin (Prof.span P + 1))) (a := g) (a' := Prof.span P - y)
      (ℓ := Prof.span Y + 1) (by omega)
  have hlocal' : Operators.blk (compInv (antiT (Prof.properPaddedInverse P))
      (⟨y, by omega⟩ : Fin (Prof.span P + 1)).rev (⟨g, by omega⟩ : Fin (Prof.span P + 1)).rev)
      ((⟨y, by omega⟩ : Fin (Prof.span P + 1)).rev : ℕ)
      ((⟨y, by omega⟩ : Fin (Prof.span P + 1)).rev : ℕ) (Prof.span Y + 1) =
      antiT (Prof.properPaddedInverse Y) := by
    rw [hrevy, compInv_antiT, hblk, blk_compInv_eq P hgy hy hpc]
  have hyS : ((⟨g, by omega⟩ : Fin (Prof.span P + 1)).rev : ℕ) =
      ((⟨y, by omega⟩ : Fin (Prof.span P + 1)).rev : ℕ) + Prof.span Y := by
    simp only [Fin.val_rev]; omega
  have hcU : ∀ j, j ≤ Prof.span Y →
      coeff j (compU jtSeries (antiT (Prof.properPaddedInverse P))
        (⟨y, by omega⟩ : Fin (Prof.span P + 1)).rev (⟨g, by omega⟩ : Fin (Prof.span P + 1)).rev) =
      coeff j (unitU (Prof.span Y) (antiT (Prof.properPaddedInverse Y)) jtSeries) := by
    intro j hj
    rw [compU_eq_unitU_block hR' hyS j hj, hlocal']
  have hq := gridded_quotient_of_strip hω hper hf hD hT hR hspD hspT hspR hlN hMN hRrow Y e
    (U' := unitU (Prof.span P) (antiT (Prof.properPaddedInverse P)) jtSeries)
    (by rw [constantCoeff_turnedUnit P]; exact one_ne_zero) hn₁ hn₂ hratio
  have hG : GriddedBelow p (k * p + w + 1)
      (compU jtSeries (antiT (Prof.properPaddedInverse P))
          (⟨y, by omega⟩ : Fin (Prof.span P + 1)).rev (⟨g, by omega⟩ : Fin (Prof.span P + 1)).rev *
        (uSer jtSeries (antiT (Prof.properPaddedInverse P)))⁻¹) := by
    refine GriddedBelow.of_agree hq ?_
    rw [uSer_eq_unitU]
    refine AgreeBelow.mul (fun j hj => hcU j (by omega)) (AgreeBelow.refl _ _)
  exact headDev_turned_interior_of_chart P hgy hy hpc hS hwp cwT cpT hC hI hCT hIT hk hG hkw χY
    hχY hchY hwY hk1 hkD

end SkewRestorationClock.Grid
