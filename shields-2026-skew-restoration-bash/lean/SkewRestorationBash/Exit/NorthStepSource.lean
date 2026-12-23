/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.RibbonOrdinaryAsymNorthStep
import SkewRestorationBash.Exit.RibbonOrdinaryAsymSourceBits

/-!
# A north step is a live site of the source (`lem:ordinary-live-cap`)

For a ribbon outer, a north step is a position `k` with `wordA = 1`, which is the word `Xw`; the
position is then a live source pin, and `source_live_pin_corner` gives the occupied corner of the
source band with the exact value of the mark.
-/

namespace SkewRestorationBash

open SkewGluing SkewRibbonPeriod

/-- A north step of a ribbon outer is a position with `Xw D k = 1`, that is a live source bit. -/
theorem northStep_liveBit {D : Diagram} (hD : IsConnectedSkew D) (hI : interior D = ∅)
    (hN : NorthStep D) : ∃ k : ℕ, 0 < k ∧ k < span D ∧ ordinarySourceLiveBit D (k : ℤ) = true := by
  obtain ⟨k, h1, h2, hk⟩ := hN
  refine ⟨k.toNat, by omega, by omega, ?_⟩
  have hk' : ((k.toNat : ℕ) : ℤ) = k := Int.toNat_of_nonneg (by omega)
  have h1' : (1 : ℤ) ≤ ((k.toNat : ℕ) : ℤ) := by omega
  have h2' : ((k.toNat : ℕ) : ℤ) < (span D : ℤ) := by omega
  unfold ordinarySourceLiveBit
  apply decide_eq_true
  rw [Xw_of_mem h1' h2', ← words_eq_of_ribbon hD hI h1' h2', hk']
  exact hk

/-- **A north step is a live site of the source.**  If the ribbon outer of a source-minimal chart
has a north step, some interior window of the source band has its top corner occupied, with the
exact value `−χ⁻¹` of the mark.  This is the paper's "A north step of the ribbon outer is a live
site of the source". -/
theorem northStep_live_source_corner {F : Diagram} {χ : Chart} {N : ℕ}
    (hχ : χ.IsSourceMinimal F) (hW : χ.ω.W.Nonempty) (hHH : χ.ω.case = .a)
    (hI : SkewRibbonPeriod.interior χ.D = ∅) {s t : ℤ} (hph : χ.ω.IsPhases s t)
    (hF : IsConnectedSkew F) (hNF : span F = N + 1)
    (hN : N + 1 = span χ.D * χ.ω.period.toNat + χ.ω.width)
    (cF : OrdinaryRibbonGridCuts F (span χ.D) χ.ω.period.toNat χ.ω.width)
    (hNorth : NorthStep χ.D) :
    ∃ j : ℕ, 0 < j ∧ j < span χ.D ∧
      oneTailBand (oneTailOriginalRead F hF hNF false) χ.ω.period.toNat χ.ω.width j 0
          (Fin.last χ.ω.width) = -(noTailPanelMonic (cellProfile χ.ω.W).2)⁻¹ ∧
      oneTailBand (oneTailOriginalRead F hF hNF false) χ.ω.period.toNat χ.ω.width j 0
          (Fin.last χ.ω.width) ≠ 0 := by
  obtain ⟨j, hj, hjM, hlive⟩ := northStep_liveBit hχ.1.1 hI hNorth
  exact ⟨j, hj, hjM, source_live_pin_corner hχ hW hHH hI hph hF hNF hN cF hj hjM hlive⟩

end SkewRestorationBash
