/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.AllEastInstance
import SkewRestorationBash.Exit.AllEastMarkedGradientFinal
import SkewRestorationBash.Exit.AllEastOccupancyExits
import SkewRestorationBash.Exit.AllEastWords

/-!
# The marked gradient and the first-row regularity on the concrete all-east chart

`all_east_marked_gradient` and `all_east_cap_edge_hcc` are applied to the parent of lane-one's
concrete chart (`allEastChart`, case (a), `M = 3`) with itself as its mate.  Every entrance binder is
discharged, including that the live bits of the two readings agree at every coarse step.

Sorry-free.
-/

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction SkewRibbonPeriod

/-- The entrance of the all-east exits holds for the concrete chart, with the parent as its mate. -/
theorem allEast_entrance : ∃ s₀ : ℤ,
    AllEastEntrance allEastF allEastChart s₀ 10 := by
  obtain ⟨s, hph, hshort⟩ := allEastMark_phases
  refine ⟨s, allEastChart_isSourceMinimal, allEastF_connected, rfl, allEastD_interior,
    by unfold allEastChart allEastMark; decide +kernel, rfl, hph, hshort,
    (show span allEastF = 10 + 1 by rw [allEastF_span]),
    (show span allEastF = 10 + 1 by rw [allEastF_span]), ?_, allEastChart_allEast⟩
  rintro ⟨j, hj0, hjM, hne⟩
  have hbits := allEastChart_allEast j hj0 hjM
  apply hne
  rw [hbits.1, hbits.2]

/-- **`all_east_marked_gradient` applied to the concrete chart.** -/
theorem allEast_marked_gradient_witness : True := by
  obtain ⟨s₀, hE⟩ := allEast_entrance
  have _ := all_east_marked_gradient allEastF allEastChart s₀ 10 hE allEastF_connected
    (show span allEastF = 10 + 1 by rw [allEastF_span])
  trivial

/-- **`all_east_cap_edge_hcc` applied to the concrete chart.** -/
theorem allEast_cap_edge_hcc_witness : True := by
  obtain ⟨s, hph, hshort⟩ := allEastMark_phases
  have hNF : span allEastF = 10 + 1 := by rw [allEastF_span]
  have hTop : (cellProfile allEastF).2.xi 0 = ((10 + 1 : ℕ) : ℤ) :=
    (SkewRibbonPeriod.span_eq_xi_zero allEastF_connected).symm.trans (by exact_mod_cast hNF)
  have _ := all_east_cap_edge_hcc (χ := allEastChart) (H := allEastF) (N := 10)
    allEastChart_isSourceMinimal (by unfold allEastChart allEastMark; decide +kernel) rfl
    allEastD_interior hph hshort allEastF_connected hNF hTop allEastF_connected rfl hNF hTop
    allEastChart_allEast
  trivial

/-- **The interior marked stationarity of the mate holds with no premise.** -/
theorem allEastMarkedStationary_unconditional : AllEastMarkedStationary :=
  allEastMarkedStationary_of_gradient all_east_marked_gradient

/-- **The all-east interior defect** (`M ≥ 3`, `c ≤ d`) with no premise beyond the entrance. -/
theorem all_east_interior_E_zero_unconditional {H : Diagram} {χ : Chart} {s₀ : ℤ} {N : ℕ}
    (hE : AllEastEntrance H χ s₀ N) (hM3 : 3 ≤ span χ.D) (hH : IsConnectedSkew H)
    (hNH : span H = N + 1) :
    ∃ c : Fin (χ.ω.width + 1), 0 < c.val ∧ c.val < χ.ω.width ∧
      (c.val ≤ χ.ω.width - c.val →
        dropFirstRow
          (oneTailBand (oneTailOriginalRead H hH hNH false) χ.ω.period.toNat χ.ω.width 1 -
            oneTailBand (oneTailOriginalRead H hH hNH false) χ.ω.period.toNat χ.ω.width 0) =
          0) :=
  all_east_interior_E_zero_of_gradient' all_east_marked_gradient hE hM3 hH hNH

end SkewRestorationBash
