import SkewRestorationBash.Exit.CellsHeadsDouble
import SkewRestorationBash.Exit.CellsRestrictedExit
import SkewRestorationBash.Exit.CellsCarriedNative

/-!
# Free-grid head words for carried marks, by grid kind

The exit consumes `CellsHeadsFreeForNative`, which hands the head words the carried mark: the mark of
`cellsCentral_carried_native` has the source's case, phases and overlap words (`carried_native_data`),
and only for such a mark are the head words at a free grid those of the inner.  An unrestricted `ω` with
`CellsMarkData` fixes the period, width and `ω.E = Y` but not the case or the overlap, so the head
words off the holes of its own case are not a statement about the mate.  The split of a free grid into
double-free and singly-free is the one of `cellsHeadsFree_of_split`, restated with the carried mark.
-/

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction

/-- Head words at the grids free in the mate **and** in its half-turn, for carried marks. -/
def CellsHeadsDoubleFreeCarried (n : ℕ) : Prop :=
  ∀ (F H : Diagram) (χ : Chart), CellsSetting n F H χ →
    ∀ ω, CellsMarkData H χ ω → CellsCentralWords H χ ω → CellsCarriedNative χ ω → 0 < ω.widthZ →
      ∀ s t, ω.HasPhases s t →
      ∀ j : ℕ, 1 ≤ j → j < span χ.D → ¬ CellsStartsAt H ω (j - 1) → ¬ CellsStartsAt H ω j →
        ¬ CellsStartsAt (rotate H) ω (j - 1) → ¬ CellsStartsAt (rotate H) ω j →
          CellsHeadWordsAt H ω s t j

/-- Head words at the grids free in the mate where a full child of the half-turn starts at the grid
or at the previous one, for carried marks. -/
def CellsHeadsSinglyFreeCarried (n : ℕ) : Prop :=
  ∀ (F H : Diagram) (χ : Chart), CellsSetting n F H χ →
    ∀ ω, CellsMarkData H χ ω → CellsCentralWords H χ ω → CellsCarriedNative χ ω → 0 < ω.widthZ →
      ∀ s t, ω.HasPhases s t →
      ∀ j : ℕ, 1 ≤ j → j < span χ.D → ¬ CellsStartsAt H ω (j - 1) → ¬ CellsStartsAt H ω j →
        (CellsStartsAt (rotate H) ω (j - 1) ∨ CellsStartsAt (rotate H) ω j) →
          CellsHeadWordsAt H ω s t j

/-- **The free-grid head words of `CellsHeadsFreeForNative` from the double-free and singly-free
cases.**
The restriction `P` on the source mark is carried through unchanged. -/
theorem cellsHeadsFreeFor_of_split {P : MarkedInner → Prop} {n : ℕ}
    (hD : CellsHeadsDoubleFreeCarried n) (hS : CellsHeadsSinglyFreeCarried n) :
    CellsHeadsFreeForNative P n := by
  intro F H χ hset _ ω hω hcen hcar hw s t hph j hj1 hjM h1 h2
  by_cases h : CellsStartsAt (rotate H) ω (j - 1) ∨ CellsStartsAt (rotate H) ω j
  · exact hS F H χ hset ω hω hcen hcar hw s t hph j hj1 hjM h1 h2 h
  · exact hD F H χ hset ω hω hcen hcar hw s t hph j hj1 hjM h1 h2 (fun h' => h (Or.inl h'))
      (fun h' => h (Or.inr h'))

/-- **The pure-cell exit from the free-grid head and seam words, for every source mark.**
`TopologyChartExitAt` is `TopologyChartExitAtFor` at the trivial restriction. -/
theorem topologyChartExitAt_cells_of_carried_free {n : ℕ} (hJ : JointPackage n)
    (hD : CellsHeadsDoubleFreeCarried n) (hS : CellsHeadsSinglyFreeCarried n)
    (hSeam : CellsSeamsFreeForNative (fun _ => True) n) :
    TopologyChartExitAt (n + 1) .cells := by
  intro F H χ hχ hH hs hn hk
  exact topologyChartExitAtFor_cells_of_free_grids_native (P := fun _ => True) hJ
    (cellsHeadsFreeFor_of_split hD hS) hSeam F H χ hχ hH hs hn hk trivial

end SkewRestorationBash
