/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Exit.CellsInteriorEmpty

/-!
# The interior head words by grid kind

A grid is free when no high child starts at it or at the previous grid.  The head words at free
grids are the content of the free-head theorem; at the other grids the head interval is occupied
by an endpoint of a high child.
-/

namespace SkewRestorationClock

open SkewGluing SkewAreaInduction
open SkewCoframeRigidity.Coframe (rowPos colPos)

/-- A high child of the mate starts at grid `j`. -/
def CellsStartsAt (H : Diagram) (ω : MarkedInner) (j : ℕ) : Prop :=
  PlacedPositiveComponent (chartBeta H) (j * ω.period.toNat)
    (j * ω.period.toNat + (ω.period.toNat + ω.width))

/-- The head words at one grid. -/
def CellsHeadWordsAt (H : Diagram) (ω : MarkedInner) (s t : ℤ) (j : ℕ) : Prop :=
  ∀ r : ℤ, 0 < r → r ≤ ω.widthZ →
    (r ∉ holesB ω.case s t → Xw H ((j : ℤ) * ω.period + r) = Xw ω.E r) ∧
    (r ∉ holesA ω.case s t → Yw H ((j : ℤ) * ω.period + r) = Yw ω.E r)

/-- Head words at free grids: no child of the mate starts at the grid or the one before. -/
def CellsHeadsFree (n : ℕ) : Prop :=
  ∀ (F H : Diagram) (χ : Chart), CellsSetting n F H χ →
    ∀ ω, CellsMarkData H χ ω → CellsCentralWords H χ ω → 0 < ω.widthZ → ∀ s t, ω.HasPhases s t →
      ∀ j : ℕ, 1 ≤ j → j < span χ.D → ¬ CellsStartsAt H ω (j - 1) → ¬ CellsStartsAt H ω j →
        CellsHeadWordsAt H ω s t j

/-- Head words at grids whose head interval is occupied by an endpoint of a high child. -/
def CellsHeadsOccupied (n : ℕ) : Prop :=
  ∀ (F H : Diagram) (χ : Chart), CellsSetting n F H χ →
    ∀ ω, CellsMarkData H χ ω → CellsCentralWords H χ ω → 0 < ω.widthZ → ∀ s t, ω.HasPhases s t →
      ∀ j : ℕ, 1 ≤ j → j < span χ.D → (CellsStartsAt H ω (j - 1) ∨ CellsStartsAt H ω j) →
        CellsHeadWordsAt H ω s t j

/-- The interior head words at positive width follow from the free and the occupied grids. -/
theorem cellsHeadsInteriorPos_of_split {n : ℕ} (hF : CellsHeadsFree n)
    (hO : CellsHeadsOccupied n) : CellsHeadsInteriorPos n := by
  intro F H χ hset ω hω hcen hw s t hph j r hj1 hj hr0 hrw
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, j = k := ⟨j.toNat, (Int.toNat_of_nonneg (by omega)).symm⟩
  have hk1 : 1 ≤ k := by omega
  have hkM : k < span χ.D := by exact_mod_cast hj
  by_cases h : CellsStartsAt H ω (k - 1) ∨ CellsStartsAt H ω k
  · exact hO F H χ hset ω hω hcen hw s t hph k hk1 hkM h r hr0 hrw
  · exact hF F H χ hset ω hω hcen hw s t hph k hk1 hkM (fun h' => h (Or.inl h'))
      (fun h' => h (Or.inr h')) r hr0 hrw

end SkewRestorationClock
