/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.OrdinaryConnectedWindowWords

/-!
# The occupied atlas of an original marked window

The occupied affine receipt retains the same literal ranges as the original
window extraction. This comparison uses those ranges directly; it does not
try to recover the same flags by comparing ambient gauges a second time.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewGluing
open SkewCofactorIndependence (BetaDiagram)
open SkewAreaInduction (PhysicalCoframeField)
open Polynomial

variable {w : ℕ}
local notation "Seat" => Fin (w + 1)
local notation "Low" => markedCapLowerField w
local notation "Mat" => Matrix Seat Seat PhysicalCoframeField

/-- The actual original window either is regular at the selected pole, or
has a connected affine receipt whose full two flag lists belong to that
same original window. The matrix and corner are retained in the original
whole field as well as in the physical residue field. -/
theorem ordinary_original_window_with_connected_atlas {N M p j : ℕ} (D : NoTailRead N)
    (hN : N + 1 = M * p + w) (hw : 0 < w) (hp : w < p)
    (cuts : OrdinaryRibbonGridCuts D.diagram M p w) (hj : 0 < j) (hjM : j < M)
    (A : OneTailActualCap D.diagram w) (α : Low) (hJ : j * p + (w + 1) ≤ N + 1) :
    let g := liveCapGaugeResidue α A.lowerInverse A.no_zero
    ∃ P : Mat, P.map positiveRawEmbedding = oneTailBand D p w j ∧
      ((HasClearedLiveMatrix (noTailTopEval w) α (oneTailBand D p w j) 0 ∧
        HasClearedLiveMatrix (markedCapRawEval w) α P 0) ∨
      ∃ (S : SecondPoleBorderReceipt (w := w) α g P) (B : BetaDiagram (S.size + 1)),
        OccupiedWindowIncidence D hJ S ∧ ConnectedWindowFlags (w := w) (a := j * p) D B ∧
        Nonempty (ConnectedMarkedPole (w := w) B g α P) ∧
        oneTailBand D p w j 0 (Fin.last w) = -(noTailTopEval w (X - C α))⁻¹) := by
  intro g
  obtain ⟨P, hP, o, hFlags⟩ := ordinary_second_pole_actual_window_with_incidence
    D hN hw hp cuts hj hjM A α hJ
  refine ⟨P, hP, ?_⟩
  cases o with
  | regular hC hPhysical => exact Or.inl ⟨hC, hPhysical⟩
  | occupied _ _ _ _ _ _ hCorner S =>
    have hi : OccupiedWindowIncidence D hJ S :=
      OccupiedWindowIncidence.of_ranges D hJ S hFlags.1 hFlags.2
    obtain ⟨B, hr, hc, hB⟩ := ordinary_connected_atlas_of_occupied_window hw S
    have hClosed := ordinary_occupied_window_flags_of_atlas D hJ
      (Nat.mul_pos hj (by omega)) S hi B hr hc ⟨rfl, HEq.rfl⟩
    exact Or.inr ⟨S, B, hi, hClosed, hB, hCorner⟩

end SkewRestorationBash
