/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.MaximalPacketProjection

/-!
# Multiset form of the maximal-packet matching

`maximal_original_packet_matching` returns a relation between the two index sets.  Consumers
of the several-component exit need the equality of the two multisets of
(distance, regular residue) pairs, and of each coordinate separately.
-/

namespace SkewRestorationBash

open CornerGluing MvPolynomial SkewCornerDescent SkewCornerDescent.Matrix
open SkewCornerDescent.Matrix.SelectedCoordinate

/-- The multisets of (distance, regular residue) pairs of two original wholes agree at the
selected maximal prime. -/
theorem maximal_original_packet_multiset_eq {Y : Diagram} {hY : IsConnectedSkew Y}
    (c : SelectedCoordinate Y hY) {n m : ℕ} (P : Profile n) (Q : Profile m)
    (hP : 0 < originalSelectedCount (hD := hY) P)
    (hQ : 0 < originalSelectedCount (hD := hY) Q)
    (hPmax : ∀ A ∈ edgeComponents (diagramInterior P.cells), span A ≤ (c.top : ℕ))
    (hQmax : ∀ A ∈ edgeComponents (diagramInterior Q.cells), span A ≤ (c.top : ℕ))
    (hwhole : P.schur = Q.schur) :
    (Finset.univ.val.map fun i => (originalHessenbergDistance (hD := hY) P i i,
      c.regularResidue (c.originalHessenbergResponse P i i))) =
    (Finset.univ.val.map fun i => (originalHessenbergDistance (hD := hY) Q i i,
      c.regularResidue (c.originalHessenbergResponse Q i i))) := by
  have h := maximal_original_packet_matching c P Q hP hQ hPmax hQmax hwhole
  exact Multiset.rel_eq.mp (Multiset.rel_map.mpr h)

/-- The multisets of actual Hessenberg distances of the retained packet agree. -/
theorem maximal_original_packet_distance_multiset_eq {Y : Diagram} {hY : IsConnectedSkew Y}
    (c : SelectedCoordinate Y hY) {n m : ℕ} (P : Profile n) (Q : Profile m)
    (hP : 0 < originalSelectedCount (hD := hY) P)
    (hQ : 0 < originalSelectedCount (hD := hY) Q)
    (hPmax : ∀ A ∈ edgeComponents (diagramInterior P.cells), span A ≤ (c.top : ℕ))
    (hQmax : ∀ A ∈ edgeComponents (diagramInterior Q.cells), span A ≤ (c.top : ℕ))
    (hwhole : P.schur = Q.schur) :
    (Finset.univ.val.map fun i => originalHessenbergDistance (hD := hY) P i i) =
    (Finset.univ.val.map fun i => originalHessenbergDistance (hD := hY) Q i i) := by
  have h := congrArg (Multiset.map Prod.fst)
    (maximal_original_packet_multiset_eq c P Q hP hQ hPmax hQmax hwhole)
  simpa only [Multiset.map_map, Function.comp_def] using h

end SkewRestorationBash
