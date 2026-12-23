/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.OrdinaryBalancedPrivateResidues

/-!
# A raw private entry at an offset above the span of the prime is regular at the prime

A literal raw private inverse entry `(i, j)` of a read is either zero, or an entry of the intrinsic
inverse of the placed component that starts at `i`, whose window contains `j`.  Such a component
has span at least `j - i`.  At a selected prime of span smaller than `j - i` the component has a
different Schur function from the prime, so the entry is regular there.

Sorry-free.
-/

namespace SkewRestorationBash

open SkewGluing
open SkewCornerDescent.Matrix
open SkewCornerDescent.Matrix.SelectedCoordinate
open SkewAreaInduction (profileBetaDiagram profileBetaDiagram_span)
open SkewRibbonPeriod (betaX betaY)
open SkewCoframeRigidity.Coframe

variable {N : ℕ}

private theorem placed_start_pos {H : NoTailRead N} {a b : ℕ}
    (h : PlacedPositiveComponent (profileBetaDiagram (cellProfile H.diagram).2) a b) : 0 < a := by
  obtain ⟨m, E, _, hEn, _, _, _, e, _, hc⟩ := h
  have hl : E.col (Fin.last m) = 0 := hEn
  have hcol := hc (Fin.last m)
  have hp := colPos_pos (profileBetaDiagram (cellProfile H.diagram).2) (e (Fin.last m)).val
  omega

open scoped Classical in
/-- **A raw private entry at an offset above the span of the selected prime is regular.** -/
theorem ordinary_private_raw_regular_of_span_lt {D : CornerGluing.Diagram}
    {hD : CornerGluing.IsConnectedSkew D}
    (c : SelectedCoordinate D hD) (H : NoTailRead N) (hH : IsConnectedSkew H.diagram)
    (i j : Fin (N + 1)) (hij : i.val + CornerGluing.span D < j.val) :
    ∃ z : c.RegularRing, privatePhysicalLocal c z = ordinaryPrivateRaw H i j := by
  classical
  by_cases hPos : ordinaryPositiveSeat H.diagram i.val
  · obtain ⟨a, b, hai, hib, hPlaced⟩ := hPos
    have ha := placed_start_pos hPlaced
    obtain ⟨U, hU, hSpan, hb, cL, cR, hWords⟩ :=
      ordinary_placed_private_words H hH ha hPlaced
    by_cases hjb : j.val ≤ b
    · have hne : CornerGluing.cellSchur D hD.1 ≠ (cellProfile U).2.schur := by
        intro h
        have hp : CornerGluing.cellSchur D hD.1 = SkewGluing.cellSchur U :=
          h.trans (cellSchur_of_isConnectedSkew hU).symm
        have hSpan' := congrArg polynomialSpan hp
        rw [SkewRibbonPeriod.cellSchur_eq_corner hU,
          CornerGluing.polynomialSpan_cellSchur hD,
          CornerGluing.polynomialSpan_cellSchur
            (show CornerGluing.IsConnectedSkew U from hU)] at hSpan'
        have hsU : CornerGluing.span U = span U := rfl
        omega
      let v := b - a
      have hW : a + (v + 1) ≤ N + 1 := by dsimp only [v]; omega
      have hR : a + (v + 1) = b + 1 := by dsimp only [v]; omega
      have ht : (cellProfile U).2.xi 0 = (v : ℤ) := by
        rw [← SkewRibbonPeriod.span_eq_xi_zero hU, hSpan]
      let u₀ : Fin (v + 1) := ⟨i.val - a, by dsimp only [v]; omega⟩
      let u₁ : Fin (v + 1) := ⟨j.val - a, by dsimp only [v]; omega⟩
      have h₀ : strideWindow hW u₀ = i := Fin.ext (by change a + (i.val - a) = i.val; omega)
      have h₁ : strideWindow hW u₁ = j := Fin.ext (by change a + (j.val - a) = j.val; omega)
      have hRead := ordinary_private_raw_connected_window H hH ha hW cL
        (by rwa [hR]) hU hSpan ht hWords
      have hEntry := congrArg (fun M : Matrix (Fin (v + 1)) (Fin (v + 1)) CohField =>
        M u₀ u₁) hRead
      change ordinaryPrivateRaw H (strideWindow hW u₀) (strideWindow hW u₁) =
        noTailIntrinsicInverse (cellProfile U).2 ht u₀ u₁ at hEntry
      rw [h₀, h₁] at hEntry
      obtain ⟨z, hz⟩ := ordinary_distinct_private_raw_entry_regular c _ ht hne u₀ u₁
      exact ⟨z, hz.trans hEntry.symm⟩
    · have hZero := ordinary_private_raw_cut H cR i j (by omega) (by omega)
      exact ⟨0, (map_zero (privatePhysicalLocal c)).trans hZero.symm⟩
  · have hCut := (ordinary_seat_cuts_of_not_positive H.diagram i.val hPos).2
    have hZero := ordinary_private_raw_cut H hCut i j (by omega) (by omega)
    exact ⟨0, (map_zero (privatePhysicalLocal c)).trans hZero.symm⟩

end SkewRestorationBash
