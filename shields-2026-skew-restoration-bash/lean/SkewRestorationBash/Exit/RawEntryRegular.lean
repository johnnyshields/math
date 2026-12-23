/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.PlacedStartOfCut
import SkewRestorationBash.Exit.RawFirstRow
import SkewRestorationBash.Exit.OneTailDiagResidue
import SkewRestorationBash.Exit.RibbonOrdinaryAsymLiveCorner

/-!
# Regularity of a raw entry at a selected prime

For a selected prime coordinate `c` of a connected diagram `D` and a raw entry `(i, j)` of a reading
at a seat `i` with a square cut before it:

* if the entry is the corner of a placed copy of a prime other than that of `D`, it is regular at
  `c` (`raw_regular_of_placed_distinct`);
* if the entry is not the corner of a placed copy of the prime of `D`, and the raw first row of the
  seat vanishes above `j`, it is regular at `c` (`raw_regular_of_not_placed`).  The only entries
  that can have a pole are the corner of a placed copy of the prime itself, or an interior entry of
  one, and the interior entries of a placed component starting at `i` are excluded by the
  vanishing of its corner `(i, b)` with `b > j`.

Sorry-free.
-/

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction SkewCornerDescent.Matrix
  SkewCornerDescent.Matrix.SelectedCoordinate
open SkewCoframeRigidity.Coframe (CohField)

variable {N : ℕ}

/-- The raw corner of a placed copy of a prime is the top corner of its intrinsic inverse. -/
theorem raw_corner_of_placed (H : NoTailRead N) (hH : IsConnectedSkew H.diagram)
    (i j : Fin (N + 1)) (hi : 0 < i.val) (π' : Lambda) (hpl : OrdinaryPlacedPrivatePrime H i j π') :
    ∃ U : Diagram, IsConnectedSkew U ∧ SkewGluing.cellSchur U = π' ∧ span U = j.val - i.val ∧
      ordinaryPrivateRaw H i j = -(noTailPanelMonic (cellProfile U).2)⁻¹ := by
  obtain ⟨U, hU, hπ, hLast, cL, cR, hWords⟩ := hpl
  have hj := j.isLt
  have hW : i.val + (span U + 1) ≤ N + 1 := by omega
  have ht : (cellProfile U).2.xi 0 = (span U : ℤ) := (SkewRibbonPeriod.span_eq_xi_zero hU).symm
  have hRead := ordinary_private_raw_connected_window H hH hi hW cL
    (by rwa [show i.val + (span U + 1) = j.val + 1 by omega]) hU rfl ht hWords
  have hFirst : strideWindow hW 0 = i := Fin.ext (Nat.add_zero _)
  have hEnd : strideWindow hW (Fin.last (span U)) = j := Fin.ext hLast.symm
  have hR := congrArg (fun M : Matrix (Fin (span U + 1)) (Fin (span U + 1)) CohField =>
    M 0 (Fin.last (span U))) hRead
  change ordinaryPrivateRaw H (strideWindow hW 0) (strideWindow hW (Fin.last (span U))) =
    noTailIntrinsicInverse (cellProfile U).2 ht 0 (Fin.last (span U)) at hR
  rw [hFirst, hEnd, no_tail_intrinsic_top] at hR
  exact ⟨U, hU, hπ, by omega, hR⟩

/-- A placed copy of a different prime has a regular corner. -/
theorem raw_regular_of_placed_distinct {D : CornerGluing.Diagram}
    {hD : CornerGluing.IsConnectedSkew D} (c : SelectedCoordinate D hD) (H : NoTailRead N)
    (hH : IsConnectedSkew H.diagram) (i j : Fin (N + 1)) (hi : 0 < i.val) (π' : Lambda)
    (hpl : OrdinaryPlacedPrivatePrime H i j π') (hne : CornerGluing.cellSchur D hD.1 ≠ π') :
    ∃ z : c.RegularRing, privatePhysicalLocal c z = ordinaryPrivateRaw H i j := by
  obtain ⟨U, hU, hπ, hs, hraw⟩ := raw_corner_of_placed H hH i j hi π' hpl
  obtain ⟨U', hU', hπ', hLast, cL, cR, hWords⟩ := hpl
  have hW : i.val + (span U' + 1) ≤ N + 1 := by have := j.isLt; omega
  have ht : (cellProfile U').2.xi 0 = (span U' : ℤ) := (SkewRibbonPeriod.span_eq_xi_zero hU').symm
  have hRead := ordinary_private_raw_connected_window H hH hi hW cL
    (by rwa [show i.val + (span U' + 1) = j.val + 1 by omega]) hU' rfl ht hWords
  have hFirst : strideWindow hW 0 = i := Fin.ext (Nat.add_zero _)
  have hEnd : strideWindow hW (Fin.last (span U')) = j := Fin.ext hLast.symm
  have hR := congrArg (fun M : Matrix (Fin (span U' + 1)) (Fin (span U' + 1)) CohField =>
    M 0 (Fin.last (span U'))) hRead
  change ordinaryPrivateRaw H (strideWindow hW 0) (strideWindow hW (Fin.last (span U'))) =
    noTailIntrinsicInverse (cellProfile U').2 ht 0 (Fin.last (span U')) at hR
  rw [hFirst, hEnd] at hR
  have hne' : CornerGluing.cellSchur D hD.1 ≠ (cellProfile U').2.schur := by
    rw [← cellSchur_of_isConnectedSkew hU', hπ']; exact hne
  obtain ⟨v, hv⟩ := ordinary_distinct_private_raw_entry_regular c (cellProfile U').2 ht hne' 0
    (Fin.last (span U'))
  exact ⟨v, hv.trans hR.symm⟩

/-- **A raw entry that is not a placed corner of the prime is regular.**  At a seat `i` with a
square cut before it and a raw first row vanishing above `j`. -/
theorem raw_regular_of_not_placed {D : CornerGluing.Diagram} {hD : CornerGluing.IsConnectedSkew D}
    (c : SelectedCoordinate D hD) (H : NoTailRead N) (hH : IsConnectedSkew H.diagram)
    (i j : Fin (N + 1)) (hi : 0 < i.val) (hij : i.val < j.val)
    (hcutI : HasPhysicalSquareCutBefore H.diagram i.val)
    (hrow : ∀ b : Fin (N + 1), j < b → ordinaryPrivateRaw H i b = 0)
    (hns : ¬ OrdinaryPlacedPrivatePrime H i j (CornerGluing.cellSchur D hD.1)) :
    ∃ z : c.RegularRing, privatePhysicalLocal c z = ordinaryPrivateRaw H i j := by
  classical
  by_cases hPos : ordinaryPositiveSeat H.diagram i.val
  · obtain ⟨a, b, hai, hib, hPlaced⟩ := hPos
    have hia : a = i.val := placed_start_of_cut hPlaced hai hib hcutI
    subst hia
    obtain ⟨U, hU, hSpan, hb, cL, cR, hWords⟩ := ordinary_placed_private_words H hH hi hPlaced
    by_cases hjb : j.val ≤ b
    · by_cases hs : CornerGluing.cellSchur D hD.1 = (cellProfile U).2.schur
      · exfalso
        have hsU : SkewGluing.cellSchur U = CornerGluing.cellSchur D hD.1 :=
          (cellSchur_of_isConnectedSkew hU).trans hs.symm
        rcases eq_or_lt_of_le hjb with hj_eq | hjlt
        · apply hns
          exact ⟨U, hU, hsU, by omega, hcutI, by rw [hj_eq]; exact cR,
            fun k hk => hWords k (by omega)⟩
        · have hbN : b < N + 1 := hb
          have hz := hrow ⟨b, hbN⟩ (by rw [Fin.lt_def]; exact hjlt)
          obtain ⟨U', hU', -, -, hraw⟩ := raw_corner_of_placed H hH i ⟨b, hbN⟩ hi
            (SkewGluing.cellSchur U)
            ⟨U, hU, rfl, (by change b = i.val + span U; omega), hcutI, cR,
              fun k hk => hWords k (by omega)⟩
          rw [hz] at hraw
          exact (neg_ne_zero.mpr (inv_ne_zero (noTailPanelMonic_ne_zero _))) hraw.symm
      · let v := b - i.val
        have hW : i.val + (v + 1) ≤ N + 1 := by dsimp only [v]; omega
        have hR : i.val + (v + 1) = b + 1 := by dsimp only [v]; omega
        have ht : (cellProfile U).2.xi 0 = (v : ℤ) := by
          rw [← SkewRibbonPeriod.span_eq_xi_zero hU, hSpan]
        let u₀ : Fin (v + 1) := ⟨0, by omega⟩
        let u₁ : Fin (v + 1) := ⟨j.val - i.val, by dsimp only [v]; omega⟩
        have h₀ : strideWindow hW u₀ = i := Fin.ext (by change i.val + 0 = i.val; omega)
        have h₁ : strideWindow hW u₁ = j :=
          Fin.ext (by change i.val + (j.val - i.val) = j.val; omega)
        have hRead := ordinary_private_raw_connected_window H hH hi hW cL (by rwa [hR]) hU hSpan ht
          hWords
        have hEntry := congrArg (fun M : Matrix (Fin (v + 1)) (Fin (v + 1)) CohField => M u₀ u₁)
          hRead
        change ordinaryPrivateRaw H (strideWindow hW u₀) (strideWindow hW u₁) =
          noTailIntrinsicInverse (cellProfile U).2 ht u₀ u₁ at hEntry
        rw [h₀, h₁] at hEntry
        obtain ⟨z, hz⟩ := ordinary_distinct_private_raw_entry_regular c _ ht hs u₀ u₁
        exact ⟨z, hz.trans hEntry.symm⟩
    · have hZero := ordinary_private_raw_cut H cR i j (by omega) (by omega)
      exact ⟨0, (map_zero _).trans hZero.symm⟩
  · have hCut := (ordinary_seat_cuts_of_not_positive H.diagram i.val hPos).2
    have hZero := ordinary_private_raw_cut H hCut i j (by omega) (by omega)
    exact ⟨0, (map_zero _).trans hZero.symm⟩

end SkewRestorationBash
