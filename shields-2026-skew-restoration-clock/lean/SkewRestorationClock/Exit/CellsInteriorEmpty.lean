/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Exit.CellsEdgeExit

/-!
# The pure-cell exit at width zero

A legal mark of width zero is EMPTY, so it has attachment case (a) and phases `(0, 0)`.  Its
head interval has no positions, and its seam position is the one hole of both words.  Hence
the head and seam words at interior grids are needed only at positive width.
-/

namespace SkewRestorationClock

open SkewGluing SkewAreaInduction

/-- A legal mark of width zero has an empty head interval and a seam that is a hole of both
words. -/
theorem cellsSeamWords_of_width_zero {H : Diagram} {χ : Chart} {ω : MarkedInner} {s t : ℤ}
    (hl : ω.IsLegal) (hw : ω.widthZ ≤ 0) (hph : ω.HasPhases s t) :
    CellsSeamWords H χ ω s t := by
  have hW : ω.W = ∅ := by
    by_contra hne
    have := hl.width_pos_of_nonempty (Finset.nonempty_iff_ne_empty.mpr hne)
    have h4 : ω.widthZ = (ω.width : ℤ) := rfl
    omega
  have hcase : ω.case = .a := MarkedInner.IsLegalEmpty.case_a ⟨hl, hW⟩
  rcases hph with ⟨-, rfl, rfl⟩ | ⟨hne, -⟩
  · intro j _ _
    simp [holesA, holesB, hcase]
  · exact absurd hW hne.ne_empty

/-- Head words at the grids after the first, needed at positive width only. -/
def CellsHeadsInteriorPos (n : ℕ) : Prop :=
  ∀ (F H : Diagram) (χ : Chart), CellsSetting n F H χ →
    ∀ ω, CellsMarkData H χ ω → CellsCentralWords H χ ω → 0 < ω.widthZ → ∀ s t, ω.HasPhases s t →
      ∀ j r : ℤ, 1 ≤ j → j < (span χ.D : ℤ) → 0 < r → r ≤ ω.widthZ →
        (r ∉ holesB ω.case s t → Xw H (j * ω.period + r) = Xw ω.E r) ∧
        (r ∉ holesA ω.case s t → Yw H (j * ω.period + r) = Yw ω.E r)

/-- Seam words at interior grids, needed at positive width only. -/
def CellsSeamsInteriorPos (n : ℕ) : Prop :=
  ∀ (F H : Diagram) (χ : Chart), CellsSetting n F H χ →
    ∀ ω, CellsMarkData H χ ω → CellsCentralWords H χ ω → 0 < ω.widthZ → ∀ s t, ω.HasPhases s t →
      ∀ j : ℤ, 0 < j → j < (span χ.D : ℤ) →
        (0 ∉ holesB ω.case s t → Xw H (j * ω.period) = Xw ω.E ω.period) ∧
        (0 ∉ holesA ω.case s t → Yw H (j * ω.period) = Yw ω.E ω.period)

/-- The pure-cell chart obligation from the interior head and seam words at positive width. -/
theorem topologyChartExitAt_cells_of_positive_width {n : ℕ} (hJ : JointPackage n)
    (hHd : CellsHeadsInteriorPos n) (hS : CellsSeamsInteriorPos n) :
    TopologyChartExitAt (n + 1) .cells := by
  refine topologyChartExitAt_cells_of_interior_words hJ ?_ ?_
  · intro F H χ hset ω hω hcen s t hph j r hj1 hj hr0 hrw
    by_cases hw : 0 < ω.widthZ
    · exact hHd F H χ hset ω hω hcen hw s t hph j r hj1 hj hr0 hrw
    · exfalso; omega
  · intro F H χ hset ω hω hcen s t hph j hj0 hj
    by_cases hw : 0 < ω.widthZ
    · exact hS F H χ hset ω hω hcen hw s t hph j hj0 hj
    · exact cellsSeamWords_of_width_zero (H := H) (χ := χ) hω.1 (by omega) hph j hj0 (by omega)

/-- The pure-cell exit at a source mark of width zero (EMPTY) holds under the joint package
alone. -/
theorem cells_exit_of_width_zero {n : ℕ} (hJ : JointPackage n) {F H : Diagram} {χ : Chart}
    (hχ : χ.IsSourceMinimal F) (hH : IsConnectedSkew H) (hs : cellSchur F = cellSchur H)
    (hn : F.card = n + 1) (hk : hasInteriorTopology χ.D .cells) (hw : χ.ω.width = 0) :
    ∃ ψ : Chart, ψ.IsProperLegal ∧ ψ.IsChartOf H := by
  have hset : CellsSetting n F H χ := ⟨hχ, hH, hs, hn, hk⟩
  obtain ⟨hm, hq, hN, -⟩ := cells_exit_data hJ hχ hH hs hn hk
  obtain ⟨ω, hdata, hcen⟩ := cellsCentral_of_jointPackage hJ F H χ hset
  obtain ⟨hω, hper, hwid, -⟩ := id hdata
  obtain ⟨s, t, hph⟩ := MarkedInner.exists_hasPhases' hω
  have hwZ : ω.widthZ = χ.ω.widthZ := by
    change (ω.width : ℤ) = (χ.ω.width : ℤ)
    rw [hwid]
  have hw0 : ω.widthZ ≤ 0 := by
    rw [hwZ]; change ((χ.ω.width : ℕ) : ℤ) ≤ 0; rw [hw]; simp
  have hq' : 2 ≤ ω.period := by rw [hper]; exact hq
  have hN' : (span H : ℤ) = span χ.D * ω.period + ω.widthZ := by rw [hper, hwZ]; exact hN
  obtain ⟨ψ, -, -, hproper, hchart, -⟩ :=
    prescribed_fiber_of_original_band_words hJ hχ hs hn hH hω hq' hph hm hN' hcen
      (cellsHeadWords_of_width_zero hw0)
      (cellsSeamWords_of_width_zero hω hw0 hph)
      (cellsTerminal_of_jointPackage hJ F H χ hset ω hdata hcen s t hph)
  exact ⟨ψ, hproper, hchart⟩

end SkewRestorationClock
