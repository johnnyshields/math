/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Exit.CellsCentralExit
import SkewRestorationClock.Exit.CellsEndWords

/-!
# Terminal words, first-period heads and the last seam of the pure-cell exit

The last period of the mate, read from the half-turn, and the first period read directly, are
those of the actual child.  This proves every terminal word, the heads of the first period and
the seam at the end of the grid.  The heads and seams at interior grids remain.
-/

namespace SkewRestorationClock

open SkewGluing SkewAreaInduction
open SkewRibbonPeriod (interior)

/-- The terminal words hold at every mark of the exit, with no condition on the holes. -/
theorem cellsTerminal_of_jointPackage {n : ℕ} (hJ : JointPackage n) : CellsTerminal n := by
  intro F H χ hset ω hω hcen s t hph r hr0 hrw
  obtain ⟨hχ, hH, hs, hn, hk⟩ := hset
  obtain ⟨hm, hq, hN, -⟩ := cells_exit_data hJ hχ hH hs hn hk
  obtain ⟨hωl, hωp, hωw, Y', hY', hY's, hωE⟩ := hω
  obtain ⟨hproper, ⟨t0, ht0⟩, -⟩ := id hχ
  obtain ⟨hD, hD2, hE2, hω0⟩ := hproper
  have hwhole : cellSchur H = cellSchur (χ.ω.compose χ.D) := by
    rw [← hs, ht0, cellSchur_translate]
    rfl
  have hspan : span H = (span H - 1) + 1 := by
    have := span_pos hH; omega
  obtain ⟨Y, hY, hYs, hwords⟩ := cells_terminal_words_gap hω0 hq hD hD2 hk.2 hk.1 hH hwhole
    (n := span H - 1) (by omega) hspan
  have hspY : (span Y' : ℤ) = χ.ω.period + χ.ω.widthZ := by
    have hy' := isConnectedSkew_component (CornerGluing.IsSkew.interior hH.1) hY'
    rw [span_eq_of_cellSchur_eq hy' hω0.1.1 hY's]
    exact hω0.1.span_eq
  have hpZ : (χ.ω.period.toNat : ℤ) = χ.ω.period := Int.toNat_of_nonneg hω0.period_pos.le
  have hwZ : ω.widthZ = χ.ω.widthZ := by
    change (ω.width : ℤ) = (χ.ω.width : ℤ); rw [hωw]
  rw [hwZ] at hrw
  obtain ⟨r', rfl⟩ : ∃ r' : ℕ, r = r' := ⟨r.toNat, (Int.toNat_of_nonneg hr0.le).symm⟩
  have hw := hwords r' (by
    have h4 : χ.ω.widthZ = (χ.ω.width : ℤ) := rfl
    omega)
  have hYY := cells_child_words_eq hω0 hq hD hD2 hk.2 hk.1 hH hwhole hY hY' hYs hY's
    (k := ((χ.ω.period.toNat + r' : ℕ) : ℤ)) (by positivity) (by
      have h4 : χ.ω.widthZ = (χ.ω.width : ℤ) := rfl
      have : (span Y : ℤ) = χ.ω.period + χ.ω.widthZ := by
        have hy := isConnectedSkew_component (CornerGluing.IsSkew.interior hH.1) hY
        rw [span_eq_of_cellSchur_eq hy hω0.1.1 hYs]
        exact hω0.1.span_eq
      have : (span Y' : ℤ) = χ.ω.period + χ.ω.widthZ := hspY
      push_cast; omega)
  have hp' : ω.period = χ.ω.period := hωp
  rw [hωE, hp']
  have e1 : (r' : ℤ) + (span χ.D : ℤ) * χ.ω.period = ((span χ.D * χ.ω.period.toNat + r' : ℕ) : ℤ) := by
    push_cast; rw [hpZ]; ring
  have e2 : (χ.ω.period + (r' : ℤ)) = ((χ.ω.period.toNat + r' : ℕ) : ℤ) := by
    push_cast; rw [hpZ]
  have hh : (span χ.D : ℤ) * χ.ω.period + r' = ((span χ.D * χ.ω.period.toNat + r' : ℕ) : ℤ) := by
    push_cast; rw [hpZ]
  rw [hh, e2]
  exact ⟨fun _ => hw.1.trans hYY.1, fun _ => hw.2.trans hYY.2⟩

/-- The heads of the first period and the seam at the end of the grid read the words of the
carried inner. -/
theorem cells_first_last_words {n : ℕ} (hJ : JointPackage n) {F H : Diagram} {χ : Chart}
    (hset : CellsSetting n F H χ) {ω : MarkedInner} (hω : CellsMarkData H χ ω) :
    (∀ r : ℕ, 0 < r → r ≤ ω.width →
      Xw H (r : ℤ) = Xw ω.E (r : ℤ) ∧ Yw H (r : ℤ) = Yw ω.E (r : ℤ)) ∧
    (Xw H (((span χ.D * ω.period.toNat : ℕ)) : ℤ) = Xw ω.E (ω.period.toNat : ℤ) ∧
      Yw H (((span χ.D * ω.period.toNat : ℕ)) : ℤ) = Yw ω.E (ω.period.toNat : ℤ)) := by
  obtain ⟨hχ, hH, hs, hn, hk⟩ := hset
  obtain ⟨hm, hq, hN, -⟩ := cells_exit_data hJ hχ hH hs hn hk
  obtain ⟨hωl, hωp, hωw, Y', hY', hY's, hωE⟩ := hω
  obtain ⟨hproper, ⟨t0, ht0⟩, -⟩ := id hχ
  obtain ⟨hD, hD2, hE2, hω0⟩ := hproper
  have hwhole : cellSchur H = cellSchur (χ.ω.compose χ.D) := by
    rw [← hs, ht0, cellSchur_translate]
    rfl
  have hspan : span H = (span H - 1) + 1 := by
    have := span_pos hH; omega
  have hy' := isConnectedSkew_component (CornerGluing.IsSkew.interior hH.1) hY'
  have hspY : (span Y' : ℤ) = χ.ω.period + χ.ω.widthZ := by
    rw [span_eq_of_cellSchur_eq hy' hω0.1.1 hY's]
    exact hω0.1.span_eq
  have hpZ : (χ.ω.period.toNat : ℤ) = χ.ω.period := Int.toNat_of_nonneg hω0.period_pos.le
  have hwp : χ.ω.width < χ.ω.period.toNat := by
    have h1 : (χ.ω.width : ℤ) < χ.ω.period := hω0.2.2.1.2
    omega
  have hpω : ω.period.toNat = χ.ω.period.toNat := by rw [hωp]
  have hww : ω.width = χ.ω.width := hωw
  constructor
  · intro r hr0 hrw
    obtain ⟨Y, hY, hYs, hL, -⟩ := cells_end_flag_words hω0 hq hD hD2 hk.2 hk.1 hH hwhole
      (n := span H - 1) (by omega) hspan
    have h1 := hL r hr0 (by omega)
    have h2 := cells_child_words_eq hω0 hq hD hD2 hk.2 hk.1 hH hwhole hY hY' hYs hY's
      (k := (r : ℤ)) (by positivity) (by
        have h4 : χ.ω.widthZ = (χ.ω.width : ℤ) := rfl
        have : (span Y : ℤ) = χ.ω.period + χ.ω.widthZ := by
          have hy := isConnectedSkew_component (CornerGluing.IsSkew.interior hH.1) hY
          rw [span_eq_of_cellSchur_eq hy hω0.1.1 hYs]
          exact hω0.1.span_eq
        omega)
    rw [hωE]
    exact ⟨h1.1.trans h2.1, h1.2.trans h2.2⟩
  · obtain ⟨Y, hY, hYs, hwords⟩ := cells_terminal_words_gap hω0 hq hD hD2 hk.2 hk.1 hH hwhole
      (n := span H - 1) (by omega) hspan
    have h1 := hwords 0 (Nat.zero_le _)
    have h2 := cells_child_words_eq hω0 hq hD hD2 hk.2 hk.1 hH hwhole hY hY' hYs hY's
      (k := ((χ.ω.period.toNat + 0 : ℕ) : ℤ)) (by positivity) (by
        have h4 : χ.ω.widthZ = (χ.ω.width : ℤ) := rfl
        have : (span Y : ℤ) = χ.ω.period + χ.ω.widthZ := by
          have hy := isConnectedSkew_component (CornerGluing.IsSkew.interior hH.1) hY
          rw [span_eq_of_cellSchur_eq hy hω0.1.1 hYs]
          exact hω0.1.span_eq
        push_cast; omega)
    rw [hωE, hpω]
    simp only [Nat.add_zero] at h1 h2
    exact ⟨h1.1.trans h2.1, h1.2.trans h2.2⟩

/-- Head words at the grids strictly after the first. -/
def CellsHeadsInterior (n : ℕ) : Prop :=
  ∀ (F H : Diagram) (χ : Chart), CellsSetting n F H χ →
    ∀ ω, CellsMarkData H χ ω → CellsCentralWords H χ ω → ∀ s t, ω.HasPhases s t →
      ∀ j r : ℤ, 1 ≤ j → j < (span χ.D : ℤ) → 0 < r → r ≤ ω.widthZ →
        (r ∉ holesB ω.case s t → Xw H (j * ω.period + r) = Xw ω.E r) ∧
        (r ∉ holesA ω.case s t → Yw H (j * ω.period + r) = Yw ω.E r)

/-- Seam words strictly between the first and the last grid. -/
def CellsSeamsInterior (n : ℕ) : Prop :=
  ∀ (F H : Diagram) (χ : Chart), CellsSetting n F H χ →
    ∀ ω, CellsMarkData H χ ω → CellsCentralWords H χ ω → ∀ s t, ω.HasPhases s t →
      ∀ j : ℤ, 0 < j → j < (span χ.D : ℤ) →
        (0 ∉ holesB ω.case s t → Xw H (j * ω.period) = Xw ω.E ω.period) ∧
        (0 ∉ holesA ω.case s t → Yw H (j * ω.period) = Yw ω.E ω.period)

/-- The pure-cell chart obligation from the head and seam words at interior grids alone. -/
theorem topologyChartExitAt_cells_of_interior_words {n : ℕ} (hJ : JointPackage n)
    (hHd : CellsHeadsInterior n) (hS : CellsSeamsInterior n) :
    TopologyChartExitAt (n + 1) .cells := by
  refine topologyChartExitAt_cells_of_edge_words hJ ?_ ?_ (cellsTerminal_of_jointPackage hJ)
  · intro F H χ hset ω hω hcen s t hph j r hj0 hj hr0 hrw
    have hfl := cells_first_last_words hJ hset hω
    by_cases hj1 : j = 0
    · subst hj1
      obtain ⟨r', rfl⟩ : ∃ r' : ℕ, r = r' := ⟨r.toNat, (Int.toNat_of_nonneg hr0.le).symm⟩
      have := hfl.1 r' (by exact_mod_cast hr0) (by
        have h4 : ω.widthZ = (ω.width : ℤ) := rfl
        omega)
      simp only [zero_mul, zero_add]
      exact ⟨fun _ => this.1, fun _ => this.2⟩
    · exact hHd F H χ hset ω hω hcen s t hph j r (by omega) hj hr0 hrw
  · intro F H χ hset ω hω hcen s t hph j hj0 hj
    have hfl := cells_first_last_words hJ hset hω
    by_cases hjM : j = (span χ.D : ℤ)
    · subst hjM
      have hpZ : ((ω.period.toNat : ℕ) : ℤ) = ω.period := Int.toNat_of_nonneg hω.1.period_pos.le
      have := hfl.2
      rw [← hpZ]
      have e : ((span χ.D : ℕ) : ℤ) * (ω.period.toNat : ℤ) =
          ((span χ.D * ω.period.toNat : ℕ) : ℤ) := by push_cast; ring
      rw [e]
      exact ⟨fun _ => this.1, fun _ => this.2⟩
    · exact hS F H χ hset ω hω hcen s t hph j hj0 (by omega)

end SkewRestorationClock
