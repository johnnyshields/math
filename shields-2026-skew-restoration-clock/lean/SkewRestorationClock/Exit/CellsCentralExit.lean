/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Exit.CellsExit
import SkewRestorationClock.Exit.CellsCentralWords

/-!
# The central words of the pure-cell exit

Under the joint package below the occupied area, the mate reads the central words of the actual
child in every period, at every gap size.
-/

namespace SkewRestorationClock

open SkewGluing SkewAreaInduction
open SkewRibbonPeriod (interior)

/-- The central words of the pure-cell exit hold, with the mark carried by the actual child. -/
theorem cellsCentral_of_jointPackage {n : ℕ} (hJ : JointPackage n) : CellsCentral n := by
  intro F H χ hset
  obtain ⟨hχ, hH, hs, hn, hk⟩ := hset
  obtain ⟨hm, hq, hN, -⟩ := cells_exit_data hJ hχ hH hs hn hk
  obtain ⟨hproper, ⟨t, ht⟩, -⟩ := id hχ
  obtain ⟨hD, hD2, hE2, hω⟩ := hproper
  have hwhole : cellSchur H = cellSchur (χ.ω.compose χ.D) := by
    rw [← hs, ht, cellSchur_translate]
    rfl
  have hspan : span H = (span H - 1) + 1 := by
    have := span_pos hH; omega
  obtain ⟨hpgap⟩ : Nonempty (χ.ω.period = χ.ω.period) := ⟨rfl⟩
  by_cases hgap : χ.ω.widthZ + 1 < χ.ω.period
  · have hpZ : (χ.ω.period.toNat : ℤ) = χ.ω.period := Int.toNat_of_nonneg hω.period_pos.le
    have hwp : χ.ω.width + 1 + ((χ.ω.period.toNat - χ.ω.width - 2) + 1) = χ.ω.period.toNat := by
      have : (χ.ω.widthZ : ℤ) + 1 < χ.ω.period := hgap
      have h4 : χ.ω.widthZ = (χ.ω.width : ℤ) := rfl
      omega
    obtain ⟨Y, hY, hYs, hwords⟩ := cells_central_words_gap hω hq hD hD2 hk.2 hk.1 hH hwhole
      (n := span H - 1) (d := χ.ω.period.toNat - χ.ω.width - 2) hm hspan hwp
    obtain ⟨ω, hωl, hωE, hωp, hωw⟩ := cells_exit_mark hJ hχ hn hH hY hYs
    refine ⟨ω, ⟨hωl, hωp, hωw, Y, hY, hYs, hωE⟩, ?_⟩
    intro j r hj0 hj hr1 hr2
    rw [hωE, hωp]
    rw [show ω.widthZ = χ.ω.widthZ from by
      change (ω.width : ℤ) = (χ.ω.width : ℤ); rw [hωw]] at hr1
    rw [hωp] at hr2
    obtain ⟨k, rfl⟩ : ∃ k : ℕ, j = k := ⟨j.toNat, (Int.toNat_of_nonneg hj0).symm⟩
    obtain ⟨i, hi⟩ : ∃ i : ℕ, r = χ.ω.width + 1 + i :=
      ⟨(r - (χ.ω.width + 1)).toNat, by
        have h4 : χ.ω.widthZ = (χ.ω.width : ℤ) := rfl
        omega⟩
    have hkC : k < span χ.D := by exact_mod_cast hj
    have hiL : i < (χ.ω.period.toNat - χ.ω.width - 2) + 1 := by
      have h4 : χ.ω.widthZ = (χ.ω.width : ℤ) := rfl
      omega
    have := hwords k hkC ⟨i, hiL⟩
    have e1 : ((k * χ.ω.period.toNat + (χ.ω.width + 1)) + i : ℕ) = ((k : ℤ) * χ.ω.period + r) := by
      rw [hi]; push_cast; rw [hpZ]; ring
    have e2 : (((χ.ω.width + 1) + i : ℕ) : ℤ) = r := by rw [hi]; push_cast; ring
    simp only at this
    rw [e1, e2] at this
    exact this
  · obtain ⟨Y, hY, hYs, -⟩ : ∃ Y ∈ edgeComponents (interior H), cellSchur Y = cellSchur χ.ω.E ∧
        True := by
      obtain ⟨-, -, -, Y, hY, hYs, -⟩ := cells_exit_data hJ hχ hH hs hn hk
      exact ⟨Y, hY, hYs, trivial⟩
    obtain ⟨ω, hωl, hωE, hωp, hωw⟩ := cells_exit_mark hJ hχ hn hH hY hYs
    refine ⟨ω, ⟨hωl, hωp, hωw, Y, hY, hYs, hωE⟩, ?_⟩
    apply cellsCentralWords_of_no_gap
    have : ω.widthZ = χ.ω.widthZ := by
      change (ω.width : ℤ) = (χ.ω.width : ℤ); rw [hωw]
    rw [this, hωp]
    omega

/-- The pure-cell chart obligation from the head, seam and terminal words alone: the central
words are proved. -/
theorem topologyChartExitAt_cells_of_edge_words {n : ℕ} (hJ : JointPackage n)
    (hHd : CellsHeads n) (hS : CellsSeams n) (hT : CellsTerminal n) :
    TopologyChartExitAt (n + 1) .cells :=
  topologyChartExitAt_cells_of_words hJ (cellsCentral_of_jointPackage hJ) hHd hS hT

end SkewRestorationClock
