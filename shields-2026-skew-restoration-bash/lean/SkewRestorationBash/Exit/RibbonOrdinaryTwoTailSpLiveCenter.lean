/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.RibbonOrdinaryTwoTailSpLiveWhole
import SkewRestorationBash.OrdinaryOneTailCalibration
import SkewRestorationBash.OrdinaryOneTailCapFlags
import SkewRestorationBash.OrdinaryOneTailCapReturn

/-!
# The first-window cap gauge is the coframe of the calibrated overlap

The cap of a diagram `H` read at its first window has, at the live root, the cap gauge residue whose
coefficients are those of the right coframe of any connected diagram `U` of the span of the window
whose closed flags contain the cap's rows and columns.  The calibrated words of the first window
(`Xw H k = Xw U k - [k = x]`, `Yw H k = Yw U k` for `k ≤ w`) give exactly this containment.

Sorry-free.
-/

open scoped Matrix Polynomial

namespace SkewRestorationBash

open Polynomial SkewGluing SkewAreaInduction
open SkewRibbonPeriod (betaX betaY)

variable {w : ℕ}

/-- **The cap gauge is the coframe of `U`.** -/
theorem tts_cap_gauge_eq_coframe {N : ℕ} (D : NoTailRead N) (hD : IsConnectedSkew D.diagram)
    (hc : HasPhysicalSquareCutBefore D.diagram (w + 1)) (ha : 0 + (w + 1) ≤ N + 1)
    {U : Diagram} (hU : IsConnectedSkew U) (hUw : span U = w) (x : ℤ) (α : markedCapLowerField w)
    (hα : noTailTopEval w (X - C α) = noTailPanelMonic (cellProfile U).2)
    (hcal : ∀ k : ℤ, 0 ≤ k → k ≤ w →
      Xw D.diagram k = Xw U k - (if k = x then 1 else 0) ∧ Yw D.diagram k = Yw U k)
    (i : Fin (w + 1)) :
    algebraMap (markedCapLowerField w) PhysicalCoframeField
        (PowerSeries.coeff i.val (liveCapGaugeResidue α
          (OneTailActualCap.ofCut D.diagram w hc).lowerInverse
          (OneTailActualCap.ofCut D.diagram w hc).no_zero :
            PowerSeries (markedCapLowerField w))) =
      (cellPhysicalCoframe U).coeff i.val := by
  let A := OneTailActualCap.ofCut D.diagram w hc
  let I := OneTailClosedFlags.ofSpan U hU hUw
  have hrows := I.full_row_labels hU hUw
  have hcols := I.proper_column_labels
  have hspanD : (0 : ℕ) < span D.diagram := by
    have := span_pos hD; omega
  have hflag := one_tail_original_cap_flag_ranges D A hc ha
  have hcapr : ∀ r : Fin (w + 1), r ∈ A.rows → 0 < r.val ∧ (r.val : ℤ) ∈ betaX D.diagram := by
    intro r hr
    have hrng := (hflag r).1.mpr hr
    have hr0 : 0 < r.val := by
      by_contra h0
      have hr' : r = 0 := Fin.ext (by simp only [Fin.val_zero]; omega)
      subst hr'
      obtain ⟨j, hj⟩ := hrng
      exact whole_proper_rows_ne_zero _ D.top j (hj.trans (Fin.ext rfl))
    refine ⟨hr0, ?_⟩
    have := (driver_proper_flags D (strideWindow ha r) (by change 0 < 0 + r.val; omega)).1.mp hrng
    simpa [strideWindow] using this
  have hcapc : ∀ r : Fin (w + 1), 0 < r.val → (r.val : ℤ) ∈ betaY D.diagram → r ∈ A.cols := by
    intro r hr0 hr
    refine (hflag r).2.mp ?_
    refine (driver_proper_flags D (strideWindow ha r) (by change 0 < 0 + r.val; omega)).2.mpr ?_
    simpa [strideWindow] using hr
  refine ordinary_one_tail_source_center_at_live_root A hU hUw α
    (ordinary_one_tail_physical_root (cellProfile U).2 α hα) ?_ ?_ i
  · -- the rows of the cap lie in the closed rows of `U`
    intro k hk
    obtain ⟨r, hr, rfl⟩ := Finset.mem_map.mp hk
    rw [← hrows]
    refine Finset.mem_map.mpr ⟨r, ?_, rfl⟩
    obtain ⟨hr0, hrX⟩ := hcapr r hr
    rw [SkewRibbonPeriod.mem_betaX_iff_Xw hD] at hrX
    obtain ⟨hX1, hXs, hXw⟩ := hrX
    have hrw : (r.val : ℤ) ≤ w := by exact_mod_cast Nat.lt_succ_iff.mp r.isLt
    have hc1 := (hcal r.val (by omega) hrw).1
    have hbit := Xw_bit hU (k := (r.val : ℤ)) (by omega) (by rw [hUw]; exact hrw)
    have hUX : Xw U r.val = 1 := by
      rcases hbit with h | h
      · rw [h] at hc1; split_ifs at hc1 <;> omega
      · exact h
    show r ∈ Finset.univ.filter (fun i : Fin (w + 1) => (i.val : ℤ) ∈ betaX U)
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    change (r.val : ℤ) ∈ betaX U
    rw [SkewRibbonPeriod.mem_betaX_iff_Xw hU]
    exact ⟨by omega, by rw [hUw]; exact hrw, hUX⟩
  · -- the proper columns of `U` lie in the cap's columns
    intro k hk
    rw [← hcols] at hk
    obtain ⟨c, hc', rfl⟩ := Finset.mem_map.mp hk
    obtain ⟨hc0, hcI⟩ := Finset.mem_erase.mp hc'
    refine Finset.mem_map.mpr ⟨c, ?_, rfl⟩
    have hcpos : 0 < c.val := Nat.pos_of_ne_zero fun h => hc0 (Fin.ext h)
    have hcU : (c.val : ℤ) ∈ betaY U := by
      have : c ∈ Finset.univ.filter (fun i : Fin (w + 1) => (i.val : ℤ) ∈ betaY U) := hcI
      exact (Finset.mem_filter.mp this).2
    rw [SkewRibbonPeriod.mem_betaY_iff_Yw hU] at hcU
    obtain ⟨-, hcs, hYU⟩ := hcU
    have hcw : (c.val : ℤ) ≤ w := by exact_mod_cast Nat.lt_succ_iff.mp c.isLt
    have hYD : Yw D.diagram c.val = 1 := by rw [(hcal c.val (by omega) hcw).2]; exact hYU
    apply hcapc c hcpos
    rw [SkewRibbonPeriod.mem_betaY_iff_Yw hD]
    refine ⟨by omega, ?_, hYD⟩
    have hsp : (span D.diagram : ℤ) = ((N + 1 : ℕ) : ℤ) :=
      (SkewRibbonPeriod.span_eq_xi_zero hD).trans D.top
    have : (w : ℤ) < span D.diagram := by rw [hsp]; push_cast; omega
    omega

end SkewRestorationBash
