/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.RibbonOrdinaryAsymHeadSchur
import SkewRestorationBash.Exit.RibbonOrdinaryAsymWindowTrunc
import SkewRestorationBash.Exit.RibbonOrdinaryAsymWindowRecog

/-!
# The window head data at a pin from two exports

If at the pin `k` the occupied corner comes with an export (a connected beta board, its coframe
series, its reflected series, the common cap gauge residue, and the window words) and a reference
export at another pin has the same cap gauge residue and source series, then the realized heads
have equal wholes and equal coframes through degree `w`, and `OrdinaryWindowHeadData` holds with
the reference head.
-/

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction
open SkewCofactorIndependence (BetaDiagram)

/-- The data of one window export. -/
structure WindowExportData {L : Type*} [Field L] [Algebra L PhysicalCoframeField] (w : ℕ)
    (gres S : PowerSeries L) (m : ℕ) (U : BetaDiagram (m + 1)) where
  span_eq : SkewCoframeRigidity.Coframe.span U = w
  connected : U.Connected
  Rs : PowerSeries L
  Ls : PowerSeries L
  hR : ∀ i ≤ w, algebraMap L PhysicalCoframeField (PowerSeries.coeff i Rs) =
    (physicalCoframe U).coeff i
  hL : ∀ i ≤ w, algebraMap L PhysicalCoframeField (PowerSeries.coeff i Ls) =
    (physicalCoframe U.rotation).coeff i
  hg : PowerSeries.trunc (w + 1) gres = PowerSeries.trunc (w + 1) Rs
  hP : PowerSeries.trunc (w + 1) (Rs * Ls) = PowerSeries.trunc (w + 1) S

/-- A window export at `k` and a reference export at `j` with the same `gres` and `S` give the
window head data with the reference head. -/
theorem ordinaryWindowHeadData_of_exports {n : ℕ} {L : Type*} [Field L]
    [Algebra L PhysicalCoframeField] (D : NoTailRead n) (p w k : ℕ) (gres S : PowerSeries L)
    {mj : ℕ} (Uj : BetaDiagram (mj + 1)) (hj : WindowExportData w gres S mj Uj)
    (hex : oneTailBand D p w k 0 (Fin.last w) ≠ 0 →
      ∃ (m : ℕ) (U : BetaDiagram (m + 1)) (h : WindowExportData w gres S m U),
        ∀ c : ℕ, c ≤ w → Xw D.diagram ((k * p + c : ℕ) : ℤ) = Xw (betaRealize U h.connected) c ∧
          Yw D.diagram ((k * p + c : ℕ) : ℤ) = Yw (betaRealize U h.connected) c) :
    OrdinaryWindowHeadData D p w k (betaRealize Uj hj.connected) := by
  intro hne
  obtain ⟨m, U, h, hwords⟩ := hex hne
  refine ⟨betaRealize U h.connected, betaRealize_connected U h.connected,
    betaRealize_span_eq U h.connected h.span_eq, ?_, ?_, hwords⟩
  · exact realized_heads_schur_eq U h.connected Uj hj.connected h.Rs h.Ls hj.Rs hj.Ls S
      h.span_eq hj.span_eq h.hR h.hL hj.hR hj.hL h.hP hj.hP
  · intro t ht
    rw [betaRealize_coframe, betaRealize_coframe]
    have coef : ∀ Rs : PowerSeries L,
        PowerSeries.trunc (w + 1) gres = PowerSeries.trunc (w + 1) Rs →
        PowerSeries.coeff t gres = PowerSeries.coeff t Rs := fun Rs hh => by
      have := congrArg (fun q : Polynomial L => q.coeff t) hh
      simpa [PowerSeries.coeff_trunc, ht] using this
    rw [← h.hR t (by omega), ← hj.hR t (by omega), ← coef h.Rs h.hg, ← coef hj.Rs hj.hg]

end SkewRestorationBash
