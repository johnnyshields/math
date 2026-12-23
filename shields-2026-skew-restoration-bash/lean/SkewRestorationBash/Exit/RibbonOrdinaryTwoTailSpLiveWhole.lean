/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.RibbonOrdinaryTwoTailSpLivePlain

/-!
# A live window head has the whole of the mark's end window

A window export whose source series is the product of the coframes of the end window `W` and its
rotation, through the width, realizes a head with the same whole as `W`.

Sorry-free.
-/

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction
open SkewCofactorIndependence (BetaDiagram)

theorem tts_live_head_whole_eq {L : Type*} [Field L] [Algebra L PhysicalCoframeField] {w m : ℕ}
    {gres S : PowerSeries L} {U : BetaDiagram (m + 1)} (h : WindowExportData w gres S m U)
    {W : Diagram} (hW : IsConnectedSkew W) (hWw : span W = w)
    (hS : ∀ i ≤ w, algebraMap L PhysicalCoframeField (PowerSeries.coeff i S) =
      (cellPhysicalCoframe W * cellPhysicalCoframe (rotate W)).coeff i) :
    cellSchur (betaRealize U h.connected) = cellSchur W := by
  have hcoeff : ∀ (P Q : PowerSeries L), PowerSeries.trunc (w + 1) P = PowerSeries.trunc (w + 1) Q →
      ∀ k ≤ w, PowerSeries.coeff k P = PowerSeries.coeff k Q := fun P Q h k hk => by
    have := congrArg (fun p : Polynomial L => p.coeff k) h
    simpa [PowerSeries.coeff_trunc, Nat.lt_succ_of_le hk] using this
  apply cellSchur_eq_of_physical_products (betaRealize_connected U h.connected) hW
    ((betaRealize_span_eq U h.connected h.span_eq).trans hWw.symm)
  intro k hk
  have hk' : k ≤ w := by
    have := betaRealize_span_eq U h.connected h.span_eq
    omega
  rw [betaRealize_coframe, betaRealize_rotate_coframe,
    coeff_mul_of_agree (algebraMap L PhysicalCoframeField) _ _ h.Rs h.Ls h.hR h.hL k hk',
    hcoeff _ _ h.hP k hk', hS k hk']

end SkewRestorationBash
