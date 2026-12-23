/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.RibbonOrdinaryAsymBetaRealize
import SkewRestorationBash.Exit.RibbonOrdinaryAsymWindowRecog

/-!
# The coframe agreement of the realized window head

From the exported window coframe series `Rs`, the cap gauge residue `gres` equal to it through
degree `w`, and `gres` equal to the coframe of `W` through degree `w`, the realized head `V` has
the coframe of `W` through degree `w`.
-/

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction
open SkewCofactorIndependence (BetaDiagram)

/-- The realized window head has the coframe of `Wd` through degree `w`. -/
theorem realized_head_truncEq {m w : ℕ} {L : Type*} [Field L] [Algebra L PhysicalCoframeField]
    (Ub : BetaDiagram (m + 1)) (hU : Ub.Connected) (Wd : Diagram) (Rs gres : PowerSeries L)
    (hRs : ∀ i : Fin (w + 1), algebraMap L PhysicalCoframeField (PowerSeries.coeff i.val Rs) =
      (physicalCoframe Ub).coeff i.val)
    (hg : PowerSeries.trunc (w + 1) gres = PowerSeries.trunc (w + 1) Rs)
    (hW : ∀ i : Fin (w + 1), algebraMap L PhysicalCoframeField (PowerSeries.coeff i.val gres) =
      (cellPhysicalCoframe Wd).coeff i.val) :
    ∃ V : Diagram, IsConnectedSkew V ∧ SkewGluing.span V = SkewCoframeRigidity.Coframe.span Ub ∧
      SkewRibbonPeriod.TruncEq (w + 1) (cellPhysicalCoframe V) (cellPhysicalCoframe Wd) := by
  obtain ⟨V, hV, hcof, hspan⟩ := betaDiagram_realized Ub hU
  refine ⟨V, hV, hspan, fun t ht => ?_⟩
  rw [hcof]
  have hgt : PowerSeries.coeff t gres = PowerSeries.coeff t Rs := by
    have := congrArg (fun p => Polynomial.coeff p t) hg
    simpa [PowerSeries.coeff_trunc, ht] using this
  have h1 := hRs ⟨t, ht⟩
  have h2 := hW ⟨t, ht⟩
  simp only at h1 h2
  rw [← h1, ← hgt]
  exact h2

/-- Two realized window heads of one reading, with the same cap gauge residue, have the same
coframe through degree `w`. -/
theorem realized_heads_truncEq {m m' w : ℕ} {L : Type*} [Field L] [Algebra L PhysicalCoframeField]
    (Ua : BetaDiagram (m + 1)) (hUa : Ua.Connected) (Ub : BetaDiagram (m' + 1))
    (hUb : Ub.Connected) (Rsa Rsb gres : PowerSeries L)
    (hRa : ∀ i : Fin (w + 1), algebraMap L PhysicalCoframeField (PowerSeries.coeff i.val Rsa) =
      (physicalCoframe Ua).coeff i.val)
    (hRb : ∀ i : Fin (w + 1), algebraMap L PhysicalCoframeField (PowerSeries.coeff i.val Rsb) =
      (physicalCoframe Ub).coeff i.val)
    (hga : PowerSeries.trunc (w + 1) gres = PowerSeries.trunc (w + 1) Rsa)
    (hgb : PowerSeries.trunc (w + 1) gres = PowerSeries.trunc (w + 1) Rsb) :
    ∃ Va Vb : Diagram, IsConnectedSkew Va ∧ IsConnectedSkew Vb ∧
      SkewGluing.span Va = SkewCoframeRigidity.Coframe.span Ua ∧
      SkewGluing.span Vb = SkewCoframeRigidity.Coframe.span Ub ∧
      SkewRibbonPeriod.TruncEq (w + 1) (cellPhysicalCoframe Va) (cellPhysicalCoframe Vb) := by
  obtain ⟨Va, hVa, hca, hsa⟩ := betaDiagram_realized Ua hUa
  obtain ⟨Vb, hVb, hcb, hsb⟩ := betaDiagram_realized Ub hUb
  refine ⟨Va, Vb, hVa, hVb, hsa, hsb, fun t ht => ?_⟩
  rw [hca, hcb]
  have coef : ∀ Rs : PowerSeries L, PowerSeries.trunc (w + 1) gres = PowerSeries.trunc (w + 1) Rs →
      PowerSeries.coeff t gres = PowerSeries.coeff t Rs := fun Rs h => by
    have := congrArg (fun p => Polynomial.coeff p t) h
    simpa [PowerSeries.coeff_trunc, ht] using this
  have h1 := hRa ⟨t, ht⟩
  have h2 := hRb ⟨t, ht⟩
  simp only at h1 h2
  rw [← h1, ← h2, ← coef Rsa hga, ← coef Rsb hgb]

end SkewRestorationBash
