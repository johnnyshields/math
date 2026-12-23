/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.OrdinaryFrameTransport
import SkewRestorationBash.OrdinaryNoTailsExit

/-!
# Whole antitransposition for the ordinary no-tail comparison

Both originals are antitransposed before using the horizontal result. The
returned legal chart is transported back before the original prescribed key
is invoked. The whole turn and antitransposition are different operations.
-/

namespace SkewRestorationBash

open SkewGluing MarkedInner

/-- Return the actual positive VV chart from a same-period no-tail HH chart
on the whole antitransposed mate. This consumer is independent of how the
horizontal chart was obtained. -/
theorem ordinary_no_tail_vv_return_hh {a : ℕ}
    (hJ : SkewAreaInduction.JointPackage a) {F H : Diagram} {χ ψ : Chart}
    (hχ : χ.IsSourceMinimal F) (hω : χ.ω.IsLegalNonempty) (hH : IsConnectedSkew H)
    (hwhole : cellSchur F = cellSchur H) (hn : F.card = a + 1)
    (hψ : ψ.IsProperLegal) (hm : ψ.IsChartOf (antitranspose H)) (hp : ψ.period = χ.period)
    (hcase : ψ.ω.case = .a) (hphase : ψ.ω.HasPhases χ.ω.widthZ 0) :
    ∃ η : Chart, η.IsProperLegal ∧ η.IsChartOf H ∧ η.period = χ.period ∧
      η.ω.case = .b ∧ η.ω.HasPhases χ.ω.widthZ 0 ∧
      (2 ≤ η.D.card ∧ η.D.card ≤ a) ∧ (2 ≤ η.ω.E.card ∧ η.ω.E.card ≤ a) ∧
      H ∈ fiberClass cellSchur χ.ω (cellSchur χ.D) := by
  have hw := hω.width_pos
  rcases hphase with ⟨_, hz, _⟩ | ⟨hW, hph⟩
  · omega
  have hmark : ψ.ω = ψ.ω.anti.anti := (MarkedInner.anti_anti ψ.ω).symm
  obtain ⟨hη, hηH, _, hμ, hleg, hca, hPh, hper, _, hD, hE, hFiber⟩ :=
    ordinary_original_exact_vv_mark_of_hh_chart hJ hχ hH hwhole hn hψ hm hW hcase hmark hph
  have heq : ψ.at.period = χ.period := ψ.at_period.trans hp
  have hηcase : ψ.at.ω.case = .b := hμ ▸ hca
  have hηph : ψ.at.ω.HasPhases χ.ω.widthZ 0 := Or.inr ⟨hμ ▸ hleg.2, hμ ▸ hPh⟩
  have hηE : ψ.at.ω.E.card ≤ a := by
    rw [hμ]
    exact Nat.lt_succ_iff.mp hE.2
  refine ⟨ψ.at, hη, hηH, heq, hηcase, hηph,
    ⟨hη.2.1, Nat.lt_succ_iff.mp hD.2⟩, ⟨hη.2.2.1, hηE⟩, hFiber⟩

/-- The actual no-live VV source is first compared in its whole HH gauge.
The two strict factor bounds and the prescribed fiber refer to the original
specified mate and original source minimum. -/
theorem ordinary_no_tail_vv_no_live_prescribed_fiber {a : ℕ}
    (hJ : SkewAreaInduction.JointPackage a) {F H : Diagram} {χ : Chart}
    (hχ : χ.IsSourceMinimal F) (hω : χ.ω.IsLegalNonempty) (hcase : χ.ω.case = .b)
    (hphase : χ.ω.IsPhases χ.ω.widthZ 0) (hrow : IsRowDiagram χ.D)
    (hH : IsConnectedSkew H) (hwhole : cellSchur F = cellSchur H) (hn : F.card = a + 1) :
    ∃ η : Chart, η.IsProperLegal ∧ η.IsChartOf H ∧ η.period = χ.period ∧
      η.ω.case = .b ∧ η.ω.HasPhases χ.ω.widthZ 0 ∧
      (2 ≤ η.D.card ∧ η.D.card ≤ a) ∧ (2 ≤ η.ω.E.card ∧ η.ω.E.card ≤ a) ∧
      H ∈ fiberClass cellSchur χ.ω (cellSchur χ.D) := by
  obtain ⟨hmin, hD, _, hper, hw, hHH, hleg, hPh⟩ :=
    ordinary_vv_source_frame hχ hcase hω.2 hphase
  have hanti : cellSchur (antitranspose F) = cellSchur (antitranspose H) :=
    (ordinary_antitranspose_whole_eq_iff F H).mpr hwhole
  have harea : (antitranspose F).card = a + 1 := by rw [card_antitranspose, hn]
  have hphase' : χ.at.ω.IsPhases χ.at.ω.widthZ 0 := by rw [hw]; exact hPh
  obtain ⟨ψ, hproper, hChart, hP, hCa, hφ, _, _, _⟩ :=
    ordinary_no_tail_no_live_prescribed_fiber hJ hmin hleg hHH hphase'
      (by rw [hD]; exact hrow) (isConnectedSkew_antitranspose hH) hanti harea
  rw [hw] at hφ
  exact ordinary_no_tail_vv_return_hh hJ hχ hω hH hwhole hn hproper hChart
    (hP.trans hper) hCa hφ

end SkewRestorationBash
