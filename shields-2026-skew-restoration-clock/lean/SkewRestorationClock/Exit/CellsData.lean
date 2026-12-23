/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Statement
import SkewRestorationClock.PureCellSynchronization
import SkewRestorationClock.UniformMarkAdmission

/-!
# Data of the pure-cell exit

For a source-minimal chart whose outer has a nonempty discrete interior, the specified mate
carries one actual child \(Y\) of the source inner's whole, and the inner's full original mark
transfers to \(Y\) or its half-turn.  The mate has the span of the source parent, and the outer
span is at least two.  These are the inputs the decoder consumes together with the central,
head, seam and terminal words.
-/

namespace SkewRestorationClock

open SkewGluing SkewAreaInduction
open SkewRibbonPeriod (interior)

/-- The actual child, the transferred mark and the span arithmetic of the pure-cell exit. -/
theorem cells_exit_data {n : ℕ} (hJ : JointPackage n) {F H : Diagram} {χ : Chart}
    (hχ : χ.IsSourceMinimal F) (hH : IsConnectedSkew H) (hs : cellSchur F = cellSchur H)
    (hn : F.card = n + 1) (hk : hasInteriorTopology χ.D .cells) :
    2 ≤ span χ.D ∧ 2 ≤ χ.ω.period ∧ (span H : ℤ) = span χ.D * χ.ω.period + χ.ω.widthZ ∧
    ∃ Y ∈ edgeComponents (interior H), cellSchur Y = cellSchur χ.ω.E ∧
      (span Y : ℤ) = χ.ω.period + χ.ω.widthZ ∧
      ∃ Z : Diagram, (Z = Y ∨ Z = SkewGluing.rotate Y) ∧
        let α := χ.ω.translate (-(sw χ.ω.E))
        let β : MarkedInner := ⟨SkewGluing.normalize Z, α.W, χ.ω.v, χ.ω.case⟩
        let γ := β.translate (sw Z)
        γ.IsLegal ∧ γ.E = Z ∧ γ.period = χ.ω.period ∧ γ.width = χ.ω.width ∧
          γ.case = χ.ω.case ∧ γ.v = χ.ω.v ∧ β.hatMark β.W = α.hatMark α.W := by
  obtain ⟨hproper, ⟨t, ht⟩, _⟩ := id hχ
  obtain ⟨hD, hD2, hE2, hω⟩ := hproper
  have hF : IsConnectedSkew F := isConnectedSkew_of_isSourceMinimal hχ
  have hspanF : (span F : ℤ) = span χ.D * χ.ω.period + χ.ω.widthZ := by
    rw [ht, span_translate]
    exact MarkedInner.span_compose_Z hω hD
  have hspanH : span F = span H := span_eq_of_cellSchur_eq hF hH hs
  have hq : 2 ≤ χ.ω.period := by
    have hnat : (2 : ℤ) ≤ (χ.period.toNat : ℤ) := by
      exact_mod_cast (show χ.IsProperLegal from ⟨hD, hD2, hE2, hω⟩).two_le_period
    rw [(show χ.IsProperLegal from ⟨hD, hD2, hE2, hω⟩).period_toNat] at hnat
    exact hnat
  have hwhole : cellSchur H = cellSchur (χ.ω.compose χ.D) := by
    rw [← hs, ht, cellSchur_translate]
    rfl
  obtain ⟨Y, hY, hYs, hYspan, -⟩ :=
    pure_cell_synchronization_of_discrete hω hq hD hD2 hk.2 hk.1 hH hwhole
  have hYc : IsConnectedSkew Y := isConnectedSkew_component
    (CornerGluing.IsSkew.interior hH.1) hY
  refine ⟨?_, hq, ?_, Y, hY, hYs, ?_, ?_⟩
  · exact two_le_span_of_two_le_card hD hD2
  · rw [← hspanH]; exact hspanF
  · have hp := (show χ.IsProperLegal from ⟨hD, hD2, hE2, hω⟩).period_toNat
    change (span Y : ℤ) = χ.ω.period + (χ.ω.width : ℤ)
    rw [hYspan]
    push_cast
    change ((χ.period.toNat : ℤ)) + _ = χ.ω.period + _
    rw [hp]
    rfl
  · exact uniform_original_mark_admission hJ hχ hn hYc hYs.symm

/-- A legal mark with the source's period and width whose inner is the given actual child
itself, in the frame the mate reads. -/
theorem cells_exit_mark {n : ℕ} (hJ : JointPackage n) {F H Y : Diagram} {χ : Chart}
    (hχ : χ.IsSourceMinimal F) (hn : F.card = n + 1) (hH : IsConnectedSkew H)
    (hY : Y ∈ edgeComponents (interior H)) (hYs : cellSchur Y = cellSchur χ.ω.E) :
    ∃ ω : MarkedInner, ω.IsLegal ∧ ω.E = Y ∧ ω.period = χ.ω.period ∧
      ω.width = χ.ω.width := by
  have hYc : IsConnectedSkew Y := isConnectedSkew_component
    (CornerGluing.IsSkew.interior hH.1) hY
  obtain ⟨Z, hZ, hω, hE, hper, hwid, -, -, -⟩ :=
    uniform_original_mark_admission hJ hχ hn hYc hYs.symm
  rcases hZ with rfl | rfl
  · exact ⟨_, hω, hE, hper, hwid⟩
  · refine ⟨MarkedInner.rotate _, MarkedInner.isLegal_rotate hω, ?_, ?_, ?_⟩
    · change SkewGluing.rotate _ = Y
      rw [hE, SkewGluing.rotate_rotate]
    · rw [MarkedInner.period_rotate]; exact hper
    · rw [MarkedInner.width_rotate]; exact hwid

end SkewRestorationClock
