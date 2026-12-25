/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-tensor/lean/SkewRestorationTensor/ShortRibbonRestoration.lean (cited tensor)
import SkewRestorationTensor.PrimePitch
import SkewRestorationTensor.RibbonPrivateCount
import SkewRestorationTensor.ShortRibbonHeads

/-!
# Ribbon restoration when every width-one head pair spans

The unordered corner identity transfers the source spanning condition to the mate. It gives
positive head-row agreement in both readings; short private bands supply the other readouts
of the variation bound. The relevant pitches are two and three, so the prime-pitch fiber
comparison applies as well.
-/

namespace SkewRestorationTensor

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators

/-- Stationary terminal diagonals of width-one heads on a mate give the directed head readout,
including the terminal cap. -/
private theorem short_ribbon_head_from_diagonals {F H : Diagram} {χ : Chart} {p : ℕ}
    (hF : IsConnectedSkew F) (hH : IsConnectedSkew H) (hS : cellSchur F = cellSchur H)
    (hχ : χ.IsProperLegal) (hch : χ.IsChartOf F) (hp : χ.period = p)
    (hw : χ.ω.width = 1) (ribbon : ∀ j, j < span χ.D → heightB χ.D j = 1)
    (both : ∀ i, 0 < i → i < span χ.D →
      ribbonActualHead (cellProfile H).2 p 1 i 1 1 = ribbonActualHead (cellProfile H).2 p 1 0 1 1 ∧
      ribbonActualHead (cellProfile (rotate H)).2 p 1 i 1 1 =
        ribbonActualHead (cellProfile (rotate H)).2 p 1 0 1 1) :
    ∀ l k, k ≤ span H → k % p ≤ χ.ω.width →
      support (wordX H) (wordY H) l k ≤ support (wordX H) (wordY H) l (k % p) := by
  apply ribbon_mate_head_of_rows hF hH hS hχ hch hp ribbon
  · intro i hi
    by_cases h : i = 0
    · subst i; intros; rfl
    · rw [hw]
      exact (short_head_positive_rows_iff _ _ _).mpr (both i (by omega) hi).1
  · have hM : 2 ≤ span χ.D := (chart_numerics hp.symm hχ).2.2.1
    rw [hw]
    exact (short_head_positive_rows_iff _ _ _).mpr (both (span χ.D - 1) (by omega) (by omega)).2

/-- A mate with short private bands and stationary width-one terminal diagonals in both
readings has exactly two slots and the resulting proper chart. -/
theorem restore_short_ribbon_of_diagonals {F H : Diagram} {χ : Chart} {p : ℕ}
    (hF : IsConnectedSkew F) (hH : IsConnectedSkew H) (hS : cellSchur F = cellSchur H)
    (hχ : χ.IsProperLegal) (hch : χ.IsChartOf F) (hp : χ.period = p)
    (hw : χ.ω.width = 1) (hlen : p - χ.ω.width - 1 ≤ 1)
    (ribbon : ∀ j, j < span χ.D → heightB χ.D j = 1)
    (diag : ∀ i, 0 < i → i < span χ.D →
      ribbonActualHead (cellProfile H).2 p 1 i 1 1 = ribbonActualHead (cellProfile H).2 p 1 0 1 1 ∧
      ribbonActualHead (cellProfile (rotate H)).2 p 1 i 1 1 =
        ribbonActualHead (cellProfile (rotate H)).2 p 1 0 1 1) :
    (diagramVariesSet H p).card = 2 ∧
      ∃ ψ : Chart, ψ.IsProperLegal ∧ ψ.IsChartOf H ∧ ψ.period = p ∧
        ψ.ω.width = χ.ω.width ∧ span ψ.D = span χ.D ∧ span ψ.ω.E = p + χ.ω.width ∧
        2 ≤ ψ.D.card ∧ ψ.D.card < F.card ∧ 2 ≤ ψ.ω.E.card ∧ ψ.ω.E.card < F.card := by
  obtain ⟨priv, privR⟩ := ribbon_mate_short_private_repeat hF hH hS hχ hch hp hlen ribbon
  have head := short_ribbon_head_from_diagonals hF hH hS hχ hch hp hw ribbon diag
  have hpR : χ.rotate.period = p := chart_turn_period hp
  have hwR : χ.rotate.ω.width = χ.ω.width := MarkedInner.width_rotate χ.ω
  have spanR : span χ.rotate.D = span χ.D := span_rotate
  have ribbonR (j : ℕ) (hj : j < span χ.rotate.D) : heightB χ.rotate.D j = 1 := by
    rw [spanR] at hj
    change heightB (rotate χ.D) j = 1
    rw [heightB_rotate_reflect hχ.1 hj]
    exact ribbon _ (by omega)
  have eqR : cellSchur (rotate F) = cellSchur (rotate H) := by
    simpa only [cellSchur_rotate] using hS
  have headR := short_ribbon_head_from_diagonals (isConnectedSkew_rotate hF)
    (isConnectedSkew_rotate hH) eqR hχ.rotate (TwoRoots.chart_rotate hχ hch) hpR
    (hwR.trans hw) ribbonR (by
      intro i hi0 hi
      rw [rotate_rotate, and_comm]
      exact diag i hi0 (spanR ▸ hi))
  rw [hwR] at headR
  exact restore_of_at_most_two_slots hχ hp hch hH hS.symm
    (ribbon_mate_two_slots_of_band_readouts hF hH hS hχ hch hp ribbon ⟨head, priv⟩ ⟨headR, privR⟩)

/-- A width-one ribbon with at most one private site per period restores on every Schur mate
if each internal source pair has a spanning member. -/
theorem restore_short_spanning_ribbon {F H : Diagram} {χ : Chart} {p : ℕ}
    (hF : IsConnectedSkew F) (hH : IsConnectedSkew H) (hS : cellSchur F = cellSchur H)
    (hχ : χ.IsProperLegal) (hch : χ.IsChartOf F) (hp : χ.period = p)
    (hw : χ.ω.width = 1) (hlen : p - χ.ω.width - 1 ≤ 1)
    (ribbon : ∀ j, j < span χ.D → heightB χ.D j = 1)
    (spanning : ∀ i, 0 < i → i < span χ.D →
      ribbonActualHead (cellProfile F).2 p 1 i 0 1 ≠ 0 ∨
        ribbonActualHead (cellProfile (rotate F)).2 p 1 i 0 1 ≠ 0) :
    (diagramVariesSet H p).card = 2 ∧
      ∃ ψ : Chart, ψ.IsProperLegal ∧ ψ.IsChartOf H ∧ ψ.period = p ∧
        ψ.ω.width = χ.ω.width ∧ span ψ.D = span χ.D ∧ span ψ.ω.E = p + χ.ω.width ∧
        2 ≤ ψ.D.card ∧ ψ.D.card < F.card ∧ 2 ≤ ψ.ω.E.card ∧ ψ.ω.E.card < F.card := by
  apply restore_short_ribbon_of_diagonals hF hH hS hχ hch hp hw hlen ribbon
  intro i hi0 hi
  have hcorners := ribbon_mate_internal_corner_unordered hF hH hS hχ hch hp ribbon
    (by omega) i hi0 hi
  dsimp only at hcorners
  have last : Fin.last 1 = (1 : Fin 2) := by decide
  rw [hw, last] at hcorners
  have matched : ribbonActualHead (cellProfile H).2 p 1 i 0 1 ≠ 0 ∨
      ribbonActualHead (cellProfile (rotate H)).2 p 1 i 0 1 ≠ 0 := by
    rcases hcorners with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · rw [← ha, ← hb]
      exact spanning i hi0 hi
    · rw [← hb, ← ha, or_comm]
      exact spanning i hi0 hi
  exact short_ribbon_mate_pair_spanning_stationary hF hH hS hχ hch hp ribbon hw i hi0 hi matched

/-- The short spanning-pair ribbon class is the full prescribed marked fiber. The only
possible pitches are two and three. -/
theorem short_spanning_ribbon_fiber_class_eq {χ : Chart} {p : ℕ}
    (hχ : χ.IsProperLegal) (hp : χ.period = p) (hw : χ.ω.width = 1)
    (hlen : p - χ.ω.width - 1 ≤ 1)
    (ribbon : ∀ j, j < span χ.D → heightB χ.D j = 1)
    (spanning : ∀ i, 0 < i → i < span χ.D →
      ribbonActualHead (cellProfile χ.parent).2 p 1 i 0 1 ≠ 0 ∨
        ribbonActualHead (cellProfile (rotate χ.parent)).2 p 1 i 0 1 ≠ 0) :
    {H | connectedClass (cellSchur χ.parent) H} = fiberClass cellSchur χ.ω (cellSchur χ.D) := by
  have hp2 := (chart_numerics hp.symm hχ).2.1
  have prime : p.Prime := by
    have h : p = 2 ∨ p = 3 := by omega
    rcases h with rfl | rfl <;> decide
  apply prime_pitch_fiber_class_eq prime hχ hp
  intro H hH
  have hF := hχ.2.2.2.isConnectedSkew_compose hχ.1
  obtain ⟨_, ψ, hψ, hψH, hψp, _⟩ := restore_short_spanning_ribbon hF hH.1 hH.2.symm hχ
    ⟨0, translate_zero.symm⟩ hp hw hlen ribbon spanning
  exact ⟨ψ, hψ, hψH, hψp⟩

end SkewRestorationTensor
