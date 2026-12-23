/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.CellsRestrictedExit
import SkewRestorationBash.Exit.StraightHeadFreeCard

/-!
# The native-head inputs of a pure-cell setting

Every hypothesis of the straight-head consumers that is not about the source mark's words is
supplied by a pure-cell setting with a gap between the head and the next period.
-/

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction
open SkewRibbonPeriod (interior)

theorem cells_native_data {n : ℕ} (hJ : JointPackage n) {F H : Diagram} {χ : Chart}
    (hset : CellsSetting n F H χ) (hgap : χ.ω.widthZ + 1 < χ.ω.period) :
    χ.ω.IsLegal ∧ 2 ≤ χ.ω.period ∧ IsConnectedSkew χ.D ∧ 2 ≤ χ.D.card ∧
      HasDiscreteInterior χ.D ∧ (interior χ.D).Nonempty ∧ IsConnectedSkew H ∧
      cellSchur H = cellSchur (χ.ω.compose χ.D) ∧ 2 ≤ span χ.D ∧
      span H = (span H - 1) + 1 ∧
      (∃ d : ℕ, χ.ω.width + 1 + (d + 1) = χ.ω.period.toNat) ∧
      (span H - 1) + 1 = span χ.D * χ.ω.period.toNat + χ.ω.width ∧
      χ.ω.width < χ.ω.period.toNat ∧
      (cellProfile H).2.xi 0 = (((span H - 1) + 1 : ℕ) : ℤ) ∧
      (cellProfile (χ.ω.compose χ.D)).2.xi 0 = (((span H - 1) + 1 : ℕ) : ℤ) ∧
      (cellProfile (SkewGluing.rotate H)).2.xi 0 = (((span H - 1) + 1 : ℕ) : ℤ) ∧
      (cellProfile (SkewGluing.rotate (χ.ω.compose χ.D))).2.xi 0 = (((span H - 1) + 1 : ℕ) : ℤ) := by
  obtain ⟨hχ, hH, hs, hn, hk⟩ := hset
  obtain ⟨hm, hq, hN, -⟩ := cells_exit_data hJ hχ hH hs hn hk
  obtain ⟨hproper, ⟨t, ht⟩, -⟩ := id hχ
  obtain ⟨hD, hD2, hE2, hω⟩ := hproper
  have hwhole : cellSchur H = cellSchur (χ.ω.compose χ.D) := by
    rw [← hs, ht, cellSchur_translate]
    rfl
  have hspan : span H = (span H - 1) + 1 := by
    have := span_pos hH; omega
  have hpZ : (χ.ω.period.toNat : ℤ) = χ.ω.period := Int.toNat_of_nonneg hω.period_pos.le
  have hwZ : χ.ω.widthZ = (χ.ω.width : ℤ) := rfl
  have hF : IsConnectedSkew (χ.ω.compose χ.D) := hω.isConnectedSkew_compose hD
  have hspanF : span (χ.ω.compose χ.D) = span H :=
    span_eq_of_cellSchur_eq hF hH hwhole.symm
  have hxiH : (cellProfile H).2.xi 0 = (((span H - 1) + 1 : ℕ) : ℤ) := by
    rw [← hspan, ← SkewRibbonPeriod.span_eq_xi_zero hH]
  have hxiF : (cellProfile (χ.ω.compose χ.D)).2.xi 0 = (((span H - 1) + 1 : ℕ) : ℤ) := by
    rw [← hspan, ← hspanF, ← SkewRibbonPeriod.span_eq_xi_zero hF]
  have hxiHr : (cellProfile (SkewGluing.rotate H)).2.xi 0 = (((span H - 1) + 1 : ℕ) : ℤ) := by
    rw [← hspan, ← SkewRibbonPeriod.span_eq_xi_zero (isConnectedSkew_rotate hH), span_rotate]
  have hxiFr : (cellProfile (SkewGluing.rotate (χ.ω.compose χ.D))).2.xi 0 =
      (((span H - 1) + 1 : ℕ) : ℤ) := by
    rw [← hspan, ← hspanF, ← SkewRibbonPeriod.span_eq_xi_zero (isConnectedSkew_rotate hF),
      span_rotate]
  refine ⟨hω, hq, hD, hD2, hk.2, hk.1, hH, hwhole, hm, hspan, ?_, ?_, ?_, hxiH, hxiF, hxiHr,
    hxiFr⟩
  · refine ⟨χ.ω.period.toNat - χ.ω.width - 2, ?_⟩
    have : (χ.ω.widthZ : ℤ) + 1 < χ.ω.period := hgap
    omega
  · rw [← hspan]
    have h1 : (span H : ℤ) = span χ.D * χ.ω.period + χ.ω.widthZ := hN
    have : (span H : ℤ) = ((span χ.D * χ.ω.period.toNat + χ.ω.width : ℕ) : ℤ) := by
      push_cast
      rw [h1, hpZ]
      rfl
    exact_mod_cast this
  · have : (χ.ω.widthZ : ℤ) + 1 < χ.ω.period := hgap
    omega

end SkewRestorationBash
