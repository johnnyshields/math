/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.PureCellDoubleFreeHeads

/-!
# Literal native tables from two-cell probes

Both native bit probes have genuine cuts before and after their internal
head. These cuts recover the entire ordered probe tables on both sides;
the probe functions are not used to replace either original parent.
-/

namespace SkewRestorationBash

open SkewGluing

noncomputable section

private theorem double_free_probe_height_one {D : Diagram}
    (hBit : Xw D 1 = Yw D 1) : hwd D 1 = 1 := by
  have h := hwd_succ D (k := 0) (by decide)
  rw [zero_add, hwd_zero, hBit, sub_self, add_zero] at h
  exact h

/-- The three original cuts of the two-cell native probe: after the true
first cap, before the internal head, and after that same head. -/
theorem double_free_native_probe_true_cuts {β : MarkedInner} (hβ : β.IsLegal)
    (hp₂ : 2 ≤ β.period) {D : Diagram} (hD : IsConnectedSkew D)
    (hSpan : span D = 2) (hBit : Xw D 1 = Yw D 1) :
    let p := β.period.toNat
    let w := β.width
    HasPhysicalSquareCutBefore (β.compose D) (w + 1) ∧
      HasPhysicalSquareCutBefore (β.compose D) p ∧
      HasPhysicalSquareCutBefore (β.compose D) (p + (w + 1)) := by
  let p := β.period.toNat
  let w := β.width
  have hpZ : (p : ℤ) = β.period := Int.toNat_of_nonneg hβ.period_pos.le
  have hwZ : (w : ℤ) = β.widthZ := rfl
  have hp : 0 < p := by omega
  have hC := hβ.isConnectedSkew_compose hD
  have hDZ : (span D : ℤ) = 2 := by exact_mod_cast hSpan
  have hSpanC : span (β.compose D) = 2 * p + w := by
    have h := MarkedInner.span_compose_Z hβ hD
    rw [hDZ, ← hpZ, ← hwZ] at h
    exact_mod_cast h
  have h₀ := hβ.hwd_compose_private hp₂ hD (j := 0) (by decide) (by omega)
  have h₁ := hβ.hwd_compose_private hp₂ hD (j := 1) (by decide) (by omega)
  have hC0 : hwd (β.compose D) (w : ℤ) = 1 := by
    simpa only [zero_mul, zero_add, hwd_zero, hwZ] using h₀.1
  have hL : hwd (β.compose D) ((p - 1 : ℕ) : ℤ) = 1 := by
    rw [Nat.cast_sub (Nat.succ_le_of_lt hp), Nat.cast_one, hpZ]
    simpa only [zero_mul, zero_add, hwd_zero] using h₀.2
  have hR : hwd (β.compose D) ((p + w : ℕ) : ℤ) = 1 := by
    rw [Nat.cast_add, hpZ, hwZ]
    simpa only [one_mul, double_free_probe_height_one hBit] using h₁.1
  have htC : w < span (β.compose D) := by rw [hSpanC]; omega
  have htL : p - 1 < span (β.compose D) := by rw [hSpanC]; omega
  have htR : p + w < span (β.compose D) := by rw [hSpanC]; omega
  have hcap := (physical_square_cut_after_iff_word_height hC htC).mpr hC0
  have hleft := (physical_square_cut_after_iff_word_height hC htL).mpr hL
  have hright := (physical_square_cut_after_iff_word_height hC htR).mpr hR
  rw [Nat.sub_add_cancel (Nat.succ_le_of_lt hp)] at hleft
  rw [Nat.add_assoc] at hright
  exact ⟨hcap, hleft, hright⟩

private theorem double_free_probe_table_from_diagram {D : Diagram} {p w : ℕ}
    (hD : IsConnectedSkew D) (hp : 0 < p) (hSpan : span D = 2 * p + w)
    (hC : HasPhysicalSquareCutBefore D (w + 1))
    (hL : HasPhysicalSquareCutBefore D p) (hR : HasPhysicalSquareCutBefore D (p + (w + 1))) :
    ∃ B : DoubleFreeHeadBoard w, ∀ x : Fin (w + 1),
      (x ∈ Set.range B.board.rows ↔ (x.val : ℤ) ∈ terminalClosedRows D p w) ∧
      (x ∈ Set.range B.board.cols ↔ (x.val : ℤ) ∈ terminalClosedCols D p w) := by
  let n := span D - 1
  have hn : n + 1 = span D := by dsimp only [n]; omega
  have ht : (cellProfile D).2.xi 0 = ((n + 1 : ℕ) : ℤ) := by
    rw [hn]
    exact (SkewRibbonPeriod.span_eq_xi_zero hD).symm
  have h₀ : 0 + (w + 1) ≤ n + 1 := by rw [hn, hSpan]; omega
  have hw : p + (w + 1) ≤ n + 1 := by rw [hn, hSpan]; omega
  obtain ⟨B⟩ := original_double_free_ambient_read ht h₀ hw hC hL hR
  exact ⟨B.head, B.closed_flags hD hp⟩

/-- Produce the two actual probe head tables and their two turned tables
from the genuine respective square cuts. Nothing is inferred from the
same-read gauge or from a pair of normalized inverses. -/
theorem double_free_native_probes_of_legal_mark {β : MarkedInner} (hβ : β.IsLegal)
    (hp₂ : 2 ≤ β.period) : Nonempty (DoubleFreeNativeProbes β β.period β.width) := by
  let p := β.period.toNat
  let w := β.width
  have hpZ : (p : ℤ) = β.period := Int.toNat_of_nonneg hβ.period_pos.le
  have hp : 0 < p := by omega
  have hlower (b : Bool) : ∃ B : DoubleFreeHeadBoard w, ∀ x : Fin (w + 1),
      (x ∈ Set.range B.board.rows ↔ (x.val : ℤ) ∈
        terminalClosedRows (β.compose (freeHeadBitProbe b)) β.period w) ∧
      (x ∈ Set.range B.board.cols ↔ (x.val : ℤ) ∈
        terminalClosedCols (β.compose (freeHeadBitProbe b)) β.period w) := by
    obtain ⟨hB, hs, hx, hy⟩ := free_head_probe_facts b
    have hC := hβ.isConnectedSkew_compose hB
    have hS : span (β.compose (freeHeadBitProbe b)) = 2 * p + w := by
      have h := MarkedInner.span_compose hB hβ
      rw [hs, ← hpZ] at h
      exact_mod_cast h
    obtain ⟨hc, hl, hr⟩ := double_free_native_probe_true_cuts hβ hp₂ hB hs (hx.trans hy.symm)
    obtain ⟨B, hB'⟩ := double_free_probe_table_from_diagram hC hp hS hc hl hr
    exact ⟨B, by simpa only [hpZ] using hB'⟩
  have hupper (b : Bool) : ∃ B : DoubleFreeHeadBoard w, ∀ x : Fin (w + 1),
      (x ∈ Set.range B.board.rows ↔ (x.val : ℤ) ∈
        terminalClosedRows (rotate (β.compose (freeHeadBitProbe b))) β.period w) ∧
      (x ∈ Set.range B.board.cols ↔ (x.val : ℤ) ∈
        terminalClosedCols (rotate (β.compose (freeHeadBitProbe b))) β.period w) := by
    obtain ⟨hB, hs, hx, hy⟩ := free_head_probe_facts b
    have hBr := isConnectedSkew_rotate hB
    have hsr : span (rotate (freeHeadBitProbe b)) = 2 := span_rotate.trans hs
    have hsZ : (span (freeHeadBitProbe b) : ℤ) = 2 := by exact_mod_cast hs
    have hWords := terminal_closed_words_rotate hB (x := 1) (by decide) (by omega)
    rw [hsZ, show (2 : ℤ) - 1 = 1 by norm_num] at hWords
    have hEq := hWords.1.trans (hy.trans (hx.symm.trans hWords.2.symm))
    have hp₂r : 2 ≤ β.rotate.period := by rwa [MarkedInner.period_rotate]
    have hcr := MarkedInner.rotate_compose hB.2.1 (ω := β)
    obtain ⟨hc, hl, hr⟩ := double_free_native_probe_true_cuts
      (MarkedInner.isLegal_rotate hβ) hp₂r hBr hsr hEq
    have hpR : β.rotate.period.toNat = p := by rw [MarkedInner.period_rotate]
    have hwR : β.rotate.width = w := MarkedInner.width_rotate _
    rw [hwR, hcr] at hc
    rw [hpR, hcr] at hl
    rw [hpR, hwR, hcr] at hr
    have hS : span (rotate (β.compose (freeHeadBitProbe b))) = 2 * p + w := by
      rw [span_rotate]
      have h := MarkedInner.span_compose hB hβ
      rw [hs, ← hpZ] at h
      exact_mod_cast h
    obtain ⟨B, hB'⟩ := double_free_probe_table_from_diagram
      (isConnectedSkew_rotate (hβ.isConnectedSkew_compose hB)) hp hS hc hl hr
    exact ⟨B, by simpa only [hpZ] using hB'⟩
  choose L hL using hlower
  choose R hR using hupper
  exact ⟨⟨L, R, hL, hR⟩⟩

end

end SkewRestorationBash
