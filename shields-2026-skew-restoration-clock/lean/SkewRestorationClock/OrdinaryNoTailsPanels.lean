/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.OrdinaryNoTailsCorners
import SkewRestorationClock.OrdinaryNoTailsLive

/-!
# Literal source panels of the ordinary no-tail chart

At an internal grid the source puts the tied live port on the first column
and last row of the true marked panel. The opposite two flags are absent.
Every proper flag of the mark is copied literally.
-/

namespace SkewRestorationClock

open SkewGluing MarkedInner

/-- The concrete complete marked-panel words at a real internal source grid.
The live bit is the actual outer word, not a choice of occurrence allocation. -/
theorem ordinary_no_tail_source_panel_words {ω : MarkedInner} {D : Diagram}
    (hω : ω.IsLegalNonempty) (ha : ω.case = .a) (hp : 2 ≤ ω.period)
    (hph : ω.IsPhases ω.widthZ 0) (hD : IsConnectedSkew D)
    (hI : SkewRibbonPeriod.interior D = ∅) {j : ℤ} (hj : 0 < j) (hjM : j < span D) :
    let F := ω.compose D
    let b := j * ω.period
    let ε := Xw D j
    (ε = 0 ∨ ε = 1) ∧ Xw F b = 0 ∧ Yw F b = ε ∧
      Xw F (b + ω.widthZ) = ε ∧ Yw F (b + ω.widthZ) = 0 ∧
      ∀ u : ℤ, 0 < u → u < ω.widthZ →
        Xw F (b + u) = Xw ω.W u ∧ Yw F (b + u) = Yw ω.W u := by
  intro F b ε
  let p := ω.period
  let w := ω.widthZ
  let M : ℤ := span D
  have hF : IsConnectedSkew F := hω.1.isConnectedSkew_compose hD
  have hW := hω.nonemptyMark.2.1
  have hN : (span F : ℤ) = M * p + w := MarkedInner.span_compose_Z hω.1 hD
  have hp₀ : 0 < p := by change 0 < ω.period; omega
  have hw : 0 < w := hω.width_pos
  have hwp : w < p := hω.width_lt_period
  change j < M at hjM
  have hb : b = j * p := rfl
  have hb₀ : 0 < b := by rw [hb]; exact mul_pos hj hp₀
  have hbM : b ≤ M * p := by rw [hb]; exact mul_le_mul_of_nonneg_right hjM.le hp₀.le
  have hbN : b + w ≤ (span F : ℤ) := by rw [hN]; omega
  have hspan : (span ω.W : ℤ) = w := rfl
  have hx : Xw D j = Yw D j := by
    rw [Xw_of_mem (by omega) hjM, Yw_of_mem (by omega) hjM]
    exact (SkewRibbonPeriod.words_eq_of_ribbon hD hI (by omega) hjM).symm
  have hports : Xw F (b + w) = ε ∧ Yw F b = ε := by
    have hv := hω.ports_a hD ha hph j hj.le hjM.le
    have ht : Xw F (b + w) = Xw D j ∧ Yw F b = Yw D j := by
      simpa only [ha, portDecode, add_zero, Prod.mk.injEq] using hv
    exact ⟨ht.1, ht.2.trans hx.symm⟩
  have hphase : ω.HasPhases w 0 := Or.inr ⟨hω.2, hph⟩
  have hz₀ : b % p = 0 := by
    rw [hb]
    simpa only [zero_add, Int.zero_emod] using Int.add_mul_emod_self_right 0 j p
  have hd₀ : (b - 1) / p = j - 1 := by
    rw [hb]
    apply ediv_eq_of_bounds hp₀
    · rw [sub_mul, one_mul]; omega
    · rw [show j - 1 + 1 = j by ring]; omega
  have hread : natPos p M b = p := by
    rw [natPos, ite_eq_right (not_le.mpr hb₀), hd₀, min_eq_left (show j - 1 ≤ M - 1 by omega)]
    rw [hb]
    ring
  have hzeroX : Xw F b = 0 := by
    have hN₀ : b ≤ (span F : ℤ) := by omega
    have hu := (hω.1.compose_native hphase hp hD b hb₀.le hN₀).1
    change (b % p ∉ holesB ω.case w 0 → Xw F b = Xw ω.E (natPos p M b)) at hu
    rw [hz₀, hread] at hu
    have hw₁ : (0 : ℤ) ∉ holesB ω.case w 0 := by simp [ha, holesB, (ne_of_lt hw : 0 ≠ w)]
    exact (hu hw₁).trans ((SkewAreaInduction.native_period_seam_nonvariable
      hω.1 hphase).1 hw₁)
  have hstep (k : ℤ) (hk : 0 ≤ k) (hkM : k < M) :
      Yw F (k * p + w) = Yw ω.E w := by
    have hPos := mul_nonneg hk hp₀.le
    have hLo : 0 < k * p + w := by omega
    have hHi : k * p + w ≤ (span F : ℤ) := by
      have hle := mul_le_mul_of_nonneg_right hkM.le hp₀.le
      rw [hN]
      omega
    have hd : (k * p + w - 1) / p = k := by
      apply ediv_eq_of_bounds hp₀
      · omega
      · rw [add_mul, one_mul]; omega
    have hpos : natPos p M (k * p + w) = w := by
      rw [natPos, ite_eq_right (not_le.mpr hLo), hd, min_eq_left (show k ≤ M - 1 by omega)]
      ring
    have hv := (hω.1.compose_native hphase hp hD _ hLo.le hHi).2
    change ((k * p + w) % p ∉ holesA ω.case w 0 →
      Yw F (k * p + w) = Yw ω.E (natPos p M (k * p + w))) at hv
    rw [hpos] at hv
    apply hv
    rw [add_comm, Int.add_mul_emod_self_right, Int.emod_eq_of_lt hw.le hwp]
    simp [ha, holesA, hw.ne']
  have hzeroY : Yw F (b + w) = 0 := by
    have h₀ := hstep 0 le_rfl (by have := span_pos hD; change 0 < (span D : ℤ); omega)
    simp only [zero_mul, zero_add] at h₀
    rw [hb, hstep j hj.le hjM, ← h₀]
    have h := (ordinary_first_mark_closed_words hω ha hp hph hD
      (k := w) hw.le le_rfl).2
    rw [h, ← hspan]
    exact Yw_span (span_pos hW)
  refine ⟨Xw_bit hD hj.le hjM.le, hzeroX, hports.2, hports.1, hzeroY, ?_⟩
  intro u hu huw
  have h₀ := ordinary_no_tail_source_repeat hω ha hp hph hD hj.le hjM.le hu
    (huw.trans hwp) huw.ne (by omega)
  have h₁ := ordinary_first_mark_closed_words hω ha hp hph hD (k := u) hu.le huw.le
  rw [ite_eq_right huw.ne, sub_zero] at h₁
  exact ⟨h₀.1.trans h₁.1, h₀.2.trans h₁.2⟩

end SkewRestorationClock
