/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Placements.TwoCapsLeafMean

/-!
# One-sided leaf gauge

The first-motion test contracts the actual conjugation before reading any
profile. Consequently grades whose multipliers are already zero are never
assigned values at potentially exceptional positions.
-/

namespace SkewExistenceAyb.Placements.TwoCapsLeafGauge

open SkewExistenceAyb SkewGluing SkewRestorationClock.Words
open PowerSeries (coeff)

variable {N A L η : ℕ} {F G D D' : Diagram} {h : Coequal F G N}

private theorem sum_first {K : Type*} [Semiring K] (q g : ℕ → K) {w : ℕ}
    (hw : 0 < w) (lower : ∀ i, 0 < i → i < w → q i = 0) :
    ∑ i ∈ Finset.range w, q i * g i = q 0 * g 0 := by
  rw [Finset.sum_eq_single 0]
  · intro i hi hi0
    rw [lower i (by omega) (Finset.mem_range.mp hi), zero_mul]
  · intro h
    exact (h (Finset.mem_range.mpr hw)).elim

/-- The physical first-motion equation. The true parent entry replaces the
proper zero row at the opening; no intermediate-grade reading is used. -/
theorem contracted_test (M : Matched (D := D) (D' := D') h A L)
    (reach : h.ReachLE η) {z w : ℕ} (hw : 0 < w) (fit : z+w+η < L)
    (lower : ∀ i, 0 < i → i < w → coeff i (M.left.nu h.left) = 0) :
    coeff 0 (M.left.nu h.left) *
      (h.rx (A+z+w) (A+z+η) - h.rx (z+w) (z+η)) +
    coeff w (M.left.nu h.left) *
      (h.rx (A+z+w) (A+z+η+w) -
        (if z = 0 then h.rx A (A+η) else h.rx z (z+η))) = 0 := by
  by_cases hz : z = 0
  · subst z
    have H := M.kernel_conjugation_center reach (w := w) (by omega)
    rw [Finset.sum_range_succ] at H
    rw [sum_first _ _ hw lower, sum_first _ _ hw lower] at H
    simp only [Nat.zero_add, Nat.sub_zero, ite_true, add_zero] at H ⊢
    linear_combination H
  · have H := M.kernel_conjugation reach (j := z) (w := w) (by omega) fit
    rw [Finset.sum_range_succ, sum_first _ _ hw lower] at H
    simp only [Nat.add_zero, Nat.sub_zero, Nat.add_sub_cancel, ite_eq_right hz] at H ⊢
    exact H

/-- A measured positive-row entry, with the exceptional actual output grid
explicitly excluded and no convention for a zero axis. -/
theorem measured_entry {t b c d a : ℕ} (f : ℕ → ZMod b → HField)
    (C : CapLists h t b c d a f) {v i : ℕ}
    (hv : v < b) (hi : 0 < i) (window : i < t+b)
    (low : v ≤ i+(c-a)) (fit : i+(c-a) ≤ N+v)
    (safe : ¬ (v = b-a ∧ b ∣ i)) (row : i ≤ N) :
    h.turn.rx i (i+(c-a)-v) = f v i := by
  simpa only [Coequal.rx] using C.lists v hv i hi window (by omega) fit safe row

/-- The contracted equation, read from `CapLists` only at grades `w` and zero.
The two `safe` hypotheses concern the actual grade-`w` outputs; they are
automatic off the exceptional output class. -/
theorem measured_contracted {t b c d a : ℕ} [NeZero b]
    (f : ℕ → ZMod b → HField) (C : CapLists h t b c d a f)
    (M : Matched (D := D) (D' := D') h.turn A (b+c))
    (reach : h.turn.ReachLE (c-a)) (z : ZMod b) {w : ℕ}
    (hw : 0 < w) (wc : w ≤ c)
    (fit : z.val+w+(c-a) < b+c)
    (window : A+z.val+w < t+b)
    (leftSafe : ¬ (w = b-a ∧ b ∣ A+z.val+w))
    (rightSafe : ¬ (w = b-a ∧ b ∣ z.val+w))
    (phase : f 0 (A : ZMod b) = f 0 0)
    (lower : ∀ i, 0 < i → i < w → coeff i (M.left.nu h.turn.left) = 0) :
    coeff 0 (M.left.nu h.turn.left) *
      (f w ((A+z.val+w : ℕ) : ZMod b) - f w ((z.val+w : ℕ) : ZMod b)) +
    coeff w (M.left.nu h.turn.left) *
      (f 0 ((A+z.val+w : ℕ) : ZMod b) - f 0 z) = 0 := by
  have bpos : 0 < b := Nat.pos_of_ne_zero (NeZero.ne b)
  have dbound : d ≤ b := Nat.le_of_dvd bpos C.dvd
  have cle := C.le
  have clt := C.lt
  have wbound : w < b := by omega
  have ab : a < b := by omega
  have ha := M.left.one_le
  have hN : A+(b+c) < N := h.turn.span_left ▸ M.left.lt_span
  have l0 := measured_entry f C (v := w) (i := A+z.val+w)
    wbound (by omega) window (by omega) (by omega) leftSafe (by omega)
  have r0 := measured_entry f C (v := w) (i := z.val+w)
    wbound (by omega) (by omega) (by omega) (by omega) rightSafe (by omega)
  have l1 := measured_entry f C (v := 0) (i := A+z.val+w)
    bpos (by omega) window (by omega) (by omega) (by intro bad; omega) (by omega)
  have parent := TwoCapsGauge.actual_parent_leading (A := A) f C bpos ab (by omega) (by omega) (by omega)
  have r1 : (if z.val = 0 then h.turn.rx A (A+(c-a))
      else h.turn.rx z.val (z.val+(c-a))) = f 0 z := by
    by_cases hz : z.val = 0
    · simp only [hz, ite_true]
      have zz : z = 0 := by
        have H := ZMod.natCast_zmod_val z
        rw [hz, Nat.cast_zero] at H
        exact H.symm
      rw [zz]
      exact parent.trans phase
    · rw [ite_eq_right hz]
      have H := measured_entry f C (v := 0) (i := z.val)
        bpos (by omega) (by omega) (by omega) (by omega) (by intro bad; omega) (by omega)
      simpa only [Nat.sub_zero, ZMod.natCast_zmod_val] using H
  have l0' : h.turn.rx (A+z.val+w) (A+z.val+(c-a)) =
      f w ((A+z.val+w : ℕ) : ZMod b) := by
    convert l0 using 1; congr 1; omega
  have r0' : h.turn.rx (z.val+w) (z.val+(c-a)) =
      f w ((z.val+w : ℕ) : ZMod b) := by
    convert r0 using 1; congr 1; omega
  have l1' : h.turn.rx (A+z.val+w) (A+z.val+(c-a)+w) =
      f 0 ((A+z.val+w : ℕ) : ZMod b) := by
    convert l1 using 1; congr 1; omega
  have H := contracted_test M reach (z := z.val) hw fit lower
  rw [l0', r0', l1', r1] at H
  exact H

/-- The measured d-periodic leading list descends to the actual d-cycle. -/
theorem leading_factor {t b c d a : ℕ} [NeZero b] [NeZero d]
    (f : ℕ → ZMod b → HField) (C : CapLists h t b c d a f) :
    ∃ B : ZMod d → HField, ∀ z, f 0 z = B (ZMod.castHom C.dvd (ZMod d) z) := by
  refine ⟨fun x => f 0 (x.val : ZMod b), ?_⟩
  intro z
  have image : ZMod.castHom C.dvd (ZMod d) z = (z.val : ZMod d) := by
    have H := congrArg (ZMod.castHom C.dvd (ZMod d)) (ZMod.natCast_zmod_val z)
    rw [map_natCast] at H
    exact H.symm
  rw [image]
  dsimp only
  rw [ZMod.val_natCast]
  have H := C.lead_period.nsmul (z.val / d) ((z.val % d : ℕ) : ZMod b)
  have heq : ((z.val % d : ℕ) : ZMod b) +
      (z.val / d) • (d : ZMod b) = (z.val : ZMod b) := by
    rw [nsmul_eq_mul, ← Nat.cast_mul, ← Nat.cast_add, Nat.mul_comm, Nat.mod_add_div]
  rw [heq, ZMod.natCast_zmod_val] at H
  exact H

/-- Reflection, the negative blank, and least period descend from the measured
leading profile to any supplied factorization through the `d`-cycle. -/
theorem cycle_properties {t b c d a : ℕ} [NeZero b] [NeZero d]
    (f : ℕ → ZMod b → HField) (C : CapLists h t b c d a f)
    (B : ZMod d → HField)
    (lead : ∀ z, f 0 z = B (ZMod.castHom C.dvd (ZMod d) z)) :
    (∀ x, B ((a : ZMod d)-x) = -B x) ∧
    (∀ k : ℕ, 0 < k → k ≤ c-a → B (-((k : ℕ) : ZMod d)) = 0) ∧
    (∀ s : ZMod d, (∀ x, B (x+s) = B x) → s = 0) := by
  have bpos : 0 < b := Nat.pos_of_ne_zero (NeZero.ne b)
  have dbound : d ≤ b := Nat.le_of_dvd bpos C.dvd
  constructor
  · intro x
    have H := C.reflect 0 bpos (x.val : ZMod b)
    rw [lead, lead, map_sub, map_add] at H
    simpa only [map_natCast, Nat.cast_zero, map_zero, add_zero, ZMod.natCast_zmod_val] using H
  constructor
  · intro k hk hke
    have H := C.lead_blank (-(k : ℤ)) (Or.inl ⟨by omega, by omega⟩)
    simp only [Int.cast_neg, Int.cast_natCast, lead, map_neg, map_natCast] at H
    exact H
  · intro s hs
    have sval : s.val < b := lt_of_lt_of_le (ZMod.val_lt s) dbound
    have H : Function.Periodic (f 0) (s.val : ZMod b) := by
      intro x
      rw [lead, lead, map_add, map_natCast, ZMod.natCast_zmod_val]
      exact hs _
    have dvd := C.lead_least (s.val : ZMod b) H
    rw [ZMod.val_natCast_of_lt sval] at dvd
    have val0 := Nat.eq_zero_of_dvd_of_lt dvd (ZMod.val_lt s)
    have := ZMod.natCast_zmod_val s
    rw [val0, Nat.cast_zero] at this
    exact this.symm

/-- One-sided unit gauge through `c` for a matched width-`b+c` leaf.
The only physical-window premise is that the whole leaf's tested rows are
within `CapLists`; bounded reach is that of the actual immediate parent. -/
theorem one_sided_gauge_through_c {t b c d a : ℕ} [NeZero b] [NeZero d]
    (f : ℕ → ZMod b → HField) (C : CapLists h t b c d a f)
    (M : Matched (D := D) (D' := D') h.turn A (b+c))
    (reach : h.turn.ReachLE (c-a)) (B : ZMod d → HField)
    (hA : d ∣ A) (window : A+c ≤ t)
    (lead : ∀ z, f 0 z = B (ZMod.castHom C.dvd (ZMod d) z))
    (odd : ∀ x, B ((a : ZMod d)-x) = -B x)
    (blank : ∀ k : ℕ, 0 < k → k ≤ c-a → B (-((k : ℕ) : ZMod d)) = 0)
    (least : ∀ s : ZMod d, (∀ x, B (x+s) = B x) → s = 0) :
    ∀ w, 0 < w → w ≤ c → coeff w (M.left.nu h.turn.left) = 0 := by
  have ha0 := C.pos
  have hac := C.le
  have cd := C.lt
  have center : (c-a)+a = c := by omega
  have A0 : (A : ZMod d) = 0 := (ZMod.natCast_eq_zero_iff A d).mpr hA
  have Aφ : ZMod.castHom C.dvd (ZMod d) (A : ZMod b) = 0 := by
    rw [map_natCast, A0]
  have phase : f 0 (A : ZMod b) = f 0 0 := by
    rw [lead, lead, Aφ, map_zero]
  intro w
  induction w using Nat.strong_induction_on with
  | _ w ih =>
    intro hw wc
    have nonzero : (w : ZMod d) ≠ 0 := by
      intro H
      have hdw := (ZMod.natCast_eq_zero_iff w d).mp H
      have := Nat.le_of_dvd hw hdw
      omega
    have nonperiod : ¬ ∀ x, B (x+(w : ZMod d)) = B x := by
      intro H
      exact nonzero (least _ H)
    obtain ⟨ρ, avoid, active, moved⟩ :=
      TwoCapsLeafMean.moved_away_from_one_exception B (a : ZMod d) (w : ZMod d)
        (-(w : ZMod d)) odd nonperiod
    have lower : ∀ i, 0 < i → i < w → coeff i (M.left.nu h.turn.left) = 0 := by
      intro i hi hiw
      exact ih i hiw hi (by omega)
    apply TwoCapsLeafMean.regular_class_forces_zero C.dvd ρ (A : ZMod b) (w : ZMod b)
      Aφ (f w) B (coeff 0 (M.left.nu h.turn.left)) (coeff w (M.left.nu h.turn.left))
    · intro z hz
      have zbound : z.val < b := ZMod.val_lt z
      have fit := TwoCapsLeafMean.active_class_fits C.dvd center wc B blank ρ active z hz
      have safe1 : ¬ (w = b-a ∧ b ∣ A+z.val+w) := by
        rintro ⟨_, hv⟩
        have H : ((A+z.val+w : ℕ) : ZMod d) = 0 :=
          (ZMod.natCast_eq_zero_iff _ _).mpr (C.dvd.trans hv)
        have hz' : (z.val : ZMod d) = ρ := by
          have P := congrArg (ZMod.castHom C.dvd (ZMod d)) (ZMod.natCast_zmod_val z)
          rw [map_natCast] at P
          exact P.trans hz
        rw [Nat.cast_add, Nat.cast_add, A0, zero_add, hz'] at H
        exact avoid (eq_neg_of_add_eq_zero_left H)
      have safe2 : ¬ (w = b-a ∧ b ∣ z.val+w) := by
        rintro ⟨_, hv⟩
        have H : ((z.val+w : ℕ) : ZMod d) = 0 :=
          (ZMod.natCast_eq_zero_iff _ _).mpr (C.dvd.trans hv)
        have hz' : (z.val : ZMod d) = ρ := by
          have P := congrArg (ZMod.castHom C.dvd (ZMod d)) (ZMod.natCast_zmod_val z)
          rw [map_natCast] at P
          exact P.trans hz
        rw [Nat.cast_add, hz'] at H
        exact avoid (eq_neg_of_add_eq_zero_left H)
      have T := measured_contracted f C M reach z hw wc fit (by omega) safe1 safe2 phase lower
      have castleft : ((A+z.val+w : ℕ) : ZMod b) = z+w+(A : ZMod b) := by
        rw [Nat.cast_add, Nat.cast_add, ZMod.natCast_zmod_val]
        ring
      have castright : ((z.val+w : ℕ) : ZMod b) = z+w := by
        rw [Nat.cast_add, ZMod.natCast_zmod_val]
      rw [castleft, castright, lead, lead, map_add, map_add, Aφ, add_zero, hz] at T
      simpa only [map_add, hz] using T
    · simpa only [map_natCast] using moved

/-- `CapLists` supplies the oddness, blank and least-period clauses once its
leading list is factored through the d-cycle. -/
theorem one_sided_from_caplists {t b c d a : ℕ} [NeZero b] [NeZero d]
    (f : ℕ → ZMod b → HField) (C : CapLists h t b c d a f)
    (M : Matched (D := D) (D' := D') h.turn A (b+c))
    (reach : h.turn.ReachLE (c-a)) (B : ZMod d → HField)
    (hA : d ∣ A) (window : A+c ≤ t)
    (lead : ∀ z, f 0 z = B (ZMod.castHom C.dvd (ZMod d) z)) :
    ∀ w, 0 < w → w ≤ c → coeff w (M.left.nu h.turn.left) = 0 := by
  obtain ⟨odd, blank, least⟩ := cycle_properties f C B lead
  exact one_sided_gauge_through_c f C M reach B hA window lead odd blank least

/-- On the actual immediate parent, the left gauge is one through `c`.
The only extra premises beyond the measured cap lists and matched leaf are
d-alignment, parent reach, and containment in the measured row window. -/
theorem one_sided_measured {t b c d a : ℕ} [NeZero b]
    (f : ℕ → ZMod b → HField) (C : CapLists h t b c d a f)
    (M : Matched (D := D) (D' := D') h.turn A (b+c))
    (reach : h.turn.ReachLE (c-a)) (hA : d ∣ A) (window : A+c ≤ t) :
    (coeff 0 (M.left.nu h.turn.left) = 1) ∧
      ∀ w, 0 < w → w ≤ c → coeff w (M.left.nu h.turn.left) = 0 := by
  have apos := C.pos
  have ac := C.le
  have cd := C.lt
  have : NeZero d := ⟨by omega⟩
  obtain ⟨B, lead⟩ := leading_factor f C
  refine ⟨?_, one_sided_from_caplists f C M reach B hA window lead⟩
  rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, (constantCoeff_nu M.left h.turn.left).1]

end SkewExistenceAyb.Placements.TwoCapsLeafGauge
