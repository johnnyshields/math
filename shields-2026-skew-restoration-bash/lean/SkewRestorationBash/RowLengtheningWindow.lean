/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.RowLengthening

/-!
# The terminal window of a row-lengthened chart

The composite of the lengthened outer and the composite of the original outer share every closed
word below `m p`.  In the terminal window `[m p, m p + w)`, both words are periodic with period `p`
except at the variable residues, so the two composites agree there as well off the variable
slots.  The charts therefore differ only at the slots of block `m` (where the outer bits change
from `(1, 0)` to `(0, 0)`) and at the old closing coordinate.

Sorry-free.
-/

namespace SkewRestorationBash

open SkewGluing

theorem compose_words_window {ω : SkewGluing.MarkedInner} (hω : ω.IsLegal) {s t : ℤ}
    (hph : ω.HasPhases s t) (hp : 2 ≤ ω.period) {D D' : SkewGluing.Diagram}
    (hD : SkewGluing.IsConnectedSkew D) (hD' : SkewGluing.IsConnectedSkew D')
    (hspan : span D' = span D + 1) (hm : 2 ≤ span D)
    (hX : ∀ j : ℤ, 0 ≤ j → j < (span D : ℤ) → Xw D' j = Xw D j)
    (hY : ∀ j : ℤ, 0 ≤ j → j < (span D : ℤ) → Yw D' j = Yw D j) {k : ℤ}
    (hk1 : (span D : ℤ) * ω.period ≤ k) (hk2 : k < (span (ω.compose D) : ℤ) - 0)
    (hk3 : k + 1 ≤ (span (ω.compose D) : ℤ)) :
    (k % ω.period ∉ holesB ω.case s t →
      Xw (ω.compose D') k = Xw (ω.compose D) k) ∧
    (k % ω.period ∉ holesA ω.case s t →
      Yw (ω.compose D') k = Yw (ω.compose D) k) := by
  have hpos := hω.period_pos
  have hwn : 0 ≤ ω.widthZ := hω.2.2.1.1
  have hwp : ω.widthZ < ω.period := hω.2.2.1.2
  have hpcast : ((ω.period.toNat : ℕ) : ℤ) = ω.period := Int.toNat_of_nonneg hpos.le
  have hspD : (span (ω.compose D) : ℤ) = (span D : ℤ) * ω.period + ω.widthZ := by
    rw [MarkedInner.span_compose hD hω]; rfl
  have hspD' : (span (ω.compose D') : ℤ) = (span D' : ℤ) * ω.period + ω.widthZ := by
    rw [MarkedInner.span_compose hD' hω]; rfl
  have hspan' : (span D' : ℤ) = span D + 1 := by exact_mod_cast hspan
  have hm' : (2 : ℤ) ≤ span D := by exact_mod_cast hm
  have hkp : 1 ≤ k - ω.period := by nlinarith
  have hkpm : k - ω.period < (span D : ℤ) * ω.period := by omega
  have hmp : 0 ≤ (span D : ℤ) * ω.period := by positivity
  have hk1' : 1 ≤ k := by omega
  have hkY : k < (span (ω.compose D) : ℤ) := by omega
  have hkW : k < (span (ω.compose D') : ℤ) := by rw [hspD', hspan']; nlinarith
  have hpre := compose_words_prefix hω hph hp hD hD' hspan hX hY (k := k - ω.period)
    (by omega) hkpm
  obtain ⟨hAY, hBY⟩ := hω.periodExcept_both hph hD
  obtain ⟨hAW, hBW⟩ := hω.periodExcept_both hph hD'
  have hmod : (k - ω.period) % ω.period = k % ω.period := by
    rw [Int.sub_emod, Int.emod_self, sub_zero, Int.emod_emod_of_dvd _ (dvd_refl _)]
  have hcast : ((ω.period.toNat : ℕ) : ℤ) = ω.period := hpcast
  have hsY1 : 1 ≤ span (ω.compose D) := by omega
  have hsW1 : 1 ≤ span (ω.compose D') := by omega
  constructor
  · intro hs
    have e1 := hBY (k - ω.period) (by
      simp only [Finset.mem_Icc]
      refine ⟨hkp, ?_⟩
      rw [hcast]; push_cast [Nat.cast_sub hsY1, Nat.cast_sub hsW1]; omega) (by rw [hcast, hmod]; exact hs)
    have e2 := hBW (k - ω.period) (by
      simp only [Finset.mem_Icc]
      refine ⟨hkp, ?_⟩
      rw [hcast]; push_cast [Nat.cast_sub hsY1, Nat.cast_sub hsW1]; omega) (by rw [hcast, hmod]; exact hs)
    rw [hcast, sub_add_cancel] at e1 e2
    rw [Xw_of_mem hk1' hkW, Xw_of_mem hk1' hkY, ← e1, ← e2,
      ← Xw_of_mem hkp (by omega), ← Xw_of_mem hkp (by omega)]
    exact hpre.1
  · intro hs
    have e1 := hAY (k - ω.period) (by
      simp only [Finset.mem_Icc]
      refine ⟨hkp, ?_⟩
      rw [hcast]; push_cast [Nat.cast_sub hsY1, Nat.cast_sub hsW1]; omega) (by rw [hcast, hmod]; exact hs)
    have e2 := hAW (k - ω.period) (by
      simp only [Finset.mem_Icc]
      refine ⟨hkp, ?_⟩
      rw [hcast]; push_cast [Nat.cast_sub hsY1, Nat.cast_sub hsW1]; omega) (by rw [hcast, hmod]; exact hs)
    rw [hcast, sub_add_cancel] at e1 e2
    rw [Yw_of_mem hk1' hkW, Yw_of_mem hk1' hkY, ← e1, ← e2,
      ← Yw_of_mem hkp (by omega), ← Yw_of_mem hkp (by omega)]
    exact hpre.2

/-- At block `span P` the variable slots of the original chart read the closing pair `(1, 0)` and
those of the lengthened chart read the interior pair `(0, 0)`. -/
theorem lengthen_ports_at_block {n : ℕ} {ω : SkewGluing.MarkedInner} (hω : ω.IsLegal) {s t : ℤ}
    (hph : ω.HasPhases s t) (P : CornerGluing.Profile n) :
    portDecode ω.case s t ω.period (ω.compose P.cells) (span P.cells : ℤ) = (1, 0) ∧
      portDecode ω.case s t ω.period (ω.compose (lengthen P).cells) (span P.cells : ℤ) = (0, 0) := by
  have hP := CornerGluing.Profile.isConnectedSkew_cells P
  have hW := CornerGluing.Profile.isConnectedSkew_cells (lengthen P)
  have hsP := span_pos hP
  have h1 := hω.compose_ports hph hP (span P.cells : ℤ) (by omega) le_rfl
  have hsp : ((span (lengthen P).cells : ℕ) : ℤ) = span P.cells + 1 := by
    exact_mod_cast span_lengthen P
  have h2 := hω.compose_ports hph hW (span P.cells : ℤ) (by omega) (by omega)
  have hw := lengthen_words P (by omega : 0 ≤ (span P.cells : ℤ)) le_rfl
  rw [Xw_span hsP, Yw_span hsP] at h1
  rw [h2, hw.1, hw.2, if_pos rfl, Yw_span hsP]
  exact ⟨h1, rfl⟩

/-- The slot values at block `span P` in both charts, by attachment case: a row slot at residue `s`
(cases a, c) is present in the original chart and absent in the lengthened one; a column slot at
residue `s` (cases b, d) is absent in the original chart and present in the lengthened one; the
slots at residue `t` (the `(1 - y)` row slot of cases b, c and the `y` column slot of cases a, d)
are unchanged. -/
theorem lengthen_block_slot_values {n : ℕ} {ω : SkewGluing.MarkedInner} (hω : ω.IsLegal)
    {s t : ℤ} (hph : ω.HasPhases s t) (P : CornerGluing.Profile n) :
    let m : ℤ := (span P.cells : ℤ)
    let G := ω.compose P.cells
    let G' := ω.compose (lengthen P).cells
    ((ω.case = .a ∨ ω.case = .c) →
      Xw G (m * ω.period + s) = 1 ∧ Xw G' (m * ω.period + s) = 0) ∧
    ((ω.case = .b ∨ ω.case = .c) →
      Xw G (m * ω.period + t) = 1 ∧ Xw G' (m * ω.period + t) = 1) ∧
    ((ω.case = .a ∨ ω.case = .d) →
      Yw G (m * ω.period + t) = 0 ∧ Yw G' (m * ω.period + t) = 0) ∧
    ((ω.case = .b ∨ ω.case = .d) →
      Yw G (m * ω.period + s) = 0 ∧ Yw G' (m * ω.period + s) = 1) := by
  intro m G G'
  simp only [m, G, G']
  obtain ⟨h1, h2⟩ := lengthen_ports_at_block hω hph P
  revert h1 h2
  cases hc : ω.case <;>
    simp only [portDecode, Prod.mk.injEq] <;> intro h1 h2 <;>
    refine ⟨?_, ?_, ?_, ?_⟩ <;> intro hcase <;> (try rcases hcase with h | h) <;>
    first | omega | (exfalso; simp at h)

/-- **Flag shape of the lengthened chart on `[0, S)`.**  At every coordinate `0 < k < S`, where
`S` is the span of the original composite, a row of the lengthened chart is a row of the original
chart, and a column of the original chart is a column of the lengthened chart.  Hence the rows of
the lengthened chart on `[0, S]` lie in the rows of the original together with `S`, and the
columns of the original lie in those of the lengthened chart: the shape of a native terminal edit
with pivot row `S`, in all four attachment cases. -/
theorem lengthen_flag_shape {n : ℕ} {ω : SkewGluing.MarkedInner} (hω : ω.IsLegal) {s t : ℤ}
    (hph : ω.HasPhases s t) (hp : 2 ≤ ω.period) (P : CornerGluing.Profile n)
    (hm : 2 ≤ span P.cells) {k : ℤ} (hk0 : 0 < k) (hkS : k < (span (ω.compose P.cells) : ℤ)) :
    (Xw (ω.compose (lengthen P).cells) k = 1 → Xw (ω.compose P.cells) k = 1) ∧
      (Yw (ω.compose P.cells) k = 1 → Yw (ω.compose (lengthen P).cells) k = 1) := by
  have hpos := hω.period_pos
  have hwn : 0 ≤ ω.widthZ := hω.2.2.1.1
  have hwp : ω.widthZ < ω.period := hω.2.2.1.2
  have hP := CornerGluing.Profile.isConnectedSkew_cells P
  have hW := CornerGluing.Profile.isConnectedSkew_cells (lengthen P)
  have hspD : (span (ω.compose P.cells) : ℤ) = (span P.cells : ℤ) * ω.period + ω.widthZ := by
    rw [MarkedInner.span_compose hP hω]; rfl
  have hX : ∀ j : ℤ, 0 ≤ j → j < (span P.cells : ℤ) →
      Xw (lengthen P).cells j = Xw P.cells j := fun j hj hjs => by
    rw [(lengthen_words P hj hjs.le).2, if_neg hjs.ne]
  have hY : ∀ j : ℤ, 0 ≤ j → j < (span P.cells : ℤ) →
      Yw (lengthen P).cells j = Yw P.cells j := fun j hj hjs =>
    (lengthen_words P hj hjs.le).1
  by_cases hk : k < (span P.cells : ℤ) * ω.period
  · have h := lengthen_compose_words_prefix hω hph hp P hk0.le hk
    rw [h.1, h.2]; exact ⟨id, id⟩
  · push_neg at hk
    have hwin := compose_words_window hω hph hp hP hW (span_lengthen P) hm hX hY hk
      (by omega) (by omega)
    obtain ⟨hs1, hs2, hs3, hs4⟩ := lengthen_block_slot_values hω hph P
    have hmp : 0 ≤ (span P.cells : ℤ) * ω.period := by positivity
    have hr : k = (span P.cells : ℤ) * ω.period + k % ω.period := by
      have h1 : k = (span P.cells : ℤ) * ω.period + (k - (span P.cells : ℤ) * ω.period) := by ring
      have h2 : (k - (span P.cells : ℤ) * ω.period) % ω.period = k - (span P.cells : ℤ) * ω.period :=
        Int.emod_eq_of_lt (by omega) (by omega)
      have h3 : k % ω.period = (k - (span P.cells : ℤ) * ω.period) % ω.period := by
        rw [show k = (k - (span P.cells : ℤ) * ω.period) + (span P.cells : ℤ) * ω.period by ring,
          Int.add_emod, Int.mul_emod_left, add_zero, Int.emod_emod_of_dvd _ (dvd_refl _)]
        simp
      omega
    have key : ∀ r, k % ω.period = r → k = (span P.cells : ℤ) * ω.period + r := fun r h => by
      rw [← h]; exact hr
    constructor
    · intro hXk
      by_cases hs : k % ω.period ∈ holesB ω.case s t
      · revert hs
        cases hc : ω.case with
        | a =>
          intro hs; simp only [holesB, Finset.mem_singleton] at hs
          rw [key _ hs]; exact (hs1 (Or.inl hc)).1
        | b =>
          intro hs; simp only [holesB, Finset.mem_singleton] at hs
          rw [key _ hs]; exact (hs2 (Or.inl hc)).1
        | c =>
          intro hs; simp only [holesB, Finset.mem_insert, Finset.mem_singleton] at hs
          rcases hs with hs | hs
          · rw [key _ hs]; exact (hs2 (Or.inr hc)).1
          · rw [key _ hs]; exact (hs1 (Or.inr hc)).1
        | d => intro hs; simp [holesB] at hs
      · rw [← hwin.1 hs]; exact hXk
    · intro hYk
      by_cases hs : k % ω.period ∈ holesA ω.case s t
      · revert hs
        cases hc : ω.case with
        | a =>
          intro hs; simp only [holesA, Finset.mem_singleton] at hs
          rw [key _ hs] at hYk; have := (hs3 (Or.inl hc)).1; omega
        | b =>
          intro hs; simp only [holesA, Finset.mem_singleton] at hs
          rw [key _ hs] at hYk; have := (hs4 (Or.inl hc)).1; omega
        | c => intro hs; simp [holesA] at hs
        | d =>
          intro hs; simp only [holesA, Finset.mem_insert, Finset.mem_singleton] at hs
          rcases hs with hs | hs
          · rw [key _ hs] at hYk; have := (hs3 (Or.inr hc)).1; omega
          · rw [key _ hs] at hYk; have := (hs4 (Or.inr hc)).1; omega
      · rw [hwin.2 hs]; exact hYk

end SkewRestorationBash
