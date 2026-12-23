/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.SlotFlags

/-!
# A longer and a shorter native row probe, every attachment case

The closed words of the `M`-block and the `m`-block row probe agree at every coordinate below the
span `m p + w` of the shorter one, except at the slot position `m p + s` of the phase that reads the
row's own first bit: there the row slot (cases a, c) or the column slot (cases b, d) reads
`(x_m, y_m) = (1, 0)` in the short probe and `(0, 0)` in the long one.

Sorry-free.
-/

namespace SkewRestorationBash

open SkewGluing

/-- The two outer words of a row probe at the block `j`: `(x_j, y_j)`. -/
theorem probe_ports {ω : MarkedInner} (hω : ω.IsLegal) {s t : ℤ} (hph : ω.HasPhases s t)
    (hp : 2 ≤ ω.period) {M : ℕ} (hM : 0 < M) {j : ℤ} (hj0 : 0 ≤ j) (hjM : j ≤ (M : ℤ)) :
    portDecode ω.case s t ω.period (nativeRowProbe ω M) j =
      ((if j = (M : ℤ) then 1 else 0), (if j = 0 then 1 else 0)) := by
  obtain ⟨-, hport⟩ := native_row_probe_words hω hph hp hM
  exact hport j hj0 hjM

/-- **Agreement of the row words of two probes.** -/
theorem native_probe_X_agree {ω : MarkedInner} (hω : ω.IsLegal) {s t : ℤ}
    (hph : ω.HasPhases s t) (hp : 2 ≤ ω.period) {m M : ℕ} (hm : 0 < m) (hmM : m < M) {k : ℤ}
    (hk0 : 0 < k) (hk : k < (m : ℤ) * ω.period + ω.widthZ)
    (hn : ω.case = .b ∨ ω.case = .d ∨ k ≠ (m : ℤ) * ω.period + s) :
    Xw (nativeRowProbe ω M) k = Xw (nativeRowProbe ω m) k := by
  have hM0 : 0 < M := hm.trans hmM
  have hpos := hω.period_pos
  have hwp : ω.widthZ < ω.period := hω.2.2.1.2
  have hmM' : (m : ℤ) < M := by exact_mod_cast hmM
  by_cases hs : k % ω.period ∈ holesB ω.case s t
  · obtain ⟨hj0, hjm, hdec⟩ := block_index_le hpos hwp hk0 hk (rfl : k % ω.period = k % ω.period)
    have hq := probe_ports hω hph hp hM0 hj0 (hjm.trans hmM'.le)
    have hy := probe_ports hω hph hp hm hj0 hjm
    have hmod : k = (k / ω.period) * ω.period + k % ω.period := hdec
    cases hc : ω.case with
    | a =>
      simp only [holesB, hc, Finset.mem_singleton] at hs
      have hjlt : k / ω.period < m := by
        rcases hn with h | h | h <;> first | (rw [hc] at h; exact absurd h (by decide)) | skip
        by_contra hcon
        have : k / ω.period = m := le_antisymm hjm (not_lt.mp hcon)
        apply h; rw [hmod, this, hs]
      have e1 := hq; have e2 := hy
      simp only [portDecode, hc, Prod.mk.injEq] at e1 e2
      rw [hs] at hmod
      rw [hmod, e1.1, e2.1, ite_eq_right (by omega), ite_eq_right (by omega)]
    | b =>
      simp only [holesB, hc, Finset.mem_singleton] at hs
      have e1 := hq; have e2 := hy
      simp only [portDecode, hc, Prod.mk.injEq] at e1 e2
      rw [hs] at hmod
      rw [hmod]
      have h1 : Xw (nativeRowProbe ω M) (k / ω.period * ω.period + t) = 1 - (if k / ω.period = 0 then 1 else 0) := by
        have := e1.2; linarith
      have h2 : Xw (nativeRowProbe ω m) (k / ω.period * ω.period + t) = 1 - (if k / ω.period = 0 then 1 else 0) := by
        have := e2.2; linarith
      rw [h1, h2]
    | c =>
      simp only [holesB, hc, Finset.mem_insert, Finset.mem_singleton] at hs
      have e1 := hq; have e2 := hy
      simp only [portDecode, hc, Prod.mk.injEq] at e1 e2
      rcases hs with hs | hs
      · rw [hs] at hmod
        rw [hmod]
        have h1 : Xw (nativeRowProbe ω M) (k / ω.period * ω.period + t) = 1 - (if k / ω.period = 0 then 1 else 0) := by
          have := e1.2; linarith
        have h2 : Xw (nativeRowProbe ω m) (k / ω.period * ω.period + t) = 1 - (if k / ω.period = 0 then 1 else 0) := by
          have := e2.2; linarith
        rw [h1, h2]
      · have hjlt : k / ω.period < m := by
          rcases hn with h | h | h <;> first | (rw [hc] at h; exact absurd h (by decide)) | skip
          by_contra hcon
          have : k / ω.period = m := le_antisymm hjm (not_lt.mp hcon)
          apply h; rw [hmod, this, hs]
        rw [hs] at hmod
        rw [hmod, e1.1, e2.1, ite_eq_right (by omega), ite_eq_right (by omega)]
    | d => simp [holesB, hc] at hs
  · exact (native_probe_words_agree hω hph hp hm hmM k hk0 hk).1 hs

/-- **Agreement of the column words of two probes.** -/
theorem native_probe_Y_agree {ω : MarkedInner} (hω : ω.IsLegal) {s t : ℤ}
    (hph : ω.HasPhases s t) (hp : 2 ≤ ω.period) {m M : ℕ} (hm : 0 < m) (hmM : m < M) {k : ℤ}
    (hk0 : 0 < k) (hk : k < (m : ℤ) * ω.period + ω.widthZ)
    (hn : ω.case = .a ∨ ω.case = .c ∨ k ≠ (m : ℤ) * ω.period + s) :
    Yw (nativeRowProbe ω M) k = Yw (nativeRowProbe ω m) k := by
  have hM0 : 0 < M := hm.trans hmM
  have hpos := hω.period_pos
  have hwp : ω.widthZ < ω.period := hω.2.2.1.2
  have hmM' : (m : ℤ) < M := by exact_mod_cast hmM
  by_cases hs : k % ω.period ∈ holesA ω.case s t
  · obtain ⟨hj0, hjm, hdec⟩ := block_index_le hpos hwp hk0 hk (rfl : k % ω.period = k % ω.period)
    have hq := probe_ports hω hph hp hM0 hj0 (hjm.trans hmM'.le)
    have hy := probe_ports hω hph hp hm hj0 hjm
    have hmod : k = (k / ω.period) * ω.period + k % ω.period := hdec
    have hjlt_of : (k % ω.period = s) → (ω.case = .b ∨ ω.case = .d) → k / ω.period < m := by
      intro hsk hcs
      by_contra hcon
      have : k / ω.period = m := le_antisymm hjm (not_lt.mp hcon)
      rcases hn with h | h | h
      · rcases hcs with h' | h' <;> rw [h] at h' <;> exact absurd h' (by decide)
      · rcases hcs with h' | h' <;> rw [h] at h' <;> exact absurd h' (by decide)
      · apply h; rw [hmod, this, hsk]
    have e1 := hq; have e2 := hy
    cases hc : ω.case with
    | a =>
      simp only [holesA, hc, Finset.mem_singleton] at hs
      simp only [portDecode, hc, Prod.mk.injEq] at e1 e2
      rw [hs] at hmod
      rw [hmod]
      have h1 : Yw (nativeRowProbe ω M) (k / ω.period * ω.period + t) = (if k / ω.period = 0 then 1 else 0) := e1.2
      have h2 : Yw (nativeRowProbe ω m) (k / ω.period * ω.period + t) = (if k / ω.period = 0 then 1 else 0) := e2.2
      rw [h1, h2]
    | b =>
      simp only [holesA, hc, Finset.mem_singleton] at hs
      simp only [portDecode, hc, Prod.mk.injEq] at e1 e2
      have hjlt := hjlt_of hs (Or.inl hc)
      rw [hs] at hmod
      rw [hmod]
      have h1 : Yw (nativeRowProbe ω M) (k / ω.period * ω.period + s) = 1 - (if k / ω.period = M then 1 else 0) := by
        have := e1.1; linarith
      have h2 : Yw (nativeRowProbe ω m) (k / ω.period * ω.period + s) = 1 - (if k / ω.period = m then 1 else 0) := by
        have := e2.1; linarith
      rw [h1, h2, ite_eq_right (by omega), ite_eq_right (by omega)]
    | c => simp [holesA, hc] at hs
    | d =>
      simp only [holesA, hc, Finset.mem_insert, Finset.mem_singleton] at hs
      simp only [portDecode, hc, Prod.mk.injEq] at e1 e2
      rcases hs with hs | hs
      · rw [hs] at hmod
        rw [hmod]
        have h1 : Yw (nativeRowProbe ω M) (k / ω.period * ω.period + t) = (if k / ω.period = 0 then 1 else 0) := e1.2
        have h2 : Yw (nativeRowProbe ω m) (k / ω.period * ω.period + t) = (if k / ω.period = 0 then 1 else 0) := e2.2
        rw [h1, h2]
      · have hjlt := hjlt_of hs (Or.inr hc)
        rw [hs] at hmod
        rw [hmod]
        have h1 : Yw (nativeRowProbe ω M) (k / ω.period * ω.period + s) = 1 - (if k / ω.period = M then 1 else 0) := by
          have := e1.1; linarith
        have h2 : Yw (nativeRowProbe ω m) (k / ω.period * ω.period + s) = 1 - (if k / ω.period = m then 1 else 0) := by
          have := e2.1; linarith
        rw [h1, h2, ite_eq_right (by omega), ite_eq_right (by omega)]
  · exact (native_probe_words_agree hω hph hp hm hmM k hk0 hk).2 hs

/-- The column slot of attachments (b), (d): the short probe has no column at the slot of its
last block, and the long probe has one. -/
theorem probe_slot_col_values {ω : MarkedInner} (hω : ω.IsLegal) {s t : ℤ}
    (hph : ω.HasPhases s t) (hp : 2 ≤ ω.period) (hc : ω.case = .b ∨ ω.case = .d) {m M : ℕ}
    (hm : 0 < m) (hmM : m < M) :
    Yw (nativeRowProbe ω m) ((m : ℤ) * ω.period + s) = 0 ∧
      Yw (nativeRowProbe ω M) ((m : ℤ) * ω.period + s) = 1 := by
  have hM0 : 0 < M := hm.trans hmM
  have hmM' : (m : ℤ) < M := by exact_mod_cast hmM
  have hq := probe_ports hω hph hp hM0 (j := (m : ℤ)) (by positivity) hmM'.le
  have hy := probe_ports hω hph hp hm (j := (m : ℤ)) (by positivity) le_rfl
  rcases hc with hc | hc <;> simp only [portDecode, hc, Prod.mk.injEq] at hq hy <;>
    refine ⟨?_, ?_⟩ <;> [skip; skip; skip; skip] <;> first
      | (have := hy.1; simp at this; linarith)
      | (have := hq.1; rw [ite_eq_right (by omega)] at this; linarith)

end SkewRestorationBash
