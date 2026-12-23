/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Strip/WordsCapBits.lean (spanning ribbon head inclusions)
import SkewRestorationClock.Strip.WordsEnds
import SkewRestorationClock.Strip.WordsPeriod

/-!
# The bits of the first block of a strip against the next block

Formalizes `shields-2026-skew-restoration-clock.tex`, «Composition from the closed boundary words»
(`eq:ports`) and «Ribbon outers and stationary private intervals» (`eq:cap-table`): the block `0`
of the strip `R ∘_ω E` carries the outer bits `(x_0, y_0) = (0, 1)`, the blocks `1, …, N - 1` the
bits `(0, 0)`, so the bits of the block `0` and of the block `1` differ only at the phase `t` of the
port `y`: `Y_t` for the cases HH, VH (`ω.case = a, d`) and `X_t` for VV, HV.

* `slotHead_cap`: the lists `slotHead … 0 1` and `slotHead … 0 0` agree at every position except the
  phase `t` of the `y`-port.
* `strip_bits_cap`: for the positions `c < p` of the strip (`2 ≤ N`) the bits `X = 1`, `Y = 1` at
  `c` and at `c + p` agree except at the phase `t` of the `y`-port.

Sorry-free.
-/

namespace SkewRestorationClock.Strip

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Ribbon

variable {ω : MarkedInner} {s t p : ℕ}

theorem slotHead_rows_agree {cs : AttachCase} {s t : ℕ} {R C : Finset ℕ} {x y x' y' : ℤ} {i : ℕ}
    (hr : i ∈ rowSlots cs s t → rowSlotVal cs s x y i = rowSlotVal cs s x' y' i) :
    i ∈ (slotHead cs s t R C x y).1 ↔ i ∈ (slotHead cs s t R C x' y').1 := by
  rw [mem_slotHead_rows, mem_slotHead_rows]
  by_cases h : i ∈ rowSlots cs s t
  · simp only [h, not_true_eq_false, false_and, true_and, false_or, hr h]
  · simp only [h, not_false_eq_true, true_and, false_and, or_false]

theorem slotHead_cols_agree {cs : AttachCase} {s t : ℕ} {R C : Finset ℕ} {x y x' y' : ℤ} {i : ℕ}
    (hc : i ∈ colSlots cs s t → colSlotVal cs t x y i = colSlotVal cs t x' y' i) :
    i ∈ (slotHead cs s t R C x y).2 ↔ i ∈ (slotHead cs s t R C x' y').2 := by
  rw [mem_slotHead_cols, mem_slotHead_cols]
  by_cases h : i ∈ colSlots cs s t
  · simp only [h, not_true_eq_false, false_and, true_and, false_or, hc h]
  · simp only [h, not_false_eq_true, true_and, false_and, or_false]

theorem rowSlotVal_cap (cs : AttachCase) (hmix : cs.IsMixed → s ≠ t) (i : ℕ)
    (h : ¬ (¬ (cs = AttachCase.a ∨ cs = AttachCase.d) ∧ i = t)) :
    i ∈ rowSlots cs s t → rowSlotVal cs s 0 1 i = rowSlotVal cs s 0 0 i := by
  cases cs
  · intro _; simp [rowSlotVal]
  · intro hs
    simp only [rowSlots, Finset.mem_singleton] at hs
    exact absurd ⟨by simp, hs⟩ h
  · intro hs
    simp only [rowSlots, Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with e | e
    · subst e; simp [rowSlotVal]
    · exact absurd ⟨by simp, e⟩ h
  · intro hs
    simp [rowSlots] at hs

theorem colSlotVal_cap (cs : AttachCase) (hmix : cs.IsMixed → s ≠ t) (i : ℕ)
    (h : ¬ ((cs = AttachCase.a ∨ cs = AttachCase.d) ∧ i = t)) :
    i ∈ colSlots cs s t → colSlotVal cs t 0 1 i = colSlotVal cs t 0 0 i := by
  cases cs
  · intro hs
    simp only [colSlots, Finset.mem_singleton] at hs
    exact absurd ⟨by simp, hs⟩ h
  · intro _; simp [colSlotVal]
  · intro hs
    simp [colSlots] at hs
  · intro hs
    simp only [colSlots, Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with e | e
    · exact absurd ⟨by simp, e⟩ h
    · have hne : i ≠ t := fun e' => hmix (Or.inr rfl) (e.symm.trans e')
      simp [colSlotVal, hne]

theorem slotHead_cap (cs : AttachCase) (hmix : cs.IsMixed → s ≠ t) (Rb Cb : Finset ℕ) (i : ℕ) :
    ((i ∈ (slotHead cs s t Rb Cb 0 1).1 ↔ i ∈ (slotHead cs s t Rb Cb 0 0).1) ∨
        (¬ (cs = AttachCase.a ∨ cs = AttachCase.d) ∧ i = t)) ∧
      ((i ∈ (slotHead cs s t Rb Cb 0 1).2 ↔ i ∈ (slotHead cs s t Rb Cb 0 0).2) ∨
        ((cs = AttachCase.a ∨ cs = AttachCase.d) ∧ i = t)) := by
  constructor
  · by_cases h : (¬ (cs = AttachCase.a ∨ cs = AttachCase.d) ∧ i = t)
    · exact Or.inr h
    · exact Or.inl (slotHead_rows_agree (rowSlotVal_cap cs hmix i h))
  · by_cases h : ((cs = AttachCase.a ∨ cs = AttachCase.d) ∧ i = t)
    · exact Or.inr h
    · exact Or.inl (slotHead_cols_agree (colSlotVal_cap cs hmix i h))

/-- **The bits of the first block against the second** (`eq:ports`, `eq:cap-table`). -/
theorem strip_bits_cap (hω : ω.IsLegal) (hp : ω.period = p) (hf : 2 ≤ p) (hph : ω.HasPhases s t)
    {R : Diagram} (hR : IsConnectedSkew R) {N : ℕ} (hspR : span R = N)
    (hRrow : ∀ i, 1 ≤ i → i ≤ N → wordY R i = 0) (hN : 2 ≤ N) {c : ℕ} (hc : c < p) :
    ((wordX (ω.compose R) (c + p) = 1 ↔ wordX (ω.compose R) c = 1) ∨
        (¬ (ω.case = AttachCase.a ∨ ω.case = AttachCase.d) ∧ c = t)) ∧
      ((wordY (ω.compose R) (c + p) = 1 ↔ wordY (ω.compose R) c = 1) ∨
        ((ω.case = AttachCase.a ∨ ω.case = AttachCase.d) ∧ c = t)) := by
  obtain ⟨hs, ht, hst⟩ := phases_le hω hph
  have hmix : ω.case.IsMixed → s ≠ t := fun hm => hst.resolve_right (not_not.mpr hm)
  have hw := width_lt_of_legal hω hp
  have hp0 : 0 < p := by omega
  have hsp := span_compose_nat hω hp hR
  rw [hspR] at hsp
  by_cases hcw : c ≤ ω.width
  · obtain ⟨Rb, Cb, -, h0, hneut⟩ := strip_heads hω hp hf hph hR hspR hRrow
    have h1 := hneut 1 le_rfl (by omega)
    have eX0 : c ∈ (slotHead ω.case s t Rb Cb 0 1).1 ↔ wordX (ω.compose R) c = 1 := by
      rw [← h0]; simp only [headLists, Finset.mem_filter, Finset.mem_range, zero_mul, zero_add]
      exact ⟨fun h => h.2, fun h => ⟨by omega, h⟩⟩
    have eY0 : c ∈ (slotHead ω.case s t Rb Cb 0 1).2 ↔ wordY (ω.compose R) c = 1 := by
      rw [← h0]; simp only [headLists, Finset.mem_filter, Finset.mem_range, zero_mul, zero_add]
      exact ⟨fun h => h.2, fun h => ⟨by omega, h⟩⟩
    have eX1 : c ∈ (slotHead ω.case s t Rb Cb 0 0).1 ↔ wordX (ω.compose R) (c + p) = 1 := by
      rw [← h1]; simp only [headLists, Finset.mem_filter, Finset.mem_range, one_mul]
      rw [Nat.add_comm p c]
      exact ⟨fun h => h.2, fun h => ⟨by omega, h⟩⟩
    have eY1 : c ∈ (slotHead ω.case s t Rb Cb 0 0).2 ↔ wordY (ω.compose R) (c + p) = 1 := by
      rw [← h1]; simp only [headLists, Finset.mem_filter, Finset.mem_range, one_mul]
      rw [Nat.add_comm p c]
      exact ⟨fun h => h.2, fun h => ⟨by omega, h⟩⟩
    obtain ⟨hr, hcc⟩ := slotHead_cap ω.case hmix Rb Cb c
    constructor
    · rcases hr with h | h
      · exact Or.inl ((eX1.symm.trans h.symm).trans eX0)
      · exact Or.inr h
    · rcases hcc with h | h
      · exact Or.inl ((eY1.symm.trans h.symm).trans eY0)
      · exact Or.inr h
  · have hC := hω.isConnectedSkew_compose hR
    have hmod : (c + p) % p = c % p := by rw [Nat.add_mod_right]
    have hle1 : c ≤ span (ω.compose R) := by rw [hsp]; nlinarith
    have hle2 : c + p ≤ span (ω.compose R) := by rw [hsp]; nlinarith
    have key : ∀ ℓ, support (wordX (ω.compose R)) (wordY (ω.compose R)) ℓ (c + p) =
        support (wordX (ω.compose R)) (wordY (ω.compose R)) ℓ c := by
      intro ℓ
      refine support_compose_class hω hp hf hph hR hle2 hle1 hmod ℓ ?_
      intro hmem
      have := slot_phase_le ω.case hs ht hmem
      simp only at this
      rw [hmod, Nat.mod_eq_of_lt hc] at this
      omega
    refine ⟨Or.inl ?_, Or.inl ?_⟩
    · have := key Label.X
      simp only [support] at this
      constructor <;> intro h <;> omega
    · have := key Label.Y
      simp only [support] at this
      rw [this]

end SkewRestorationClock.Strip
