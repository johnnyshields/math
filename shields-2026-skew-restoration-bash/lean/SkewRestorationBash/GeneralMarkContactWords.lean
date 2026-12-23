/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.GeneralMarkQuotient
import SkewRestorationBash.ProbeNoColumn
import SkewRestorationBash.GridAllDer1

/-!
# Where a composite and its row probe differ, read off the closed words

Two composites of one span with the same legal mark repeat the same native word at every position
that is not a variable slot, and the native position depends only on the residue modulo the period.
So a row of the first composite at `j p + r` forces a row of the second at `m p + r`, and a missing
column of the first forces a missing native bit, unless `r` is a slot.  These are the structural
inputs `hext`, `hcabs` of `grid_unknowns_general_der₁`.
-/

namespace SkewRestorationBash

open SkewGluing

/-- The native position of two coordinates in the repeated range depends only on the residue. -/
theorem natPos_eq_of_modEq {f M k₁ k₂ : ℤ} (hf : 0 < f) (h1 : 0 < k₁) (h2 : 0 < k₂)
    (h1M : k₁ ≤ M * f) (h2M : k₂ ≤ M * f) (hmod : k₁ % f = k₂ % f) :
    natPos f M k₁ = natPos f M k₂ := by
  rw [natPos_of_le hf h1 h1M, natPos_of_le hf h2 h2M]
  have h : (k₁ - 1) % f = (k₂ - 1) % f := by
    have : k₁ ≡ k₂ [ZMOD f] := hmod
    exact (this.sub_right 1)
  rw [h]

section Words

variable {ω : MarkedInner} {D₁ D₂ : Diagram}

/-- The common arithmetic of the two positions `j p + r` and `m p + r`. -/
private theorem positions_arith (hω : ω.IsLegal) {j m r M : ℕ} (hm1 : 1 ≤ m) (hmj : m ≤ j)
    (hjM : j < M) (hr : r < ω.period.toNat) :
    (0 : ℤ) < (m : ℤ) * ω.period + r ∧ (0 : ℤ) < (j : ℤ) * ω.period + r ∧
    ((m : ℤ) * ω.period + r ≤ (M : ℤ) * ω.period) ∧
    ((j : ℤ) * ω.period + r ≤ (M : ℤ) * ω.period) ∧
    (((j : ℤ) * ω.period + r) % ω.period = ((m : ℤ) * ω.period + r) % ω.period) ∧
    ((j : ℤ) * ω.period + r) % ω.period = r := by
  have hpos := hω.period_pos
  have hpcast : ((ω.period.toNat : ℕ) : ℤ) = ω.period := Int.toNat_of_nonneg hpos.le
  have hr' : (r : ℤ) < ω.period := by
    have : (r : ℤ) < ((ω.period.toNat : ℕ) : ℤ) := by exact_mod_cast hr
    rwa [hpcast] at this
  have hr0 : (0 : ℤ) ≤ r := by positivity
  have hmpos : (0 : ℤ) < (m : ℤ) * ω.period := mul_pos (by exact_mod_cast hm1) hpos
  have hjM' : (j : ℤ) + 1 ≤ M := by exact_mod_cast hjM
  have hmj' : (m : ℤ) ≤ j := by exact_mod_cast hmj
  have hmod : ∀ q : ℕ, ((q : ℤ) * ω.period + r) % ω.period = r := fun q => by
    rw [add_comm, Int.add_mul_emod_self_right]
    exact Int.emod_eq_of_lt hr0 hr'
  refine ⟨by linarith, ?_, ?_, ?_, ?_, hmod j⟩
  · have : (0 : ℤ) ≤ (j : ℤ) * ω.period := by positivity
    have : (m : ℤ) * ω.period ≤ (j : ℤ) * ω.period := mul_le_mul_of_nonneg_right hmj' hpos.le
    linarith
  · have : ((m : ℤ) + 1) * ω.period ≤ (M : ℤ) * ω.period :=
      mul_le_mul_of_nonneg_right (by linarith) hpos.le
    nlinarith
  · have : ((j : ℤ) + 1) * ω.period ≤ (M : ℤ) * ω.period :=
      mul_le_mul_of_nonneg_right hjM' hpos.le
    nlinarith
  · rw [hmod j, hmod m]

/-- A row of the first composite at `j p + r` with `r` not a row slot is a row of the second at
`m p + r`. -/
theorem word_row_of_not_slot (hω : ω.IsLegal) {s t : ℤ} (hph : ω.HasPhases s t)
    (hp : 2 ≤ ω.period) (hD₁ : IsConnectedSkew D₁) (hD₂ : IsConnectedSkew D₂)
    (hspan : span D₁ = span D₂) {j m r : ℕ} (hm1 : 1 ≤ m) (hmj : m ≤ j) (hjM : j < span D₁)
    (hr : r < ω.period.toNat)
    (hX₁ : Xw (ω.compose D₁) ((j : ℤ) * ω.period + r) = 1)
    (hns : (r : ℤ) ∉ holesB ω.case s t) :
    Xw (ω.compose D₂) ((m : ℤ) * ω.period + r) = 1 := by
  have hpos := hω.period_pos
  have hwn : 0 ≤ ω.widthZ := hω.2.2.1.1
  have hsp (D : Diagram) (hD : IsConnectedSkew D) :
      (span (ω.compose D) : ℤ) = (span D : ℤ) * ω.period + ω.widthZ := by
    rw [MarkedInner.span_compose hD hω]; rfl
  obtain ⟨hm0, hj0, hmM, hjM', hmod, hmod1⟩ := positions_arith hω hm1 hmj hjM hr
  have hmM' : (m : ℤ) * ω.period + r ≤ (span D₁ : ℤ) * ω.period := hmM
  have e1 := (hω.compose_native hph hp hD₁ _ hj0.le (by rw [hsp D₁ hD₁]; linarith)).1
    (by rw [hmod1]; exact hns)
  have e2 := (hω.compose_native hph hp hD₂ _ hm0.le (by
      rw [hsp D₂ hD₂, ← hspan]; linarith)).1
    (by rw [← hmod, hmod1]; exact hns)
  rw [hspan] at e1
  have hn := natPos_eq_of_modEq (M := (span D₂ : ℤ)) hpos hj0 hm0 (by rw [← hspan]; exact hjM')
    (by rw [← hspan]; exact hmM') hmod
  rw [e2, ← hn, ← e1, hX₁]

/-- A missing column of the first composite at `j p + r`, with `r` not a column slot, is a missing
native bit at the position `m p + r`. -/
theorem word_col_native_zero (hω : ω.IsLegal) {s t : ℤ} (hph : ω.HasPhases s t)
    (hp : 2 ≤ ω.period) (hD₁ : IsConnectedSkew D₁) {j m r : ℕ} (hm1 : 1 ≤ m) (hmj : m ≤ j)
    (hjM : j < span D₁) (hr : r < ω.period.toNat)
    (hY₁ : Yw (ω.compose D₁) ((j : ℤ) * ω.period + r) = 0)
    (hns : (r : ℤ) ∉ holesA ω.case s t) :
    Yw ω.E (natPos ω.period (span D₁ : ℤ) (((m * ω.period.toNat + r : ℕ)) : ℤ)) = 0 := by
  have hpos := hω.period_pos
  have hwn : 0 ≤ ω.widthZ := hω.2.2.1.1
  have hpcast : ((ω.period.toNat : ℕ) : ℤ) = ω.period := Int.toNat_of_nonneg hpos.le
  have hsp : (span (ω.compose D₁) : ℤ) = (span D₁ : ℤ) * ω.period + ω.widthZ := by
    rw [MarkedInner.span_compose hD₁ hω]; rfl
  obtain ⟨hm0, hj0, hmM, hjM', hmod, hmod1⟩ := positions_arith hω hm1 hmj hjM hr
  have e1 := (hω.compose_native hph hp hD₁ _ hj0.le (by rw [hsp]; linarith)).2
    (by rw [hmod1]; exact hns)
  have hn := natPos_eq_of_modEq (M := (span D₁ : ℤ)) hpos hj0 hm0 hjM' hmM hmod
  have hk2 : (((m * ω.period.toNat + r : ℕ)) : ℤ) = (m : ℤ) * ω.period + r := by
    push_cast; rw [hpcast]
  rw [hk2, ← hn, ← e1, hY₁]

/-- The row slots, by attachment. -/
theorem holesB_cases {x : AttachCase} {s t r : ℤ} (h : r ∈ holesB x s t) :
    (r = s ∧ (x = .a ∨ x = .c)) ∨ (r = t ∧ (x = .b ∨ x = .c)) := by
  cases x <;> simp_all [holesB] <;> tauto

/-- The column slots, by attachment. -/
theorem holesA_cases {x : AttachCase} {s t r : ℤ} (h : r ∈ holesA x s t) :
    (r = t ∧ (x = .a ∨ x = .d)) ∨ (r = s ∧ (x = .b ∨ x = .d)) := by
  cases x <;> simp_all [holesA] <;> tauto

end Words

end SkewRestorationBash
