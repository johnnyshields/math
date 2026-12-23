-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Core/GenericWordsD.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Core/GenericWordsD.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Core/GenericWordsD.lean (dependency closure of the cell admission)
import SkewGluing.FoldSupplied.HypMixed
import SkewRibbonPeriod.Core.CoreSlotsA

/-!
# Boundary words of a case-(d) composite at generic positions

Supports `lem:marked-core` in `shields-2026-skew-ribbon-period.tex`, section "Strict descent and
actual realization" (`sec:descent`), starting mark of case (d).

For a legal nonempty case-(d) mark `ω` with phases `t < s` (both slots on the northwest word) and a
connected outer `D` of span at least two, the southeast word of `D ∘_ω E` is `p`-periodic and the
northwest word is `p`-periodic off the residues `t`, `s`.  With `gA F a = 1` at `a = 0` and `A_a`
otherwise, and `gB F a = 0` at `a = 0` and `B_a` otherwise:

* `wordA_gen_d`: off the slots, `A_x = gA F (x % p)`;
* `wordB_gen_d`: everywhere, `B_x = gB F (x % p)`;
* `gA_slot_d`: `gA F t = gA F s = 1` (the caps).

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing SkewGluing.MarkedInner MarkedInnerFacts

variable {ω : MarkedInner} {D : Diagram}

theorem wordA_gen_d (hl : ω.IsLegalNonempty) (hD : IsConnectedSkew D) (hD2 : 2 ≤ span D)
    (hcd : ω.case = .d) {s t : ℤ} (hph : ω.IsPhases s t) {x : ℕ} (h1 : 1 ≤ x)
    (h2 : x < span (ω.compose D)) (hne : x % ω.period.toNat ≠ t.toNat)
    (hns : x % ω.period.toNat ≠ s.toNat) :
    wordA (ω.compose D) (x : ℤ) = gA (ω.compose D) (x % ω.period.toNat) := by
  have hp : 0 < ω.period.toNat := by
    have := hl.1.period_toNat_cast; have := hl.1.period_pos; omega
  obtain ⟨pA, -⟩ := hl.gluing_coding_periodic hD hph
  obtain ⟨hs1, hs2, ht1, ht2, -, -⟩ := id hph
  have hS : ((x % ω.period.toNat : ℕ) : ℤ) ∉ holesA ω.case s t := by
    rw [hcd]; simp only [holesA, Finset.mem_insert, Finset.mem_singleton]
    intro hh; rcases hh with hh | hh
    · exact hne (by omega)
    · exact hns (by omega)
  obtain ⟨r1, r2⟩ := reduce_period pA hp x h1 h2 hS
  have hpspan := FoldSupplied.period_le_span_compose hl hD hD2
  unfold gA
  by_cases h0 : x % ω.period.toNat = 0
  · simp only [h0, if_true]
    rw [r2 h0]
    have ht0 : 1 ≤ t := by
      by_contra hc
      apply hne
      rw [h0]; omega
    have := IsLegalNonempty.wordA_period_d hl hD hD2 hcd hph ht0
    have hc := hl.1.period_toNat_cast
    rw [← hc] at this
    exact this
  · simp only [h0, if_false]
    rw [r1 h0]

theorem wordB_gen_d (hl : ω.IsLegalNonempty) (hD : IsConnectedSkew D) (hD2 : 2 ≤ span D)
    (hcd : ω.case = .d) {s t : ℤ} (hph : ω.IsPhases s t) {x : ℕ} (h1 : 1 ≤ x)
    (h2 : x < span (ω.compose D)) :
    wordB (ω.compose D) (x : ℤ) = gB (ω.compose D) (x % ω.period.toNat) := by
  have hp : 0 < ω.period.toNat := by
    have := hl.1.period_toNat_cast; have := hl.1.period_pos; omega
  obtain ⟨-, pB⟩ := hl.gluing_coding_periodic hD hph
  have hS : ((x % ω.period.toNat : ℕ) : ℤ) ∉ holesB ω.case s t := by
    rw [hcd]; simp [holesB]
  obtain ⟨r1, r2⟩ := reduce_period pB hp x h1 h2 hS
  have hpspan := FoldSupplied.period_le_span_compose hl hD hD2
  unfold gB
  by_cases h0 : x % ω.period.toNat = 0
  · simp only [h0, if_true]
    rw [r2 h0]
    have := (hl.caps_d hD hcd hph).2.2.2.2.2
    have hc := hl.1.period_toNat_cast
    rw [← hc] at this
    exact this
  · simp only [h0, if_false]
    rw [r1 h0]

theorem gA_slot_d (hl : ω.IsLegalNonempty) (hD : IsConnectedSkew D) (hD2 : 2 ≤ span D)
    (hcd : ω.case = .d) {s t : ℤ} (hph : ω.IsPhases s t) (hp : 0 < ω.period.toNat) :
    gA (ω.compose D) t.toNat = 1 ∧ gA (ω.compose D) s.toNat = 1 := by
  obtain ⟨hs1, hs2, ht1, ht2, -, -⟩ := id hph
  have hcp := hl.caps_d hD hcd hph
  have hlt := hl.phases_lt (Or.inr hcd) hph
  have hpc := hl.1.period_toNat_cast
  have hwp := hl.width_lt_period
  constructor
  · unfold gA
    by_cases h0 : t.toNat = 0
    · simp [h0]
    · simp only [h0, if_false]
      have := hcp.1 (by omega)
      have e : (t.toNat : ℤ) = t := by omega
      rw [e]; exact this
  · unfold gA
    have h0 : s.toNat ≠ 0 := by omega
    simp only [h0, if_false]
    have e : (s.toNat : ℤ) = s := by omega
    rw [e]; exact hcp.2.1

end SkewRibbonPeriod
