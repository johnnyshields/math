/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.MarkOffsetMonotone

/-!
# The end window never carries fewer row flags or more column flags than the head window

For `F = ω.compose D` with `M = span D ≥ 2` and `0 ≤ y < w`,
`X_F(M p + y) ≥ X_F(p + y)` and `Y_F(M p + y) ≤ Y_F(p + y)`.  Off the variable residues this is
`offsets_monotone` through `E_words_period_diff`; at a variable residue the two words are outer
words `X_D`, `Y_D` at the blocks `M` and `1`, read through the port table, and the closed caps
`X_D(M) = 1`, `Y_D(M) = 0` decide the sign.

Sorry-free.
-/

namespace SkewRestorationBash

open SkewGluing SkewGluing.MarkedInner

theorem end_head_word_diff {ω : MarkedInner} {D : Diagram} {s t : ℤ}
    (hω : ω.IsLegalNonempty) (hp2 : 2 ≤ ω.period) (hph : ω.IsPhases s t)
    (hD : IsConnectedSkew D) (hMD : 2 ≤ span D) {y : ℕ} (hy : (y : ℤ) < ω.widthZ) :
    0 ≤ Xw (ω.compose D) ((span D * ω.period.toNat + y : ℕ) : ℤ) -
        Xw (ω.compose D) ((1 * ω.period.toNat + y : ℕ) : ℤ) ∧
      Yw (ω.compose D) ((span D * ω.period.toNat + y : ℕ) : ℤ) -
        Yw (ω.compose D) ((1 * ω.period.toNat + y : ℕ) : ℤ) ≤ 0 := by
  have hpZ : ((ω.period.toNat : ℕ) : ℤ) = ω.period := hω.1.period_toNat_cast
  have hwlt : ω.widthZ < ω.period := hω.width_lt_period
  have hwpos := hω.width_pos
  have hyw : y ≤ ω.width := by
    have : (y : ℤ) < ω.widthZ := hy
    unfold MarkedInner.widthZ at this
    omega
  have hyp : y < ω.period.toNat := by omega
  have hphs : ω.HasPhases s t := Or.inr ⟨hω.2, hph⟩
  have hports := hω.1.compose_ports hphs hD
  have p1 := hports 1 (by norm_num) (by exact_mod_cast (by omega : 1 ≤ span D))
  have pM := hports (span D : ℤ) (by positivity) le_rfl
  have hMsp : 1 ≤ (span D : ℤ) := by exact_mod_cast (by omega : 1 ≤ span D)
  have XM : Xw D (span D : ℤ) = 1 := Xw_span hMsp
  have YM : Yw D (span D : ℤ) = 0 := Yw_span hMsp
  have X1 := Xw_bit hD (k := 1) (by norm_num) (by exact_mod_cast (by omega : 1 ≤ span D))
  have Y1 := Yw_bit hD (k := 1) (by norm_num) (by exact_mod_cast (by omega : 1 ≤ span D))
  have eM : ((span D * ω.period.toNat + y : ℕ) : ℤ) = (span D : ℤ) * ω.period + y := by
    push_cast; rw [hpZ]
  have e1 : ((1 * ω.period.toNat + y : ℕ) : ℤ) = (1 : ℤ) * ω.period + y := by
    push_cast; rw [hpZ]
  rw [eM, e1]
  -- non-hole words
  have nhX : (y : ℤ) ∉ holesB ω.case s t →
      0 ≤ Xw (ω.compose D) ((span D : ℤ) * ω.period + y) -
        Xw (ω.compose D) ((1 : ℤ) * ω.period + y) := by
    intro hn
    rcases Nat.eq_zero_or_pos y with rfl | hy1
    · have j1 := compose_words_junction (D := D) hω hp2 hph hD (k := 1) le_rfl (by omega)
      have jM := compose_words_junction (D := D) hω hp2 hph hD (k := span D) (by omega) le_rfl
      have e2 : ((span D * ω.period.toNat : ℕ) : ℤ) = (span D : ℤ) * ω.period := by
        push_cast; rw [hpZ]
      have e3 : ((1 * ω.period.toNat : ℕ) : ℤ) = (1 : ℤ) * ω.period := by push_cast; rw [hpZ]
      rw [e2] at jM
      rw [e3] at j1
      have hn0 : (0 : ℤ) ∉ holesB ω.case s t := by simpa using hn
      simp only [Nat.cast_zero, add_zero]
      rw [jM.1 hn0, j1.1 hn0]
      omega
    · have he := compose_words_end (D := D) hω hp2 hph hD (r := y) hy1 hyw
      have hb := compose_words_block (D := D) hω hp2 hph hD (k := 1) (r := y) (by omega) hy1 hyp
      have hE := E_words_period_diff hω hy1 hy
      have hm := offsets_monotone hω hph (a := (y : ℤ) - 1) (b := y) (by omega) (by omega) (by omega)
      rw [← eM, ← e1, he.1 hn, hb.1 hn]
      omega
  have nhY : (y : ℤ) ∉ holesA ω.case s t →
      Yw (ω.compose D) ((span D : ℤ) * ω.period + y) -
        Yw (ω.compose D) ((1 : ℤ) * ω.period + y) ≤ 0 := by
    intro hn
    rcases Nat.eq_zero_or_pos y with rfl | hy1
    · have j1 := compose_words_junction (D := D) hω hp2 hph hD (k := 1) le_rfl (by omega)
      have jM := compose_words_junction (D := D) hω hp2 hph hD (k := span D) (by omega) le_rfl
      have e2 : ((span D * ω.period.toNat : ℕ) : ℤ) = (span D : ℤ) * ω.period := by
        push_cast; rw [hpZ]
      have e3 : ((1 * ω.period.toNat : ℕ) : ℤ) = (1 : ℤ) * ω.period := by push_cast; rw [hpZ]
      rw [e2] at jM
      rw [e3] at j1
      have hn0 : (0 : ℤ) ∉ holesA ω.case s t := by simpa using hn
      simp only [Nat.cast_zero, add_zero]
      rw [jM.2 hn0, j1.2 hn0]
      omega
    · have he := compose_words_end (D := D) hω hp2 hph hD (r := y) hy1 hyw
      have hb := compose_words_block (D := D) hω hp2 hph hD (k := 1) (r := y) (by omega) hy1 hyp
      have hE := E_words_period_diff hω hy1 hy
      have hm := offsets_monotone hω hph (a := (y : ℤ) - 1) (b := y) (by omega) (by omega) (by omega)
      rw [← eM, ← e1, he.2 hn, hb.2 hn]
      omega
  -- the hole cases
  constructor
  · by_cases hB : (y : ℤ) ∈ holesB ω.case s t
    · cases hc : ω.case <;> simp only [hc, holesB, Finset.mem_insert, Finset.mem_singleton,
        Finset.notMem_empty, or_false] at hB <;> simp only [hc, portDecode, Prod.mk.injEq] at p1 pM
      · rw [hB]; omega
      · rw [hB]; omega
      · rcases hB with hB | hB <;> (rw [hB]; omega)
    · exact nhX hB
  · by_cases hA : (y : ℤ) ∈ holesA ω.case s t
    · cases hc : ω.case <;> simp only [hc, holesA, Finset.mem_insert, Finset.mem_singleton,
        Finset.notMem_empty, or_false] at hA <;> simp only [hc, portDecode, Prod.mk.injEq] at p1 pM
      · rw [hA]; omega
      · rw [hA]; omega
      · rcases hA with hA | hA <;> (rw [hA]; omega)
    · exact nhY hA

end SkewRestorationBash
