/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.HeadEndOffset

/-!
# The words of the end window against those of the head window

The head window of `ω.compose D` reads the words of the inner `E` at `r`, the end window those at
`p + r`.  For `1 ≤ r < w` the difference of the two words at `r` is the change of the diagonal
offsets `dHi`, `dLo` between `r - 1` and `r`; in particular the words agree at `r` whenever `r - 1`
and `r` both lie outside the two tails, where `dLo = dHi = 0`.

Sorry-free.
-/

namespace SkewRestorationBash

open SkewGluing SkewGluing.MarkedInner

/-- **The period difference of the inner words** is the change of the diagonal offsets. -/
theorem E_words_period_diff {ω : MarkedInner} (hω : ω.IsLegalNonempty) {r : ℕ} (hr1 : 1 ≤ r)
    (hr : (r : ℤ) < ω.widthZ) :
    Xw ω.E (ω.period + r) - Xw ω.E r = ω.dHi ((r : ℤ) - 1) - ω.dHi r ∧
    Yw ω.E (ω.period + r) - Yw ω.E r = ω.dLo ((r : ℤ) - 1) - ω.dLo r := by
  have hsp := hω.span_eq
  have hp := hω.1.period_pos
  have hr0 : (r : ℤ) ≠ 0 := by omega
  have hrs : (r : ℤ) ≠ (span ω.E : ℤ) := by omega
  have hprs : ω.period + (r : ℤ) ≠ (span ω.E : ℤ) := by omega
  have hpr0 : ω.period + (r : ℤ) ≠ 0 := by omega
  simp only [Xw, Yw, if_neg hr0, if_neg hrs, if_neg hpr0, if_neg hprs]
  unfold wordA wordB bitA bitB MarkedInner.dHi MarkedInner.dLo MarkedInner.lo MarkedInner.hi
  have e1 : minContent ω.E + ((ω.period : ℤ) + r) - 1 =
      minContent ω.E + (((r : ℤ) - 1) + ω.period) := by ring
  have e2 : minContent ω.E + ((ω.period : ℤ) + r) = minContent ω.E + ((r : ℤ) + ω.period) := by
    ring
  rw [e1, e2]
  constructor <;> ring_nf

/-- **The words agree off the tails.**  If `dLo` and `dHi` vanish at `r - 1` and at `r`, the head
and end words agree at `r`. -/
theorem E_words_eq_of_offsets_zero {ω : MarkedInner} (hω : ω.IsLegalNonempty) {r : ℕ}
    (hr1 : 1 ≤ r) (hr : (r : ℤ) < ω.widthZ)
    (h1 : ω.dLo ((r : ℤ) - 1) = 0 ∧ ω.dHi ((r : ℤ) - 1) = 0)
    (h2 : ω.dLo r = 0 ∧ ω.dHi r = 0) :
    Xw ω.E (ω.period + r) = Xw ω.E r ∧ Yw ω.E (ω.period + r) = Yw ω.E r := by
  obtain ⟨hx, hy⟩ := E_words_period_diff hω hr1 hr
  rw [h1.1, h2.1] at hy
  rw [h1.2, h2.2] at hx
  constructor <;> omega

/-- **Both offsets vanish off the tails.**  For `t ≤ a < s` in the middle phases,
`dLo a = dHi a = 0`. -/
theorem offsets_zero_off_tails {ω : MarkedInner} {s t : ℤ} (hph : ω.IsPhases s t) {a : ℤ}
    (ha0 : t ≤ a) (ha1 : a < s) (ha2 : 0 ≤ a) (ha3 : a ≤ ω.widthZ - 1) :
    ω.dLo a = 0 ∧ ω.dHi a = 0 := by
  obtain ⟨-, -, -, -, hL, hU⟩ := hph
  have h1 := (hL a ha2 ha3).not.mpr (by omega)
  have h2 := (hU a ha2 ha3).not.mpr (by omega)
  unfold MarkedInner.TailLower at h1
  unfold MarkedInner.TailUpper at h2
  omega

/-- **The head and end windows of a composite carry equal words strictly between the phases.**  For
`t < r < s` the closed words of `ω.compose D` at `p + r` (head window) and at `M p + r` (end window)
agree: both read the inner outside the tails, away from the variable residues `s`, `t`. -/
theorem compose_head_end_words_eq {ω : MarkedInner} {D : Diagram} {s t : ℤ}
    (hω : ω.IsLegalNonempty) (hp2 : 2 ≤ ω.period) (hph : ω.IsPhases s t)
    (hD : IsConnectedSkew D) (hMD : 2 ≤ span D) {r : ℕ} (hrt : t < r) (hrs : (r : ℤ) < s) :
    Xw (ω.compose D) ((span D * ω.period.toNat + r : ℕ) : ℤ) =
        Xw (ω.compose D) ((1 * ω.period.toNat + r : ℕ) : ℤ) ∧
      Yw (ω.compose D) ((span D * ω.period.toNat + r : ℕ) : ℤ) =
        Yw (ω.compose D) ((1 * ω.period.toNat + r : ℕ) : ℤ) := by
  have hwpos := hω.width_pos
  have hsw : s ≤ ω.widthZ := hph.2.1
  have hr1 : 1 ≤ r := by
    have := hph.2.2.1
    omega
  have hrw : r ≤ ω.width := by
    have : (r : ℤ) < ω.widthZ := by omega
    unfold MarkedInner.widthZ at this
    omega
  have hpZ : ((ω.period.toNat : ℕ) : ℤ) = ω.period := hω.1.period_toNat_cast
  have hwlt : ω.widthZ < ω.period := hω.width_lt_period
  have hrp : r < ω.period.toNat := by
    have : (r : ℤ) < ω.period := by omega
    omega
  have hnh : (r : ℤ) ∉ holesB ω.case s t ∧ (r : ℤ) ∉ holesA ω.case s t := by
    cases ω.case <;> simp [holesA, holesB] <;> omega
  have he := compose_words_end (D := D) hω hp2 hph hD hr1 hrw
  have hb := compose_words_block (D := D) hω hp2 hph hD (k := 1) (r := r) (by omega) hr1 hrp
  have hE := E_words_eq_of_offsets_zero hω hr1 (by omega)
    (offsets_zero_off_tails hph (a := (r : ℤ) - 1) (by omega) (by omega) (by omega) (by omega))
    (offsets_zero_off_tails hph (a := (r : ℤ)) (by omega) (by omega) (by omega) (by omega))
  rw [he.1 hnh.1, he.2 hnh.2, hb.1 hnh.1, hb.2 hnh.2]
  exact hE

end SkewRestorationBash
