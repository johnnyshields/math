-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Empty/ZeroRemainderPhases.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Empty/ZeroRemainderPhases.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Empty/ZeroRemainderPhases.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Response.Producers.Confinement

/-!
# Phase confinement at zero span remainder

Formalizes `shields-2026-skew-ribbon-period.tex`, section "Empty overlaps and zero span remainder"
(`app:empty`, proof of `prop:zero-remainder`): "Its actual singleton pins force `t = 0, s = w`: a
tail crossing either private endpoint would increase that singleton's height."

This is `lem:phase-confinement` at `c = 0`.  Under `𝒫(g, 0)` and a period `p = a g`, a chart of
a positive mark on a row outer has its exceptional phases at the ends, `t = 0` and `s = w`,
ordinary (`OrdBits.confine_row_zero`) or mixed (`MixBits.confine_row_zero`).

Sorry-free.
-/

namespace SkewRibbonPeriod.Response

open SkewGluing SkewRibbonPeriod

namespace OrdBits

variable {S : Diagram} {p w t s M ea eb : ℤ} (h : OrdBits S p w t s M ea eb)

include h

theorem confine_row_zero {g a : ℕ} (hT : HasP S g 0) (hp : p = a * g) (hea : ea = 0)
    (heb : eb = 0) : t = 0 ∧ s = w := by
  have hN := h.span_eq
  have hge := h.span_ge
  have hwp := h.w_lt
  have hM2 := h.M_two
  have hs := h.s_range
  have ht := h.t_range
  have hspan := hasP_span hT
  obtain ⟨L, hL⟩ : ∃ L : ℕ, span S / g = L := ⟨_, rfl⟩
  rw [hL] at hspan
  push_cast at hspan
  have hMp : (M - 1) * p ≥ p := by nlinarith
  have hM1 : (M - 1) * p = M * p - p := by ring
  have hap : (a : ℤ) * g = p := hp.symm
  constructor
  · by_contra hcon
    have h1 := h.capA0 (by omega)
    have h2 := h.intA 1 (by omega) (by omega)
    have hB : wordB S (t + p) = wordB S t := by
      by_cases hts : t = s
      · subst hts
        have := h.intB 1 (by omega) (by omega)
        rw [show t + p = 1 * p + t by ring, this, h.capB0, heb]
      · exact h.perB t (by omega) (by omega)
          (by rw [Int.emod_eq_of_lt (by omega) (by omega)]; exact hts)
    have h3 := hasP_shift_int hT hL (a := a) (k := t) (by push_cast; omega) (by omega)
    have e : t + (a : ℤ) * g = t + p := by rw [hp]
    rw [e, hB, show t + p = 1 * p + t by ring, h2] at h3
    omega
  · by_contra hcon
    have h1 := h.capB1 (by omega)
    have h2 := h.intB (M - 1) (by omega) (by omega)
    have hA : wordA S ((M - 1) * p + s + p) = wordA S ((M - 1) * p + s) := by
      by_cases hst : s = t
      · subst hst
        have := h.intA (M - 1) (by omega) (by omega)
        rw [show (M - 1) * p + s + p = (span S : ℤ) - w + s by rw [hN]; ring, h.capA1, this, hea]
      · exact h.perA _ (by omega) (by omega) (by rw [mod_block (by omega) (by omega)]; exact hst)
    have h3 := hasP_shift_int hT hL (a := a) (k := (M - 1) * p + s) (by push_cast; omega)
      (by omega)
    have e : (M - 1) * p + s + (a : ℤ) * g = (M - 1) * p + s + p := by rw [hp]
    rw [e, hA, show (M - 1) * p + s + p = (span S : ℤ) - w + s by rw [hN]; ring, h1, h2] at h3
    omega

end OrdBits

namespace MixBits

variable {S : Diagram} {p w t s M e : ℤ} (h : MixBits S p w t s M e)

include h

theorem shift_zero {g a : ℕ} (hT : HasP S g 0) (hp : p = a * g) (k : ℤ) (hk : 0 < k)
    (hkp : k + p < (span S : ℤ)) : wordA S (k + p) = wordA S k := by
  have hspan := hasP_span hT
  obtain ⟨L, hL⟩ : ∃ L : ℕ, span S / g = L := ⟨_, rfl⟩
  rw [hL] at hspan
  push_cast at hspan
  have hap : (a : ℤ) * g = p := hp.symm
  have h3 := hasP_shift_int hT hL (a := a) (k := k) (by push_cast; omega) (by omega)
  rw [show k + (a : ℤ) * g = k + p by rw [hp], h.perB k (by omega) (by omega)] at h3
  omega

theorem confine_row_zero {g a : ℕ} (hT : HasP S g 0) (hp : p = a * g) (he : e = 0) :
    t = 0 ∧ s = w := by
  have hN := h.span_eq
  have hge := h.span_ge
  have hwp := h.w_lt
  have hM2 := h.M_two
  have hs := h.s_range
  have ht := h.t_range
  have hMp : (M - 1) * p ≥ p := by nlinarith
  have hM1 : (M - 1) * p = M * p - p := by ring
  constructor
  · by_contra hcon
    have h1 := h.capA0t (by omega)
    have h2 := h.intAt 1 (by omega) (by omega)
    have h3 := h.shift_zero hT hp t (by omega) (by omega)
    rw [show t + p = 1 * p + t by ring, h2] at h3
    omega
  · by_contra hcon
    have h1 := h.capA1s (by omega)
    have h2 := h.intAs (M - 1) (by omega) (by omega)
    have h3 := h.shift_zero hT hp ((M - 1) * p + s) (by omega) (by omega)
    rw [show (M - 1) * p + s + p = (span S : ℤ) - w + s by rw [hN]; ring, h1, h2] at h3
    omega

end MixBits

end SkewRibbonPeriod.Response
