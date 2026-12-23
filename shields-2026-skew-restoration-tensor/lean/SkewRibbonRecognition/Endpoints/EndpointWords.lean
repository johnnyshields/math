-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Endpoints/EndpointWords.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Endpoints/EndpointWords.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Endpoints/EndpointWords.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Endpoints.EndpointHeights
import SkewRibbonRecognition.Endpoints.WordHeights

/-!
# The finer source at its endpoints

Formalizes `shields-2026-skew-ribbon-recognition.tex`, section "Endpoint scalars and ordinary
reflection" (`app:endpoints`, `ph:endpoint-splice`).

For a finer with middle phases `s = w₀` (the width) and `t = 0` there is no tail on any marked
diagonal, so `E` coincides with its lower copy on the first `w₀` diagonals and each marked diagonal
`a + q` of `E` is the translate by `v` of the diagonal `a`.  The boundary words of `E` on `[1, w₀ - 1]`
are those of `W`, and the word of `E` at `q + a` is the word at `a`.

Sorry-free.
-/

namespace SkewRibbonRecognition.Endpoints

open SkewGluing SkewGluing.MarkedInner

variable {ω : MarkedInner}

/-- With phases `s = w₀` and `t = 0`, both offsets vanish on every marked diagonal. -/
theorem dLo_dHi_zero (h : ω.IsLegalNonempty) (hph : ω.IsPhases ω.widthZ 0) {a : ℤ} (h0 : 0 ≤ a)
    (h1 : a ≤ ω.widthZ - 1) : ω.dLo a = 0 ∧ ω.dHi a = 0 := by
  have hl := hph.2.2.2.2.1 a h0 h1
  have hu := hph.2.2.2.2.2 a h0 h1
  unfold TailLower at hl
  unfold TailUpper at hu
  have hl' : ¬ (0 < ω.dLo a ∨ ω.dHi a < 0) := fun hh => by
    have := hl.mp hh; omega
  have hu' : ¬ (ω.dLo a < 0 ∨ 0 < ω.dHi a) := fun hh => by
    have := hu.mp hh; omega
  omega

theorem diagHi_W_eq (h : ω.IsLegalNonempty) (hph : ω.IsPhases ω.widthZ 0) {a : ℤ} (h0 : 0 ≤ a)
    (h1 : a ≤ ω.widthZ - 1) : diagHi ω.W (minContent ω.E + a) = diagHi ω.E (minContent ω.E + a) := by
  have := dLo_dHi_zero h hph h0 h1
  rw [h.diagHi_W h0 h1]
  obtain ⟨-, h2⟩ := this
  unfold MarkedInner.dHi at h2
  have e : diagHi ω.E (minContent ω.E + a) = ω.hi a := rfl
  rw [e]
  omega

theorem diagLo_W_eq (h : ω.IsLegalNonempty) (hph : ω.IsPhases ω.widthZ 0) {a : ℤ} (h0 : 0 ≤ a)
    (h1 : a ≤ ω.widthZ - 1) : diagLo ω.W (minContent ω.E + a) = diagLo ω.E (minContent ω.E + a) := by
  have := dLo_dHi_zero h hph h0 h1
  rw [h.diagLo_W h0 h1]
  obtain ⟨h2, -⟩ := this
  unfold MarkedInner.dLo at h2
  have e : diagLo ω.E (minContent ω.E + a) = ω.lo a := rfl
  rw [e]
  omega

/-- The words of `E` and of its lower copy agree on `[1, w₀ - 1]`. -/
theorem wordB_E_eq_W (h : ω.IsLegalNonempty) (hph : ω.IsPhases ω.widthZ 0) {j : ℤ} (h1 : 1 ≤ j)
    (h2 : j ≤ ω.widthZ - 1) : SkewGluing.wordB ω.E j = SkewGluing.wordB ω.W j := by
  unfold SkewGluing.wordB bitB
  rw [h.minContent_W]
  have e : minContent ω.E + j - 1 = minContent ω.E + (j - 1) := by ring
  rw [e, diagHi_W_eq h hph (by omega) (by omega), diagHi_W_eq h hph (by omega) h2]

theorem wordA_E_eq_W (h : ω.IsLegalNonempty) (hph : ω.IsPhases ω.widthZ 0) {j : ℤ} (h1 : 1 ≤ j)
    (h2 : j ≤ ω.widthZ - 1) : SkewGluing.wordA ω.E j = SkewGluing.wordA ω.W j := by
  unfold SkewGluing.wordA bitA
  rw [h.minContent_W]
  have e : minContent ω.E + j - 1 = minContent ω.E + (j - 1) := by ring
  rw [e, diagLo_W_eq h hph (by omega) (by omega), diagLo_W_eq h hph (by omega) h2]

/-- The word of `E` at `q + a` is the word at `a`, for `1 ≤ a ≤ w₀ - 1`. -/
theorem wordB_E_shift (h : ω.IsLegalNonempty) (hph : ω.IsPhases ω.widthZ 0) {a : ℤ} (h1 : 1 ≤ a)
    (h2 : a ≤ ω.widthZ - 1) :
    SkewGluing.wordB ω.E (ω.period + a) = SkewGluing.wordB ω.E a := by
  have d1 := dLo_dHi_zero h hph (a := a) (by omega) h2
  have d0 := dLo_dHi_zero h hph (a := a - 1) (by omega) (by omega)
  unfold SkewGluing.wordB bitB
  have e1 : minContent ω.E + (ω.period + a) - 1 = minContent ω.E + ((a - 1) + ω.period) := by ring
  have e2 : minContent ω.E + (ω.period + a) = minContent ω.E + (a + ω.period) := by ring
  have e3 : minContent ω.E + a - 1 = minContent ω.E + (a - 1) := by ring
  rw [e1, e2, e3]
  change ω.hi ((a - 1) + ω.period) - ω.hi (a + ω.period) = ω.hi (a - 1) - ω.hi a
  have d1' := d1.2
  have d0' := d0.2
  unfold MarkedInner.dHi at d1' d0'
  have e : (a - 1 + ω.period) = (a - 1) + ω.period := rfl
  omega

theorem wordA_E_shift (h : ω.IsLegalNonempty) (hph : ω.IsPhases ω.widthZ 0) {a : ℤ} (h1 : 1 ≤ a)
    (h2 : a ≤ ω.widthZ - 1) :
    SkewGluing.wordA ω.E (ω.period + a) = SkewGluing.wordA ω.E a := by
  have d1 := dLo_dHi_zero h hph (a := a) (by omega) h2
  have d0 := dLo_dHi_zero h hph (a := a - 1) (by omega) (by omega)
  unfold SkewGluing.wordA bitA
  have e1 : minContent ω.E + (ω.period + a) - 1 = minContent ω.E + ((a - 1) + ω.period) := by ring
  have e2 : minContent ω.E + (ω.period + a) = minContent ω.E + (a + ω.period) := by ring
  have e3 : minContent ω.E + a - 1 = minContent ω.E + (a - 1) := by ring
  rw [e1, e2, e3]
  change ω.lo ((a - 1) + ω.period) - ω.lo (a + ω.period) = ω.lo (a - 1) - ω.lo a
  have d1' := d1.1
  have d0' := d0.1
  unfold MarkedInner.dLo at d1' d0'
  omega

end SkewRibbonRecognition.Endpoints
