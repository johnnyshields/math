-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Boundary/MixedEmptyProofsLastSubst.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Boundary/MixedEmptyProofsLastSubst.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Boundary/MixedEmptyProofsLastSubst.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Boundary.MixedEmptyProofsFinalAnn
import SkewRibbonRecognition.Boundary.MixedEmptyProofsLastPivot

/-!
# The general lawful substitution and the attainable series

Formalizes `shields-2026-skew-ribbon-recognition.tex`, appendix "An empty upper over a mixed
inner" (`app:mixed-empty`, `rt:mixed-empty`), the paragraph "A cyclic translation with delay at
most two", in the form needed to make the series `T` an arbitrary coordinate.

* `subst_general`: replace the annihilator `g` by any `g'` with the same constants, and add
  `z^{r+β} Z(z^r)`; the letters `h'` agree with `h` below `r`.
* `exists_letters`: for every series `T*` with constant term one and every `Z`, letters `h̃`
  agreeing with `h` below `r` whose Schur complements have the same constants, `tOf = T*` at
  every phase, and the residual at the phase `β` shifted by `u^{d+1} Z`, all the other residuals
  fixed.  This removes the need for algebraic independence of the `T_n`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open PowerSeries Matrix Finset

section SubstGen

variable {K : Type*} [Field K] {q : ℕ}

theorem subst_general {r : ℕ} (hr : r ≠ 0) (h : ℤ → K) (hneg : ∀ m, m < 0 → h m = 0)
    (cph : Fin q → ℕ) (t0 s0 : ℕ) (gC gC' : Fin q → K⟦X⟧) (gt gs gt' gs' : K⟦X⟧)
    (hG0 : constantCoeff (Gz r hr cph t0 s0 gC' gt' gs') ≠ 0) (W : K⟦X⟧)
    (hW : Gz r hr cph t0 s0 gC gt gs = Gz r hr cph t0 s0 gC' gt' gs' + X ^ r * W)
    {β : ℕ} (hβ : β < r) (Z : K⟦X⟧) :
    ∃ h' : ℤ → K, (∀ m, m < 0 → h' m = 0) ∧ (∀ j : ℤ, j < (r : ℤ) → h' j = h j) ∧
      ∀ {b : ℕ}, b < r →
        cycRow h' (r : ℤ) (fun j => (cph j : ℤ)) (t0 : ℤ) (s0 : ℤ) gC' gt' gs' (b : ℤ) =
          cycRow h (r : ℤ) (fun j => (cph j : ℤ)) (t0 : ℤ) (s0 : ℤ) gC gt gs (b : ℤ) +
            (if b = β then X * Z else 0) := by
  set G := Gz r hr cph t0 s0 gC gt gs with hG
  set G' := Gz r hr cph t0 s0 gC' gt' gs' with hG'
  set Δ : K⟦X⟧ := X ^ r * (Hz h * W + X ^ β * expand r hr Z) * G'⁻¹ with hΔ
  refine ⟨fun j => if 0 ≤ j then coeff j.toNat (Hz h + Δ) else 0, fun m hm => by simp [hm],
    fun j hj => ?_, fun {b} hb => ?_⟩
  · by_cases h0 : 0 ≤ j
    · simp only [h0, if_true, map_add]
      have : Δ = X ^ r * ((Hz h * W + X ^ β * expand r hr Z) * G'⁻¹) := by rw [hΔ]; ring
      rw [this, coeff_X_pow_mul', if_neg (by omega), add_zero, Hz, coeff_mk]
      simp [h0]
    · simp only [h0, if_false]; exact (hneg j (by omega)).symm
  · have hH' : Hz (fun j => if 0 ≤ j then coeff j.toNat (Hz h + Δ) else 0) = Hz h + Δ := by
      ext n; simp [Hz]
    rw [cycRow_eq_compPh hr _ (fun m hm => by simp [hm]) cph t0 s0 gC' gt' gs' hb,
      cycRow_eq_compPh hr h hneg cph t0 s0 gC gt gs hb, hH']
    have hGG : G'⁻¹ * G' = 1 := PowerSeries.inv_mul_cancel _ hG0
    have e : (Hz h + Δ) * G' = Hz h * G + X ^ β * expand r hr (X * Z) := by
      have e1 : Δ * G' = X ^ r * (Hz h * W + X ^ β * expand r hr Z) * (G'⁻¹ * G') := by
        rw [hΔ]; ring
      rw [add_mul, e1, hGG, hW, map_mul, expand_X]; ring
    rw [e, compPh_add, compPh_X_pow_mul_expand_self hr hb hβ]

end SubstGen

end SkewRibbonRecognition
