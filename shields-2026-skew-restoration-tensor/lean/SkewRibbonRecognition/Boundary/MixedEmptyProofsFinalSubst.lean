-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Boundary/MixedEmptyProofsFinalSubst.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Boundary/MixedEmptyProofsFinalSubst.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Boundary/MixedEmptyProofsFinalSubst.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Boundary.MixedEmptyProofsFinalComp

/-!
# The lawful substitution

Formalizes `shields-2026-skew-ribbon-recognition.tex`, appendix "An empty upper over a mixed
inner" (`app:mixed-empty`, `rt:mixed-empty`), the paragraph "A cyclic translation with delay at
most two": the substitution `H'(z) = H(z) + z^{r+β} Z(z^r) / g(z)`.

* `lawful_substitution`: for an annihilator whose series `G(z) = ∑_c z^c g_c(z^r)` is invertible,
  the new letters `h'` vanish at negative indices, agree with `h` below `r + β`, and give the row
  functional `cycRow h'` of the same `g` equal to that of `h` plus `u Z` at phase `β` and nothing
  at any other phase.

Sorry-free.
-/

namespace SkewRibbonRecognition

open PowerSeries Finset

section Subst

variable {K : Type*} [Field K]

/-- **The lawful substitution.** -/
theorem lawful_substitution {q r : ℕ} (hr : r ≠ 0) (h : ℤ → K) (hneg : ∀ m, m < 0 → h m = 0)
    (cph : Fin q → ℕ) (t0 s0 : ℕ) (gC : Fin q → K⟦X⟧) (gt gs : K⟦X⟧)
    (hG0 : constantCoeff (Gz r hr cph t0 s0 gC gt gs) ≠ 0) {β : ℕ} (hβ : β < r) (Z : K⟦X⟧) :
    ∃ h' : ℤ → K, (∀ m, m < 0 → h' m = 0) ∧ (∀ j : ℤ, j < (r : ℤ) + β → h' j = h j) ∧
      ∀ {b : ℕ}, b < r →
        cycRow h' (r : ℤ) (fun j => (cph j : ℤ)) (t0 : ℤ) (s0 : ℤ) gC gt gs (b : ℤ) =
          cycRow h (r : ℤ) (fun j => (cph j : ℤ)) (t0 : ℤ) (s0 : ℤ) gC gt gs (b : ℤ) +
            (if b = β then X * Z else 0) := by
  set G := Gz r hr cph t0 s0 gC gt gs with hG
  set Δ : K⟦X⟧ := X ^ (r + β) * (expand r hr Z * G⁻¹) with hΔ
  refine ⟨fun j => if 0 ≤ j then coeff j.toNat (Hz h + Δ) else 0, fun m hm => by simp [hm],
    fun j hj => ?_, fun {b} hb => ?_⟩
  · by_cases h0 : 0 ≤ j
    · simp only [h0, if_true, map_add]
      rw [hΔ, coeff_X_pow_mul', if_neg (by omega), add_zero, Hz, coeff_mk]
      simp [h0]
    · simp only [h0, if_false]; exact (hneg j (by omega)).symm
  · have hH' : Hz (fun j => if 0 ≤ j then coeff j.toNat (Hz h + Δ) else 0) = Hz h + Δ := by
      ext n; simp [Hz]
    rw [cycRow_eq_compPh hr _ (fun m hm => by simp [hm]) cph t0 s0 gC gt gs hb,
      cycRow_eq_compPh hr h hneg cph t0 s0 gC gt gs hb, hH', add_mul, compPh_add]
    congr 1
    have hGG : G⁻¹ * G = 1 := PowerSeries.inv_mul_cancel _ hG0
    have e : Δ * G = X ^ β * expand r hr (X * Z) := by
      calc Δ * G = X ^ (r + β) * expand r hr Z * (G⁻¹ * G) := by rw [hΔ]; ring
        _ = X ^ β * expand r hr (X * Z) := by
          rw [hGG, map_mul, expand_X]; ring
    rw [e, compPh_X_pow_mul_expand_self hr hb hβ]

end Subst

end SkewRibbonRecognition
