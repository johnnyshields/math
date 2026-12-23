-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Empty/FourSumCoherent.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Empty/FourSumCoherent.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Empty/FourSumCoherent.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Empty.FourSum
import SkewRibbonPeriod.Contacts.Leading.Unconditional

/-!
# The coherent extension of the Witt annihilator

Supports `prop:empty-exit` in `shields-2026-skew-ribbon-period.tex` (`app:empty`), the case
`μ = 1`, through the coherent extension at the end of the proof of `thm:contact-rigidity`
(`app:contacts`): "an observed rational identity at `h_0 = 1` has the coherent extension used
here".

The evaluation `h_k ↦ ν⁻¹ h_k` (`k ≥ 1`) sends `h_z` to `ν⁻¹ · hSeries hr z` for every `z`, including
`h_0 = 1 = ν⁻¹ ν`.  By homogeneity of `fourSum`, the annihilator `𝓛_s f_S = 0` gives `fourSum = 0`
at the contact generators `h_0 = ν`, `h_k = hr k`.

Sorry-free.
-/

namespace SkewRibbonPeriod.Response

open SkewGluing MvPolynomial Matrix

variable {n : ℕ} (I C : Fin n → ℤ) (N : ℤ) (s : ℕ)

section Coherent

open HahnSeries Contacts

/-- The coherent evaluation `h_k ↦ ν⁻¹ h_k` (`k ≥ 1`) into the Laurent series. -/
noncomputable def nuEval (hr : ℤ → ℝ) : Lambda →+* HahnSeries ℤ ℝ :=
  MvPolynomial.eval₂Hom (HahnSeries.C.comp (Rat.castHom ℝ)) fun k => nuInv * HahnSeries.C (hr k)

theorem nuInv_ne_zero : nuInv ≠ 0 := by
  intro h
  have := nuInv_mul_nu
  rw [h, zero_mul] at this
  exact zero_ne_one this

theorem nuEval_hh {hr : ℤ → ℝ} (hneg : ∀ k < 0, hr k = 0) (z : ℤ) :
    nuEval hr (hh z) = nuInv * hSeries hr z := by
  rcases lt_trichotomy z 0 with h | rfl | h
  · rw [hh_of_neg h, map_zero]
    simp [hSeries, h.ne, hneg z h]
  · rw [hh_zero, map_one]
    simp [hSeries, nuInv_mul_nu]
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ+, ((k : ℕ) : ℤ) = z := ⟨⟨z.toNat, by omega⟩, by simp; omega⟩
    rw [hh_pnat]
    simp [nuEval, hSeries]

/-- **The coherent extension of the annihilator.**  At the contact generators `h_0 = ν`,
`h_k = hr k`, the annihilator `𝓛_s f_S = 0` gives `fourSum = 0`. -/
theorem fourSum_hSeries_eq_zero {hr : ℤ → ℝ} (hneg : ∀ k < 0, hr k = 0) (hs : 1 ≤ s)
    (hW : wittK N s (srcF I C N) = 0) (hdet : (lMat I C (hSeries hr)).det ≠ 0) :
    fourSum I C N s (hSeries hr) = 0 := by
  have hcomp : (fun z => nuEval hr (hh z)) = fun z => nuInv * hSeries hr z :=
    funext (nuEval_hh hneg)
  have hd : nuEval hr (jtMatrix I C).det ≠ 0 := by
    rw [RingHom.map_det, RingHom.mapMatrix_apply, ← lMat_comp, hcomp]
    have : lMat I C (fun z => nuInv * hSeries hr z) = nuInv • lMat I C (hSeries hr) := by
      ext i j; simp [lMat]
    rw [this, Matrix.det_smul]
    exact mul_ne_zero (pow_ne_zero _ nuInv_ne_zero) hdet
  have h := fourSum_eq_zero_of_witt I C N s (nuEval hr) hs hW hd
  rw [hcomp, fourSum_smul I C N s _ nuInv_ne_zero] at h
  exact (mul_eq_zero.mp h).resolve_left nuInv_ne_zero

end Coherent

end SkewRibbonPeriod.Response
