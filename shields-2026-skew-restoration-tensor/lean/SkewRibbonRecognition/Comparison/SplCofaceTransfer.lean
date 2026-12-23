-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Comparison/SplCofaceTransfer.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Comparison/SplCofaceTransfer.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Comparison/SplCofaceTransfer.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.ChartTransferOrd
import SkewRibbonRecognition.Cofaces.RowRecordGen

/-!
# A ratio of coframe coordinates transfers along a pair of ring maps

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:endpoint-splice`, the passage from the
chart to the actual letters.  The chart letters are `f ∘ hR` and the actual letters are `φ ∘ hR`
for ring maps `f : R → K`, `φ : R → K'` out of a common ring `R` (`ordinary_chart_specialization`
supplies `R = Localization.Away u`).  A coframe coordinate is
`cofaceGK (f ∘ hR) Q j = -f(N_j) / f(D)` with `N_j`, `D` polynomials over `R` (`cofaceGK_eq_adj`),
so a relation `cofaceGK Q i = f γ · cofaceGK Q j` over `K` with `f` injective clears to
`N_i = γ N_j` in `R` and pushes forward through `φ` (`cofaceGK_ratio_transfer`), with no division
in `R`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewRibbonRecognition.Comparison Matrix

variable {R K K' : Type*} [CommRing R] [Field K] [Field K']

/-- A coframe coordinate over the letters `f ∘ hR` is the adjugate expression over `R`. -/
theorem cofaceGK_eq_adj (f : R →+* K) (hR : ℤ → R) {n : ℕ} (Q : Profile n) (j : Fin n) :
    cofaceGK (fun m => f (hR m)) Q j
      = -((f (jtR hR (properRows Q) (properCols Q)).det)⁻¹ *
          f ((adjugate (jtR hR (properRows Q) (properCols Q)) *ᵥ
            fun i => hR (properRows Q i)) j)) := by
  have e : jtK (fun m => f (hR m)) (properRows Q) (properCols Q)
      = (jtR hR (properRows Q) (properCols Q)).map f := by
    ext a b; simp [jtK, jtR]
  unfold cofaceGK
  rw [e, inv_mulVec_map f (jtR hR (properRows Q) (properCols Q)) (fun i => hR (properRows Q i)) j,
    det_map_eq]

theorem ratio_transfer_aux (f : R →+* K) (hf : Function.Injective f) (φ : R →+* K')
    (a b d γ : R) (hDf : f d ≠ 0) (hDφ : φ d ≠ 0)
    (h : -((f d)⁻¹ * f a) = f γ * -((f d)⁻¹ * f b)) :
    -((φ d)⁻¹ * φ a) = φ γ * -((φ d)⁻¹ * φ b) := by
  have h1 : f a = f γ * f b := by
    field_simp at h
    linear_combination -h
  have h2 : a = γ * b := hf (by rw [h1, map_mul])
  rw [h2, map_mul]
  ring

/-- **A ratio of coframe coordinates transfers from `f ∘ hR` to `φ ∘ hR`.** -/
theorem cofaceGK_ratio_transfer (f : R →+* K) (hf : Function.Injective f) (φ : R →+* K')
    (hR : ℤ → R) {n : ℕ} (Q : Profile n)
    (hDf : f (jtR hR (properRows Q) (properCols Q)).det ≠ 0)
    (hDφ : φ (jtR hR (properRows Q) (properCols Q)).det ≠ 0) (i j : Fin n) (γ : R)
    (h : cofaceGK (fun m => f (hR m)) Q i = f γ * cofaceGK (fun m => f (hR m)) Q j) :
    cofaceGK (fun m => φ (hR m)) Q i = φ γ * cofaceGK (fun m => φ (hR m)) Q j := by
  rw [cofaceGK_eq_adj f hR Q i, cofaceGK_eq_adj f hR Q j] at h
  rw [cofaceGK_eq_adj φ hR Q i, cofaceGK_eq_adj φ hR Q j]
  exact ratio_transfer_aux f hf φ _ _ _ γ hDf hDφ h

/-- **A coframe coordinate equal to an image of `γ` transfers.** -/
theorem cofaceGK_const_transfer (f : R →+* K) (hf : Function.Injective f) (φ : R →+* K')
    (hR : ℤ → R) {n : ℕ} (Q : Profile n)
    (hDf : f (jtR hR (properRows Q) (properCols Q)).det ≠ 0)
    (hDφ : φ (jtR hR (properRows Q) (properCols Q)).det ≠ 0) (i : Fin n) (γ : R)
    (h : cofaceGK (fun m => f (hR m)) Q i = f γ) :
    cofaceGK (fun m => φ (hR m)) Q i = φ γ := by
  rw [cofaceGK_eq_adj f hR Q i] at h
  rw [cofaceGK_eq_adj φ hR Q i]
  set D := (jtR hR (properRows Q) (properCols Q)).det
  set N := (adjugate (jtR hR (properRows Q) (properCols Q)) *ᵥ fun i => hR (properRows Q i)) i
  have h1 : f N = -(f γ * f D) := by
    field_simp at h
    linear_combination -h
  have h2 : N = -(γ * D) := hf (by rw [h1, map_neg, map_mul])
  rw [h2, map_neg, map_mul]
  field_simp

end SkewRibbonRecognition
