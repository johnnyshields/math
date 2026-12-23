-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/KindFMap.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/KindFMap.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/KindFMap.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Comparison.LandingWholeTwist
import SkewRibbonRecognition.Comparison.TwoKindCrossing

/-!
# The response of either kind commutes with a ring map of the letters

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:ordinary-two-copy`: for a ring map
`g : R → S` and letters `hR` with a unit fixed block, the response `kindF κ` of the mapped letters
`g ∘ hR` is the coefficientwise image of the response of `hR`.

* `kindF_map`, `coeffZ_kindF_map`.

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open Polynomial

variable {R S : Type*} [CommRing R] [CommRing S] {k : ℕ}

theorem kindF_map (g : R →+* S) (hR : ℤ → R) (r : ℕ) (s δ : ℤ) (B₀ C₀ : Fin k → ℤ)
    (hBC : ∀ b c, B₀ b - C₀ c < r) (hsC : ∀ c, s - C₀ c < r)
    (hD : IsUnit (fixedBlock hR r B₀ C₀).det) (κ : Bool) (i : ℤ)
    (hi : κ = false → s - (i - δ) < r ∧ ∀ b, B₀ b - (i - δ) < r) :
    kindF κ (fun n => g (hR n)) r s δ B₀ C₀ i = PowerSeries.map g (kindF κ hR r s δ B₀ C₀ i) := by
  have hresp : ∀ d : ℤ, d < (r : ℤ) → respSeries (fun n => g (hR n)) r d =
      PowerSeries.map g (respSeries hR r d) := fun d _ => by
    ext n; simp [respSeries]
  cases κ
  · obtain ⟨h1, h2⟩ := hi rfl
    simp only [kindF, Bool.false_eq_true, ite_false]
    exact ordinaryFG_transport (PowerSeries.map g) hR (fun n => g (hR n)) s δ B₀ C₀ hBC hsC hresp
      hD i h1 h2
  · simp only [kindF, ite_true]
    exact ordinaryFP_transport (PowerSeries.map g) hR (fun n => g (hR n))
      (PowerSeries.map_X g) s δ B₀ C₀ hBC hsC hresp hD i

theorem coeffZ_kindF_map (g : R →+* S) (hR : ℤ → R) (r : ℕ) (s δ : ℤ) (B₀ C₀ : Fin k → ℤ)
    (hBC : ∀ b c, B₀ b - C₀ c < r) (hsC : ∀ c, s - C₀ c < r)
    (hD : IsUnit (fixedBlock hR r B₀ C₀).det) (κ : Bool) (i : ℤ)
    (hi : κ = false → s - (i - δ) < r ∧ ∀ b, B₀ b - (i - δ) < r) (n : ℕ) :
    coeffZ (n : ℤ) (kindF κ (fun m => g (hR m)) r s δ B₀ C₀ i) =
      g (coeffZ (n : ℤ) (kindF κ hR r s δ B₀ C₀ i)) := by
  rw [kindF_map g hR r s δ B₀ C₀ hBC hsC hD κ i hi]
  have hn : ¬ ((n : ℤ) < 0) := by omega
  simp [coeffZ, hn]

end SkewRibbonRecognition.Comparison
