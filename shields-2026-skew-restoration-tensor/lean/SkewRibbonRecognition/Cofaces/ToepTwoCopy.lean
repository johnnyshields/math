-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/ToepTwoCopy.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/ToepTwoCopy.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/ToepTwoCopy.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.ToepRecordValues
import SkewRibbonRecognition.Cofaces.TwoCopyActualNorm

/-!
# The left record solves the three-period system of `Z`

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:ordinary-two-copy`: with
`ℓ b m = [u^m] rowRecordAt b` the coefficients of the left record of the fixed block, the vector
`w (q r + b) = -ℓ b (2 - q)` solves `w D₂ = -c` on the columns of the ordinary two-copy order.

* `toepEll`: the coefficients `ℓ`.
* `toep_system`: the value-indexed Toeplitz system.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewRibbonRecognition.Comparison SkewCofactorIndependence
  SkewCoframeRigidity.Coframe SkewCoframeRigidity.FixedCap Matrix

variable {μ : MarkedInner} {s t : ℤ}

/-- The coefficients `ℓ b m = [u^m]` of the row record of the fixed block at the row `b`. -/
noncomputable def toepEll (μ : MarkedInner) (s : ℤ) {k : ℕ} (B₀ C₀ : Fin k → ℤ) (b : ℤ) (m : ℕ) :
    FractionRing Lambda :=
  PowerSeries.coeff m (rowRecordAt (letterOf Endpoints.fracLetters) μ.period.toNat s B₀ C₀ b)

/-- A kernel-free square block listed by `decList` has no left kernel by value. -/
theorem kerTriv_of_decList (h : ℤ → FractionRing Lambda) {m : ℕ} (S C : Finset ℤ)
    (hS : S.card = m) (hC : C.card = m)
    (hdet : IsUnit (Matrix.of fun (i j : Fin m) => h (decList S m i - decList C m j)).det) :
    KerTriv h S C := by
  classical
  intro y hy
  have hinj : Function.Injective (decList S m) := (decList_strictAnti S hS).injective
  have himg : Finset.univ.image (decList S m) = S := by
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨fun ⟨i, hi⟩ => hi ▸ decList_mem S hS i, fun hx => exists_decList S hS hx⟩
  have hv : (fun i => y (decList S m i)) ᵥ* (Matrix.of fun (i j : Fin m) =>
      h (decList S m i - decList C m j)) = 0 := by
    funext j
    have := hy (decList C m j) (decList_mem C hC j)
    rw [← himg, Finset.sum_image (fun a _ b _ hab => hinj hab)] at this
    simpa [Matrix.vecMul, dotProduct] using this
  have := Matrix.eq_zero_of_vecMul_eq_zero (isUnit_iff_ne_zero.mp hdet) hv
  intro b hb
  obtain ⟨i, rfl⟩ := exists_decList S hS hb
  exact congrFun this i

section Lists

variable (hμ : μ.IsLegal) (hW : μ.W.Nonempty) (hca : μ.case = .a) (hph : μ.IsPhases s t)
include hμ hW hca hph

theorem ordKerTriv_p :
    KerTriv (letterOf Endpoints.fracLetters) (ordBp μ) (ordCp μ t) := by
  obtain ⟨uA, -, -⟩ := ordBlocks_isUnit hμ hW hca hph
  exact kerTriv_of_decList _ _ _ rfl (card_ordCp hμ hW hca hph) uA

theorem ordKerTriv_m :
    KerTriv (letterOf Endpoints.fracLetters) (ordBm μ) (ordCm μ) := by
  obtain ⟨-, uB, -⟩ := ordBlocks_isUnit hμ hW hca hph
  exact kerTriv_of_decList _ _ _ rfl (card_ordCm hμ hW hca hph) uB

theorem ordKerTriv :
    KerTriv (letterOf Endpoints.fracLetters) (ordBp μ ∪ ordBm μ) (ordCp μ t ∪ ordCm μ) := by
  obtain ⟨hs1, hsv, ht0, htv, hv1, hvr, -⟩ := ordWords hμ hW hca hph
  refine kerTriv_union _ ?_ ?_ (ordKerTriv_p hμ hW hca hph) (ordKerTriv_m hμ hW hca hph)
  · rw [Finset.disjoint_left]
    intro x hx hx'
    rw [mem_ordBp] at hx; rw [mem_ordBm] at hx'; omega
  · intro b hb c hc
    rw [mem_ordBp] at hb; rw [mem_ordCm] at hc
    exact letterOf_of_neg _ (by omega)

end Lists

end SkewRibbonRecognition
