-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/ToepBorderLeft.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/ToepBorderLeft.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/ToepBorderLeft.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.ToepCoframe

/-!
# The left null vector of the two-copy matrix at the first-period rows

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:ordinary-two-copy`: for any matrix `Dm`
with the entries `H_{ρ x - κ y}` and invertible determinant, `borderLeft Dm (valc …)` at a row
`x` of the three periods is the Toeplitz vector `W (ρ x)`, and at a first-period private row of
value `b` it is `-ℓ b 2`.

* `toep_borderLeft_inl`: `borderLeft Dm cc (inl x) = toeplitzW ℓ r (ρ x)`.
* `toep_borderLeft_private`: the value `-ℓ b 2` at `ρ x = b ∈ B₋`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewRibbonRecognition.Comparison SkewCofactorIndependence
  SkewCoframeRigidity.Coframe SkewCoframeRigidity.FixedCap Matrix

variable {μ : MarkedInner} {s t : ℤ}

section Main

variable (hμ : μ.IsLegal) (hW : μ.W.Nonempty) (hca : μ.case = .a) (hph : μ.IsPhases s t)
include hμ hW hca hph

theorem toep_borderLeft_inl_gen (ℓ : ℤ → ℕ → FractionRing Lambda)
    (hsys : ∀ y ∈ toeplitzCols μ.period (ordCp μ t ∪ ordCm μ) (ordCp μ t),
      ∑ x ∈ toeplitzRows μ.period (ordBp μ) (ordBp μ ∪ ordBm μ),
        toeplitzW ℓ μ.period x * letterOf Endpoints.fracLetters (x - y) =
          -letterOf Endpoints.fracLetters (2 * μ.period + s - y))
    (Dm : Matrix (((Fin (ordBp μ).card ⊕ Fin (ordBm μ).card) ⊕ (Fin (ordBp μ).card ⊕
      Fin (ordBm μ).card)) ⊕ Fin (ordBp μ).card) (((Fin (ordBp μ).card ⊕ Fin (ordBm μ).card) ⊕
      (Fin (ordBp μ).card ⊕ Fin (ordBm μ).card)) ⊕ Fin (ordBp μ).card) (FractionRing Lambda))
    (hunit : IsUnit Dm.det)
    (hentry : ∀ x y, Dm x y = letterOf Endpoints.fracLetters
      (tcRow μ s (Sum.inl x) - tcCol μ t (Sum.inl y)))
    (x : (((Fin (ordBp μ).card ⊕ Fin (ordBm μ).card) ⊕ (Fin (ordBp μ).card ⊕
      Fin (ordBm μ).card)) ⊕ Fin (ordBp μ).card)) :
    borderLeft Dm (valc Endpoints.fracLetters (tcRow μ s) (tcCol μ t)) (Sum.inl x) =
      toeplitzW (ℓ) μ.period (tcRow μ s (Sum.inl x)) := by
  classical
  have hinj : Function.Injective fun x => tcRow μ s (Sum.inl x) := fun a b hab =>
    Sum.inl_injective (tcRow_injective hμ hW hca hph hab)
  refine borderLeft_inl_eq hunit _ (fun x => toeplitzW (ℓ) μ.period
    (tcRow μ s (Sum.inl x))) ?_ x
  funext y
  have hsys := hsys _ (tcCol_mem hμ hW hca hph y)
  simp only [Matrix.vecMul, dotProduct, hentry, Pi.neg_apply, valc]
  rw [← tcRow_image hμ hW hca hph, Finset.sum_image (fun a _ b _ hab => hinj hab)] at hsys
  rw [hsys]
  rfl

/-- At a first-period private row of value `b`, `borderLeft = -ℓ b 2`. -/
theorem toep_borderLeft_private_gen (ℓ : ℤ → ℕ → FractionRing Lambda)
    (hsys : ∀ y ∈ toeplitzCols μ.period (ordCp μ t ∪ ordCm μ) (ordCp μ t),
      ∑ x ∈ toeplitzRows μ.period (ordBp μ) (ordBp μ ∪ ordBm μ),
        toeplitzW ℓ μ.period x * letterOf Endpoints.fracLetters (x - y) =
          -letterOf Endpoints.fracLetters (2 * μ.period + s - y))
    (Dm : Matrix (((Fin (ordBp μ).card ⊕ Fin (ordBm μ).card) ⊕ (Fin (ordBp μ).card ⊕
      Fin (ordBm μ).card)) ⊕ Fin (ordBp μ).card) (((Fin (ordBp μ).card ⊕ Fin (ordBm μ).card) ⊕
      (Fin (ordBp μ).card ⊕ Fin (ordBm μ).card)) ⊕ Fin (ordBp μ).card) (FractionRing Lambda))
    (hunit : IsUnit Dm.det)
    (hentry : ∀ x y, Dm x y = letterOf Endpoints.fracLetters
      (tcRow μ s (Sum.inl x) - tcCol μ t (Sum.inl y)))
    {b : ℤ} (hb : b ∈ ordBm μ)
    (x : (((Fin (ordBp μ).card ⊕ Fin (ordBm μ).card) ⊕ (Fin (ordBp μ).card ⊕
      Fin (ordBm μ).card)) ⊕ Fin (ordBp μ).card)) (hx : tcRow μ s (Sum.inl x) = b) :
    borderLeft Dm (valc Endpoints.fracLetters (tcRow μ s) (tcCol μ t)) (Sum.inl x) =
      -ℓ b 2 := by
  obtain ⟨-, -, -, -, -, hvr, -⟩ := ordWords hμ hW hca hph
  have hb' := (mem_ordBm.mp hb).1
  rw [toep_borderLeft_inl_gen hμ hW hca hph ℓ hsys Dm hunit hentry x, hx]
  unfold toeplitzW
  rw [if_pos (by omega)]

theorem toep_borderLeft_inl {k : ℕ} (B₀ C₀ : Fin k → ℤ) (hB : Function.Injective B₀)
    (hBr : Finset.univ.image B₀ = ordBp μ ∪ ordBm μ)
    (hCr : Finset.univ.image C₀ = ordCp μ t ∪ ordCm μ)
    (Dm : Matrix (((Fin (ordBp μ).card ⊕ Fin (ordBm μ).card) ⊕ (Fin (ordBp μ).card ⊕
      Fin (ordBm μ).card)) ⊕ Fin (ordBp μ).card) (((Fin (ordBp μ).card ⊕ Fin (ordBm μ).card) ⊕
      (Fin (ordBp μ).card ⊕ Fin (ordBm μ).card)) ⊕ Fin (ordBp μ).card) (FractionRing Lambda))
    (hunit : IsUnit Dm.det)
    (hentry : ∀ x y, Dm x y = letterOf Endpoints.fracLetters
      (tcRow μ s (Sum.inl x) - tcCol μ t (Sum.inl y)))
    (x : (((Fin (ordBp μ).card ⊕ Fin (ordBm μ).card) ⊕ (Fin (ordBp μ).card ⊕
      Fin (ordBm μ).card)) ⊕ Fin (ordBp μ).card)) :
    borderLeft Dm (valc Endpoints.fracLetters (tcRow μ s) (tcCol μ t)) (Sum.inl x) =
      toeplitzW (toepEll μ s B₀ C₀) μ.period (tcRow μ s (Sum.inl x)) :=
  toep_borderLeft_inl_gen hμ hW hca hph (toepEll μ s B₀ C₀) (toep_system hμ hW hca hph B₀ C₀ hB hBr hCr) Dm hunit hentry x

/-- At a first-period private row of value `b`, `borderLeft = -ℓ b 2`. -/
theorem toep_borderLeft_private {k : ℕ} (B₀ C₀ : Fin k → ℤ) (hB : Function.Injective B₀)
    (hBr : Finset.univ.image B₀ = ordBp μ ∪ ordBm μ)
    (hCr : Finset.univ.image C₀ = ordCp μ t ∪ ordCm μ)
    (Dm : Matrix (((Fin (ordBp μ).card ⊕ Fin (ordBm μ).card) ⊕ (Fin (ordBp μ).card ⊕
      Fin (ordBm μ).card)) ⊕ Fin (ordBp μ).card) (((Fin (ordBp μ).card ⊕ Fin (ordBm μ).card) ⊕
      (Fin (ordBp μ).card ⊕ Fin (ordBm μ).card)) ⊕ Fin (ordBp μ).card) (FractionRing Lambda))
    (hunit : IsUnit Dm.det)
    (hentry : ∀ x y, Dm x y = letterOf Endpoints.fracLetters
      (tcRow μ s (Sum.inl x) - tcCol μ t (Sum.inl y)))
    {b : ℤ} (hb : b ∈ ordBm μ)
    (x : (((Fin (ordBp μ).card ⊕ Fin (ordBm μ).card) ⊕ (Fin (ordBp μ).card ⊕
      Fin (ordBm μ).card)) ⊕ Fin (ordBp μ).card)) (hx : tcRow μ s (Sum.inl x) = b) :
    borderLeft Dm (valc Endpoints.fracLetters (tcRow μ s) (tcCol μ t)) (Sum.inl x) =
      -toepEll μ s B₀ C₀ b 2 :=
  toep_borderLeft_private_gen hμ hW hca hph (toepEll μ s B₀ C₀) (toep_system hμ hW hca hph B₀ C₀ hB hBr hCr) Dm hunit hentry hb x hx

end Main

end SkewRibbonRecognition
