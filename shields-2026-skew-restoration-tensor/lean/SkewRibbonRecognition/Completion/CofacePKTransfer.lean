-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/CofacePKTransfer.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/CofacePKTransfer.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/CofacePKTransfer.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.CofacePK
import SkewRibbonRecognition.Cofaces.LetterTransfer

/-!
# Specializing a numerator coefficient

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:transpose`.  The scalar
`h_a - r T⁻¹ b` is the Schur complement of the bordered matrix `[[T, b], [r, h_a]]`, so
`det [[T, b], [r, h_a]] = det T * (h_a - r T⁻¹ b)` (`det_bordered`).  Letters that specialize along an
injective ring map `f` and a map `φ` into a field keep the coefficient nonzero
(`cofacePKl_ne_zero_of_spec`).

Sorry-free.
-/

namespace SkewRibbonRecognition

open Matrix SkewGluing SkewRibbonRecognition.Comparison

/-- The scalar `h_a - ∑_j h_{a - ζ_j} (T⁻¹ b)_j` on explicit row and column lists. -/
noncomputable def cofacePKl {K : Type*} [Field K] (hk : ℤ → K) {k : ℕ} (ξ ζ : Fin k → ℤ) (a : ℤ) :
    K :=
  hk a - ∑ j, hk (a - ζ j) * ((jtK hk ξ ζ)⁻¹ *ᵥ fun i => hk (ξ i)) j

theorem cofacePK_eq_cofacePKl {K : Type*} [Field K] (hk : ℤ → K) {n : ℕ} (P : Profile n) (a : ℤ) :
    cofacePK hk P a = cofacePKl hk (properRows P) (properCols P) a := rfl

/-- The bordered matrix `[[T, b], [r, h_a]]` over a commutative ring of letters. -/
def borderedR {R : Type*} (hR : ℤ → R) {k : ℕ} (ξ ζ : Fin k → ℤ) (a : ℤ) :
    Matrix (Fin k ⊕ Unit) (Fin k ⊕ Unit) R :=
  Matrix.fromBlocks (jtR hR ξ ζ) (Matrix.of fun i _ => hR (ξ i))
    (Matrix.of fun _ j => hR (a - ζ j)) (Matrix.of fun _ _ => hR a)

theorem det_bordered {K : Type*} [Field K] (hk : ℤ → K) {k : ℕ} (ξ ζ : Fin k → ℤ) (a : ℤ)
    (hT : (jtK hk ξ ζ).det ≠ 0) :
    (borderedR hk ξ ζ a).det = (jtK hk ξ ζ).det * cofacePKl hk ξ ζ a := by
  have hu : Invertible (jtR hk ξ ζ) := by
    have : IsUnit (jtR hk ξ ζ).det := isUnit_iff_ne_zero.mpr hT
    exact (Matrix.isUnit_iff_isUnit_det _).mpr this |>.nonempty_invertible.some
  unfold borderedR
  rw [Matrix.det_fromBlocks₁₁]
  congr 1
  have e : jtR hk ξ ζ = jtK hk ξ ζ := rfl
  rw [Matrix.det_unique]
  simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.of_apply, invOf_eq_nonsing_inv,
    Finset.univ_unique, Finset.sum_const, Finset.card_singleton, one_smul, cofacePKl,
    Matrix.mulVec, dotProduct, Fintype.sum_unique, Unique.default_eq]
  congr 1
  simp only [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [e]; ring


/-- **The numerator coefficient survives specialization.**  Letters `f ∘ hR` over `K` and `hE` over a
field `E` agree with `hR` through an injective `f : R → K` and a map `φ : R → E` on the letters
below `M`.  If `det T ≠ 0` and the coefficient is nonzero over `E`, then it is nonzero over `K`. -/
theorem cofacePKl_ne_zero_of_spec {R : Type*} [CommRing R] {K E : Type*} [Field K] [Field E]
    (f : R →+* K) (hf : Function.Injective f) (φ : R →+* E) (hR : ℤ → R) (hE : ℤ → E) (M : ℤ)
    (hφ : ∀ n : ℤ, n < M → φ (hR n) = hE n) {k : ℕ} (ξ ζ : Fin k → ℤ) (a : ℤ)
    (hb : ∀ i j, ξ i - ζ j < M) (hb1 : ∀ i, ξ i < M) (hb2 : ∀ j, a - ζ j < M) (ha : a < M)
    (hT : (jtK hE ξ ζ).det ≠ 0) (h : cofacePKl hE ξ ζ a ≠ 0) :
    cofacePKl (fun n => f (hR n)) ξ ζ a ≠ 0 := by
  have eT : (jtR hR ξ ζ).map φ = jtK hE ξ ζ := by
    ext i j; simp only [jtR, Matrix.map_apply, Matrix.of_apply, jtK]; exact hφ _ (hb i j)
  have h1 : ∀ i, φ (hR (ξ i)) = hE (ξ i) := fun i => hφ _ (hb1 i)
  have h2 : ∀ j, φ (hR (a - ζ j)) = hE (a - ζ j) := fun j => hφ _ (hb2 j)
  have h3 : ∀ i j, φ (hR (ξ i - ζ j)) = hE (ξ i - ζ j) := fun i j => hφ _ (hb i j)
  have h4 : φ (hR a) = hE a := hφ _ ha
  have eB : (borderedR hR ξ ζ a).map φ = borderedR hE ξ ζ a := by
    ext i j
    rcases i with i | i <;> rcases j with j | j <;>
      simp [borderedR, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
        Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, jtR, h1, h2, h3, h4]
  have hdE := det_bordered hE ξ ζ a hT
  have hBE : (borderedR hE ξ ζ a).det ≠ 0 := by rw [hdE]; exact mul_ne_zero hT h
  have hBR : (borderedR hR ξ ζ a).det ≠ 0 := by
    intro h0; apply hBE; rw [← eB]; have := RingHom.map_det φ (borderedR hR ξ ζ a); simp only [RingHom.mapMatrix_apply] at this; rw [← this, h0, map_zero]
  have hTR : (jtR hR ξ ζ).det ≠ 0 := by
    intro h0; apply hT; rw [← eT]; have := RingHom.map_det φ (jtR hR ξ ζ); simp only [RingHom.mapMatrix_apply] at this; rw [← this, h0, map_zero]
  have eTK : jtK (fun n => f (hR n)) ξ ζ = (jtR hR ξ ζ).map f := by
    ext i j; simp [jtK, jtR]
  have eBK : borderedR (fun n => f (hR n)) ξ ζ a = (borderedR hR ξ ζ a).map f := by
    ext i j
    rcases i with i | i <;> rcases j with j | j <;>
      simp [borderedR, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
        Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, jtR]
  have hTK : (jtK (fun n => f (hR n)) ξ ζ).det ≠ 0 := by
    rw [eTK]; have := RingHom.map_det f (jtR hR ξ ζ); simp only [RingHom.mapMatrix_apply] at this; rw [← this]; exact fun h0 => hTR (hf (by rw [h0, map_zero]))
  have hBK : (borderedR (fun n => f (hR n)) ξ ζ a).det ≠ 0 := by
    rw [eBK]; have := RingHom.map_det f (borderedR hR ξ ζ a); simp only [RingHom.mapMatrix_apply] at this; rw [← this]; exact fun h0 => hBR (hf (by rw [h0, map_zero]))
  rw [det_bordered _ ξ ζ a hTK] at hBK
  exact right_ne_zero_of_mul hBK

end SkewRibbonRecognition
