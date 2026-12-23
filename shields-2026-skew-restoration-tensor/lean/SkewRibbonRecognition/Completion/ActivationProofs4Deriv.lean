-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/ActivationProofs4Deriv.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/ActivationProofs4Deriv.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/ActivationProofs4Deriv.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.ActivationProofs4Border
import SkewRibbonRecognition.Completion.ActivationProofsSchurDerivative

/-!
# The Wronskian of the mark

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:ordinary-activation` (`app:physical`):
`𝒲 = B ∂A - A ∂B` for `A = det [[H, q], [a, h]]` the mark determinant, `B = det H` its contact
minor and `∂ = ∂_{h_w}`.  If `∂` moves exactly the entry `(r*, c*)` of the bordered matrix, then
over a field containing the ring and with `det H` nonzero,
`𝒲 = (det H)² · U(c*) · V(r*)` with `U = (-H⁻¹ q, 1)` and `V = (-a H⁻¹, 1)`: the two extreme
records of the mark block (`wronskian_eq`).

Sorry-free.
-/

namespace SkewRibbonRecognition

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

open Matrix

section Wronskian

variable {R F ι : Type*} [CommRing R] [Field F] [Fintype ι] [DecidableEq ι]

/-- The column record `U = (-H⁻¹ q, 1)` of a bordered mark matrix. -/
noncomputable def markU (H : Matrix ι ι F) (q : ι → F) : ι ⊕ Unit → F :=
  Sum.elim (fun b => -(H⁻¹ *ᵥ q) b) fun _ => 1

/-- The row record `V = (-a H⁻¹, 1)` of a bordered mark matrix. -/
noncomputable def markV (H : Matrix ι ι F) (a : ι → F) : ι ⊕ Unit → F :=
  Sum.elim (fun i => -(a ᵥ* H⁻¹) i) fun _ => 1

/-- **The Wronskian of a mark.** -/
theorem wronskian_eq (φ : R →+* F) (D : Derivation ℤ R R) (MA : Matrix (ι ⊕ Unit) (ι ⊕ Unit) R)
    (rs cs : ι ⊕ Unit) (hD : ∀ x y, D (MA x y) = if x = rs ∧ y = cs then 1 else 0)
    (hH : φ (Matrix.of fun i j => MA (Sum.inl i) (Sum.inl j)).det ≠ 0) :
    φ ((Matrix.of fun i j => MA (Sum.inl i) (Sum.inl j)).det * D MA.det -
        MA.det * D (Matrix.of fun i j => MA (Sum.inl i) (Sum.inl j)).det) =
      φ (Matrix.of fun i j => MA (Sum.inl i) (Sum.inl j)).det ^ 2 *
        markU (φ.mapMatrix (Matrix.of fun i j => MA (Sum.inl i) (Sum.inl j)))
          (fun b => φ (MA (Sum.inl b) (Sum.inr ()))) cs *
        markV (φ.mapMatrix (Matrix.of fun i j => MA (Sum.inl i) (Sum.inl j)))
          (fun i => φ (MA (Sum.inr ()) (Sum.inl i))) rs := by
  set H : Matrix ι ι R := Matrix.of fun i j => MA (Sum.inl i) (Sum.inl j) with hHdef
  set HF : Matrix ι ι F := φ.mapMatrix H with hHF
  set qF : ι → F := fun b => φ (MA (Sum.inl b) (Sum.inr ())) with hq
  set aF : ι → F := fun i => φ (MA (Sum.inr ()) (Sum.inl i)) with ha
  set hF : F := φ (MA (Sum.inr ()) (Sum.inr ())) with hhF
  have hdet : HF.det = φ H.det := (RingHom.map_det φ H).symm
  have hdet' : HF.det ≠ 0 := by rw [hdet]; exact hH
  have hMA : φ.mapMatrix MA = portBordered HF qF aF hF := by
    ext (x | x) (y | y) <;> simp [portBordered, hHF, hHdef, hq, ha, hhF]
  have hAdj : φ.mapMatrix (adjugate MA) = adjugate (portBordered HF qF aF hF) := by
    rw [← hMA, RingHom.map_adjugate]
  have hAdjH : φ.mapMatrix (adjugate H) = adjugate HF := by rw [hHF, RingHom.map_adjugate]
  have hdA : D MA.det = adjugate MA cs rs := by
    rw [derivation_det]
    simp only [hD, ite_and, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.sum_ite_eq,
      Finset.mem_univ, if_true]
  have hdB : D H.det = ∑ i, ∑ k, adjugate H i k * (if Sum.inl k = rs ∧ Sum.inl i = cs then 1 else 0) := by
    rw [derivation_det]
    simp only [hHdef, Matrix.of_apply, hD]
  have hMAdj : ∀ x y, φ (adjugate MA x y) = adjugate (portBordered HF qF aF hF) x y := fun x y => by
    rw [← hAdj]; rfl
  have hHAdj : ∀ x y, φ (adjugate H x y) = adjugate HF x y := fun x y => by
    rw [← hAdjH]; rfl
  have hAMdet : φ MA.det = HF.det * portSigma HF qF aF hF := by
    rw [RingHom.map_det, hMA, det_portBordered _ _ _ _ hdet']
  have E11 : ∀ b a, adjugate (portBordered HF qF aF hF) (Sum.inl b) (Sum.inl a) =
      HF.det * portSigma HF qF aF hF * HF⁻¹ b a + HF.det * ((HF⁻¹ *ᵥ qF) b * (aF ᵥ* HF⁻¹) a) :=
    fun b a => by
      rw [adjugate_portBordered _ _ _ _ hdet']
      simp [fromBlocks_apply₁₁, Matrix.add_apply, Matrix.smul_apply]
  have E12 : ∀ b, adjugate (portBordered HF qF aF hF) (Sum.inl b) (Sum.inr ()) =
      -(HF.det * (HF⁻¹ *ᵥ qF) b) := fun b => by
    rw [adjugate_portBordered _ _ _ _ hdet']; simp [fromBlocks_apply₁₂]
  have E21 : ∀ a, adjugate (portBordered HF qF aF hF) (Sum.inr ()) (Sum.inl a) =
      -(HF.det * (aF ᵥ* HF⁻¹) a) := fun a => by
    rw [adjugate_portBordered _ _ _ _ hdet']; simp [fromBlocks_apply₂₁]
  have E22 : adjugate (portBordered HF qF aF hF) (Sum.inr ()) (Sum.inr ()) = HF.det := by
    rw [adjugate_portBordered _ _ _ _ hdet']; simp [fromBlocks_apply₂₂]
  have hadjH : ∀ b a, adjugate HF b a = HF.det * HF⁻¹ b a := fun b a => by
    have : adjugate HF = HF.det • HF⁻¹ := by
      calc adjugate HF = HF⁻¹ * (HF * adjugate HF) := by
            rw [← Matrix.mul_assoc, nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet'), one_mul]
        _ = _ := by rw [mul_adjugate, Matrix.mul_smul, Matrix.mul_one]
    rw [this]; simp
  rcases cs with b | ⟨⟩ <;> rcases rs with a | ⟨⟩
  · have hB : D H.det = adjugate H b a := by
      rw [hdB]; simp [ite_and, Finset.sum_ite_eq]
    rw [map_sub, map_mul, map_mul, hdA, hB, ← hdet, hAMdet, hMAdj, hHAdj, hadjH, E11]
    simp only [markU, markV, Sum.elim_inl, neg_mul, mul_neg, neg_neg]
    ring
  · have hB : D H.det = 0 := by
      rw [hdB]; simp
    rw [map_sub, map_mul, map_mul, hdA, hB, ← hdet, hAMdet, hMAdj, E12]
    simp only [markU, markV, Sum.elim_inl, Sum.elim_inr, neg_mul, mul_neg, neg_neg, map_zero]
    ring
  · have hB : D H.det = 0 := by
      rw [hdB]; simp
    rw [map_sub, map_mul, map_mul, hdA, hB, ← hdet, hAMdet, hMAdj, E21]
    simp only [markU, markV, Sum.elim_inl, Sum.elim_inr, neg_mul, mul_neg, neg_neg, map_zero]
    ring
  · have hB : D H.det = 0 := by
      rw [hdB]; simp
    rw [map_sub, map_mul, map_mul, hdA, hB, ← hdet, hAMdet, hMAdj, E22]
    simp only [markU, markV, Sum.elim_inr, map_zero]
    ring

/-- The `η`-term: the corner entry of the mark inverse when both coordinates are mark indices. -/
def etaV {ι F : Type*} [Zero F] (Hi : Matrix ι ι F) : ι ⊕ Unit → ι ⊕ Unit → F
  | Sum.inl j, Sum.inl i => Hi j i
  | _, _ => 0

/-- The derivative of the contact minor is `det H` times the corner of `H⁻¹`. -/
theorem D_mark_det (φ : R →+* F) (D : Derivation ℤ R R) (MA : Matrix (ι ⊕ Unit) (ι ⊕ Unit) R)
    (rs cs : ι ⊕ Unit) (hD : ∀ x y, D (MA x y) = if x = rs ∧ y = cs then 1 else 0)
    (hH : φ (Matrix.of fun i j => MA (Sum.inl i) (Sum.inl j)).det ≠ 0) :
    φ (D (Matrix.of fun i j => MA (Sum.inl i) (Sum.inl j)).det) =
      φ (Matrix.of fun i j => MA (Sum.inl i) (Sum.inl j)).det *
        etaV (φ.mapMatrix (Matrix.of fun i j => MA (Sum.inl i) (Sum.inl j)))⁻¹ cs rs := by
  set H : Matrix ι ι R := Matrix.of fun i j => MA (Sum.inl i) (Sum.inl j) with hHdef
  set HF : Matrix ι ι F := φ.mapMatrix H with hHF
  have hdet : HF.det = φ H.det := (RingHom.map_det φ H).symm
  have hdet' : HF.det ≠ 0 := by rw [hdet]; exact hH
  have hAdjH : φ.mapMatrix (adjugate H) = adjugate HF := by rw [hHF, RingHom.map_adjugate]
  have hHAdj : ∀ x y, φ (adjugate H x y) = adjugate HF x y := fun x y => by
    rw [← hAdjH]; rfl
  have hadjH : ∀ b a, adjugate HF b a = HF.det * HF⁻¹ b a := fun b a => by
    have : adjugate HF = HF.det • HF⁻¹ := by
      calc adjugate HF = HF⁻¹ * (HF * adjugate HF) := by
            rw [← Matrix.mul_assoc, nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet'), one_mul]
        _ = _ := by rw [mul_adjugate, Matrix.mul_smul, Matrix.mul_one]
    rw [this]; simp
  have hdB : D H.det = ∑ i, ∑ k, adjugate H i k *
      (if Sum.inl k = rs ∧ Sum.inl i = cs then 1 else 0) := by
    rw [derivation_det]
    simp only [hHdef, Matrix.of_apply, hD]
  rw [← hdet]
  rcases cs with b | ⟨⟩ <;> rcases rs with a | ⟨⟩
  · have hB : D H.det = adjugate H b a := by
      rw [hdB]; simp [ite_and, Finset.sum_ite_eq]
    rw [hB, hHAdj, hadjH]; simp [etaV]
  · have hB : D H.det = 0 := by rw [hdB]; simp
    rw [hB]; simp [etaV]
  · have hB : D H.det = 0 := by rw [hdB]; simp
    rw [hB]; simp [etaV]
  · have hB : D H.det = 0 := by rw [hdB]; simp
    rw [hB]; simp [etaV]

end Wronskian

end SkewRibbonRecognition
