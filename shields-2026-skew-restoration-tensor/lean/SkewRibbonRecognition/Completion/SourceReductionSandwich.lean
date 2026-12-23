-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/SourceReductionSandwich.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/SourceReductionSandwich.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/SourceReductionSandwich.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.SourceReductionBridgeEAdj

/-!
# The global scalar as a sandwich of a relabeled matrix

`shields-2026-skew-ribbon-recognition.tex` (proof of `rt:principal-star`, "The whole negative
mask"): the global scalar `𝒢_Q = (adj A · K_Q · adj A)(ζ = 0, ξ = S)` of a profile is read on any
relabeling of its Jacobi--Trudi matrix.  For labelings `ℓ, ℓ'` of the row and column beta sets,
the matrix `M = (h_{ℓ a - ℓ' b})` and its raised matrix `K = (h_{Q + ℓ a - ℓ' b})` give
`𝒢_Q = (adj M · K · adj M)(b, a)` at the column `b` of the least column beta value and the row
`a` of the greatest row beta value (`globalScalar_eq_sandwich`).  There is no sign: the two
relabeling signs of the two adjugates cancel (`sandwich_submatrix`).

Sorry-free.
-/

namespace SkewRibbonRecognition

open Matrix Finset SkewGluing SkewRibbonRecognition.Comparison

section sandwich

variable {R : Type*} [CommRing R] {ι m : Type*} [Fintype ι] [DecidableEq ι] [Fintype m]
  [DecidableEq m]

/-- **The sandwich of a relabeled matrix.** -/
theorem sandwich_submatrix (ρ γ : ι ≃ m) (A K : Matrix m m R) (i j : ι) :
    (adjugate (A.submatrix ρ γ) * K.submatrix ρ γ * adjugate (A.submatrix ρ γ)) i j =
      (adjugate A * K * adjugate A) (γ i) (ρ j) := by
  set sg : R := ((Equiv.Perm.sign (γ.trans ρ.symm) : ℤˣ) : R) with hsgdef
  have hsg : sg * sg = 1 := by
    rw [hsgdef, ← Int.cast_mul, ← Units.val_mul]
    simp
  have rhs : (adjugate A * K * adjugate A) (γ i) (ρ j) =
      ∑ e : ι, (∑ d : ι, adjugate A (γ i) (ρ d) * K (ρ d) (γ e)) * adjugate A (γ e) (ρ j) := by
    simp only [Matrix.mul_apply]
    rw [← Equiv.sum_comp γ (fun q => (∑ p, adjugate A (γ i) p * K p q) * adjugate A q (ρ j))]
    refine Finset.sum_congr rfl fun e _ => ?_
    congr 1
    exact (Equiv.sum_comp ρ (fun p => adjugate A (γ i) p * K p (γ e))).symm
  rw [rhs]
  simp only [Matrix.mul_apply, adjugate_submatrix_equivs, submatrix_apply]
  refine Finset.sum_congr rfl fun e _ => ?_
  have hsum : (∑ d : ι, sg * adjugate A (γ i) (ρ d) * K (ρ d) (γ e)) =
      sg * ∑ d : ι, adjugate A (γ i) (ρ d) * K (ρ d) (γ e) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun d _ => by ring
  rw [hsum]
  calc sg * (∑ d : ι, adjugate A (γ i) (ρ d) * K (ρ d) (γ e)) * (sg * adjugate A (γ e) (ρ j))
      = (sg * sg) * ((∑ d : ι, adjugate A (γ i) (ρ d) * K (ρ d) (γ e)) *
          adjugate A (γ e) (ρ j)) := by ring
    _ = _ := by rw [hsg, one_mul]

end sandwich

section profile

variable {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A labeling that is injective with image the beta set is the beta function composed with an
equivalence. -/
theorem exists_equiv_of_labels (xi : Fin (n + 1) → ℤ) (hxi : Function.Injective xi) (ℓ : ι → ℤ)
    (hℓ : Function.Injective ℓ) (himg : Finset.univ.image ℓ = Finset.univ.image xi) :
    ∃ ρ : ι ≃ Fin (n + 1), ∀ a, xi (ρ a) = ℓ a := by
  classical
  have hex : ∀ a, ∃ i, xi i = ℓ a := fun a => by
    have : ℓ a ∈ Finset.univ.image xi := himg ▸ Finset.mem_image_of_mem ℓ (Finset.mem_univ a)
    obtain ⟨i, -, hi⟩ := Finset.mem_image.1 this
    exact ⟨i, hi⟩
  choose f hf using hex
  refine ⟨Equiv.ofBijective f ⟨fun a b h => hℓ (by rw [← hf a, ← hf b, h]), fun i => ?_⟩, hf⟩
  have : xi i ∈ Finset.univ.image ℓ := himg ▸ Finset.mem_image_of_mem xi (Finset.mem_univ i)
  obtain ⟨a, -, ha⟩ := Finset.mem_image.1 this
  exact ⟨a, hxi (by rw [hf a, ha])⟩

/-- **The global scalar as a sandwich of the matrix of two labelings.** -/
theorem globalScalar_eq_sandwich (P : Profile n) (ℓ ℓ' : ι → ℤ) (hℓ : Function.Injective ℓ)
    (hℓ' : Function.Injective ℓ') (himg : Finset.univ.image ℓ = Finset.univ.image P.xi)
    (himg' : Finset.univ.image ℓ' = Finset.univ.image P.zeta) (Q : ℤ) (a b : ι)
    (ha : ℓ a = P.xi 0) (hb : ℓ' b = P.zeta (Fin.last n)) :
    globalScalar P Q =
      (adjugate (Matrix.of fun a b : ι => hh (ℓ a - ℓ' b)) *
        (Matrix.of fun a b : ι => hh (Q + ℓ a - ℓ' b)) *
        adjugate (Matrix.of fun a b : ι => hh (ℓ a - ℓ' b))) b a := by
  obtain ⟨ρ, hρ⟩ := exists_equiv_of_labels P.xi P.xi_strictAnti.injective ℓ hℓ himg
  obtain ⟨γ, hγ⟩ := exists_equiv_of_labels P.zeta P.zeta_strictAnti.injective ℓ' hℓ' himg'
  have e1 : (Matrix.of fun a b : ι => hh (ℓ a - ℓ' b)) = (Comparison.jtMatrix P 0).submatrix ρ γ := by
    refine Matrix.ext fun a b => ?_; simp [Comparison.jtMatrix, hρ, hγ]
  have e2 : (Matrix.of fun a b : ι => hh (Q + ℓ a - ℓ' b)) = (Comparison.jtMatrix P Q).submatrix ρ γ := by
    refine Matrix.ext fun a b => ?_; simp [Comparison.jtMatrix, hρ, hγ]
  rw [e1, e2, sandwich_submatrix]
  have h1 : γ b = Fin.last n := P.zeta_strictAnti.injective (by rw [hγ, hb])
  have h2 : ρ a = 0 := P.xi_strictAnti.injective (by rw [hρ, ha])
  rw [h1, h2]
  rfl

end profile

end SkewRibbonRecognition
