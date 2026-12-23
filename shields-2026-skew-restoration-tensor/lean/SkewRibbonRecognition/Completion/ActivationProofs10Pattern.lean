-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/ActivationProofs10Pattern.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/ActivationProofs10Pattern.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/ActivationProofs10Pattern.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.ActivationProofs10Compound

/-!
# The sorting sign depends only on the order pattern

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:mixed-compound` (`app:physical`), the
sign `(-1)^{k+b}` of the displayed identity.  If `er`, `ec` sort the rows and columns of an index
type `I` into decreasing lists, the sign `permSign (ec.trans er.symm)` is the sign of the permutation
`x ↦ er⁻¹ (ec x)`, which depends only on how the row values and the column values are ordered
(`permSign_pattern`).  An order isomorphism `φ : I ≃ I'` of both value orders carries one sign to
the other.

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.style.longLine false

open Matrix

theorem permSign_conj {I I' : Type*} [Fintype I] [DecidableEq I] [Fintype I'] [DecidableEq I']
    (σ : I ≃ I) (φ : I ≃ I') :
    permSign (φ.symm.trans (σ.trans φ)) = permSign σ := by
  unfold permSign
  rw [← det_submatrix_equiv_self φ.symm ((1 : Matrix I I ℤ).submatrix id σ)]
  congr 1
  ext y z
  simp only [submatrix_apply, id_eq, Matrix.one_apply, Equiv.trans_apply]
  by_cases h : φ.symm y = σ (φ.symm z)
  · have h2 : y = φ (σ (φ.symm z)) := (Equiv.symm_apply_eq φ).mp h
    simp [h, h2]
  · have h2 : ¬ y = φ (σ (φ.symm z)) := fun h2 => h ((Equiv.symm_apply_eq φ).mpr h2)
    simp [h, h2]

/-- The rank of an element in a sorted listing is the number of larger values. -/
theorem rank_eq_card {I : Type*} [Fintype I] [DecidableEq I] {N : ℕ} (ξ : Fin N → ℤ)
    (hξ : StrictAnti ξ) (e : I ≃ Fin N) (v : I → ℤ) (hv : ∀ x, ξ (e x) = v x) (x : I) :
    ((e x : Fin N) : ℕ) = (Finset.univ.filter fun z => v x < v z).card := by
  rw [← Fin.card_Iio (e x)]
  refine (Finset.card_equiv e ?_).symm
  intro z
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iio]
  rw [← hv, ← hv]
  exact hξ.lt_iff_gt

/-- **The sorting sign is determined by the order pattern.** -/
theorem permSign_pattern {I I' : Type*} [Fintype I] [DecidableEq I] [Fintype I'] [DecidableEq I']
    {N N' : ℕ} {ξ ζ : Fin N → ℤ} {ξ' ζ' : Fin N' → ℤ}
    (hξ : StrictAnti ξ) (hζ : StrictAnti ζ) (hξ' : StrictAnti ξ') (hζ' : StrictAnti ζ')
    {er ec : I ≃ Fin N} {er' ec' : I' ≃ Fin N'} {ρ c : I → ℤ} {ρ' c' : I' → ℤ}
    (her : ∀ x, ξ (er x) = ρ x) (hec : ∀ x, ζ (ec x) = c x)
    (her' : ∀ x, ξ' (er' x) = ρ' x) (hec' : ∀ x, ζ' (ec' x) = c' x)
    (φ : I ≃ I') (hρ : ∀ x y, ρ x < ρ y ↔ ρ' (φ x) < ρ' (φ y))
    (hc : ∀ x y, c x < c y ↔ c' (φ x) < c' (φ y)) :
    permSign (ec.trans er.symm) = permSign (ec'.trans er'.symm) := by
  have key : ∀ x, ec'.trans er'.symm (φ x) = φ (ec.trans er.symm x) := by
    intro x
    set y := er.symm (ec x) with hy
    have h1 : er y = ec x := by rw [hy]; simp
    have r1 := rank_eq_card ξ hξ er ρ her y
    have r2 := rank_eq_card ζ hζ ec c hec x
    have r3 := rank_eq_card ξ' hξ' er' ρ' her' (φ y)
    have r4 := rank_eq_card ζ' hζ' ec' c' hec' (φ x)
    have cardρ : (Finset.univ.filter fun z => ρ' (φ y) < ρ' z).card =
        (Finset.univ.filter fun z => ρ y < ρ z).card := by
      refine (Finset.card_equiv φ.symm ?_)
      intro z
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [hρ y (φ.symm z)]; simp
    have cardc : (Finset.univ.filter fun z => c' (φ x) < c' z).card =
        (Finset.univ.filter fun z => c x < c z).card := by
      refine (Finset.card_equiv φ.symm ?_)
      intro z
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [hc x (φ.symm z)]; simp
    have : er' (φ y) = ec' (φ x) := by
      apply Fin.ext
      rw [r3, r4, cardρ, cardc, ← r1, ← r2, h1]
    show er'.symm (ec' (φ x)) = φ (er.symm (ec x))
    exact (Equiv.symm_apply_eq er').mpr this.symm
  have : ec'.trans er'.symm = φ.symm.trans ((ec.trans er.symm).trans φ) := by
    ext z
    obtain ⟨x, rfl⟩ := φ.surjective z
    have := key x
    simp only [Equiv.trans_apply] at this ⊢
    rw [this]; simp
  rw [this, permSign_conj]

end SkewRibbonRecognition.Comparison
