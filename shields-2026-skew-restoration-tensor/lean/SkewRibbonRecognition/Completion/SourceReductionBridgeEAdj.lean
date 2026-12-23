-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/SourceReductionBridgeEAdj.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/SourceReductionBridgeEAdj.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/SourceReductionBridgeEAdj.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.SourceReductionBridgeRev
import SkewRibbonRecognition.Completion.SourceReductionBridgeESets
import SkewRibbonRecognition.Completion.BorderedAdjugate

/-!
# Keyed adjugate entries against the adjugate of a relabeled matrix

Formalizes the "insertion sign" step of `shields-2026-skew-ribbon-recognition.tex`
(`rt:principal-star`, "The actual source blocks and endpoint records"): the keyed adjugate
`diagramAdj E x y` of the source reads the sorted Jacobi--Trudi matrix of its beta sets, while the
bordered matrix `[[N, Q₀], [P, H]]` lists the same labels in native-plus-port order.  For labelings
`ℓ, ℓ' : ι → ℤ` whose images are the row and column beta sets, the bordered matrix is the sorted
matrix with its rows and columns permuted by the sorted-position equivalences `ρ, γ`
(`ofLabels_eq_submatrix`), and every adjugate entry of it is `ε` times the keyed adjugate, with
the one global sign `ε = sign (γ ρ⁻¹)` (`adjugate_ofLabels_eq_keyedAdj`).  Both endpoint records
carry the same `ε`, which squares to one in their contraction.

Sorry-free.
-/

namespace SkewRibbonRecognition

open Matrix Finset SkewGluing SkewRibbonRecognition.Comparison

/-! ### The adjugate of a matrix with permuted rows and columns -/

section perm

variable {R : Type*} [CommRing R] {ι m : Type*} [Fintype ι] [DecidableEq ι] [Fintype m]
  [DecidableEq m]

/-- The determinant of a matrix with rows and columns relabeled by two different equivalences. -/
theorem det_submatrix_equivs (ρ γ : ι ≃ m) (B : Matrix m m R) :
    (B.submatrix ρ γ).det = ((Equiv.Perm.sign (γ.trans ρ.symm) : ℤˣ) : R) * B.det := by
  have : B.submatrix ρ γ = (B.submatrix ρ ρ).submatrix id (γ.trans ρ.symm) := by
    ext a b; simp
  rw [this, Matrix.det_permute', Matrix.det_submatrix_equiv_self]

/-- **The adjugate of a relabeled matrix** is the relabeled adjugate, times the sign of the
relabeling. -/
theorem adjugate_submatrix_equivs (ρ γ : ι ≃ m) (A : Matrix m m R) (i j : ι) :
    adjugate (A.submatrix ρ γ) i j =
      ((Equiv.Perm.sign (γ.trans ρ.symm) : ℤˣ) : R) * adjugate A (γ i) (ρ j) := by
  rw [adjugate_apply, adjugate_apply]
  have : (A.submatrix ρ γ).updateRow j (Pi.single i 1) =
      (A.updateRow (ρ j) (Pi.single (γ i) 1)).submatrix ρ γ := by
    ext a b
    simp only [updateRow_apply, submatrix_apply, Equiv.apply_eq_iff_eq]
    by_cases ha : a = j
    · subst ha
      simp [Pi.single_apply]
    · simp [ha]
  rw [this, det_submatrix_equivs]

end perm

/-! ### Sorted positions of a labeling -/

section sorted

variable {ι : Type*} [Fintype ι]

/-- The sorted position of the labels of an injective labeling whose image is `X`. -/
noncomputable def sortEquiv (X : Finset ℤ) {k : ℕ} (hX : X.card = k) (ℓ : ι → ℤ)
    (hℓ : Function.Injective ℓ) (himg : Finset.univ.image ℓ = X) : ι ≃ Fin k :=
  (Equiv.ofBijective (fun i => (⟨ℓ i, himg ▸ Finset.mem_image_of_mem ℓ (Finset.mem_univ i)⟩ : X))
    ⟨fun a b h => hℓ (congrArg Subtype.val h), fun ⟨x, hx⟩ => by
      rw [← himg] at hx
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
      exact ⟨i, rfl⟩⟩).trans (X.orderIsoOfFin hX).symm.toEquiv

theorem orderEmb_sortEquiv (X : Finset ℤ) {k : ℕ} (hX : X.card = k) (ℓ : ι → ℤ)
    (hℓ : Function.Injective ℓ) (himg : Finset.univ.image ℓ = X) (a : ι) :
    X.orderEmbOfFin hX (sortEquiv X hX ℓ hℓ himg a) = ℓ a := by
  rw [← Finset.coe_orderIsoOfFin_apply]
  simp [sortEquiv]
  rfl

variable {R : Type*} [CommRing R]

omit [CommRing R] in
/-- The matrix of two labelings is the sorted matrix with rows and columns relabeled. -/
theorem ofLabels_eq_submatrix (h : ℤ → R) (X Y : Finset ℤ) {k : ℕ} (hX : X.card = k)
    (hY : Y.card = k) (ℓ ℓ' : ι → ℤ) (hℓ : Function.Injective ℓ) (hℓ' : Function.Injective ℓ')
    (himg : Finset.univ.image ℓ = X) (himg' : Finset.univ.image ℓ' = Y) :
    (Matrix.of fun a b : ι => h (ℓ a - ℓ' b)) =
      (Matrix.of fun i j : Fin k => h (X.orderEmbOfFin hX i - Y.orderEmbOfFin hY j)).submatrix
        (sortEquiv X hX ℓ hℓ himg) (sortEquiv Y hY ℓ' hℓ' himg') := by
  ext a b
  simp [orderEmb_sortEquiv]

end sorted

/-! ### The keyed adjugate of a profile -/

theorem keyedAdj_xi_zeta {n : ℕ} (P : Profile n) (i j : Fin (n + 1)) :
    keyedAdj P (P.xi i) (P.zeta j) = adjugate (Comparison.jtMatrix P 0) j i := by
  classical
  have hx : ∃ i', P.xi i' = P.xi i := ⟨i, rfl⟩
  have hy : ∃ j', P.zeta j' = P.zeta j := ⟨j, rfl⟩
  unfold keyedAdj
  rw [dif_pos hx, dif_pos hy, P.xi_strictAnti.injective hx.choose_spec,
    P.zeta_strictAnti.injective hy.choose_spec]

theorem card_image_xi {n : ℕ} (P : Profile n) : (Finset.univ.image P.xi).card = n + 1 := by
  rw [Finset.card_image_of_injective _ P.xi_strictAnti.injective]; simp

theorem card_image_zeta {n : ℕ} (P : Profile n) : (Finset.univ.image P.zeta).card = n + 1 := by
  rw [Finset.card_image_of_injective _ P.zeta_strictAnti.injective]; simp

/-- The sign of the permutation carrying the sorted position of a column label to the sorted
position of the row label of the same rank: the one global sign of the relabeling. -/
noncomputable def labelSign {n : ℕ} (P : Profile n) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ℓ ℓ' : ι → ℤ)
    (hℓ : Function.Injective ℓ) (hℓ' : Function.Injective ℓ')
    (himg : Finset.univ.image ℓ = Finset.univ.image P.xi)
    (himg' : Finset.univ.image ℓ' = Finset.univ.image P.zeta) : ℤˣ :=
  Equiv.Perm.sign ((sortEquiv _ (card_image_zeta P) ℓ' hℓ' himg').trans
    (sortEquiv _ (card_image_xi P) ℓ hℓ himg).symm)

/-- **Keyed adjugate against bordered adjugate.**  For labelings `ℓ, ℓ'` of a profile's row and
column beta sets, every adjugate entry of the matrix `(h_{ℓ a - ℓ' b})` is the keyed adjugate times
one global sign. -/
theorem adjugate_ofLabels_eq_keyedAdj {n : ℕ} (P : Profile n) {ι : Type*} [Fintype ι]
    [DecidableEq ι] (ℓ ℓ' : ι → ℤ) (hℓ : Function.Injective ℓ) (hℓ' : Function.Injective ℓ')
    (himg : Finset.univ.image ℓ = Finset.univ.image P.xi)
    (himg' : Finset.univ.image ℓ' = Finset.univ.image P.zeta) (a b : ι) :
    adjugate (Matrix.of fun a b : ι => hh (ℓ a - ℓ' b)) b a =
      (labelSign P ℓ ℓ' hℓ hℓ' himg himg' : Lambda) * keyedAdj P (ℓ a) (ℓ' b) := by
  classical
  have hcξ := card_image_xi P
  have hcζ := card_image_zeta P
  set ρ := sortEquiv _ hcξ ℓ hℓ himg
  set γ := sortEquiv _ hcζ ℓ' hℓ' himg'
  have hM := ofLabels_eq_submatrix hh _ _ hcξ hcζ ℓ ℓ' hℓ hℓ' himg himg'
  rw [hM, adjugate_submatrix_equivs]
  unfold labelSign
  congr 1
  obtain ⟨i, -, hi⟩ := Finset.mem_image.1 (himg ▸ Finset.mem_image_of_mem ℓ (Finset.mem_univ a))
  obtain ⟨j, -, hj⟩ := Finset.mem_image.1 (himg' ▸ Finset.mem_image_of_mem ℓ' (Finset.mem_univ b))
  have hrev : ∀ A : Matrix (Fin (n + 1)) (Fin (n + 1)) Lambda,
      adjugate (A.submatrix Fin.rev Fin.rev) = (adjugate A).submatrix Fin.rev Fin.rev :=
    fun A => adjugate_submatrix_equiv_self (Fin.revPerm : Equiv.Perm (Fin (n + 1))) A
  rw [← hi, ← hj, keyedAdj_xi_zeta, jtMatrix_eq_jtMatDesc P hcξ hcζ, jtMatDesc_eq_submatrix,
    hrev]
  simp only [submatrix_apply]
  have e1 : ρ a = Fin.rev i := by
    apply ((Finset.univ.image P.xi).orderEmbOfFin hcξ).injective
    rw [orderEmb_sortEquiv, orderEmbOfFin_image_strictAnti P.xi_strictAnti hcξ, Fin.rev_rev, hi]
  have e2 : γ b = Fin.rev j := by
    apply ((Finset.univ.image P.zeta).orderEmbOfFin hcζ).injective
    rw [orderEmb_sortEquiv, orderEmbOfFin_image_strictAnti P.zeta_strictAnti hcζ, Fin.rev_rev, hj]
  rw [e1, e2]

end SkewRibbonRecognition
