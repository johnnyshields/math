/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonThickening.BoundaryResponse
import SkewRibbonThickening.CutSupport
import SkewRibbonThickening.Specialization

/-!
# Finite realizations of the boundary coefficient alphabet

The cut selector of `lem:cut-support` needs only finitely many coefficients.
Prescribing those coefficients in an independent alphabet suffices; the
specialization used on the original whole need not be injective.
-/

namespace SkewRibbonThickening.BoundaryResponse

open BoundaryBoard CutSupport SkewGluing Matrix
open scoped Matrix

abbrev BaseField := SkewCoframeRigidity.RowCap.K

/-- Base repeated matrix, cap row, and negative forcing column are preserved
in a physical extension agreeing through the base period. -/
theorem base_blocks {F : Type*} [Field F] {r : ℕ} {B : Period (r + 1)} (hb : B.Valid)
    {h g : ℤ → F} (he : AgreeThrough B.d h g) :
    G B g 0 = G B h 0 ∧ C B g 0 = C B h 0 ∧ A B g (-1) = A B h (-1) := by
  have h' : AgreeThrough (1 * (B.d : ℤ)) h g := by simpa only [one_mul] using he
  exact ⟨G_eq_of_period hb h' (by norm_num : (0 : ℤ) < 1),
    C_eq_of_period hb h' (by norm_num : (0 : ℤ) ≤ 1),
    A_eq_of_period hb h' (by norm_num : (-1 : ℤ) < 1)⟩

/-- Transport a determinant and its inverse to a field extension. -/
theorem map_base_inverse {F : Type*} [Field F] (f : BaseField →+* F)
    {r : ℕ} {B : Period (r + 1)} (hb : B.Valid) :
    (G B (f ∘ completeFrac) 0).det ≠ 0 ∧
      (G B (f ∘ completeFrac) 0)⁻¹ = ((G B completeFrac 0)⁻¹).map f := by
  have hG : G B (f ∘ completeFrac) 0 = f.mapMatrix (G B completeFrac 0) := rfl
  have hd := G_zero_det_ne_zero hb
  refine ⟨?_, ?_⟩
  · rw [hG, ← f.map_det]
    exact (map_ne_zero_iff f f.injective).2 hd
  · apply Matrix.inv_eq_right_inv
    rw [hG]
    change f.mapMatrix (G B completeFrac 0) * f.mapMatrix (G B completeFrac 0)⁻¹ = 1
    rw [← map_mul, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hd), map_one]

/-- All native streams commute with injective scalar extension. -/
theorem map_native_stream {F : Type*} [Field F] (f : BaseField →+* F)
    {r : ℕ} {B : Period (r + 1)} (hb : B.Valid) (b c : Bool) (j : ℤ) :
    stream B (f ∘ completeFrac) b c j = f (stream B completeFrac b c j) := by
  let D := (G B completeFrac 0)⁻¹
  have h₁ := map_streamFrom B f completeFrac D (map_base_inverse f hb).2.symm b c j
  have h₂ := map_streamFrom B (RingHom.id BaseField) completeFrac D rfl b c j
  change streamFrom B completeFrac D b c j = stream B completeFrac b c j at h₂
  rw [← h₁, h₂]

/-- Moving only letters strictly above the physical period does not change the
fixed negative coefficient, or the degree-zero coefficient on a split board. -/
theorem split_base_of_agree {F : Type*} [Field F] {r : ℕ} {B : Period (r + 1)} (hb : B.Valid)
    {h g : ℤ → F} (he : AgreeThrough B.d h g) (left right : Fin (r + 1))
    (hg : B.cut left + B.a < B.cut right)
    (hL : ∀ i, left < i → (C B h 0 ᵥ* (G B h 0)⁻¹) i = 0)
    (hR : ∀ j, j < right → ((G B h 0)⁻¹ *ᵥ A B h (-1)) j = 0) :
    stream B g true true 0 = stream B h true true 0 := by
  obtain ⟨hG, hC, hA⟩ := base_blocks hb he
  have h' : AgreeThrough (1 * (B.d : ℤ)) h g := by simpa only [one_mul] using he
  have hC₁ := C_eq_of_period hb h' (le_refl (1 : ℤ))
  have hA₀ := A_eq_of_period hb h' (by norm_num : (0 : ℤ) < 1)
  have hp : (B.a : ℤ) ≤ B.d := by have := hb.last; omega
  have ht : (B.d : ℤ) + B.a + B.cut left - B.cut right ≤ B.d := by omega
  have hsplit := repeated_corner_slope hb 1 left right
    (C B h 0 ᵥ* (G B h 0)⁻¹) ((G B h 0)⁻¹ *ᵥ A B h (-1)) hL hR
    (fun j hj => he j (by rw [one_mul] at hj; omega))
  rw [one_mul, he _ ht, sub_self, mul_zero] at hsplit
  rw [Z_zero, Z_zero, hG, hC, hA, hC₁, hA₀, he _ hp]
  simp only [Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.vecMul_vecMul,
    Matrix.mul_assoc] at hsplit ⊢
  rw [sub_eq_zero.mp hsplit]

/-- The degree `-1` coefficient vanishes on separated supported end components. -/
theorem split_negative_zero {F : Type*} [Field F] {r : ℕ} {B : Period (r + 1)} (hb : B.Valid)
    {h : ℤ → F} (hn : ∀ j < 0, h j = 0) (h₀ : h 0 = 1)
    (left right : Fin (r + 1)) (hgap : left < right)
    (hR : ∀ j, j < right → ((G B h 0)⁻¹ *ᵥ A B h (-1)) j = 0) :
    stream B h true true (-1) = 0 := by
  rw [Z_neg_one hb hn, neg_eq_zero, C_zero hb hn h₀, single_dotProduct, one_mul]
  exact hR 0 ((Fin.zero_le left).trans_lt hgap)

/-- The independent target coefficient field for the bounded physical selector. -/
abbrev SelectorField (related freeZero : Bool) (m : ℕ) :=
  FractionRing (MvPolynomial (BoundedVariable related freeZero m) BaseField)

/-- A finite native prescription yields literal cut recovery in the original whole. -/
theorem cut_eq_of_prescribed_alphabet {r m l : ℕ} {B : Period (r + 1)} (hb : B.Valid)
    (related freeZero : Bool) (c : BaseField) (zConst : ℤ → BaseField) (t v : Grid m l)
    (hz₀ : freeZero = false → zConst 0 ≠ 0)
    (h : ℤ → SelectorField related freeZero m)
    (hbase : AgreeThrough B.d (algebraMap BaseField _ ∘ completeFrac) h)
    (hread : ∀ x : BoundedVariable related freeZero m,
      (Streams.ofBoundary B h).alphabet related freeZero x.val =
        algebraMap (MvPolynomial (BoundedVariable related freeZero m) BaseField) _ (MvPolynomial.X x))
    (hrel : related = true → (Streams.ofBoundary B h).Q 1 =
      (Streams.ofBoundary B h).P 1 - algebraMap BaseField _ c)
    (hz : ∀ j ≤ 0, (freeZero = true → j ≠ 0) →
      stream B h true true j = algebraMap BaseField _ (zConst j))
    (he : cellSchur (thickening B.a (parentProfile B hb t)).cells =
      cellSchur (thickening B.a (parentProfile B hb v)).cells) : t.cut = v.cut := by
  let F := SelectorField related freeZero m
  let f : BaseField →+* F := algebraMap _ _
  have hG := (base_blocks hb hbase).1
  have hg : (G B h 0).det ≠ 0 := by rw [hG]; exact (map_base_inverse f hb).1
  have hn (j : ℤ) (hj : j < 0) : h j = 0 := by
    rw [hbase _ (by omega), Function.comp_apply, completeFrac_of_neg hj, map_zero]
  have h0 : h 0 = 1 := by rw [hbase _ (by omega), Function.comp_apply, completeFrac_zero, map_one]
  refine cut_eq_of_boundary_outer_eq_bounded B h c zConst t v ?_ hrel hz hz₀
    (outer_eq_of_whole_under_specialization B hb t v h hn h0 hg he)
  have hx := MvPolynomial.algebraicIndependent_X (BoundedVariable related freeZero m) BaseField
  let R := MvPolynomial (BoundedVariable related freeZero m) BaseField
  have hh := hx.map' (f := IsScalarTower.toAlgHom BaseField R F) (IsFractionRing.injective R F)
  exact (funext hread).symm ▸ hh

end SkewRibbonThickening.BoundaryResponse
