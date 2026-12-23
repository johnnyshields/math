/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.OrdinaryZeroPencil
import SkewRestorationBash.Exit.RibbonOrdinaryAsymGapBoardOfEmb
import SkewRestorationBash.Exit.RibbonOrdinaryAsymEmbedRange

/-!
# The flags of a board on the line through two boards

If the normalized embedded inverse of a board lies on the affine line through those of two other
boards of one raw matrix and differs from the second, its flag lists are those of the first.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewCoframeRigidity.Coframe (CohField)

section Pencil

section Gap2

variable {ι s s₂ K : Type*} [Fintype ι] [DecidableEq ι] [Fintype s] [DecidableEq s]
  [Fintype s₂] [DecidableEq s₂] [Field K]

/-- The gap board of a pair of flag embeddings and an inverse. -/
noncomputable def gapBoardOfEmb2 (H : Matrix ι ι K) (r : s ↪ ι) (c : s₂ ↪ ι) (V : Matrix s₂ s K)
    (h1 : H.submatrix r c * V = 1) (h2 : V * H.submatrix r c = 1) : OrdinaryGapBoard H where
  rows := Finset.univ.image r
  cols := Finset.univ.image c
  inverse := V.submatrix (embEquiv c).symm (embEquiv r).symm
  raw_mul_inverse := by
    have hA : H.submatrix (Function.Embedding.subtype (fun x => x ∈ Finset.univ.image r))
        (Function.Embedding.subtype (fun x => x ∈ Finset.univ.image c)) =
        (H.submatrix r c).submatrix (embEquiv r).symm (embEquiv c).symm := by
      ext a b
      simp only [Matrix.submatrix_apply, Function.Embedding.coe_subtype]
      have ha : r ((embEquiv r).symm a) = a.val := by
        have := embEquiv_val r ((embEquiv r).symm a)
        rw [Equiv.apply_symm_apply] at this
        exact this.symm
      have hb : c ((embEquiv c).symm b) = b.val := by
        have := embEquiv_val c ((embEquiv c).symm b)
        rw [Equiv.apply_symm_apply] at this
        exact this.symm
      rw [ha, hb]
    show H.submatrix (Function.Embedding.subtype (fun x => x ∈ Finset.univ.image r))
        (Function.Embedding.subtype (fun x => x ∈ Finset.univ.image c)) *
      V.submatrix (embEquiv c).symm (embEquiv r).symm = 1
    rw [hA, Matrix.submatrix_mul_equiv, h1, Matrix.submatrix_one_equiv]
  inverse_mul_raw := by
    have hA : H.submatrix (Function.Embedding.subtype (fun x => x ∈ Finset.univ.image r))
        (Function.Embedding.subtype (fun x => x ∈ Finset.univ.image c)) =
        (H.submatrix r c).submatrix (embEquiv r).symm (embEquiv c).symm := by
      ext a b
      simp only [Matrix.submatrix_apply, Function.Embedding.coe_subtype]
      have ha : r ((embEquiv r).symm a) = a.val := by
        have := embEquiv_val r ((embEquiv r).symm a)
        rw [Equiv.apply_symm_apply] at this
        exact this.symm
      have hb : c ((embEquiv c).symm b) = b.val := by
        have := embEquiv_val c ((embEquiv c).symm b)
        rw [Equiv.apply_symm_apply] at this
        exact this.symm
      rw [ha, hb]
    show V.submatrix (embEquiv c).symm (embEquiv r).symm *
      H.submatrix (Function.Embedding.subtype (fun x => x ∈ Finset.univ.image r))
        (Function.Embedding.subtype (fun x => x ∈ Finset.univ.image c)) = 1
    rw [hA, Matrix.submatrix_mul_equiv, h2, Matrix.submatrix_one_equiv]

/-- The physical inverse of the gap board of two flag embeddings is their embedded inverse. -/
theorem gapBoardOfEmb2_physicalInverse (H : Matrix ι ι K) (r : s ↪ ι) (c : s₂ ↪ ι) (V : Matrix s₂ s K)
    (h1 : H.submatrix r c * V = 1) (h2 : V * H.submatrix r c = 1) :
    (gapBoardOfEmb2 H r c V h1 h2).physicalInverse = embeddedNegativeInverse r c V := by
  unfold OrdinaryGapBoard.physicalInverse
  refine embedded_eq_of_range H _ _ (gapBoardOfEmb2 H r c V h1 h2).inverse r c V ?_ ?_
    (gapBoardOfEmb2 H r c V h1 h2).raw_mul_inverse h2
  · ext x
    simp only [Set.mem_range, Finset.coe_image]
    constructor
    · rintro ⟨⟨y, hy⟩, rfl⟩
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hy
      exact ⟨i, rfl⟩
    · rintro ⟨i, rfl⟩
      exact ⟨⟨r i, Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩⟩, rfl⟩
  · ext x
    simp only [Set.mem_range, Finset.coe_image]
    constructor
    · rintro ⟨⟨y, hy⟩, rfl⟩
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hy
      exact ⟨i, rfl⟩
    · rintro ⟨i, rfl⟩
      exact ⟨⟨c i, Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩⟩, rfl⟩

end Gap2

theorem range_eq_coe_image {ι t : Type*} [Fintype ι] [DecidableEq ι] [Fintype t] [DecidableEq t]
    (f : t ↪ ι) : Set.range f = ↑(Finset.univ.image f) := by
  simp

variable {ι s s' s'' sD K : Type*} [Fintype ι] [DecidableEq ι] [Fintype s] [DecidableEq s]
  [Fintype s'] [DecidableEq s'] [Fintype s''] [DecidableEq s''] [Fintype sD] [DecidableEq sD]
  [Field K]

theorem normalizedInverse_lin (G : (Matrix ι ι K)ˣ) (X Y Z : Matrix ι ι K) (τ : K) :
    normalizedInverse G X = normalizedInverse G Y + τ • (normalizedInverse G Z - normalizedInverse G Y) ↔
      X = Y + τ • (Z - Y) := by
  unfold normalizedInverse
  constructor
  · intro h
    have h2 : (G : Matrix ι ι K) * ((↑G⁻¹ : Matrix ι ι K) * X * (G : Matrix ι ι K)) * (↑G⁻¹ : Matrix ι ι K) =
        (G : Matrix ι ι K) * ((↑G⁻¹ : Matrix ι ι K) * Y * (G : Matrix ι ι K) +
          τ • ((↑G⁻¹ : Matrix ι ι K) * Z * (G : Matrix ι ι K) -
            (↑G⁻¹ : Matrix ι ι K) * Y * (G : Matrix ι ι K))) * (↑G⁻¹ : Matrix ι ι K) := by
      rw [h]
    have hG : (G : Matrix ι ι K) * (↑G⁻¹ : Matrix ι ι K) = 1 := Units.mul_inv G
    have hG' : (↑G⁻¹ : Matrix ι ι K) * (G : Matrix ι ι K) = 1 := Units.inv_mul G
    have e1 : (G : Matrix ι ι K) * ((↑G⁻¹ : Matrix ι ι K) * X * (G : Matrix ι ι K)) *
        (↑G⁻¹ : Matrix ι ι K) = X := by
      calc _ = ((G : Matrix ι ι K) * (↑G⁻¹ : Matrix ι ι K)) * X *
            ((G : Matrix ι ι K) * (↑G⁻¹ : Matrix ι ι K)) := by
            simp only [Matrix.mul_assoc]
        _ = X := by rw [hG, Matrix.one_mul, Matrix.mul_one]
    have e2 : ∀ W : Matrix ι ι K, (G : Matrix ι ι K) * ((↑G⁻¹ : Matrix ι ι K) * W *
        (G : Matrix ι ι K)) * (↑G⁻¹ : Matrix ι ι K) = W := by
      intro W
      calc _ = ((G : Matrix ι ι K) * (↑G⁻¹ : Matrix ι ι K)) * W *
            ((G : Matrix ι ι K) * (↑G⁻¹ : Matrix ι ι K)) := by
            simp only [Matrix.mul_assoc]
        _ = W := by rw [hG, Matrix.one_mul, Matrix.mul_one]
    rw [e1] at h2
    rw [h2, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub,
      Matrix.sub_mul, e2 Y, e2 Z]
  · intro h
    rw [h]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub,
      Matrix.sub_mul]

/-- **The flags of a board on the pencil.** -/
theorem zero_flags_of_pencil (H : Matrix ι ι K) (G : (Matrix ι ι K)ˣ)
    (r c : s ↪ ι) (V : Matrix s s K) (h1 : H.submatrix r c * V = 1) (h2 : V * H.submatrix r c = 1)
    (rz cz : s' ↪ ι) (Vz : Matrix s' s' K) (hz1 : H.submatrix rz cz * Vz = 1)
    (hz2 : Vz * H.submatrix rz cz = 1)
    (rD cD : sD ↪ ι) (VD : Matrix sD sD K) (hD1 : H.submatrix rD cD * VD = 1)
    (hD2 : VD * H.submatrix rD cD = 1)
    (τ : K)
    (hline : normalizedInverse G (embeddedNegativeInverse rD cD VD) =
      normalizedInverse G (embeddedNegativeInverse rz cz Vz) +
        τ • (normalizedInverse G (embeddedNegativeInverse r c V) -
          normalizedInverse G (embeddedNegativeInverse rz cz Vz)))
    (hne : normalizedInverse G (embeddedNegativeInverse rD cD VD) ≠
      normalizedInverse G (embeddedNegativeInverse r c V)) :
    Set.range rD = Set.range rz ∧ Set.range cD = Set.range cz := by
  have hl := (normalizedInverse_lin G _ _ _ τ).mp hline
  have hpen := ordinary_complete_board_pencil (gapBoardOfEmb H rz cz Vz hz1 hz2)
    (gapBoardOfEmb H r c V h1 h2) (gapBoardOfEmb H rD cD VD hD1 hD2) τ (by
      rw [gapBoardOfEmb_physicalInverse, gapBoardOfEmb_physicalInverse,
        gapBoardOfEmb_physicalInverse]
      exact hl)
  rcases hpen with ⟨hr, hc⟩ | ⟨hr, hc⟩
  · exact ⟨by rw [range_eq_coe_image rD, range_eq_coe_image rz]; exact congrArg _ hr,
      by rw [range_eq_coe_image cD, range_eq_coe_image cz]; exact congrArg _ hc⟩
  · exfalso
    apply hne
    have hr' : Set.range rD = Set.range r := by
      rw [range_eq_coe_image rD, range_eq_coe_image r]; exact congrArg _ hr
    have hc' : Set.range cD = Set.range c := by
      rw [range_eq_coe_image cD, range_eq_coe_image c]; exact congrArg _ hc
    rw [embedded_eq_of_range H rD cD VD r c V hr' hc' hD1 h2]

/-- **The flags of a board on the pencil, candidate with unequal index types.** -/
theorem zero_flags_of_pencil2 (H : Matrix ι ι K) (G : (Matrix ι ι K)ˣ)
    (r c : s ↪ ι) (V : Matrix s s K) (h1 : H.submatrix r c * V = 1) (h2 : V * H.submatrix r c = 1)
    (rz : s' ↪ ι) (cz : s'' ↪ ι) (Vz : Matrix s'' s' K) (hz1 : H.submatrix rz cz * Vz = 1)
    (hz2 : Vz * H.submatrix rz cz = 1)
    (rD cD : sD ↪ ι) (VD : Matrix sD sD K) (hD1 : H.submatrix rD cD * VD = 1)
    (hD2 : VD * H.submatrix rD cD = 1)
    (τ : K)
    (hline : normalizedInverse G (embeddedNegativeInverse rD cD VD) =
      normalizedInverse G (embeddedNegativeInverse rz cz Vz) +
        τ • (normalizedInverse G (embeddedNegativeInverse r c V) -
          normalizedInverse G (embeddedNegativeInverse rz cz Vz)))
    (hne : normalizedInverse G (embeddedNegativeInverse rD cD VD) ≠
      normalizedInverse G (embeddedNegativeInverse r c V)) :
    Set.range rD = Set.range rz ∧ Set.range cD = Set.range cz := by
  have hl := (normalizedInverse_lin G _ _ _ τ).mp hline
  have hpen := ordinary_complete_board_pencil (gapBoardOfEmb2 H rz cz Vz hz1 hz2)
    (gapBoardOfEmb H r c V h1 h2) (gapBoardOfEmb H rD cD VD hD1 hD2) τ (by
      rw [gapBoardOfEmb2_physicalInverse, gapBoardOfEmb_physicalInverse,
        gapBoardOfEmb_physicalInverse]
      exact hl)
  rcases hpen with ⟨hr, hc⟩ | ⟨hr, hc⟩
  · exact ⟨by rw [range_eq_coe_image rD, range_eq_coe_image rz]; exact congrArg _ hr,
      by rw [range_eq_coe_image cD, range_eq_coe_image cz]; exact congrArg _ hc⟩
  · exfalso
    apply hne
    have hr' : Set.range rD = Set.range r := by
      rw [range_eq_coe_image rD, range_eq_coe_image r]; exact congrArg _ hr
    have hc' : Set.range cD = Set.range c := by
      rw [range_eq_coe_image cD, range_eq_coe_image c]; exact congrArg _ hc
    rw [embedded_eq_of_range H rD cD VD r c V hr' hc' hD1 h2]

end Pencil

end SkewRestorationBash
