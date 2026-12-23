/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.OrdinaryRemoteOriginalCaller
import SkewRestorationBash.Exit.RibbonOrdinaryNoTailLinkEmbed
import SkewRestorationBash.Exit.RibbonOrdinaryAsymEmbedRange

/-!
# A gap board from flag embeddings

A board given by two flag embeddings `r c : s ↪ ι` and an inverse `V` is the `OrdinaryGapBoard` on
the images of the embeddings, with the same physical inverse.
-/

open scoped Matrix

namespace SkewRestorationBash

section GapOfEmb

variable {ι s K : Type*} [Fintype ι] [DecidableEq ι] [Fintype s] [DecidableEq s] [Field K]

/-- The equivalence of a flag embedding's source with the finite set of its images. -/
noncomputable def embEquiv (r : s ↪ ι) : s ≃ ↥(Finset.univ.image r) :=
  (Equiv.ofInjective r r.injective).trans
    (Equiv.subtypeEquivRight (fun x => by simp [Finset.mem_image, Set.mem_range]))

theorem embEquiv_val (r : s ↪ ι) (i : s) : ((embEquiv r i : ↥(Finset.univ.image r)) : ι) = r i := rfl

/-- The gap board of a pair of flag embeddings and an inverse. -/
noncomputable def gapBoardOfEmb (H : Matrix ι ι K) (r c : s ↪ ι) (V : Matrix s s K)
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
theorem gapBoardOfEmb_physicalInverse (H : Matrix ι ι K) (r c : s ↪ ι) (V : Matrix s s K)
    (h1 : H.submatrix r c * V = 1) (h2 : V * H.submatrix r c = 1) :
    (gapBoardOfEmb H r c V h1 h2).physicalInverse = embeddedNegativeInverse r c V := by
  unfold OrdinaryGapBoard.physicalInverse
  refine embedded_eq_of_range H _ _ (gapBoardOfEmb H r c V h1 h2).inverse r c V ?_ ?_
    (gapBoardOfEmb H r c V h1 h2).raw_mul_inverse h2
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

end GapOfEmb

end SkewRestorationBash
