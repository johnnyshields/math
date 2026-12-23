/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.RibbonLiveCapTransport
import SkewRestorationBash.Exit.RibbonOrdinaryNoTailLinkEmbed
import SkewRestorationBash.OrdinaryNoTailsPhysical

/-!
# The physical inverse lies in the image of the physical coframe field

Every entry of the complete normalized physical inverse of a diagram is the image of an element
of the physical coframe field under the positive embedding.  This is the preimage needed to read
a cleared residue over the physical coframe field.
-/

open scoped Matrix
open Polynomial

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction
open SkewCoframeRigidity.Coframe (CohRing CohField physInclude)

section Qmem

private noncomputable abbrev physSub : Subring CohField := positiveRawEmbedding.range

private theorem qmem_positive_letter (k : ℕ) :
    positiveRawEmbedding (physicalCoframeLetters k) = physicalLetters k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [physicalLetters]
  · let j : ℕ+ := ⟨k, hk⟩
    unfold physicalCoframeLetters positiveRawEmbedding
    rw [IsFractionRing.lift_algebraMap]
    change algebraMap CohRing CohField (physInclude (SkewGluing.hPos k)) = physicalLetters k
    rw [show SkewGluing.hPos k = MvPolynomial.X j from SkewGluing.hPos_pnat j,
      show physInclude (MvPolynomial.X j) = MvPolynomial.X (j : ℕ) from MvPolynomial.rename_X _ _,
      physicalLetters, ite_eq_right hk.ne']
    rfl

private theorem qmem_toeplitz {a : ℕ → CohField} (ha : ∀ k, a k ∈ physSub) (n : ℕ) (i j : Fin n) :
    Shields.toeplitzLower a n i j ∈ physSub := by
  rw [Shields.toeplitzLower_apply]
  split_ifs
  · exact ha _
  · exact physSub.zero_mem

private theorem qmem_recip {a : ℕ → CohField} (ha : ∀ k, a k ∈ physSub) :
    ∀ k, Shields.recipCoeff a k ∈ physSub := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    rcases k with _ | m
    · simp only [Shields.recipCoeff_zero]; exact physSub.one_mem
    · rw [Shields.recipCoeff_succ]
      refine physSub.neg_mem (physSub.sum_mem fun j hj => physSub.mul_mem (ha _) (ih j ?_))
      have := Finset.mem_range.mp hj
      omega

private theorem qmem_mul {ι : Type*} [Fintype ι] {A B : Matrix ι ι CohField}
    (hA : ∀ i k, A i k ∈ physSub) (hB : ∀ k j, B k j ∈ physSub) : ∀ i j, (A * B) i j ∈ physSub := by
  intro i j
  rw [Matrix.mul_apply]
  exact physSub.sum_mem fun k _ => physSub.mul_mem (hA i k) (hB k j)

/-- Every entry of the complete normalized physical inverse is in the image of the physical
coframe field. -/
theorem emptyRibbonPhysicalQ_mem {n : ℕ} (D : Diagram)
    (hD : (cellProfile D).2.xi 0 = ((n + 1 : ℕ) : ℤ)) (i j : Fin (n + 1)) :
    emptyRibbonPhysicalQ D hD i j ∈ positiveRawEmbedding.range := by
  classical
  let P := (cellProfile D).2
  let rows := wholeProperRows P hD
  let cols := wholeProperCols P hD
  let B := wholeProperInverse P
  let W := embeddedNegativeInverse rows cols B
  let g := creationColumn W (physicalRawMatrix (n + 1)) (Pi.single 0 1)
  have hB : ∀ a b, B a b ∈ physSub := fun a b => ⟨_, rfl⟩
  have hW : ∀ x y, W x y ∈ physSub := by
    intro x y
    show embeddedNegativeInverse rows cols B x y ∈ physSub
    rw [embed_apply]
    refine physSub.neg_mem (physSub.sum_mem fun a _ => physSub.sum_mem fun b _ => ?_)
    split_ifs
    · exact hB a b
    · exact physSub.zero_mem
    · exact physSub.zero_mem
  have hraw : ∀ k l, physicalRawMatrix (n + 1) k l ∈ physSub :=
    qmem_toeplitz (fun m => ⟨physicalCoframeLetters m, qmem_positive_letter m⟩) (n + 1)
  have hg : ∀ x, g x ∈ physSub := by
    intro x
    simp only [g, creationColumn, Pi.add_apply]
    refine physSub.add_mem ?_ ?_
    · rw [Pi.single_apply]; split_ifs
      · exact physSub.one_mem
      · exact physSub.zero_mem
    · simp only [Matrix.mulVec, dotProduct]
      refine physSub.sum_mem fun a _ => physSub.mul_mem (hW x a)
        (physSub.sum_mem fun b _ => physSub.mul_mem (hraw a b) ?_)
      rw [Pi.single_apply]; split_ifs
      · exact physSub.one_mem
      · exact physSub.zero_mem
  have ha : ∀ k, columnCoefficients g k ∈ physSub := by
    intro k
    unfold columnCoefficients
    split_ifs
    · exact hg _
    · exact physSub.zero_mem
  show (Shields.toeplitzLower (Shields.recipCoeff (columnCoefficients g)) (n + 1) * W *
    Shields.toeplitzLower (columnCoefficients g) (n + 1)) i j ∈ physSub
  exact qmem_mul (qmem_mul (qmem_toeplitz (qmem_recip ha) (n + 1)) hW)
    (qmem_toeplitz ha (n + 1)) i j

/-- The complete normalized physical inverse has a preimage over the physical coframe field. -/
theorem emptyRibbonPhysicalQ_preimage {n : ℕ} (D : Diagram)
    (hD : (cellProfile D).2.xi 0 = ((n + 1 : ℕ) : ℤ)) :
    ∃ Q : Matrix (Fin (n + 1)) (Fin (n + 1)) PhysicalCoframeField,
      Q.map positiveRawEmbedding = emptyRibbonPhysicalQ D hD := by
  choose Q hQ using emptyRibbonPhysicalQ_mem D hD
  exact ⟨Matrix.of Q, by ext i j; exact hQ i j⟩

end Qmem

end SkewRestorationBash
