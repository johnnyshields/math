-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/AlgIndepCountInv.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/AlgIndepCountInv.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/AlgIndepCountInv.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.AlgIndepCount

/-!
# The counting lemma with one inverse

Formalizes the counting step of `shields-2026-skew-ribbon-recognition.tex`, `rt:self-inner`,
"The positive finer": like `algebraicIndependent_of_adjoin_count`, but the independent family `y`
may lie in `F[x][u]` for one element `u` with `u w = 1`, `w ∈ F[x]` (`P(0)⁻¹`).

Mathlib revision `d13f23b723b8a846827a245b89c10fc7d3f11612` has no such statement.

Sorry-free.
-/

namespace SkewRibbonRecognition

open Algebra Set Cardinal

universe u

theorem algebraicIndependent_of_adjoin_count_inv {F : Type*} {K ι κ : Type u} [Field F]
    [CommRing K] [IsDomain K] [Algebra F K] [Finite ι] [Finite κ] (x : ι → K) (y : κ → K)
    (hy : AlgebraicIndependent F y) (a w : K) (hw : w ∈ Algebra.adjoin F (range x))
    (haw : a * w = 1) (hyx : ∀ k, y k ∈ Algebra.adjoin F (range x ∪ {a}))
    (hcard : Nat.card ι ≤ Nat.card κ) : AlgebraicIndependent F x := by
  classical
  let B : Subalgebra F K := Algebra.adjoin F (range x ∪ {a})
  have hxB : ∀ i, x i ∈ B := fun i => Algebra.subset_adjoin (Or.inl ⟨i, rfl⟩)
  have haB : a ∈ B := Algebra.subset_adjoin (Or.inr rfl)
  let x' : ι → B := fun i => ⟨x i, hxB i⟩
  let y' : κ → B := fun k => ⟨y k, hyx k⟩
  let a' : B := ⟨a, haB⟩
  have hy' : AlgebraicIndependent F y' := AlgebraicIndependent.of_comp B.val hy
  have hfaith : FaithfulSMul F B := by
    rw [faithfulSMul_iff_algebraMap_injective]
    intro p q hpq
    exact (algebraMap F K).injective (congrArg Subtype.val hpq)
  let R : Subalgebra F B := Algebra.adjoin F (range x')
  have hmapR : R.map B.val = Algebra.adjoin F (range x) := by
    rw [AlgHom.map_adjoin]
    congr 1
    ext z; simp [x', Set.mem_image, Set.mem_range]
  obtain ⟨w', hw'R, hw'⟩ : ∃ w' ∈ R, B.val w' = w := by
    have : w ∈ R.map B.val := by rw [hmapR]; exact hw
    exact this
  have hΩ : Algebra.adjoin F (range x' ∪ {a'}) = ⊤ := by
    apply Subalgebra.map_injective (f := B.val) Subtype.val_injective
    rw [AlgHom.map_adjoin, Algebra.map_top, Subalgebra.range_val]
    congr 1
    ext z
    simp only [Set.mem_image, Set.mem_union, Set.mem_range, Set.mem_singleton_iff]
    constructor
    · rintro ⟨b, (⟨i, rfl⟩ | rfl), rfl⟩
      · exact Or.inl ⟨i, rfl⟩
      · exact Or.inr rfl
    · rintro (⟨i, rfl⟩ | rfl)
      · exact ⟨x' i, Or.inl ⟨i, rfl⟩, rfl⟩
      · exact ⟨a', Or.inr rfl, rfl⟩
  have hRa : Algebra.adjoin R {a'} = ⊤ := by
    have := Algebra.adjoin_union_eq_adjoin_adjoin (R := F) (range x') {a'}
    rw [hΩ] at this
    refine Algebra.eq_top_iff.mpr fun b => ?_
    have hb : b ∈ (Algebra.adjoin R {a'}).restrictScalars F := by rw [← this]; trivial
    exact hb
  have haR : IsAlgebraic R a' := by
    refine ⟨Polynomial.C ⟨w', hw'R⟩ * Polynomial.X - 1, ?_, ?_⟩
    · intro h0
      have := Polynomial.ext_iff.mp h0 0
      simp [Polynomial.coeff_one] at this
    · have h3 : w' * a' = 1 := by
        apply Subtype.ext
        show B.val w' * a = 1
        rw [hw', mul_comm, haw]
      simp only [map_sub, map_mul, Polynomial.aeval_C, Polynomial.aeval_X, map_one]
      show w' * a' - 1 = 0
      rw [h3, sub_self]
  have halg : Algebra.IsAlgebraic R B := by
    have h1 : (Algebra.adjoin R {a'}).IsAlgebraic :=
      Algebra.isAlgebraic_adjoin_iff.mpr (by simpa using haR)
    rw [hRa] at h1
    exact ⟨fun b => h1 b trivial⟩
  have h1 : (Cardinal.mk κ) ≤ Algebra.trdeg F B := hy'.cardinalMk_le_trdeg
  have h2 : Cardinal.mk ι ≤ Algebra.trdeg F B := by
    refine le_trans ?_ h1
    have := Fintype.ofFinite ι
    have := Fintype.ofFinite κ
    rw [Cardinal.mk_fintype, Cardinal.mk_fintype]
    exact_mod_cast (by simpa [Nat.card_eq_fintype_card] using hcard)
  have htb : AlgebraicIndependent F x' :=
    (Algebra.IsAlgebraic.isTranscendenceBasis_of_le_trdeg_of_finite F x' h2).1
  exact htb.map' (f := (B.val : B →ₐ[F] K)) Subtype.val_injective
    |> fun h => by simpa [Function.comp_def, x'] using h

end SkewRibbonRecognition
