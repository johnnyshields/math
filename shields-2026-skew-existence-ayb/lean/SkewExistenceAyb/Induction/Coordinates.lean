/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Boundary.Coframe

/-!
# The native coordinates are algebraically independent

The proper inputs `U_A[j]` at `j ∈ Y_A`, `j > 0`, and the proper outputs `V_A[j]` at
`0 < j < N`, `j ∉ X_A`, are `N - 1` elements which recover `h_1, …, h_{N-1}` through `H = V/U`.
They are therefore algebraically independent over `ℚ`.
-/

namespace SkewExistenceAyb.Induction

open SkewGluing SkewRestorationClock.Words Finset

/-- The positions of the proper input coordinates. -/
def inPos (A : Diagram) : Finset ℕ := (boundaryY A).erase 0

/-- The positions of the proper output coordinates. -/
def outPos (A : Diagram) : Finset ℕ := Ioo 0 (span A) \ boundaryX A

/-- The native coordinates of a connected word. -/
noncomputable def coords {A : Diagram} (hA : IsConnectedSkew A) :
    inPos A ⊕ outPos A → HField :=
  Sum.elim (fun j => uA hA j.1) (fun j => vA hA j.1)

theorem card_inPos_add_outPos {A : Diagram} (hA : IsConnectedSkew A) :
    (inPos A).card + (outPos A).card = span A - 1 := by
  obtain ⟨S⟩ := nonempty_seats hA
  have cx : (boundaryX A).card = S.rows + 1 := by
    rw [← S.image_x, card_image_of_injective _ S.x_mono.injective, card_univ, Fintype.card_fin]
  have cy : (boundaryY A).card = S.rows + 1 := by
    rw [← S.image_y, card_image_of_injective _ S.y_mono.injective, card_univ, Fintype.card_fin]
  have h0 : (0 : ℕ) ∈ boundaryY A := S.mem_boundaryY.mpr ⟨0, S.y_zero⟩
  have hN : span A ∈ boundaryX A := S.mem_boundaryX.mpr ⟨Fin.last _, S.x_last⟩
  have x0 : (0 : ℕ) ∉ boundaryX A := by
    intro h
    obtain ⟨i, hi⟩ := S.mem_boundaryX.mp h
    have := S.y_lt_x i
    omega
  have sub : (boundaryX A).erase (span A) ⊆ Ioo 0 (span A) := by
    intro k hk
    obtain ⟨hne, hk⟩ := mem_erase.mp hk
    obtain ⟨i, rfl⟩ := S.mem_boundaryX.mp hk
    have := S.x_le i
    have : S.x i ≠ 0 := fun e => x0 (e ▸ hk)
    rw [mem_Ioo]; omega
  have e : outPos A = Ioo 0 (span A) \ (boundaryX A).erase (span A) := by
    ext k
    simp only [outPos, mem_sdiff, mem_erase, mem_Ioo]
    constructor
    · exact fun h => ⟨h.1, fun hc => h.2 hc.2⟩
    · exact fun h => ⟨h.1, fun hc => h.2 ⟨by omega, hc⟩⟩
  have c2 := card_sdiff_add_card_eq_card sub
  rw [← e, card_erase_of_mem hN, Nat.card_Ioo] at c2
  rw [inPos, card_erase_of_mem h0]
  omega

/-- A finite family whose algebra contains as many independent elements is independent. -/
theorem algebraicIndependent_of_mem_adjoin {ι κ : Type} [Fintype ι] [Fintype κ]
    (c : ι → HField) (z : κ → HField) (hz : AlgebraicIndependent ℚ z)
    (mem : ∀ k, z k ∈ Algebra.adjoin ℚ (Set.range c))
    (card : Fintype.card ι ≤ Fintype.card κ) : AlgebraicIndependent ℚ c := by
  set R := Algebra.adjoin ℚ (Set.range c) with hR
  let x : ι → R := fun i => ⟨c i, Algebra.subset_adjoin ⟨i, rfl⟩⟩
  have : Algebra.IsAlgebraic (Algebra.adjoin ℚ (Set.range x)) R := by
    have top : Algebra.adjoin ℚ (Set.range x) = ⊤ := by
      refine Subalgebra.map_injective (f := R.val) Subtype.val_injective ?_
      rw [AlgHom.map_adjoin, Algebra.map_top, Subalgebra.range_val, ← Set.range_comp]
      rfl
    refine ⟨fun r => ?_⟩
    exact isAlgebraic_algebraMap (R := Algebra.adjoin ℚ (Set.range x)) (A := R)
      ⟨r, by rw [top]; trivial⟩
  have le : Cardinal.mk ι ≤ Algebra.trdeg ℚ R := by
    let y : κ → R := fun k => ⟨z k, mem k⟩
    have hy : AlgebraicIndependent ℚ y := AlgebraicIndependent.of_comp R.val hz
    refine le_trans ?_ hy.cardinalMk_le_trdeg
    simpa only [Cardinal.mk_fintype, Nat.cast_le] using card
  have : FaithfulSMul ℚ R :=
    (faithfulSMul_iff_algebraMap_injective ℚ R).mpr (algebraMap ℚ R).injective
  have basis := Algebra.IsAlgebraic.isTranscendenceBasis_of_le_trdeg_of_finite (R := ℚ) x le
  exact basis.1.map' (f := R.val) Subtype.val_injective

/-- **The native coordinates are algebraically independent.** -/
theorem coords_algebraicIndependent {A : Diagram} (hA : IsConnectedSkew A) :
    AlgebraicIndependent ℚ (coords hA) := by
  set s := Set.range (coords hA) with hs
  set R := Algebra.adjoin ℚ s with hR
  have gen : ∀ x ∈ s, x ∈ R := fun x hx => Algebra.subset_adjoin hx
  -- every proper input and output lies in the algebra
  have uMem : ∀ j < span A, uA hA j ∈ R := by
    intro j hj
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · rw [uA_zero]; exact one_mem _
    by_cases h : j ∈ boundaryY A
    · exact gen _ ⟨Sum.inl ⟨j, mem_erase.mpr ⟨hj0.ne', h⟩⟩, rfl⟩
    · rw [(isInput_uA hA).support j h]; exact zero_mem _
  have vMem : ∀ j, 0 < j → j < span A → vA hA j ∈ R := by
    intro j hj0 hj
    by_cases h : j ∈ boundaryX A
    · rw [show vA hA j = 0 from (isInput_uA hA).test j h hj.ne]; exact zero_mem _
    · exact gen _ ⟨Sum.inr ⟨j, mem_sdiff.mpr ⟨mem_Ioo.mpr ⟨hj0, hj⟩, h⟩⟩, rfl⟩
  have h0 : hK 0 = 1 := by simp [hK, hPos]
  have hMem : ∀ k, k < span A → hK k ∈ R := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro hk
      rcases Nat.eq_zero_or_pos k with rfl | hk0
      · rw [h0]; exact one_mem _
      have e : vA hA k = hK k + ∑ j ∈ range k, hK (k - (j + 1)) * uA hA (j + 1) := by
        rw [vA, heat, sum_range_succ', Nat.sub_zero, uA_zero, mul_one, add_comm]
      rw [show hK k = vA hA k - ∑ j ∈ range k, hK (k - (j + 1)) * uA hA (j + 1) by rw [e]; ring]
      refine sub_mem (vMem k hk0 hk) (sum_mem fun j hj => ?_)
      rw [mem_range] at hj
      exact mul_mem (ih _ (by omega) (by omega)) (uMem _ (by omega))
  -- the letters below the span are independent
  have letters : AlgebraicIndependent ℚ fun k : Ioo 0 (span A) => hK k.1 := by
    have X : AlgebraicIndependent ℚ fun k : Ioo 0 (span A) =>
        (MvPolynomial.X ⟨k.1, (mem_Ioo.mp k.2).1⟩ : Lambda) :=
      (MvPolynomial.algebraicIndependent_X ℕ+ ℚ).comp _ fun a b h =>
        Subtype.ext (congrArg (fun p : ℕ+ => (p : ℕ)) h)
    have := X.map' (f := IsScalarTower.toAlgHom ℚ Lambda HField)
      (IsFractionRing.injective Lambda HField)
    convert this using 1
    funext k
    simp [hK, hPos, (mem_Ioo.mp k.2).1]
  refine algebraicIndependent_of_mem_adjoin (coords hA) _ letters
    (fun k => hMem k.1 (mem_Ioo.mp k.2).2) ?_
  simp only [Fintype.card_sum, Fintype.card_coe]
  rw [card_inPos_add_outPos hA, Nat.card_Ioo, Nat.sub_zero]

end SkewExistenceAyb.Induction
