-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Endpoints/AdjugateBlock.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Endpoints/AdjugateBlock.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Endpoints/AdjugateBlock.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Endpoints.AdjugateExpansion

/-!
# The lowest grades of the adjugate of the block matrix

Formalizes `shields-2026-skew-ribbon-recognition.tex`, section "First responses and the unshifted
defect" (`app:physical`, `ph:first-grade`).

For `ε [[A, U], [V, T]] + ρ [[0, 0], [0, I]]` over `R[ε]` with `q` cores and `m` units, every adjugate
entry has no coefficient of `ε^k` for `k + 1 < q`; at `ε^{q-1}` the entry is zero unless both indices
are cores, where it is `ρ^m` times the adjugate entry of the core block.

Sorry-free.
-/

namespace SkewRibbonRecognition.Endpoints

open Finset Equiv Matrix Polynomial

variable {R : Type*} [CommRing R] {q m : ℕ}

theorem adjMixed_not_subset (M : Matrix (Fin q ⊕ Fin m) (Fin q ⊕ Fin m) R)
    (i j : Fin q ⊕ Fin m) (T : Finset (Fin q ⊕ Fin m)) (hT : ¬ T ⊆ unitsSet q m) :
    adjMixed M (unitDiag R q m) i j T = 0 := by
  unfold adjMixed
  refine Finset.sum_eq_zero fun σ _ => ?_
  have : ∏ c ∈ T, unitDiag R q m (σ c) c = 0 := by
    obtain ⟨c, hc, hn⟩ := Finset.not_subset.mp hT
    refine Finset.prod_eq_zero hc ?_
    rcases c with c | b
    · unfold unitDiag
      rcases hσ : σ (Sum.inl c) with a | b <;> simp [hσ]
    · exact absurd (mem_unitsSet.mpr ⟨b, rfl⟩) hn
  split_ifs
  · rw [this]; simp
  · rfl

theorem adjMixed_map_C (M : Matrix (Fin q ⊕ Fin m) (Fin q ⊕ Fin m) R) (i j : Fin q ⊕ Fin m)
    (T : Finset (Fin q ⊕ Fin m)) :
    adjMixed (M.map Polynomial.C) (unitDiag R[X] q m) i j T =
      Polynomial.C (adjMixed M (unitDiag R q m) i j T) := by
  have hU : unitDiag R[X] q m = (unitDiag R q m).map Polynomial.C := by
    unfold unitDiag
    ext a b
    rcases a with a | a <;> rcases b with b | b <;> simp [Matrix.one_apply, Matrix.fromBlocks]
  unfold adjMixed
  rw [hU, map_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  split_ifs
  · simp only [zsmul_eq_mul, map_mul, map_prod, map_intCast, Matrix.map_apply]
  · simp

theorem coeff_adjugate_epsBlock (M : Matrix (Fin q ⊕ Fin m) (Fin q ⊕ Fin m) R) (ρ : R)
    (i j : Fin q ⊕ Fin m) (k : ℕ) :
    (adjugate (epsBlock M ρ) i j).coeff k =
      ∑ T ∈ (univ.erase i).powerset,
        if k = q + m - 1 - T.card then ρ ^ T.card * adjMixed M (unitDiag R q m) i j T else 0 := by
  unfold epsBlock
  rw [adjugate_smul_add_smul, Polynomial.finset_sum_coeff]
  refine Finset.sum_congr rfl fun T _ => ?_
  rw [adjMixed_map_C, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
  have e : (X : R[X]) ^ (q + m - 1 - T.card) * Polynomial.C ρ ^ T.card *
      Polynomial.C (adjMixed M (unitDiag R q m) i j T) =
      Polynomial.C (ρ ^ T.card * adjMixed M (unitDiag R q m) i j T) * X ^ (q + m - 1 - T.card) := by
    simp only [map_mul, map_pow]; ring
  rw [e, Polynomial.coeff_C_mul_X_pow]

/-- **Below degree `q - 1` every adjugate entry vanishes.** -/
theorem coeff_adjugate_epsBlock_lt (M : Matrix (Fin q ⊕ Fin m) (Fin q ⊕ Fin m) R) (ρ : R)
    (i j : Fin q ⊕ Fin m) {k : ℕ} (hk : k + 1 < q) :
    (adjugate (epsBlock M ρ) i j).coeff k = 0 := by
  rw [coeff_adjugate_epsBlock]
  refine Finset.sum_eq_zero fun T hT => ?_
  by_cases hS : T ⊆ unitsSet q m
  · have := Finset.card_le_card hS
    rw [card_unitsSet] at this
    rw [if_neg (by omega)]
  · rw [adjMixed_not_subset M i j T hS]; simp

theorem adjugate_fromBlocks_core (A : Matrix (Fin q) (Fin q) R) (a b : Fin q) :
    adjugate (fromBlocks A 0 0 (1 : Matrix (Fin m) (Fin m) R)) (Sum.inl a) (Sum.inl b) =
      adjugate A a b := by
  rw [adjugate_apply, adjugate_apply]
  have : (fromBlocks A 0 0 (1 : Matrix (Fin m) (Fin m) R)).updateRow (Sum.inl b)
      (Pi.single (Sum.inl a) 1) =
      fromBlocks (A.updateRow b (Pi.single a 1)) 0 0 1 := by
    ext r c
    rcases r with r | r <;> rcases c with c | c <;>
      simp [Matrix.updateRow_apply, Matrix.fromBlocks, Pi.single_apply]
  rw [this, det_fromBlocks_zero₂₁]
  simp

/-- **The mixed adjugate over the units is the adjugate of the core block.** -/
theorem adjMixed_units_core (M : Matrix (Fin q ⊕ Fin m) (Fin q ⊕ Fin m) R) (a : Fin q)
    (j : Fin q ⊕ Fin m) :
    adjMixed M (unitDiag R q m) (Sum.inl a) j (unitsSet q m) =
      match j with
      | Sum.inl b => adjugate M.toBlocks₁₁ a b
      | Sum.inr _ => 0 := by
  set T := unitsSet q m with hT
  set F : Matrix (Fin q ⊕ Fin m) (Fin q ⊕ Fin m) R := fromBlocks M.toBlocks₁₁ 0 0 1 with hFdef
  unfold adjMixed
  have hfixB : ∀ σ : Perm (Fin q ⊕ Fin m), ∏ c ∈ T, unitDiag R q m (σ c) c ≠ 0 →
      ∀ b, σ (Sum.inr b) = Sum.inr b := by
    intro σ hB b
    by_contra hne
    apply hB
    refine Finset.prod_eq_zero (mem_unitsSet.mpr ⟨b, rfl⟩) ?_
    rcases hσ : σ (Sum.inr b) with c | d
    · simp [unitDiag, hσ]
    · have : d ≠ b := fun h => hne (by rw [hσ, h])
      simp [unitDiag, hσ, this, Matrix.one_apply]
  rcases j with b | b
  · show _ = adjugate M.toBlocks₁₁ a b
    rw [← adjugate_fromBlocks_core (m := m) M.toBlocks₁₁ a b, adjugate_eq_sum_perm]
    refine Finset.sum_congr rfl fun σ _ => ?_
    by_cases hσ : σ (Sum.inl a) = Sum.inl b
    · rw [if_pos hσ, if_pos hσ]
      congr 1
      have hTT : ∏ c ∈ T, F (σ c) c = ∏ c ∈ T, unitDiag R q m (σ c) c := by
        refine Finset.prod_congr rfl fun c hc => ?_
        obtain ⟨d, rfl⟩ := mem_unitsSet.mp hc
        rcases hσ' : σ (Sum.inr d) with x | y <;> simp [hFdef, unitDiag, hσ']
      have hsplit : univ.erase (Sum.inl a : Fin q ⊕ Fin m) =
          T ∪ (univ.erase (Sum.inl a) \ T) := by
        ext c
        simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_univ, and_true,
          Finset.mem_sdiff, hT]
        by_cases hc : c ∈ unitsSet q m
        · have : c ≠ Sum.inl a := by
            obtain ⟨d, rfl⟩ := mem_unitsSet.mp hc; simp
          simp [hc, this]
        · simp [hc]
      have hdisj : Disjoint T (univ.erase (Sum.inl a) \ T) := Finset.disjoint_sdiff
      have hprod : ∏ c ∈ univ.erase (Sum.inl a : Fin q ⊕ Fin m), F (σ c) c =
          (∏ c ∈ T, F (σ c) c) * ∏ c ∈ univ.erase (Sum.inl a) \ T, F (σ c) c := by
        rw [← Finset.prod_union hdisj, ← hsplit]
      rw [hprod, hTT]
      by_cases hB : ∏ c ∈ T, unitDiag R q m (σ c) c = 0
      · rw [hB]; simp
      · congr 1
        refine Finset.prod_congr rfl fun c hc => ?_
        have hcT : c ∉ T := (Finset.mem_sdiff.mp hc).2
        obtain ⟨x, rfl⟩ : ∃ x, c = Sum.inl x := by
          rcases c with x | y
          · exact ⟨x, rfl⟩
          · exact absurd (mem_unitsSet.mpr ⟨y, rfl⟩) hcT
        rcases hσ' : σ (Sum.inl x) with u | v
        · simp [hFdef, hσ', Matrix.toBlocks₁₁]
        · exfalso
          have := hfixB σ hB v
          have h2 : σ (Sum.inr v) = σ (Sum.inl x) := by rw [this, hσ']
          exact Sum.inr_ne_inl (σ.injective h2)
    · rw [if_neg hσ, if_neg hσ]
  · show _ = 0
    refine Finset.sum_eq_zero fun σ _ => ?_
    by_cases hσ : σ (Sum.inl a) = Sum.inr b
    · rw [if_pos hσ]
      by_cases hB : ∏ c ∈ T, unitDiag R q m (σ c) c = 0
      · rw [hB]; simp
      · exfalso
        have := hfixB σ hB b
        have h2 : σ (Sum.inr b) = σ (Sum.inl a) := by rw [this, hσ]
        exact Sum.inr_ne_inl (σ.injective h2)
    · rw [if_neg hσ]

/-- **The grade `q - 1` of an adjugate entry with a core row index is `ρ^m` times the adjugate entry
of the core block, and zero if the column index is a unit.** -/
theorem coeff_adjugate_epsBlock_core (M : Matrix (Fin q ⊕ Fin m) (Fin q ⊕ Fin m) R) (ρ : R)
    (hq : 1 ≤ q) (a : Fin q) (j : Fin q ⊕ Fin m) :
    (adjugate (epsBlock M ρ) (Sum.inl a) j).coeff (q - 1) =
      ρ ^ m * (match j with
        | Sum.inl b => adjugate M.toBlocks₁₁ a b
        | Sum.inr _ => 0) := by
  rw [coeff_adjugate_epsBlock]
  have hmem : unitsSet q m ∈ (univ.erase (Sum.inl a : Fin q ⊕ Fin m)).powerset := by
    rw [Finset.mem_powerset]
    intro c hc
    obtain ⟨d, rfl⟩ := mem_unitsSet.mp hc
    simp
  rw [Finset.sum_eq_single_of_mem (unitsSet q m) hmem]
  · rw [if_pos (by rw [card_unitsSet]; omega), card_unitsSet, adjMixed_units_core]
  · intro T hT hne
    by_cases hS : T ⊆ unitsSet q m
    · have hlt : T.card < m := by
        have := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hS, hne⟩)
        rwa [card_unitsSet] at this
      rw [if_neg (by omega)]
    · rw [adjMixed_not_subset M _ j T hS]; simp

/-- **The grade `q - 1` of an adjugate entry with a unit row index vanishes.** -/
theorem coeff_adjugate_epsBlock_unit (M : Matrix (Fin q ⊕ Fin m) (Fin q ⊕ Fin m) R) (ρ : R)
    (hq : 1 ≤ q) (b : Fin m) (j : Fin q ⊕ Fin m) :
    (adjugate (epsBlock M ρ) (Sum.inr b) j).coeff (q - 1) = 0 := by
  rw [coeff_adjugate_epsBlock]
  refine Finset.sum_eq_zero fun T hT => ?_
  by_cases hS : T ⊆ unitsSet q m
  · have hS' : T ⊆ (unitsSet q m).erase (Sum.inr b) := by
      intro c hc
      refine Finset.mem_erase.mpr ⟨?_, hS hc⟩
      exact (Finset.mem_erase.mp (Finset.mem_powerset.mp hT hc)).1
    have hc := Finset.card_le_card hS'
    rw [Finset.card_erase_of_mem (mem_unitsSet.mpr ⟨b, rfl⟩), card_unitsSet] at hc
    have hm : 0 < m := b.pos
    rw [if_neg (by omega)]
  · rw [adjMixed_not_subset M _ j T hS]; simp

end SkewRibbonRecognition.Endpoints
