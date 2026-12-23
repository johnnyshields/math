-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Endpoints/AdjugateGradeQ.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Endpoints/AdjugateGradeQ.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Endpoints/AdjugateGradeQ.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Endpoints.AdjugateBlock

/-!
# The grade `q` off-diagonal entries of the adjugate of the block matrix

Formalizes `shields-2026-skew-ribbon-recognition.tex`, section "First responses and the unshifted
defect" (`app:physical`, `ph:first-grade`).

For `ε [[A, U], [V, T]] + ρ [[0, 0], [0, I]]`, the coefficient of `ε^q` of the adjugate entry with a
core index `a` and a unit index `z` is `-ρ^{m-1}` times the entry `a` of `adj A · U_z`, where `U_z` is
the column `z` of `U`.

Sorry-free.
-/

namespace SkewRibbonRecognition.Endpoints

open Finset Equiv Matrix Polynomial

variable {R : Type*} [CommRing R] {q m : ℕ}

/-- `M` with the core part of the column `inl a` replaced by the core part of the column `inr z`,
and zero on the units of that column. -/
def replaceCol (M : Matrix (Fin q ⊕ Fin m) (Fin q ⊕ Fin m) R) (a : Fin q) (z : Fin m) :
    Matrix (Fin q ⊕ Fin m) (Fin q ⊕ Fin m) R :=
  Matrix.of fun r c =>
    if c = Sum.inl a then (match r with | Sum.inl b => M (Sum.inl b) (Sum.inr z) | Sum.inr _ => 0)
    else M r c

theorem toBlocks₁₁_replaceCol (M : Matrix (Fin q ⊕ Fin m) (Fin q ⊕ Fin m) R) (a : Fin q)
    (z : Fin m) : (replaceCol M a z).toBlocks₁₁ =
      M.toBlocks₁₁.updateCol a (fun b => M (Sum.inl b) (Sum.inr z)) := by
  ext r c
  by_cases hc : c = a
  · subst hc; simp [replaceCol, Matrix.toBlocks₁₁, Matrix.updateCol_apply]
  · simp [replaceCol, Matrix.toBlocks₁₁, Matrix.updateCol_apply, hc]

/-- **The mixed adjugate over the units but one is minus a mixed determinant of the matrix with a
replaced column.** -/
theorem adjMixed_erase_unit (M : Matrix (Fin q ⊕ Fin m) (Fin q ⊕ Fin m) R) (a : Fin q)
    (z : Fin m) :
    adjMixed M (unitDiag R q m) (Sum.inl a) (Sum.inr z) ((unitsSet q m).erase (Sum.inr z)) =
      - mixedDet (replaceCol M a z) (unitDiag R q m) (unitsSet q m) := by
  set T := unitsSet q m with hT
  set Tz := T.erase (Sum.inr z) with hTz
  set sw : Perm (Fin q ⊕ Fin m) := Equiv.swap (Sum.inl a) (Sum.inr z) with hsw
  unfold adjMixed mixedDet
  rw [← Finset.sum_neg_distrib]
  rw [← Equiv.sum_comp (Equiv.mulRight sw)]
  refine Finset.sum_congr rfl fun σ' _ => ?_
  simp only [Equiv.coe_mulRight, Perm.mul_apply, hsw, Equiv.swap_apply_self]
  rw [Equiv.swap_apply_left]
  have hsgn : Perm.sign (σ' * sw) = - Perm.sign σ' := by
    rw [Perm.sign_mul, hsw, Perm.sign_swap (by simp)]; simp
  by_cases hz : σ' (Sum.inr z) = Sum.inr z
  swap
  · -- the right side vanishes because the unit `inr z` is not fixed
    rw [if_neg hz]
    have : ∏ i ∈ T, unitDiag R q m (σ' i) i = 0 := by
      refine Finset.prod_eq_zero (mem_unitsSet.mpr ⟨z, rfl⟩) ?_
      have hzT : (Sum.inr z : Fin q ⊕ Fin m) ∈ T := mem_unitsSet.mpr ⟨z, rfl⟩
      rcases hσ : σ' (Sum.inr z) with c | d
      · simp [unitDiag, hσ]
      · have : d ≠ z := fun h => hz (by rw [hσ, h])
        simp [unitDiag, hσ, this, Matrix.one_apply]
    rw [this]; simp
  rw [if_pos hz]
  -- the product over the units splits off `inr z`
  have hzT : (Sum.inr z : Fin q ⊕ Fin m) ∈ T := mem_unitsSet.mpr ⟨z, rfl⟩
  have hTsplit : ∏ i ∈ T, unitDiag R q m (σ' i) i =
      ∏ i ∈ Tz, unitDiag R q m (σ' i) i := by
    rw [← Finset.mul_prod_erase T _ hzT, hz]
    simp [unitDiag, hTz]
  have hTzfix : ∀ x ∈ Tz, (Equiv.swap (Sum.inl a : Fin q ⊕ Fin m) (Sum.inr z)) x = x := by
    intro x hx
    have hxT := Finset.mem_erase.mp hx
    obtain ⟨d, rfl⟩ := mem_unitsSet.mp hxT.2
    exact Equiv.swap_apply_of_ne_of_ne (by simp) (fun h => hxT.1 h)
  have hLT : ∏ x ∈ Tz, unitDiag R q m (σ' (sw x)) x = ∏ i ∈ Tz, unitDiag R q m (σ' i) i :=
    Finset.prod_congr rfl fun x hx => by rw [hsw, hTzfix x hx]
  by_cases hB : ∏ i ∈ Tz, unitDiag R q m (σ' i) i = 0
  · rw [hLT, hB, hTsplit, hB]; simp
  · -- `σ'` fixes every unit, hence maps cores to cores
    have hfix : ∀ d : Fin m, σ' (Sum.inr d) = Sum.inr d := by
      intro d
      by_cases hdz : d = z
      · rw [hdz]; exact hz
      · by_contra hne
        apply hB
        refine Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨?_, mem_unitsSet.mpr ⟨d, rfl⟩⟩) ?_
        · intro h; exact hdz (Sum.inr_injective h)
        · rcases hσ : σ' (Sum.inr d) with c | e
          · simp [unitDiag, hσ]
          · have : e ≠ d := fun h => hne (by rw [hσ, h])
            simp [unitDiag, hσ, this, Matrix.one_apply]
    have hcore : ∀ x, ∃ y, σ' (Sum.inl x) = Sum.inl y := by
      intro x
      rcases hσ : σ' (Sum.inl x) with y | e
      · exact ⟨y, rfl⟩
      · exfalso
        have h2 : σ' (Sum.inr e) = σ' (Sum.inl x) := by rw [hfix e, hσ]
        exact Sum.inr_ne_inl (σ'.injective h2)
    rw [hLT, hTsplit, hsgn]
    have hprod : ∏ x ∈ univ.erase (Sum.inl a : Fin q ⊕ Fin m) \ Tz,
        M (σ' (sw x)) x = ∏ i ∈ Tᶜ, replaceCol M a z (σ' i) i := by
      refine Finset.prod_equiv sw (fun x => ?_) (fun x hx => ?_)
      · simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_compl,
          hTz, hT]
        rcases x with x | y
        · by_cases hxa : x = a
          · subst hxa; simp [hsw, Equiv.swap_apply_left, mem_unitsSet]
          · have : sw (Sum.inl x) = Sum.inl x :=
              Equiv.swap_apply_of_ne_of_ne (by simpa using hxa) (by simp)
            rw [this]; simp [hxa, mem_unitsSet]
        · by_cases hyz : y = z
          · subst hyz; simp [hsw, Equiv.swap_apply_right, mem_unitsSet]
          · have : sw (Sum.inr y) = Sum.inr y :=
              Equiv.swap_apply_of_ne_of_ne (by simp) (by simpa using hyz)
            rw [this]; simp [hyz, mem_unitsSet]
      · obtain ⟨hxa, hxTz⟩ := Finset.mem_sdiff.mp hx
        have hx1 : x ≠ Sum.inl a := (Finset.mem_erase.mp hxa).1
        rcases x with x | y
        · have : sw (Sum.inl x) = Sum.inl x :=
            Equiv.swap_apply_of_ne_of_ne hx1 (by simp)
          rw [this]
          simp [replaceCol, hx1]
        · have hyz : y = z := by
            by_contra hyz
            exact hxTz (Finset.mem_erase.mpr ⟨fun h => hyz (Sum.inr_injective h),
              mem_unitsSet.mpr ⟨y, rfl⟩⟩)
          subst hyz
          have : sw (Sum.inr y) = Sum.inl a := by rw [hsw]; exact Equiv.swap_apply_right _ _
          rw [this]
          obtain ⟨c, hc⟩ := hcore a
          simp [replaceCol, hc]
    rw [hprod, Units.val_neg, neg_smul]

theorem adjMixed_unit_mem (M : Matrix (Fin q ⊕ Fin m) (Fin q ⊕ Fin m) R) (a : Fin q) (z : Fin m)
    (T : Finset (Fin q ⊕ Fin m)) (hz : (Sum.inr z : Fin q ⊕ Fin m) ∈ T) :
    adjMixed M (unitDiag R q m) (Sum.inl a) (Sum.inr z) T = 0 := by
  unfold adjMixed
  refine Finset.sum_eq_zero fun σ _ => ?_
  by_cases hσ : σ (Sum.inl a) = Sum.inr z
  · rw [if_pos hσ]
    have : ∏ c ∈ T, unitDiag R q m (σ c) c = 0 := by
      by_cases hfix : σ (Sum.inr z) = Sum.inr z
      · exfalso
        exact Sum.inr_ne_inl (σ.injective (hfix.trans hσ.symm))
      · refine Finset.prod_eq_zero hz ?_
        rcases hσ' : σ (Sum.inr z) with c | d
        · simp [unitDiag, hσ']
        · have : d ≠ z := fun h => hfix (by rw [hσ', h])
          simp [unitDiag, hσ', this, Matrix.one_apply]
    rw [this]; simp
  · rw [if_neg hσ]

/-- **The grade `q` coefficient of the adjugate entry with a core row `a` and a unit column `z`.** -/
theorem coeff_adjugate_epsBlock_core_unit (M : Matrix (Fin q ⊕ Fin m) (Fin q ⊕ Fin m) R) (ρ : R)
    (a : Fin q) (z : Fin m) :
    (adjugate (epsBlock M ρ) (Sum.inl a) (Sum.inr z)).coeff q =
      - (ρ ^ (m - 1) * (M.toBlocks₁₁.adjugate *ᵥ (fun b => M (Sum.inl b) (Sum.inr z))) a) := by
  have hm : 1 ≤ m := z.pos
  rw [coeff_adjugate_epsBlock]
  have hzT : (unitsSet q m).erase (Sum.inr z) ∈ (univ.erase (Sum.inl a : Fin q ⊕ Fin m)).powerset := by
    rw [Finset.mem_powerset]
    intro c hc
    obtain ⟨d, rfl⟩ := mem_unitsSet.mp (Finset.mem_erase.mp hc).2
    simp
  rw [Finset.sum_eq_single_of_mem _ hzT]
  · have hc : ((unitsSet q m).erase (Sum.inr z)).card = m - 1 := by
      rw [Finset.card_erase_of_mem (mem_unitsSet.mpr ⟨z, rfl⟩), card_unitsSet]
    rw [if_pos (by rw [hc]; omega), hc, adjMixed_erase_unit, mixedDet_units, toBlocks₁₁_replaceCol,
      ← Matrix.cramer_apply, Matrix.cramer_eq_adjugate_mulVec]
    ring
  · intro T hT hne
    by_cases hS : T ⊆ unitsSet q m
    · by_cases hzm : (Sum.inr z : Fin q ⊕ Fin m) ∈ T
      · rw [adjMixed_unit_mem M a z T hzm]; simp
      · have hS' : T ⊆ (unitsSet q m).erase (Sum.inr z) :=
          fun c hc => Finset.mem_erase.mpr ⟨fun h => hzm (h ▸ hc), hS hc⟩
        by_cases hcard : q = q + m - 1 - T.card
        · have hc : ((unitsSet q m).erase (Sum.inr z)).card = m - 1 := by
            rw [Finset.card_erase_of_mem (mem_unitsSet.mpr ⟨z, rfl⟩), card_unitsSet]
          have hle := Finset.card_le_card hS'
          rw [hc] at hle
          have hc2 : T.card = m - 1 := by omega
          exact absurd (Finset.eq_of_subset_of_card_le hS' (by rw [hc, hc2])) hne
        · rw [if_neg hcard]
    · rw [adjMixed_not_subset M _ _ T hS]; simp

theorem epsBlock_transpose (M : Matrix (Fin q ⊕ Fin m) (Fin q ⊕ Fin m) R) (ρ : R) :
    (epsBlock M ρ)ᵀ = epsBlock Mᵀ ρ := by
  unfold epsBlock
  have hU : (unitDiag R[X] q m)ᵀ = unitDiag R[X] q m := by
    unfold unitDiag
    rw [fromBlocks_transpose]; simp
  rw [Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_smul, hU, Matrix.transpose_map]

/-- **The grade `q` coefficient of the adjugate entry with a unit row `z` and a core column `c`.** -/
theorem coeff_adjugate_epsBlock_unit_core (M : Matrix (Fin q ⊕ Fin m) (Fin q ⊕ Fin m) R) (ρ : R)
    (z : Fin m) (c : Fin q) :
    (adjugate (epsBlock M ρ) (Sum.inr z) (Sum.inl c)).coeff q =
      - (ρ ^ (m - 1) * (M.toBlocks₁₁.adjugate.transpose *ᵥ
          (fun b => M (Sum.inr z) (Sum.inl b))) c) := by
  have h := coeff_adjugate_epsBlock_core_unit Mᵀ ρ c z
  have e : adjugate (epsBlock M ρ) (Sum.inr z) (Sum.inl c) =
      adjugate (epsBlock Mᵀ ρ) (Sum.inl c) (Sum.inr z) := by
    rw [← epsBlock_transpose, ← Matrix.adjugate_transpose]; rfl
  have e2 : Mᵀ.toBlocks₁₁ = M.toBlocks₁₁ᵀ := by ext; rfl
  rw [e, h, e2, ← Matrix.adjugate_transpose]
  rfl

end SkewRibbonRecognition.Endpoints
