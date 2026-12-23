-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/ToepLowBlockG.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/ToepLowBlockG.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/ToepLowBlockG.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.MixedEllLowBlock
import SkewRibbonRecognition.Cofaces.MixedBaselineDet
import SkewRibbonRecognition.Cofaces.RowRecordGen
import SkewRibbonRecognition.Cofaces.CofaceBlocks

/-!
# A low column of the right coframe depends only on the low block

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:mixed-native`: for a Jacobi-Trudi matrix
`D₀ = (h(B₀ b - C₀ c))` whose low-row/high-column block vanishes, the entry of `D₀⁻¹ z` at a low
column, with `z_b = h(B₀ b)`, is read from the low-low block alone:
`(D₀⁻¹ z)_σ = ∑_i (JT(low rows, low cols)⁻¹)_{j i} h(low row i)`.

* `invMulVec_low`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open Matrix SkewGluing

variable {K : Type*} [Field K] {k : ℕ}

theorem invMulVec_low (h : ℤ → K) (B₀ C₀ : Fin k → ℤ) (hB : Function.Injective B₀)
    (hC : Function.Injective C₀) (v : ℤ) (hlo : ∀ b, B₀ b ≤ v ↔ C₀ b ≤ v)
    (hzero : ∀ b c, B₀ b ≤ v → ¬ C₀ c ≤ v → h (B₀ b - C₀ c) = 0)
    (hdet : (jtG h B₀ C₀).det ≠ 0)
    {n : ℕ} (hnr : (lowVals B₀ v).card = n) (hnc : (lowVals C₀ v).card = n)
    (σ : Fin k) (hσ : C₀ σ ≤ v) (j : Fin n) (hj : decEnum (lowVals C₀ v) hnc j = C₀ σ) :
    ((jtG h B₀ C₀)⁻¹ *ᵥ fun b => h (B₀ b)) σ =
      ∑ i : Fin n, (jtG h (decEnum (lowVals B₀ v) hnr) (decEnum (lowVals C₀ v) hnc))⁻¹ j i *
        h (decEnum (lowVals B₀ v) hnr i) := by
  classical
  set D0 := jtG h B₀ C₀ with hD0
  -- the block-triangular vanishing of the inverse
  let f : Fin k → ℕ := fun x => if B₀ x ≤ v then 1 else 0
  have htri : Matrix.BlockTriangular D0 f := by
    intro x y hxy
    simp only [f] at hxy
    by_cases hy : B₀ y ≤ v
    · rw [if_pos hy] at hxy; split_ifs at hxy <;> omega
    · by_cases hx : B₀ x ≤ v
      · simp only [hD0, jtG, Matrix.of_apply]
        exact hzero x y hx (fun h'' => hy ((hlo y).mpr h''))
      · rw [if_neg hy, if_neg hx] at hxy; omega
  letI : Invertible D0 := Matrix.invertibleOfIsUnitDet D0 (isUnit_iff_ne_zero.mpr hdet)
  have hinvtri := Matrix.blockTriangular_inv_of_blockTriangular htri
  have hz : ∀ y : Fin k, ¬ B₀ y ≤ v → D0⁻¹ σ y = 0 := by
    intro y hy
    apply hinvtri
    have hσ' : B₀ σ ≤ v := (hlo σ).mpr hσ
    simp only [f]; rw [if_neg hy, if_pos hσ']; exact Nat.zero_lt_one
  have hrow : ∀ x, x ∈ lowVals B₀ v → ∃ y : Fin k, B₀ y = x ∧ B₀ y ≤ v := fun x hx =>
    (mem_lowVals B₀ v x).mp hx
  choose bi hbi1 hbi2 using fun i : Fin n => hrow _ (decEnum_mem (lowVals B₀ v) hnr i)
  have hbi_inj : Function.Injective bi := fun i i' hii => by
    have := hbi1 i; rw [hii, hbi1 i'] at this
    exact (decEnum_strictAnti _ hnr).injective this.symm
  -- split the sum over `b` into low and high
  simp only [Matrix.mulVec, dotProduct]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun b => B₀ b ≤ v)]
  rw [Finset.sum_eq_zero (s := Finset.univ.filter fun b => ¬ B₀ b ≤ v)
    (fun y hy => by rw [hz y (Finset.mem_filter.mp hy).2, zero_mul]), add_zero]
  -- reindex the low part by `bi`
  have himg : Finset.univ.image bi = Finset.univ.filter fun b => B₀ b ≤ v := by
    ext b
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter]
    constructor
    · rintro ⟨i, rfl⟩; exact hbi2 i
    · intro hb
      have hmem : B₀ b ∈ lowVals B₀ v := (mem_lowVals B₀ v _).mpr ⟨b, rfl, hb⟩
      obtain ⟨i, hi⟩ := exists_decEnum (lowVals B₀ v) hnr hmem
      exact ⟨i, hB (by rw [hbi1 i, hi])⟩
  rw [← himg, Finset.sum_image (fun a _ b _ hab => hbi_inj hab)]
  refine Finset.sum_congr rfl fun i _ => ?_
  show D0⁻¹ σ (bi i) * h (B₀ (bi i)) = _
  rw [hbi1 i, hD0]
  rw [jtG_lowBlock_inv h B₀ C₀ hB hC v hlo hzero hdet hnr hnc σ (bi i) hσ (hbi2 i) i j
    (hbi1 i).symm hj]

/-- **Two profiles with the same low block have the same low right-coframe coordinate.** -/
theorem cofaceGK_low_eq (h : ℤ → K) (hneg : ∀ m < 0, h m = 0) {m m' : ℕ}
    (Q : Profile m) (Q' : Profile m') (v : ℤ)
    (hdet : (jtK h (properRows Q) (properCols Q)).det ≠ 0)
    (hdet' : (jtK h (properRows Q') (properCols Q')).det ≠ 0)
    (hlo : ∀ b, properRows Q b ≤ v ↔ properCols Q b ≤ v)
    (hlo' : ∀ b, properRows Q' b ≤ v ↔ properCols Q' b ≤ v)
    (hrows : lowVals (properRows Q) v = lowVals (properRows Q') v)
    (hcols : lowVals (properCols Q) v = lowVals (properCols Q') v)
    (j : Fin m) (j' : Fin m') (hj : properCols Q j = properCols Q' j')
    (hjv : properCols Q j ≤ v) :
    cofaceGK h Q j = cofaceGK h Q' j' := by
  classical
  have hBi : Function.Injective (properRows Q) := (properRows_strictAnti Q).injective
  have hCi : Function.Injective (properCols Q) := (properCols_strictAnti Q).injective
  have hBi' : Function.Injective (properRows Q') := (properRows_strictAnti Q').injective
  have hCi' : Function.Injective (properCols Q') := (properCols_strictAnti Q').injective
  have hz : ∀ {mm : ℕ} (R : Fin mm → ℤ) (C : Fin mm → ℤ) (b c : Fin mm), R b ≤ v → ¬ C c ≤ v →
      h (R b - C c) = 0 := fun R C b c hb hc => hneg _ (by omega)
  have hcardQ : (lowVals (properRows Q) v).card = (lowVals (properCols Q) v).card := by
    rw [lowVals_card _ hBi, lowVals_card _ hCi]
    exact Fintype.card_congr (Equiv.subtypeEquivRight hlo)
  have hcardQ' : (lowVals (properRows Q') v).card = (lowVals (properCols Q') v).card := by
    rw [lowVals_card _ hBi', lowVals_card _ hCi']
    exact Fintype.card_congr (Equiv.subtypeEquivRight hlo')
  set n := (lowVals (properRows Q) v).card with hn
  have hnr : (lowVals (properRows Q) v).card = n := rfl
  have hnc : (lowVals (properCols Q) v).card = n := hcardQ.symm
  have hnr' : (lowVals (properRows Q') v).card = n := by rw [← hrows]
  have hnc' : (lowVals (properCols Q') v).card = n := by rw [← hcols]; exact hnc
  have hjmem : properCols Q j ∈ lowVals (properCols Q) v :=
    (mem_lowVals _ v _).mpr ⟨j, rfl, hjv⟩
  obtain ⟨jj, hjj⟩ := exists_decEnum (lowVals (properCols Q) v) hnc hjmem
  have hjv' : properCols Q' j' ≤ v := hj ▸ hjv
  have hjj' : decEnum (lowVals (properCols Q') v) hnc' jj = properCols Q' j' := by
    rw [← hj, ← hjj]; exact congrFun (decEnum_congr hnc' hnc hcols.symm) jj
  have e1 := invMulVec_low h (properRows Q) (properCols Q) hBi hCi v hlo (hz _ _) hdet hnr hnc j
    hjv jj hjj
  have e2 := invMulVec_low h (properRows Q') (properCols Q') hBi' hCi' v hlo' (hz _ _) hdet' hnr'
    hnc' j' hjv' jj hjj'
  have hrr : decEnum (lowVals (properRows Q') v) hnr' = decEnum (lowVals (properRows Q) v) hnr :=
    decEnum_congr hnr' hnr hrows.symm
  have hcc : decEnum (lowVals (properCols Q') v) hnc' = decEnum (lowVals (properCols Q) v) hnc :=
    decEnum_congr hnc' hnc hcols.symm
  rw [hrr, hcc] at e2
  unfold cofaceGK
  have : ((jtK h (properRows Q) (properCols Q))⁻¹ *ᵥ fun i => h (properRows Q i)) j =
      ((jtK h (properRows Q') (properCols Q'))⁻¹ *ᵥ fun i => h (properRows Q' i)) j' := by
    exact e1.trans e2.symm
  rw [this]

end SkewRibbonRecognition
