/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.RibbonOrdinaryNoTailLinkJacobi
import SkewRestorationBash.Exit.RibbonOrdinaryNoTailLinkEmbed

/-!
# The pivot column of a board is the creation column

If a vector `y` with first entry one, supported on the column flags of a board, solves the board's
equation on every retained row except `t`, then it is the embedded `t`-column of the board's
inverse, scaled to have entry one at the column of position zero.
-/

open scoped Matrix

namespace SkewRestorationBash

variable {ι s K : Type*} [Fintype ι] [DecidableEq ι] [Fintype s] [DecidableEq s] [Field K]

/-- Uniqueness of the creation column: it is the normalized `t`-column of the inverse. -/
theorem creation_eq_pivot_column (M : Matrix ι ι K) (rows cols : s ↪ ι) (V : Matrix s s K)
    (hAV : M.submatrix rows cols * V = 1) (t bot : s) (hne : V bot t ≠ 0) (z₀ : ι)
    (hbot : cols bot = z₀) (y : ι → K) (hy0 : y z₀ = 1)
    (hsupp : ∀ a, a ∉ Set.range cols → y a = 0)
    (hrow : ∀ i, i ≠ t → (M *ᵥ y) (rows i) = 0) :
    y = fun a => ∑ j, if cols j = a then V j t / V bot t else 0 := by
  have hVA : V * M.submatrix rows cols = 1 := mul_eq_one_comm.mp hAV
  set A := M.submatrix rows cols with hA
  let z : s → K := fun j => y (cols j) - V j t / V bot t
  have hMy : ∀ i, (M *ᵥ y) (rows i) = ∑ j, M (rows i) (cols j) * y (cols j) := by
    intro i
    simp only [Matrix.mulVec, dotProduct]
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image cols))]
    · rw [Finset.sum_image (fun a _ b _ h => cols.injective h)]
    · intro a _ ha
      have : a ∉ Set.range cols := fun ⟨j, hj⟩ => ha (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, hj⟩)
      rw [hsupp a this, mul_zero]
  have hAz : ∀ i, i ≠ t → (A *ᵥ z) i = 0 := by
    intro i hi
    have h1 := hrow i hi
    rw [hMy] at h1
    have h2 : ∑ j, A i j * (V j t / V bot t) = 0 := by
      have := congrFun (congrFun hAV i) t
      rw [Matrix.mul_apply] at this
      have e : ∑ j, A i j * (V j t / V bot t) = (∑ j, A i j * V j t) / V bot t := by
        rw [Finset.sum_div]
        exact Finset.sum_congr rfl fun j _ => by ring
      rw [e, this, Matrix.one_apply_ne hi, zero_div]
    simp only [Matrix.mulVec, dotProduct, z, mul_sub, Finset.sum_sub_distrib]
    rw [h2, sub_zero]
    exact h1
  set lam := (A *ᵥ z) t with hlam
  have hAz' : A *ᵥ z = lam • Pi.single t 1 := by
    funext i
    by_cases hi : i = t
    · subst hi; simp [hlam]
    · simp [hAz i hi, Pi.single_apply, hi]
  have hz : z = lam • (fun j => V j t) := by
    calc z = (V * A) *ᵥ z := by rw [hVA, Matrix.one_mulVec]
      _ = V *ᵥ (A *ᵥ z) := by rw [Matrix.mulVec_mulVec]
      _ = _ := by
        rw [hAz', Matrix.mulVec_smul]
        congr 1
        funext j
        simp [Matrix.mulVec, dotProduct, Pi.single_apply]
  have hzb : z bot = 0 := by
    simp only [z, hbot, hy0, div_self hne, sub_self]
  have hlam0 : lam = 0 := by
    have := congrFun hz bot
    rw [hzb] at this
    simp only [Pi.smul_apply, smul_eq_mul] at this
    exact (mul_eq_zero.mp this.symm).resolve_right hne
  have hz0 : ∀ j, z j = 0 := fun j => by rw [congrFun hz j, hlam0]; simp
  funext a
  by_cases ha : a ∈ Set.range cols
  · obtain ⟨j, rfl⟩ := ha
    rw [Finset.sum_eq_single j]
    · rw [if_pos rfl]
      have := hz0 j
      simp only [z] at this
      exact sub_eq_zero.mp this
    · intro k _ hk
      rw [if_neg (fun h => hk (cols.injective h))]
    · intro h; exact absurd (Finset.mem_univ j) h
  · rw [hsupp a ha]
    symm
    apply Finset.sum_eq_zero
    intro j _
    rw [if_neg (fun h => ha ⟨j, h⟩)]

/-- The creation column is a multiple of the pivot column, without a normalization at the pivot. -/
theorem creation_eq_smul_pivot_column (M : Matrix ι ι K) (rows cols : s ↪ ι) (V : Matrix s s K)
    (hAV : M.submatrix rows cols * V = 1) (t c₀ : s) (z₀ : ι)
    (hc₀ : cols c₀ = z₀) (y : ι → K) (hy0 : y z₀ = 1)
    (hsupp : ∀ a, a ∉ Set.range cols → y a = 0)
    (hrow : ∀ i, i ≠ t → (M *ᵥ y) (rows i) = 0) :
    ∃ lam : K, V c₀ t * lam = 1 ∧
      y = fun a => ∑ j, if cols j = a then lam * V j t else 0 := by
  have hVA : V * M.submatrix rows cols = 1 := mul_eq_one_comm.mp hAV
  set A := M.submatrix rows cols with hA
  let yc : s → K := fun j => y (cols j)
  have hMy : ∀ i, (M *ᵥ y) (rows i) = (A *ᵥ yc) i := by
    intro i
    simp only [Matrix.mulVec, dotProduct, hA, Matrix.submatrix_apply, yc]
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image cols))]
    · rw [Finset.sum_image (fun a _ b _ h => cols.injective h)]
    · intro a _ ha
      have : a ∉ Set.range cols := fun ⟨j, hj⟩ => ha (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, hj⟩)
      rw [hsupp a this, mul_zero]
  set lam := (A *ᵥ yc) t with hlam
  have hAy : A *ᵥ yc = lam • Pi.single t 1 := by
    funext i
    by_cases hi : i = t
    · subst hi; simp [hlam]
    · rw [← hMy, hrow i hi]; simp [Pi.single_apply, hi]
  have hyc : yc = lam • (fun j => V j t) := by
    calc yc = (V * A) *ᵥ yc := by rw [hVA, Matrix.one_mulVec]
      _ = V *ᵥ (A *ᵥ yc) := by rw [Matrix.mulVec_mulVec]
      _ = _ := by
        rw [hAy, Matrix.mulVec_smul]
        congr 1
        funext j
        simp [Matrix.mulVec, dotProduct, Pi.single_apply]
  refine ⟨lam, ?_, ?_⟩
  · have := congrFun hyc c₀
    simp only [yc, hc₀, hy0, Pi.smul_apply, smul_eq_mul] at this
    rw [mul_comm]; exact this.symm
  · funext a
    by_cases ha : a ∈ Set.range cols
    · obtain ⟨j, rfl⟩ := ha
      rw [Finset.sum_eq_single j]
      · rw [if_pos rfl]
        have := congrFun hyc j
        simpa [yc] using this
      · intro k _ hk
        rw [if_neg (fun h => hk (cols.injective h))]
      · intro h; exact absurd (Finset.mem_univ j) h
    · rw [hsupp a ha]
      symm
      apply Finset.sum_eq_zero
      intro j _
      rw [if_neg (fun h => ha ⟨j, h⟩)]

end SkewRestorationBash
