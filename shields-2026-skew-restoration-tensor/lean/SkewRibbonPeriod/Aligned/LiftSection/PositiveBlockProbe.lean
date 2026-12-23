-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Aligned/LiftSection/PositiveBlockProbe.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Aligned/LiftSection/PositiveBlockProbe.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Aligned/LiftSection/PositiveBlockProbe.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Aligned.LiftSection.PositiveBlockKernel
import SkewRibbonPeriod.Aligned.LiftSection.PositiveDetProper
import SkewRibbonPeriod.Aligned.LiftSection.PositiveBlockIndex

/-!
# The top cofactors of a probe matrix with raw upper block

Formalizes `shields-2026-skew-ribbon-period.tex`, "A returned section realizes the whole
polynomial" (`prop:noncell-realization`, `eq:gradient-product`).

Let `Pj` be a profile whose first `c + 1` upper entries and first `c` lower entries are those of a
reference profile `P₁` shifted by `t`, with every other upper entry below every lower entry of the
block.  For a series `H` whose labels below `q` are raw, the evaluated Jacobi-Trudi matrix of `Pj`
has the top `(c+1) × c` block `blockMat` of the raw labels of `P₁`, and its cofactors in the block
rows satisfy `b_0 w_i = b_i w_0` against the signed minors `b` of `blockMat`
(`upper_ratio_probe`).

Sorry-free.
-/

namespace SkewRibbonPeriod

open PowerSeries SkewGluing Finset

variable {K : Type*} [Field K] [CharZero K]

/-- The raw-label block of a reference profile: `φ₀(h_{ξ_i - ζ_k})`, `i ≤ c`, `k < c`. -/
noncomputable def blockMat (φ₀ : Lambda →+* K) {m₁ : ℕ} (P₁ : Profile m₁) (c : ℕ)
    (hc : c ≤ m₁) : Matrix (Fin (c + 1)) (Fin c) K :=
  Matrix.of fun i k => φ₀ (hh (P₁.xi ⟨i, by have := i.2; omega⟩ - P₁.zeta ⟨k, by have := k.2; omega⟩))

/-- A series with raw labels below `q` evaluates `h_m` as `φ₀` does, for `m < q`. -/
theorem evalSeries_hh_low {φ₀ : Lambda →+* K} {H : K⟦X⟧} (hH : constantCoeff H = 1) {q : ℕ}
    (hlow : ∀ m, m < q → coeff m H = coeff m (rawSeries φ₀)) {m : ℤ} (hm : m < q) :
    evalSeries H (hh m) = φ₀ (hh m) := by
  rw [evalSeries_hh hH]
  by_cases h0 : m < 0
  · rw [if_pos h0, hh_of_neg h0, map_zero]
  · rw [if_neg h0]
    have h1 := hlow m.toNat (by omega)
    rw [h1, coeff_rawSeries]
    congr 2
    exact Int.toNat_of_nonneg (by omega)

/-- **The top cofactors of a probe matrix with raw upper block.** -/
theorem upper_ratio_probe {m₁ mj c : ℕ} (P₁ : Profile m₁) (Pj : Profile mj) (hc₁ : c ≤ m₁)
    (hcj : c ≤ mj) {q : ℕ} {A t : ℤ}
    (hbX : ∀ i : Fin (mj + 1), i.val < c + 1 ↔ A ≤ Pj.xi i)
    (hbY : ∀ k : Fin (mj + 1), k.val < c ↔ A ≤ Pj.zeta k)
    (hvX : ∀ (i : Fin (mj + 1)) (i' : Fin (m₁ + 1)), i.val = i'.val → i.val < c + 1 →
      Pj.xi i = P₁.xi i' + t)
    (hvY : ∀ (k : Fin (mj + 1)) (k' : Fin (m₁ + 1)), k.val = k'.val → k.val < c →
      Pj.zeta k = P₁.zeta k' + t)
    (hlab : ∀ i' k' : Fin (m₁ + 1), i'.val < c + 1 → k'.val < c →
      P₁.xi i' - P₁.zeta k' < q)
    (φ₀ : Lambda →+* K) {H : K⟦X⟧} (hH : constantCoeff H = 1)
    (hlow : ∀ m, m < q → coeff m H = coeff m (rawSeries φ₀))
    (hb0 : signedMinor (blockMat φ₀ P₁ c hc₁) 0 ≠ 0)
    (i₀ : Fin (mj + 1)) (hi₀ : i₀.val < c + 1) (istar : Fin (c + 1))
    (hist : Pj.xi i₀ = P₁.xi ⟨istar, by have := istar.2; omega⟩ + t) :
    signedMinor (blockMat φ₀ P₁ c hc₁) 0 *
        ((-1 : K) ^ (i₀ : ℕ) *
          (((jtMatrix Pj.xi Pj.zeta).map (evalSeries H)).submatrix i₀.succAbove
            (Fin.last _).succAbove).det) =
      signedMinor (blockMat φ₀ P₁ c hc₁) istar *
        (((jtMatrix Pj.xi Pj.zeta).map (evalSeries H)).submatrix
          (0 : Fin (mj + 1)).succAbove (Fin.last _).succAbove).det := by
  set M : Matrix (Fin (mj + 1)) (Fin (mj + 1)) K := (jtMatrix Pj.xi Pj.zeta).map (evalSeries H)
    with hM
  set M' : Matrix (Fin (mj + 1)) (Fin mj) K := M.submatrix id (Fin.last mj).succAbove with hM'
  have hz : ∀ (i : Fin (mj + 1)) (k : Fin mj), c < (i : ℕ) → (k : ℕ) < c → M' i k = 0 := by
    intro i k hi hk
    have h1 : ¬ A ≤ Pj.xi i := fun h => by have := (hbX i).2 h; omega
    have h2 : A ≤ Pj.zeta ((Fin.last mj).succAbove k) := by
      rw [← hbY]; simp [Fin.succAbove_last, hk]
    have h3 : Pj.xi i - Pj.zeta ((Fin.last mj).succAbove k) < 0 := by omega
    simp only [hM', hM, Matrix.submatrix_apply, Matrix.map_apply, jtMatrix, Matrix.of_apply, id]
    rw [evalSeries_hh hH, if_pos h3]
  have hblk : M'.submatrix (Fin.castLE (by omega : c + 1 ≤ mj + 1)) (Fin.castLE hcj) =
      blockMat φ₀ P₁ c hc₁ := by
    ext i k
    simp only [hM', hM, Matrix.submatrix_apply, Matrix.map_apply, jtMatrix, Matrix.of_apply, id,
      blockMat, Fin.succAbove_last]
    have e1 := hvX (Fin.castLE (by omega : c + 1 ≤ mj + 1) i)
      ⟨i, by have := i.2; omega⟩ rfl (by simp only [Fin.val_castLE]; exact i.2)
    have e2 := hvY (Fin.castSucc (Fin.castLE hcj k)) ⟨k, by have := k.2; omega⟩ (by simp)
      (by simp)
    rw [e1, e2]
    have := evalSeries_hh_low hH hlow (m := P₁.xi ⟨i, by have := i.2; omega⟩ -
      P₁.zeta ⟨k, by have := k.2; omega⟩ ) (hlab _ _ (by have := i.2; simp; omega) (by have := k.2; simp))
    rw [← this]
    congr 2
    ring
  rw [← hblk] at hb0
  have key := signedMinors_topBlock hcj M' hz hb0 ⟨i₀, hi₀⟩
  have hi : ⟨i₀, hi₀⟩ = istar := by
    have e1 := hvX i₀ ⟨i₀, by omega⟩ rfl hi₀
    have : P₁.xi ⟨(⟨i₀, hi₀⟩ : Fin (c + 1)), by omega⟩ = P₁.xi ⟨istar, by have := istar.2; omega⟩ := by
      simp only
      omega
    have := P₁.xi_strictAnti.injective this
    exact Fin.ext (by simpa using congrArg Fin.val this)
  rw [hblk, hi] at key
  have hc0 : (Fin.castLE (by omega : c + 1 ≤ mj + 1) istar) = i₀ := by
    ext; have := congrArg Fin.val hi; simp at this ⊢; omega
  rw [hc0] at key
  have hc00 : (Fin.castLE (by omega : c + 1 ≤ mj + 1) (0 : Fin (c + 1))) = (0 : Fin (mj + 1)) := rfl
  rw [hc00] at key
  have e0 : signedMinor M' 0 = (M.submatrix (0 : Fin (mj + 1)).succAbove
      (Fin.last mj).succAbove).det := by
    simp [signedMinor, hM']
  have ei : signedMinor M' i₀ = (-1 : K) ^ (i₀ : ℕ) *
      (M.submatrix i₀.succAbove (Fin.last mj).succAbove).det := rfl
  rw [ei, e0] at key
  linear_combination key

end SkewRibbonPeriod
