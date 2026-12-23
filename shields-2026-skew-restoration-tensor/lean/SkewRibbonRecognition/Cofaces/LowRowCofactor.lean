-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/LowRowCofactor.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/LowRowCofactor.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/LowRowCofactor.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.MixedNormalization

/-!
# The first-order inverse of a one-period block is a cofactor

Formalizes `shields-2026-skew-ribbon-recognition.tex`, section "Finite comparisons on actual
composition charts" (`sec:comparison`, `ph:mixed-native`, the row reader at an actual row): the
nonvanishing of the one-period response `[u^1] ℓ_b` of the mixed row record
`ℓ = e_s^T D(u)^{-1}`, `D(u) = D_0 + u D_1 + ⋯`, at every native row.

`[u^1] D(u)^{-1} = -D_0^{-1} D_1 D_0^{-1}`.  With native rows `B` and columns `C` in `[0, r)`, the
two-period board `M = JT((r + B) ∪ B, (r + C) ∪ C)` is block upper triangular with diagonal blocks
`D_0` and corner `D_1`, so `-D_0^{-1} D_1 D_0^{-1}` is the corner of `M^{-1}`: an entry of the
inverse of a Jacobi–Trudi matrix at the column `r + c` and the row `b`, with `b < r + c`.  Such an
entry is a signed cofactor over `det M`, and deleting a row below a deleted column keeps the two
lists interlaced, so the cofactor is a nonzero skew Schur function.

* `jtF_inv_ne_zero`: for strictly decreasing interlaced lists, `(JT(ξ, ζ)^{-1})_{p, q} ≠ 0` whenever
  `ξ_q < ζ_p`.
* `jtF_twoPeriod_blocks`: the two-period board in block form.
* `first_order_inverse_ne_zero`: every entry of `D_0^{-1} D_1 D_0^{-1}` is nonzero, for interlaced
  strictly decreasing native lists in `[0, r)`.

**Differs from the paper's route.**  The paper reads `[u^1] ℓ_b` as `η C_{N_J - b}`, a coframe
coordinate of `J`; at a low mark row `b < v` with `t > 0` that identity fails
(`scripts/check_mixed_coframe_legal_marks.py`).  The nonvanishing is proved here directly, over
`Λ`, at every native row and every column.

Sorry-free.
-/

namespace SkewRibbonRecognition

open Matrix SkewGluing

/-- **An inverse entry of an interlaced Jacobi–Trudi matrix is nonzero** when the deleted row lies
below the deleted column. -/
theorem jtF_inv_ne_zero {m : ℕ} {ξ ζ : Fin (m + 1) → ℤ} (hξ : StrictAnti ξ) (hζ : StrictAnti ζ)
    (hle : ∀ i, ζ i ≤ ξ i) (p q : Fin (m + 1)) (hpq : ξ q < ζ p) : (jtF ξ ζ)⁻¹ p q ≠ 0 := by
  have hpq' : p ≤ q := by
    by_contra h
    push Not at h
    have := hζ h
    have := hle q
    omega
  have hdet := det_jtF_ne_zero hξ hζ hle
  rw [Matrix.inv_def, Matrix.smul_apply, adjugate_fin_succ_eq_det_submatrix, Ring.inverse_eq_inv',
    smul_eq_mul]
  refine mul_ne_zero (inv_ne_zero hdet) (mul_ne_zero (pow_ne_zero _ (by norm_num)) ?_)
  have e : (jtF ξ ζ).submatrix q.succAbove p.succAbove =
      jtF (fun i => ξ (q.succAbove i)) (fun j => ζ (p.succAbove j)) := by
    ext i j; simp [jtF, jtMatrix]
  rw [e]
  refine det_jtF_ne_zero (hξ.comp_strictMono (Fin.strictMono_succAbove q))
    (hζ.comp_strictMono (Fin.strictMono_succAbove p)) fun i => ?_
  -- deleting the row `q` below the column `p` keeps the lists interlaced
  by_cases hip : i.castSucc < p
  · rw [Fin.succAbove_of_castSucc_lt _ _ hip,
      Fin.succAbove_of_castSucc_lt _ _ (lt_of_lt_of_le hip hpq')]
    exact hle _
  · push Not at hip
    rw [Fin.succAbove_of_le_castSucc _ _ hip]
    by_cases hiq : i.castSucc < q
    · rw [Fin.succAbove_of_castSucc_lt _ _ hiq]
      exact (hζ i.castSucc_lt_succ).le.trans (hle _)
    · push Not at hiq
      rw [Fin.succAbove_of_le_castSucc _ _ hiq]
      exact hle _

section TwoPeriod

variable {k : ℕ} (B C : Fin k → ℤ) (r : ℤ)

/-- The rows of the two-period board, decreasing: `r + B`, then `B`. -/
def twoRows : Fin (k + k) → ℤ := Fin.append (fun i => r + B i) B

/-- The columns of the two-period board, decreasing: `r + C`, then `C`. -/
def twoCols : Fin (k + k) → ℤ := Fin.append (fun j => r + C j) C

variable {B C r}

@[simp] theorem twoRows_left (i : Fin k) : twoRows B r (Fin.castAdd k i) = r + B i := by
  simp [twoRows]

@[simp] theorem twoRows_right (i : Fin k) : twoRows B r (Fin.natAdd k i) = B i := by
  unfold twoRows; exact Fin.append_right _ _ i

@[simp] theorem twoCols_left (j : Fin k) : twoCols C r (Fin.castAdd k j) = r + C j := by
  simp [twoCols]

@[simp] theorem twoCols_right (j : Fin k) : twoCols C r (Fin.natAdd k j) = C j := by
  unfold twoCols; exact Fin.append_right _ _ j

theorem twoPeriod_strictAnti {L : Fin k → ℤ} (hL : StrictAnti L) (h0 : ∀ i, 0 ≤ L i)
    (hr : ∀ i, L i < r) : StrictAnti (Fin.append (fun i => r + L i) L) := by
  intro i j hij
  induction i using Fin.addCases with
  | left i =>
    induction j using Fin.addCases with
    | left j =>
      simp only [Fin.append_left]
      have := hL (show i < j from Fin.lt_def.mpr (by simpa using Fin.lt_def.mp hij)); omega
    | right j =>
      rw [Fin.append_left, Fin.append_right]
      have := h0 i; have := hr j; omega
  | right i =>
    induction j using Fin.addCases with
    | left j =>
      exfalso
      have := Fin.lt_def.mp hij
      simp at this; omega
    | right j =>
      rw [Fin.append_right, Fin.append_right]
      exact hL (show i < j from Fin.lt_def.mpr (by simpa using Fin.lt_def.mp hij))

/-- **The two-period board in block form**: `[[D_0, D_1], [0, D_0]]` with `D_0 = JT(B, C)` and
`D_1 = JT(r + B, C)`. -/
theorem jtF_twoPeriod_blocks (hB : ∀ i, B i < r) (hC : ∀ j, 0 ≤ C j) :
    (jtF (twoRows B r) (twoCols C r)).submatrix finSumFinEquiv finSumFinEquiv =
      fromBlocks (jtF B C) (jtF (fun i => r + B i) C) 0 (jtF B C) := by
  ext (i | i) (j | j)
  · simp only [submatrix_apply, finSumFinEquiv_apply_left, jtF, jtMatrix, map_apply, of_apply,
      twoRows_left, twoCols_left, fromBlocks_apply₁₁, add_sub_add_left_eq_sub]
  · simp only [submatrix_apply, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, jtF,
      jtMatrix, map_apply, of_apply, twoRows_left, twoCols_right, fromBlocks_apply₁₂]
  · have : B i - (r + C j) < 0 := by have := hB i; have := hC j; omega
    simp only [submatrix_apply, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, jtF,
      jtMatrix, map_apply, of_apply, twoRows_right, twoCols_left, fromBlocks_apply₂₁,
      Matrix.zero_apply, hh_of_neg this, map_zero]
  · simp only [submatrix_apply, finSumFinEquiv_apply_right, jtF, jtMatrix, map_apply, of_apply,
      twoRows_right, twoCols_right, fromBlocks_apply₂₂]

/-- **`[u^1] D(u)^{-1}` has no zero entry.**  For strictly decreasing interlaced native lists
`B`, `C` in `[0, r)`, every entry of `D_0^{-1} D_1 D_0^{-1}` is nonzero over the fraction field
of `Λ`, with `D_0 = JT(B, C)` and `D_1 = JT(r + B, C)`. -/
theorem first_order_inverse_ne_zero (hBa : StrictAnti B) (hCa : StrictAnti C)
    (hle : ∀ i, C i ≤ B i) (hB : ∀ i, B i < r) (hC : ∀ j, 0 ≤ C j) (σ β : Fin k) :
    ((jtF B C)⁻¹ * jtF (fun i => r + B i) C * (jtF B C)⁻¹) σ β ≠ 0 := by
  have hB0 : ∀ i, 0 ≤ B i := fun i => (hC i).trans (hle i)
  have hD : (jtF B C).det ≠ 0 := det_jtF_ne_zero hBa hCa hle
  have hDu : IsUnit (jtF B C) := (isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hD)
  have hR := twoPeriod_strictAnti hBa hB0 hB
  have hCC := twoPeriod_strictAnti hCa hC fun j => (hle j).trans_lt (hB j)
  have hRC : ∀ i, twoCols C r i ≤ twoRows B r i := fun i => by
    induction i using Fin.addCases with
    | left i => rw [twoCols_left, twoRows_left]; have := hle i; omega
    | right i => rw [twoCols_right, twoRows_right]; exact hle i
  have hinv := inv_fromBlocks_zero₂₁_of_isUnit_iff (jtF B C) (jtF (fun i => r + B i) C) (jtF B C)
    ⟨fun _ => hDu, fun _ => hDu⟩
  have hentry : -((jtF B C)⁻¹ * jtF (fun i => r + B i) C * (jtF B C)⁻¹) σ β =
      (jtF (twoRows B r) (twoCols C r))⁻¹ (finSumFinEquiv (Sum.inl σ))
        (finSumFinEquiv (Sum.inr β)) := by
    have h1 : (jtF (twoRows B r) (twoCols C r))⁻¹ (finSumFinEquiv (Sum.inl σ))
        (finSumFinEquiv (Sum.inr β)) = ((jtF (twoRows B r) (twoCols C r)).submatrix
          finSumFinEquiv finSumFinEquiv)⁻¹ (Sum.inl σ) (Sum.inr β) := by
      rw [inv_submatrix_equiv]; rfl
    rw [h1, jtF_twoPeriod_blocks hB hC, hinv, fromBlocks_apply₁₂, Matrix.neg_apply]
  intro h0
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by have := σ.isLt; omega⟩
  have hk : k' + 1 + (k' + 1) = (k' + k' + 1) + 1 := by omega
  have hne : (jtF (twoRows B r) (twoCols C r))⁻¹ (finSumFinEquiv (Sum.inl σ))
      (finSumFinEquiv (Sum.inr β)) ≠ 0 := by
    have key : ∀ {n : ℕ} (hn : k' + 1 + (k' + 1) = n + 1) (ξ ζ : Fin (k' + 1 + (k' + 1)) → ℤ),
        StrictAnti ξ → StrictAnti ζ → (∀ i, ζ i ≤ ξ i) → ∀ p q, ξ q < ζ p →
          (jtF ξ ζ)⁻¹ p q ≠ 0 := by
      intro n hn ξ ζ h1 h2 h3 p q h4
      obtain rfl : n = k' + 1 + k' := by omega
      exact jtF_inv_ne_zero h1 h2 h3 p q h4
    refine key hk _ _ hR hCC hRC _ _ ?_
    simp only [finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, Fin.append_left,
      Fin.append_right]
    have := hB β; have := hC σ; omega
  rw [← hentry, h0, neg_zero] at hne
  exact hne rfl

end TwoPeriod

end SkewRibbonRecognition
