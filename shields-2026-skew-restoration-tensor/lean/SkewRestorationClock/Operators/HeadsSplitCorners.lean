/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Operators/HeadsSplitCorners.lean (nonspanning ribbon head inclusions (ribbonSelInclNonspanning))
import SkewRestorationClock.Operators.HeadsSplitInternal
import SkewRestorationClock.Operators.HeadsNeighborsBoth

/-!
# The corners `λ_i^±` of the internal split

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`sec:heads`, `eq:head-split`, `lem:neighbors`).

`lamP_mul`, `lamM_mul`: `λ_i^+ W(0) = [B_i^+ - A]_{0,w}` and `λ_i^- W(0) = [B_i^- - A^*]_{0,w}` for
every `HeadSplit`.  `delta_refl_of_star`: if `B_{M-i}^+ = (B_i^-)^*` and `X_{M-i} = -X_i^*` then
`λ_{M-i}^+ = λ_i^-`, `λ_{M-i}^- = λ_i^+`, so `δ_{M-i} = -δ_i`.  `internalSplit2` is `internalSplit`
with the deviations written out and the star duality for every `i ≤ M`.

Sorry-free.
-/

namespace SkewRestorationClock.Operators

open PowerSeries Matrix

variable {K : Type*} [Field K] {w : ℕ} {W : K⟦X⟧} {M : ℕ}

theorem lamP_mul (S : HeadSplit w W M) (i : ℕ) :
    S.lamP i * constantCoeff W = corner (S.Bp i - S.A) := by
  have h : S.Bp i - S.A = S.lamP i • E0 w W + S.X i := by rw [S.plus i]; abel
  rw [h]
  have e : corner (S.lamP i • E0 w W + S.X i) = S.lamP i * corner (E0 w W) + corner (S.X i) := by
    simp [corner, Matrix.add_apply, Matrix.smul_apply]
  rw [e, S.corner_X i, corner_E0, add_zero]

theorem lamM_mul (S : HeadSplit w W M) (i : ℕ) :
    S.lamM i * constantCoeff W = corner (S.Bm i - S.B) := by
  have h : S.Bm i - S.B = S.lamM i • E0 w W - S.X i := by
    rw [S.minus i]; unfold HeadSplit.B; abel
  rw [h]
  have e : corner (S.lamM i • E0 w W - S.X i) = S.lamM i * corner (E0 w W) - corner (S.X i) := by
    simp [corner, Matrix.sub_apply, Matrix.smul_apply]
  rw [e, S.corner_X i, corner_E0, sub_zero]

/-- **`δ_{M-i} = -δ_i` from the star duality.** -/
theorem delta_refl_of_star (hW : constantCoeff W ≠ 0) (S : HeadSplit w W M)
    (hstar : ∀ i, i ≤ M → S.Bp (M - i) = adj (gram w W) (S.Bm i)) :
    ∀ i, i ≤ M → S.delta (M - i) = -S.delta i := by
  have hGu := isUnit_det_gram (w := w) hW
  have hsym := gram_symm (w := w) W
  intro i hi
  have hi' : M - (M - i) = i := by omega
  have cB : corner S.B = corner S.A := by unfold HeadSplit.B; exact corner_adj hW S.A
  have a1 : S.lamP (M - i) = S.lamM i := by
    apply mul_right_cancel₀ hW
    rw [lamP_mul, lamM_mul, hstar i hi, corner_sub, corner_adj hW, corner_sub, cB]
  have b1 : S.lamM (M - i) = S.lamP i := by
    apply mul_right_cancel₀ hW
    have h := hstar (M - i) (by omega)
    rw [hi'] at h
    have h2 : S.Bm (M - i) = adj (gram w W) (S.Bp i) := by rw [h, adj_adj hGu hsym]
    rw [lamP_mul, lamM_mul, h2, corner_sub, corner_adj hW, corner_sub, cB]
  unfold HeadSplit.delta
  rw [a1, b1]; ring

theorem internalSplit2 {W : K⟦X⟧} (hW : constantCoeff W ≠ 0) (M : ℕ)
    (A : Matrix (Fin (w + 1)) (Fin (w + 1)) K)
    (Bp Bm : ℕ → Matrix (Fin (w + 1)) (Fin (w + 1)) K) (μ : ℕ → K)
    (hstar : ∀ i, 1 ≤ i → i < M → Bp (M - i) = adj (gram w W) (Bm i))
    (hpair : ∀ i, 1 ≤ i → i < M → Bp i + Bm i = A + adj (gram w W) A + μ i • E0 w W) :
    ∃ S : HeadSplit w W M, S.A = A ∧
      (∀ i, 1 ≤ i → i < M → S.Bp i = Bp i ∧ S.Bm i = Bm i) ∧
      (∀ i, S.X i = S.Bp i - A - (corner (S.Bp i - A) / constantCoeff W) • E0 w W) ∧
      S.X 0 = 0 ∧ S.X M = 0 ∧
      (∀ i, i ≤ M → S.X (M - i) = -adj (gram w W) (S.X i)) ∧
      (∀ i, i ≤ M → S.Bp (M - i) = adj (gram w W) (S.Bm i)) ∧
      (∀ i, ¬ (1 ≤ i ∧ i < M) → S.Bp i = A ∧ S.Bm i = adj (gram w W) A) := by
  classical
  have hGu := isUnit_det_gram (w := w) hW
  have hsym := gram_symm (w := w) W
  set Bp' : ℕ → Matrix (Fin (w + 1)) (Fin (w + 1)) K :=
    fun i => if 1 ≤ i ∧ i < M then Bp i else A with hBp'
  set Bm' : ℕ → Matrix (Fin (w + 1)) (Fin (w + 1)) K :=
    fun i => if 1 ≤ i ∧ i < M then Bm i else adj (gram w W) A with hBm'
  set μ' : ℕ → K := fun i => if 1 ≤ i ∧ i < M then μ i else 0 with hμ'
  have hp' : ∀ i, Bp' i + Bm' i = A + adj (gram w W) A + μ' i • E0 w W := by
    intro i
    by_cases h : 1 ≤ i ∧ i < M
    · simp only [hBp', hBm', hμ', if_pos h]; exact hpair i h.1 h.2
    · simp [hBp', hBm', hμ', if_neg h]
  have hs' : ∀ i, i ≤ M → Bp' (M - i) = adj (gram w W) (Bm' i) := by
    intro i hi
    by_cases h : 1 ≤ i ∧ i < M
    · have h2 : 1 ≤ M - i ∧ M - i < M := ⟨by omega, by omega⟩
      simp only [hBp', hBm', if_pos h, if_pos h2]; exact hstar i h.1 h.2
    · have h2 : ¬ (1 ≤ M - i ∧ M - i < M) := by omega
      simp only [hBp', hBm', if_neg h, if_neg h2, adj_adj hGu hsym]
  refine ⟨HeadSplit.ofHeads hW M A Bp' Bm' μ' hp', rfl, ?_, fun i => rfl, ?_, ?_, ?_, hs', ?_⟩
  · intro i h1 h2
    have h : 1 ≤ i ∧ i < M := ⟨h1, h2⟩
    exact ⟨by simp [HeadSplit.ofHeads, hBp', if_pos h], by simp [HeadSplit.ofHeads, hBm', if_pos h]⟩
  · have h : ¬ (1 ≤ 0 ∧ 0 < M) := by omega
    simp [HeadSplit.ofHeads, hBp', if_neg h, corner_sub]
  · have h : ¬ (1 ≤ M ∧ M < M) := by omega
    simp [HeadSplit.ofHeads, hBp', if_neg h, corner_sub]
  · intro i hi
    exact ofHeads_refl hW M A Bp' Bm' μ' hp' hs' hi
  · intro i h
    exact ⟨by simp [HeadSplit.ofHeads, hBp', if_neg h], by simp [HeadSplit.ofHeads, hBm', if_neg h]⟩

end SkewRestorationClock.Operators
