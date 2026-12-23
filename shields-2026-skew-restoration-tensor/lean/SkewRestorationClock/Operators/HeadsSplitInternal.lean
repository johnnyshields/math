/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Operators/HeadsSplitInternal.lean (nonspanning ribbon head inclusions (ribbonSelInclNonspanning))
import SkewRestorationClock.Operators.HeadsAssemble
import SkewRestorationClock.Operators.HeadsReflect

/-!
# The head split over the internal heads

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`sec:heads`, `eq:head-split`, `lem:neighbors`, `prop:spanning`): the deviations `X_i` are
defined for the internal heads `1 ≤ i < M`, and the boundary values are `X_0 = X_M = 0`.

`internalSplit`: given the references `A`, `A^*`, the blocks `B_i^±` at the internal indices with
the
star duality `B_{M-i}^+ = (B_i^-)^*` and the paired sums `A + A^* + μ_i E_0` there, the family
`B_i^+ := A`, `B_i^- := A^*` outside the internal range extends it to a `HeadSplit` whose deviations
at `0` and `M` are zero by construction and whose reflection `X_{M-i} = -X_i^*` holds for every
`i ≤ M`.  The deviations at the internal indices are those of `HeadSplit.ofHeads` for the actual
blocks.  `prop_spanning_internal` is `prop_spanning_assembled` for this split, with `h0`, `hM`,
`hrefl` discharged.

Sorry-free.
-/

namespace SkewRestorationClock.Operators

open PowerSeries Matrix

variable {K : Type*} [Field K] {w : ℕ}

theorem internalSplit {W : K⟦X⟧} (hW : constantCoeff W ≠ 0) (M : ℕ)
    (A : Matrix (Fin (w + 1)) (Fin (w + 1)) K)
    (Bp Bm : ℕ → Matrix (Fin (w + 1)) (Fin (w + 1)) K) (μ : ℕ → K)
    (hstar : ∀ i, 1 ≤ i → i < M → Bp (M - i) = adj (gram w W) (Bm i))
    (hpair : ∀ i, 1 ≤ i → i < M → Bp i + Bm i = A + adj (gram w W) A + μ i • E0 w W) :
    ∃ S : HeadSplit w W M, S.A = A ∧
      (∀ i, 1 ≤ i → i < M → S.Bp i = Bp i ∧ S.Bm i = Bm i) ∧ S.X 0 = 0 ∧ S.X M = 0 ∧
      (∀ i, i ≤ M → S.X (M - i) = -adj (gram w W) (S.X i)) := by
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
  refine ⟨HeadSplit.ofHeads hW M A Bp' Bm' μ' hp', rfl, ?_, ?_, ?_, ?_⟩
  · intro i h1 h2
    have h : 1 ≤ i ∧ i < M := ⟨h1, h2⟩
    exact ⟨by simp [HeadSplit.ofHeads, hBp', if_pos h], by simp [HeadSplit.ofHeads, hBm', if_pos h]⟩
  · have h : ¬ (1 ≤ 0 ∧ 0 < M) := by omega
    simp [HeadSplit.ofHeads, hBp', if_neg h, corner_sub]
  · have h : ¬ (1 ≤ M ∧ M < M) := by omega
    simp [HeadSplit.ofHeads, hBp', if_neg h, corner_sub]
  · intro i hi
    exact ofHeads_refl hW M A Bp' Bm' μ' hp' hs' hi

/-- **`prop:spanning` over the internal heads.**  `prop_spanning_assembled` for the split of
`internalSplit`: `h0`, `hM` and the reflection hold by construction; the remaining inputs concern
the
internal deviations (`htri` at `j = 0`, `M - 1` is a statement on `X_1`, `X_{M-1}` alone). -/
theorem prop_spanning_internal [CharZero K] [IsFormallyReal K] {W : K⟦X⟧} {M : ℕ}
    (hW : constantCoeff W ≠ 0) (A : Matrix (Fin (w + 1)) (Fin (w + 1)) K)
    (Bp Bm : ℕ → Matrix (Fin (w + 1)) (Fin (w + 1)) K) (μ : ℕ → K)
    (hstar : ∀ i, 1 ≤ i → i < M → Bp (M - i) = adj (gram w W) (Bm i))
    (hpair : ∀ i, 1 ≤ i → i < M → Bp i + Bm i = A + adj (gram w W) A + μ i • E0 w W)
    (u : K⟦X⟧) (hu : rhoRow w W ⬝ᵥ coeffVec w u = 0) :
    ∃ S : HeadSplit w W M, S.A = A ∧
      (∀ i, 1 ≤ i → i < M → S.Bp i = Bp i ∧ S.Bm i = Bm i) ∧
      ((∀ x : K⟦X⟧, ∃ c : K, S.X 1 * S.U x + S.V x * S.X 1 +
        (2 : K) • (S.X 1 * mulMat w x * S.X 1) = c • E0 w W) →
      (∀ i, 1 ≤ i → i < M → ∃ c : K, S.X i * S.U u + S.V u * S.X i +
        (2 : K) • (S.X i * mulMat w u * S.X i) = c • E0 w W) →
      (∀ j, 1 ≤ j → j + 1 < M → ∃ c : K, S.X (j + 1) * S.U u + S.V u * S.X j +
        (2 : K) • (S.X (j + 1) * mulMat w u * S.X j) +
        (S.D * mulMat w (act (S.X 1) u) - mulMat w (act (S.X 1) u) * S.D) +
        (2 : K) • (S.X (j + 1) * mulMat w (act (S.X 1) u)) -
        (2 : K) • (mulMat w (act (S.X 1) u) * S.X j) +
        S.delta (j + 1) • (E0 w W * (mulMat w u * S.X j + mulMat w (act (S.X 1) u))) +
        S.delta j • ((S.X (j + 1) * mulMat w u - mulMat w (act (S.X 1) u)) * E0 w W) =
        c • E0 w W) →
      (∀ j, 1 ≤ j → j + 1 < M →
        S.delta (j + 1) * (bVal S u j + bVal S u 1) +
          S.delta j * (bVal S u (j + 1) - bVal S u 1) = 0) →
      (∀ j < M, ∀ a b : Fin (w + 1), a < b → (mulMat w u * (S.X (j + 1) - S.X j)) a b = 0) →
      ∀ j < M, ∀ i, (mulMat w u * (S.X (j + 1) - S.X j)) i i = 0) := by
  obtain ⟨S, hA, hB, h0, hM, hr⟩ := internalSplit hW M A Bp Bm μ hstar hpair
  refine ⟨S, hA, hB, ?_⟩
  intro hselfAll hself htrans hnb htri
  refine prop_spanning_assembled hW S u hu h0 hM ?_ hselfAll hself htrans hnb htri
  intro h1
  exact hr 1 h1

end SkewRestorationClock.Operators
