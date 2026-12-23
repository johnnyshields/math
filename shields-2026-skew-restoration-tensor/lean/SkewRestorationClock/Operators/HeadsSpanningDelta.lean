/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Operators/HeadsSpanningDelta.lean (nonspanning ribbon head inclusions (ribbonSelInclNonspanning))
import SkewRestorationClock.Operators.HeadsSplitCorners
import SkewRestorationClock.Operators.Tied2NeighborsA

/-!
# `prop:spanning` over the internal heads, with `lem:neighbors` from the `δ_s` term

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`sec:heads`, `lem:neighbors`, `prop:spanning`).

`prop_spanning_internal_delta`: for the split `internalSplit2` of the internal blocks, the diagonals
of every `T ΔX_j` vanish from the identities `hselfAll`, `hself`, `htri` and from the instances
`htr` of `eq:transverse` at `(j, 1, j + 1)` for the drivers of `R_0`, the vanishing `hX` of the
deviation at an internal head with a nonzero corner (`xzero_chartfree`) and `hboth` of
`lem:neighbors`.  `lem:neighbors` is `hnb_of_neighbors_delta` (`Tied2NeighborsA`: the `δ_s` term of
`eq:transverse` replaces the centralizer statement; `corner D = 0` holds for every reference,
`corner_D_zero`), `δ_{M-i} = -δ_i` is `delta_refl_of_star`, and `X_{M-i} = -X_i^*`, `X_0 = X_M = 0`
hold
by construction.

Sorry-free.
-/

namespace SkewRestorationClock.Operators

open PowerSeries Matrix

variable {K : Type*} [Field K] {w : ℕ}

theorem prop_spanning_internal_delta [CharZero K] [IsFormallyReal K] {W : K⟦X⟧} {M : ℕ}
    (hW : constantCoeff W ≠ 0) (A : Matrix (Fin (w + 1)) (Fin (w + 1)) K)
    (Bp Bm : ℕ → Matrix (Fin (w + 1)) (Fin (w + 1)) K) (μ : ℕ → K)
    (hstar : ∀ i, 1 ≤ i → i < M → Bp (M - i) = adj (gram w W) (Bm i))
    (hpair : ∀ i, 1 ≤ i → i < M → Bp i + Bm i = A + adj (gram w W) A + μ i • E0 w W)
    (u : K⟦X⟧) (hu : rhoRow w W ⬝ᵥ coeffVec w u = 0) :
    ∃ S : HeadSplit w W M, S.A = A ∧
      (∀ i, 1 ≤ i → i < M → S.Bp i = Bp i ∧ S.Bm i = Bm i) ∧
      ((∀ i, 1 ≤ i → i < M →
          (corner (Bp i - A) ≠ 0 ∨ corner (Bm i - adj (gram w W) A) ≠ 0) →
          Bp i - A - (corner (Bp i - A) / constantCoeff W) • E0 w W = 0) →
        (∀ j, 1 ≤ j → j + 1 < M → ∀ u' : K⟦X⟧, rhoRow w W ⬝ᵥ coeffVec w u' = 0 →
          Transverse S u' j 1 (j + 1)) →
        (∀ j, 1 ≤ j → j + 1 < M → S.X 1 ≠ 0 → S.X (j + 1) ≠ 0 → S.X (j + 1) = S.X 1) →
        (∀ x : K⟦X⟧, ∃ c : K, S.X 1 * S.U x + S.V x * S.X 1 +
          (2 : K) • (S.X 1 * mulMat w x * S.X 1) = c • E0 w W) →
        (∀ i, 1 ≤ i → i < M → ∃ c : K, S.X i * S.U u + S.V u * S.X i +
          (2 : K) • (S.X i * mulMat w u * S.X i) = c • E0 w W) →
        (∀ j < M, ∀ a b : Fin (w + 1), a < b → (mulMat w u * (S.X (j + 1) - S.X j)) a b = 0) →
        ∀ j < M, ∀ i, (mulMat w u * (S.X (j + 1) - S.X j)) i i = 0) := by
  obtain ⟨S, hA, hB, hXdef, h0, hM, hr, hstS, hout⟩ := internalSplit2 hW M A Bp Bm μ hstar hpair
  refine ⟨S, hA, hB, ?_⟩
  intro hX htr hboth hselfAll hself htri
  have hXc : ∀ i, (S.lamP i ≠ 0 ∨ S.lamM i ≠ 0) → S.X i = 0 := by
    intro i hi
    by_cases hint : 1 ≤ i ∧ i < M
    · have hBpi := (hB i hint.1 hint.2).1
      have hBmi := (hB i hint.1 hint.2).2
      have hBeq : S.B = adj (gram w W) A := by unfold HeadSplit.B; rw [hA]
      have hP := lamP_mul S i
      have hQ := lamM_mul S i
      rw [hBpi, hA] at hP
      rw [hBmi, hBeq] at hQ
      have hc : (corner (Bp i - A) ≠ 0 ∨ corner (Bm i - adj (gram w W) A) ≠ 0) := by
        rcases hi with h | h
        · left; rw [← hP]; exact mul_ne_zero h hW
        · right; rw [← hQ]; exact mul_ne_zero h hW
      rw [hXdef i, hBpi]
      exact hX i hint.1 hint.2 hc
    · obtain ⟨e1, e2⟩ := hout i hint
      exfalso
      have hP := lamP_mul S i
      have hQ := lamM_mul S i
      have hBeq : S.B = adj (gram w W) A := by unfold HeadSplit.B; rw [hA]
      rw [e1, hA, sub_self] at hP
      rw [e2, hBeq, sub_self] at hQ
      have c0 : corner (0 : Matrix (Fin (w + 1)) (Fin (w + 1)) K) = 0 := rfl
      rw [c0] at hP hQ
      rcases hi with h | h
      · exact h (by simpa [hW] using hP)
      · exact h (by simpa [hW] using hQ)
  have hδ := delta_refl_of_star hW S hstS
  have hnb := hnb_of_neighbors_delta hW S hXc (corner_D_zero hW S) hr hδ htr hboth u hu
  refine prop_spanning_assembled hW S u hu h0 hM ?_ hselfAll hself ?_ hnb htri
  · intro h1; exact hr 1 h1
  · intro j hj1 hj2; exact htr j hj1 hj2 u hu

end SkewRestorationClock.Operators
