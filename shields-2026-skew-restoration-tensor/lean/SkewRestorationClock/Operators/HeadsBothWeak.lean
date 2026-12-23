/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Operators/HeadsBothWeak.lean (spanning ribbon head inclusions)
import SkewRestorationClock.Operators.Tied2NeighborsA

/-!
# `lem:neighbors` with the hypotheses of its third case

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`sec:heads`, `lem:neighbors`): "If \(\delta_s \ne 0\) then \(b_{s+1} = b_1\), \(b_{s-1} = -b_1\)".

`hnb_of_neighbors_delta` takes the third case as `hboth : X_1 ≠ 0 → X_{j+1} ≠ 0 → X_{j+1} = X_1` for
every `j`.  The paper proves it only for an index `s` with `δ_s ≠ 0` (so that `s` spans and `X_s =
0`),
for the two doubly nonspanning end sites `1` and `s + 1`.  `hnb_of_neighbors_delta_w` takes exactly
that:
`hboth` with the extra hypothesis `δ_j ≠ 0`.  The old statement is the corollary with the hypothesis
dropped.

Sorry-free.
-/

namespace SkewRestorationClock.Operators

open PowerSeries Matrix

variable {K : Type*} [Field K] {w : ℕ}

/-- **`lem:neighbors`, both equalities, with the third case at an index with `δ_j ≠ 0` only.** -/
theorem hnb_of_neighbors_delta_w [CharZero K] {W : K⟦X⟧} {M : ℕ} (hW : constantCoeff W ≠ 0)
    (S : HeadSplit w W M)
    (hXc : ∀ i, (S.lamP i ≠ 0 ∨ S.lamM i ≠ 0) → S.X i = 0)
    (hDc : S.D 0 (Fin.last w) = 0)
    (hrefl : ∀ i, i ≤ M → S.X (M - i) = -adj (gram w W) (S.X i))
    (hδrefl : ∀ i, i ≤ M → S.delta (M - i) = -S.delta i)
    (htr : ∀ j, 1 ≤ j → j + 1 < M → ∀ u' : K⟦X⟧, rhoRow w W ⬝ᵥ coeffVec w u' = 0 →
      Transverse S u' j 1 (j + 1))
    (hboth : ∀ j, 1 ≤ j → j + 1 < M → S.delta j ≠ 0 → S.X 1 ≠ 0 → S.X (j + 1) ≠ 0 →
      S.X (j + 1) = S.X 1)
    (u : K⟦X⟧) (hu : rhoRow w W ⬝ᵥ coeffVec w u = 0) :
    ∀ j, 1 ≤ j → j + 1 < M →
      S.delta (j + 1) * (bVal S u j + bVal S u 1) +
        S.delta j * (bVal S u (j + 1) - bVal S u 1) = 0 := by
  intro j hj1 hjM
  have t2 : S.delta j * (bVal S u (j + 1) - bVal S u 1) = 0 := by
    by_cases hd : S.delta j = 0
    · rw [hd, zero_mul]
    · rw [neighbors_first_delta hW S j hXc hd hDc (htr j hj1 hjM) (hboth j hj1 hjM hd) u hu,
        sub_self, mul_zero]
  have t1 : S.delta (j + 1) * (bVal S u j + bVal S u 1) = 0 := by
    by_cases hd : S.delta (j + 1) = 0
    · rw [hd, zero_mul]
    · have hd' : S.delta (M - (j + 1)) ≠ 0 := by
        rw [hδrefl (j + 1) (by omega)]; exact neg_ne_zero.mpr hd
      have hs1 : 1 ≤ M - (j + 1) := by omega
      have hs2 : M - (j + 1) + 1 < M := by omega
      have h := neighbors_first_delta hW S (M - (j + 1)) hXc hd' hDc (htr _ hs1 hs2)
        (hboth _ hs1 hs2 hd') u hu
      have e1 : M - (M - (j + 1) + 1) = j := by omega
      have r1 := bVal_reflect hW S u (i := j) (j := M - j) (by
        have := hrefl j (by omega); exact this)
      have r2 := bVal_reflect hW S u (i := M - (j + 1) + 1) (j := j) (by
        have := hrefl (M - (j + 1) + 1) (by omega)
        rwa [e1] at this)
      have e2 : M - (j + 1) + 1 = M - j := by omega
      rw [e2] at h r2
      rw [h] at r2
      rw [r2]; ring
  rw [t1, t2, add_zero]

end SkewRestorationClock.Operators
