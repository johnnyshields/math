/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Operators/HeadsBothReads.lean (spanning ribbon head inclusions)
import SkewRestorationClock.Operators.HeadsBothMinus

/-!
# `hboth` for either reading

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`sec:heads`, `lem:neighbors`, third case, tex lines 423 to 427): `X_k = X_1`.

If the heads of the split at the indices `1` and `k` coincide in one of the two readings, the
deviations coincide (`hboth_of_reads`).  The plain case follows from `proj_eq_of_corner` and the
minus
case from `proj_eq_of_corner_minus`, each with the actual heads of the split equal to the projection
blocks of the mate (`hboth_plain`, `hboth_minus`).

Sorry-free.
-/

namespace SkewRestorationClock.Operators

open PowerSeries Matrix

variable {K : Type*} [Field K] {w : ℕ} {W : K⟦X⟧} {M : ℕ}

theorem hboth_of_reads (hW : constantCoeff W ≠ 0) (S : HeadSplit w W M) {k : ℕ}
    (h : S.Bp 1 = S.Bp k ∨ S.Bm 1 = S.Bm k) : S.X k = S.X 1 := by
  rcases h with h | h
  · exact (X_eq_of_Bp_eq hW S h).symm
  · exact (X_eq_of_Bm_eq hW S h).symm

theorem hboth_plain (hW : constantCoeff W ≠ 0) (S : HeadSplit w W M) {k : ℕ}
    {B1 Bk : Matrix (Fin (w + 1)) (Fin (w + 1)) K} (h1 : S.Bp 1 = B1) (hk : S.Bp k = Bk)
    (hB : B1 = Bk) : S.X k = S.X 1 :=
  hboth_of_reads hW S (Or.inl (by rw [h1, hk, hB]))

theorem hboth_minus (hW : constantCoeff W ≠ 0) (S : HeadSplit w W M) {k : ℕ}
    {B1 Bk : Matrix (Fin (w + 1)) (Fin (w + 1)) K} (h1 : S.Bm 1 = B1) (hk : S.Bm k = Bk)
    (hB : B1 = Bk) : S.X k = S.X 1 :=
  hboth_of_reads hW S (Or.inr (by rw [h1, hk, hB]))

end SkewRestorationClock.Operators
