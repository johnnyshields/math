/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Domino/SelInclCases.lean (nonspanning ribbon head inclusions (ribbonSelInclNonspanning))
import SkewRestorationClock.Operators.Tied2D00
import SkewRestorationClock.Operators.HeadsSpanningDelta

/-!
# The case structure of `RibbonSelIncl`

The proof of `prop:ribbon-outer` (`sec:heads`) splits the internal heads of a ribbon chart as follows.
"Suppose some internal head spans" (`prop:spanning`); otherwise no internal head of the mate spans
(`hnosp`), and at an internal head `t` of the source the initial signatures of the two reads are
(S) absent for both reads (no signature of positive span), split by the count of unit starts at local
position `0`; (T) tied; or (U) a largest signature occurs once.

* `head_cases`: this dichotomy on the boards, as one theorem.  The alternatives are the case
  hypotheses of the branch theorems:
  - spanning: some internal head of the mate has a nonzero corner in a read; the inputs of this
    alternative are the fields of `SpanningInputs` (`prop_spanning_internal_delta`, no `hcent`);
  - (S, even): `ribbonSelIncl_noPosSig_branch` / `incl_all_of_noPosSig_even` (`hno`, `heven`);
  - (S, one unit): `ribbonSelIncl_unit_branch` (`hno`, count `= 1`; orientations `hor`, `hown`) and
    `ribbonSelIncl_unit_flip`;
  - (T): `ribbonSelIncl_tied_branch` (`hT : TiedSig`);
  - (U): `ribbonSelIncl_largestOnce_branch` (`hLO : LargestOnce`) and `_flip`.
* `SpanningInputs`, `spanning_diag_zero`: the named inputs of the spanning alternative, and its
  conclusion (the diagonals of `T ΔX_j` vanish), restating `prop_spanning_internal_delta`.

Sorry-free.
-/

namespace SkewRestorationClock.Domino

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Ribbon PowerSeries Matrix

/-- **The dichotomy of the internal heads.**  `LH` is the proper board of the mate (the `hm ▸` cast
removed), `Lp`, `Lm` the plain and turned proper boards of the source, `eF` the sorted pairing of the
source's selection, `M = span χ.D`. -/
theorem head_cases {m : ℕ} (LH Lp Lm : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField)
    {CF IF : Finset (Fin (m + 1))} (eF : CF ≃ IF) (p w M : ℕ) :
    (∃ t, 1 ≤ t ∧ t < M ∧
        ¬ (blk LH (t * p) (t * p) (w + 1) 0 (Fin.last w) = 0 ∧
          blk (antiT LH) (t * p) (t * p) (w + 1) 0 (Fin.last w) = 0)) ∨
      ((∀ t, 1 ≤ t → t < M →
          blk LH (t * p) (t * p) (w + 1) 0 (Fin.last w) = 0 ∧
          blk (antiT LH) (t * p) (t * p) (w + 1) 0 (Fin.last w) = 0) ∧
        ∀ t, 1 ≤ t → t < M →
          (¬ HasPosSig Lp (t * p) w ∧ ¬ HasPosSig Lm (t * p) w ∧
            ¬ (startInd (startsColor eF 1) p t 0 + startInd (startsColor (turnPair eF) 1) p t 0 = 1)) ∨
          (¬ HasPosSig Lp (t * p) w ∧ ¬ HasPosSig Lm (t * p) w ∧
            startInd (startsColor eF 1) p t 0 + startInd (startsColor (turnPair eF) 1) p t 0 = 1) ∨
          TiedSig Lp Lm (t * p) w ∨ LargestOnce Lp Lm (t * p) w) := by
  by_cases hns : ∀ t, 1 ≤ t → t < M →
      blk LH (t * p) (t * p) (w + 1) 0 (Fin.last w) = 0 ∧
      blk (antiT LH) (t * p) (t * p) (w + 1) 0 (Fin.last w) = 0
  · right
    refine ⟨hns, fun t _ _ => ?_⟩
    rcases nonspanning_cases Lp Lm (t * p) w with ⟨h1, h2⟩ | h | h
    · by_cases hc : startInd (startsColor eF 1) p t 0 +
          startInd (startsColor (turnPair eF) 1) p t 0 = 1
      · exact Or.inr (Or.inl ⟨h1, h2, hc⟩)
      · exact Or.inl ⟨h1, h2, hc⟩
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr h))
  · left
    by_contra hcon
    apply hns
    intro t ht1 ht
    by_contra h
    exact hcon ⟨t, ht1, ht, h⟩

section Spanning

variable {K : Type*} [Field K] {w : ℕ}

/-- **The named inputs of the spanning alternative** for a head split `S` of the internal blocks
(`internalSplit2`), a driver `u`: the vanishing `hX` of the deviation at an internal head with a
nonzero corner (`xzero_chartfree`), the transverse identities `htr` of `eq:transverse` at
`(j, 1, j + 1)` for the drivers of `R_0`, the neighbor statement `hboth` of `lem:neighbors`, the
self-adjoint identities `hselfAll`, `hself`, and the triangularity `htri`.  `hcent` (the centralizer
statement) is not an input: it is replaced by the `δ_s` term of `eq:transverse`
(`hnb_of_neighbors_delta`). -/
structure SpanningInputs {W : K⟦X⟧} {M : ℕ} (A : Matrix (Fin (w + 1)) (Fin (w + 1)) K)
    (Bp Bm : ℕ → Matrix (Fin (w + 1)) (Fin (w + 1)) K) (S : HeadSplit w W M)
    (u : K⟦X⟧) : Prop where
  hX : ∀ i, 1 ≤ i → i < M →
    (corner (Bp i - A) ≠ 0 ∨ corner (Bm i - adj (gram w W) A) ≠ 0) →
      Bp i - A - (corner (Bp i - A) / constantCoeff W) • E0 w W = 0
  htr : ∀ j, 1 ≤ j → j + 1 < M → ∀ u' : K⟦X⟧, rhoRow w W ⬝ᵥ coeffVec w u' = 0 →
    Transverse S u' j 1 (j + 1)
  hboth : ∀ j, 1 ≤ j → j + 1 < M → S.X 1 ≠ 0 → S.X (j + 1) ≠ 0 → S.X (j + 1) = S.X 1
  hselfAll : ∀ x : K⟦X⟧, ∃ c : K, S.X 1 * S.U x + S.V x * S.X 1 +
    (2 : K) • (S.X 1 * mulMat w x * S.X 1) = c • E0 w W
  hself : ∀ i, 1 ≤ i → i < M → ∃ c : K, S.X i * S.U u + S.V u * S.X i +
    (2 : K) • (S.X i * mulMat w u * S.X i) = c • E0 w W
  htri : ∀ j < M, ∀ a b : Fin (w + 1), a < b → (mulMat w u * (S.X (j + 1) - S.X j)) a b = 0

/-- **The conclusion of the spanning alternative**, restating `prop_spanning_internal_delta`: the
diagonals of `T ΔX_j` vanish. -/
theorem spanning_diag_zero [CharZero K] [IsFormallyReal K] {W : K⟦X⟧} {M : ℕ}
    (hW : constantCoeff W ≠ 0) (A : Matrix (Fin (w + 1)) (Fin (w + 1)) K)
    (Bp Bm : ℕ → Matrix (Fin (w + 1)) (Fin (w + 1)) K) (μ : ℕ → K)
    (hstar : ∀ i, 1 ≤ i → i < M → Bp (M - i) = adj (gram w W) (Bm i))
    (hpair : ∀ i, 1 ≤ i → i < M → Bp i + Bm i = A + adj (gram w W) A + μ i • E0 w W)
    (u : K⟦X⟧) (hu : rhoRow w W ⬝ᵥ coeffVec w u = 0) :
    ∃ S : HeadSplit w W M, S.A = A ∧
      (∀ i, 1 ≤ i → i < M → S.Bp i = Bp i ∧ S.Bm i = Bm i) ∧
      (SpanningInputs A Bp Bm S u → ∀ j < M, ∀ i, (mulMat w u * (S.X (j + 1) - S.X j)) i i = 0) := by
  obtain ⟨S, hA, hB, h⟩ := prop_spanning_internal_delta hW A Bp Bm μ hstar hpair u hu
  exact ⟨S, hA, hB, fun I => h I.hX I.htr I.hboth I.hselfAll I.hself I.htri⟩

end Spanning

end SkewRestorationClock.Domino
