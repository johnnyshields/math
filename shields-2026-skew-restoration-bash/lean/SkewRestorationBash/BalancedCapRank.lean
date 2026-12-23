/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.BalancedExclusionCap
import SkewRestorationBash.OrdinaryOneTailZeroCut

/-!
# The two actual caps of a mate have equal rank

The caps of the two readings of a legal overlap \(U\) are its closed flags with one row and the
exterior column deleted, so each has \(\#\beta^X(U) - 1\) rows, and the half-turn exchanges the
two flag lists of \(U\) up to the reflection \(x \mapsto \operatorname{span} U - x\).

Sorry-free.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewGluing SkewGluing.MarkedInner SkewAreaInduction
open SkewCoframeRigidity.Coframe (CohField)
open SkewRibbonPeriod (betaX betaY mem_betaX_rotate mem_betaY_rotate)

/-- The flag lists of a connected diagram have equal size. -/
theorem card_betaX_eq_card_betaY (U : Diagram) : (betaX U).card = (betaY U).card := by
  rw [SkewRibbonPeriod.betaX, SkewRibbonPeriod.betaY,
    Finset.card_image_of_injective _ (cellProfile U).2.xi_strictAnti.injective,
    Finset.card_image_of_injective _ (cellProfile U).2.zeta_strictAnti.injective]

/-- The row flags of the rotation are the reflected column flags. -/
theorem card_betaX_rotate {U : Diagram} (hU : IsConnectedSkew U) :
    (betaX (rotate U)).card = (betaX U).card := by
  have : betaX (rotate U) = (betaY U).image (fun y => (span U : ℤ) - y) := by
    ext x
    rw [mem_betaX_rotate hU, Finset.mem_image]
    constructor
    · intro h
      exact ⟨(span U : ℤ) - x, h, by ring⟩
    · rintro ⟨y, hy, rfl⟩
      simpa using hy
  rw [this, Finset.card_image_of_injective _ (fun a b h => by simpa using h),
    card_betaX_eq_card_betaY]

theorem OneTailClosedFlags.card_rows {D : Diagram} {w : ℕ} (A : OneTailClosedFlags D w) :
    A.rows.card = (betaX D).card := by
  rw [← A.row_labels, Finset.card_image_of_injective _ (fun a b h => Fin.ext (by exact_mod_cast h))]

/-- **Equal cap ranks.**  The two actual caps of the mate, each the closed flags of its overlap
with one row and the exterior column deleted, have the same number of rows. -/
theorem caps_rank_eq {U : Diagram} (hU : IsConnectedSkew U) {w : ℕ} (hUw : span U = w)
    {B C : OrdinaryGapBoard (rawBeforePole w)} {a b : Fin (w + 1)}
    (hB : (OneTailClosedFlags.ofSpan U hU hUw).OmitsRow B a)
    (hC : (OneTailClosedFlags.ofSpan (rotate U) (isConnectedSkew_rotate hU)
      (span_rotate.trans hUw)).OmitsRow C b) :
    B.rows.card = C.rows.card := by
  rw [hB.2.1, hC.2.1, Finset.card_erase_of_mem hB.1, Finset.card_erase_of_mem hC.1,
    OneTailClosedFlags.card_rows, OneTailClosedFlags.card_rows, card_betaX_rotate hU]

/-- The hypothesis `hrank` of `balanced_cap_gradient_excluded`, from the omitted-row flags of the
two caps. -/
theorem caps_mapped_rank_eq {H : Diagram} {w : ℕ} {U : Diagram} (hU : IsConnectedSkew U)
    (hUw : span U = w) (hd₀ : HasPhysicalSquareCutBefore H (w + 1))
    (hd₁ : HasPhysicalSquareCutBefore (rotate H) (w + 1)) {a b : Fin (w + 1)}
    (hB : (OneTailClosedFlags.ofSpan U hU hUw).OmitsRow
      (OneTailActualCap.ofCut H w hd₀).physicalBoard a)
    (hC : (OneTailClosedFlags.ofSpan (rotate U) (isConnectedSkew_rotate hU)
      (span_rotate.trans hUw)).OmitsRow
      (OneTailActualCap.ofCut (rotate H) w hd₁).physicalBoard b) :
    (((OneTailActualCap.ofCut H w hd₀).physicalBoard).mapBy
        (positiveRawEmbedding : PhysicalCoframeField →+* CohField)
        (one_tail_raw_before_pole_map w)).rank =
      (((OneTailActualCap.ofCut (rotate H) w hd₁).physicalBoard).mapBy
        (positiveRawEmbedding : PhysicalCoframeField →+* CohField)
        (one_tail_raw_before_pole_map w)).rank :=
  caps_rank_eq hU hUw hB hC

end SkewRestorationBash
