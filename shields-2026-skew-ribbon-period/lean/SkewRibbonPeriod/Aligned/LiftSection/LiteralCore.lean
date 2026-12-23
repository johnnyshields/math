/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonPeriod.LowerFull
import SkewRibbonPeriod.ClassQuotient.ClassQuotient

/-!
# A Schur-equal diagram is a literal composite through a source-minimal mark

Formalizes `shields-2026-skew-ribbon-period.tex`, "A returned section realizes the whole
polynomial" (`prop:noncell-realization`, `eq:capped-core-quotient`): the quotient identity is read
literally, as an identity of diagrams.

If `⟨J, η⟩` is a source-minimal chart of `η ∘ J` and `S` is a connected diagram of smaller area
bound `n` with the same Schur function, then, under `JointBelow n`, `S` is a translate of
`ω ∘ D` with `ω` equal to `η` or its rotation and `D` connected of the span of `J`.  This is the
full fiber of `lem:lower-full` read as a diagram identity.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing

/-- **The literal quotient through a source-minimal mark.** -/
theorem literal_of_source_minimal {n : ℕ} (hJ : JointBelow n) {η : MarkedInner} {J S : Diagram}
    (hχ : (⟨J, η⟩ : Chart).IsSourceMinimal (η.compose J)) (hS : IsConnectedSkew S)
    (hSn : S.card < n) (hSJ : cellSchur S = cellSchur (η.compose J)) :
    ∃ (ω : MarkedInner) (D : Diagram) (t : ℤ × ℤ), (ω = η ∨ ω = η.rotate) ∧ IsConnectedSkew D ∧
      span D = span J ∧ S = translate t (ω.compose D) := by
  have hp : (⟨J, η⟩ : Chart).IsProperLegal := hχ.1
  have hJc : IsConnectedSkew J := hp.1
  have hG : IsConnectedSkew (η.compose J) := hp.2.2.2.isConnectedSkew_compose hJc
  have hcard : (η.compose J).card = S.card :=
    SkewGluing.card_eq_of_cellSchur_eq hS hG.1 hSJ.symm
  rcases lower_full hJ hG (by omega) with ⟨hno, -⟩ | ⟨-, hfull⟩
  · exact absurd ⟨⟨J, η⟩, hp, hχ.2.1⟩ hno
  · have hmem := (hfull ⟨J, η⟩ hχ S).1 ⟨hS, hSJ⟩
    obtain ⟨χ', hχ'p, ⟨t, ht⟩, hω, hD⟩ :=
      exists_chart_of_mem_fiberClass hp.2.2.2 hp.2.2.1 hmem
    refine ⟨χ'.ω, χ'.D, t, hω, hχ'p.1, ?_, ht⟩
    exact span_eq_of_cellSchur_eq hχ'p.1 hJc hD
end SkewRibbonPeriod
