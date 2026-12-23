-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Aligned/LiftSection/CoreLiteralTransport.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Aligned/LiftSection/CoreLiteralTransport.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Aligned/LiftSection/CoreLiteralTransport.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Aligned.LiftSection.PositiveTransportPhase
import SkewRibbonPeriod.Aligned.LiftSection.PhaseUniqueQuotient

/-!
# The transported fine mark with its phase, from a literal source

Formalizes `shields-2026-skew-ribbon-period.tex`, "A returned section realizes the whole
polynomial" (`prop:noncell-realization`, `eq:capped-core-quotient`).

`LiteralTransport` states that the source inner `E` is a literal composite `ν ∘ A` (up to
translation) through a transport `ν ∈ {η, η*}` of the fine mark whose end windows hold, with `A`
connected of the span `R = k + b ≥ 2` of the offset quotient.  Given it, the residue phase `τ` of
`E` is the phase of `ν` (`residue_phase_eq_of_literal`, by `phase_unique_translate`), which is
`PositiveTransportPhased` (`positiveTransportPhased_of_literal`).

The literal composite is the output of the strengthened induction of `eq:capped-core-quotient`
for `E` itself, not for its zero-free core: for an arbitrary connected `E` with the offset quotient
and the two windows the phase need not be that of the transport (`abstract_counterexample` in
`scripts/check_phase_match_unique.py`), and for literal composites it is (same script).

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing SkewMarkedFactor SkewGluing.MarkedInner

/-- **The residue phase of a literal composite is the phase of its mark.** -/
theorem residue_phase_eq_of_literal {ν : MarkedInner} (h : ν.IsLegalNonempty)
    {A J : Diagram} (hA : IsConnectedSkew A) (hJ : IsConnectedSkew J) (hca : ν.case = .a)
    {s : ℤ} (hph : ν.IsPhases s s) (hspan : span J = span A) (h2 : 2 ≤ span A) {τ : ℤ}
    (hτ1 : 0 < τ) (hτw : τ < ν.widthZ) (v : ℤ × ℤ)
    (hq : ResidueQuotient (translate v (ν.compose A)) ν.period τ J) : τ = s := by
  by_contra hne
  exact phase_unique_translate h hA hJ hca hph hspan h2 hτ1 hτw hne v hq

/-- **The transported fine mark is a literal factor of the source** (statement): a transport
`ν ∈ {η, η*}` carrying the window inclusions of `E` such that `E` is a translate of `ν ∘ A`, with
`A` connected of span `R`. -/
def LiteralTransport : Prop :=
  ∀ (n : ℕ) (F H : Diagram) (χ χ' : Chart) (k b u : ℕ) (P L : Lambda) (R : ℕ+),
    AlignedSetting n F H χ' → FullImageHyp F H χ χ' k b u → (R : ℕ) = k + b →
    FullImageData χ χ' u P L R → ¬ DistinctPhases χ'.ω → NoncellInterior χ' → 0 < u →
    χ'.ω.case = .a → ∀ (τ : ℕ) (J : Diagram),
    PositivePhaseData χ.ω.E χ'.period.toNat u R τ J →
      ∃ ν : MarkedInner, (ν = χ'.ω ∨ ν = χ'.ω.rotate) ∧ ν.IsLegal ∧ ν.period = χ'.ω.period ∧
        (∀ x ∈ betaX χ.ω.E, 0 < x → x < (χ'.period.toNat : ℤ) → x ∈ betaX ν.E) ∧
        (∀ y ∈ betaY ν.E, y < (χ'.period.toNat : ℤ) → y ∈ betaY χ.ω.E) ∧
        ∃ (A : Diagram) (v : ℤ × ℤ), IsConnectedSkew A ∧ span A = R ∧
          χ.ω.E = translate v (ν.compose A)

/-- **The transported fine mark with its phase**, from the literal composite through the
transport. -/
theorem positiveTransportPhased_of_literal (hL : LiteralTransport) : PositiveTransportPhased := by
  intro n F H χ χ' k b u P L R hset hyp hR hdata hdist hnc hu hca τ J hph
  obtain ⟨ν, hν, hνl, hνp, hX, hY, A, v, hA, hAs, hE⟩ :=
    hL n F H χ χ' k b u P L R hset hyp hR hdata hdist hnc hu hca τ J hph
  have hη := fine_isLegalNonempty hyp hu
  obtain ⟨-, hχ', -, -, -, -, -, hk, -, -, hu', -, -⟩ := id hyp
  obtain ⟨-, s, hs⟩ := coincident_of_not_distinct hη.1 (by rw [hu']; exact hu) hdist
  have hwZ : χ'.ω.widthZ = u := by
    have e : χ'.ω.widthZ = (χ'.ω.width : ℤ) := rfl
    rw [e, hu']
  have hq : (χ'.period.toNat : ℤ) = χ'.ω.period := hχ'.period_toNat
  have hRk : (R : ℕ) = k + b := hR
  -- the data of the transport
  have key : ν.IsLegalNonempty ∧ ν.case = .a ∧ (∃ s', ν.IsPhases s' s') ∧ ν.widthZ = u ∧
      compositionMap ν = compositionMap χ'.ω := by
    rcases hν with rfl | rfl
    · exact ⟨hη, hca, ⟨s, hs⟩, hwZ, rfl⟩
    · refine ⟨hη.rotate, by rw [rotate_case, hca]; rfl, ⟨_, isPhases_rotate hη hs⟩, ?_,
        compositionMap_rotate _⟩
      rw [widthZ_rotate, hwZ]
  obtain ⟨hνn, hνa, ⟨s', hs'⟩, hνw, hνc⟩ := key
  have hspanA : span A = R := hAs
  have hspanJ : span J = span A := by rw [hph.spanJ, hspanA]
  have h2 : 2 ≤ span A := by rw [hspanA]; omega
  have hτ : (τ : ℤ) = s' := by
    refine residue_phase_eq_of_literal hνn hA hph.connJ hνa hs' hspanJ h2
      (by exact_mod_cast hph.tau_pos) (by rw [hνw]; exact_mod_cast hph.tau_lt) v ?_
    have := hph.quot
    rw [hνp, ← hq, hE] at *
    exact this
  refine ⟨ν, hνn, hνp, hνc, hνa, ?_, hX, hY⟩
  rw [hτ]; exact hs'

end SkewRibbonPeriod
