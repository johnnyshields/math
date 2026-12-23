-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Aligned/LiftSection/PositivePhaseOfLiteral.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Aligned/LiftSection/PositivePhaseOfLiteral.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Aligned/LiftSection/PositivePhaseOfLiteral.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Aligned.LiftSection.CoreLiteralTransport
import SkewRibbonPeriod.Aligned.LiftSection.PositiveWindowSymmetry
import SkewRibbonPeriod.Aligned.LiftSection.WindowOrientTransfer

/-!
# The phase match from the literal transport

Formalizes `shields-2026-skew-ribbon-period.tex`, "A returned section realizes the whole
polynomial" (`prop:noncell-realization`, `eq:capped-core-quotient`).

`LiteralTransport` gives a transport `ν₀ ∈ {η, η*}` of the fine mark with `E` a translate of
`ν₀ ∘ A`, so the residue phase is the phase of `ν₀` (`residue_phase_eq_of_literal`) and the first
window of `E` is the first window of the inner of `ν₀` (`first_window_iff`).  A second transport
`ν` carrying the window inclusions is `ν₀` or its half-turn.  In the second case the two window
inclusions are the window comparison of the inner of `ν₀` against its own half-turn, which forces
`2 s = w` (`phase_eq_of_window`), so the half-turn has the phase of `ν₀` as well.
`positivePhaseMatch_of_literal` is `PositivePhaseMatch` from `LiteralTransport`.

Checked by `scripts/check_phase_match_orientation.py`.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing SkewMarkedFactor SkewGluing.MarkedInner

/-- **`PositivePhaseMatch` from the literal transport.** -/
theorem positivePhaseMatch_of_literal (hL : LiteralTransport) : PositivePhaseMatch := by
  intro n F H χ χ' k b u P L R hset hyp hR hdata hdist hnc hu hca τ J hph ν hν hνl hνp hX hY
  obtain ⟨ν₀, hν₀, hν₀l, hν₀p, -, -, A, v, hA, hAs, hE⟩ :=
    hL n F H χ χ' k b u P L R hset hyp hR hdata hdist hnc hu hca τ J hph
  have hη := fine_isLegalNonempty hyp hu
  obtain ⟨-, hχ', -, -, -, -, -, hk, -, -, hu', -, -⟩ := id hyp
  obtain ⟨-, s, hs⟩ := coincident_of_not_distinct hη.1 (by rw [hu']; exact hu) hdist
  have hwZ : χ'.ω.widthZ = u := by
    have e : χ'.ω.widthZ = (χ'.ω.width : ℤ) := rfl
    rw [e, hu']
  have hq : (χ'.period.toNat : ℤ) = χ'.ω.period := hχ'.period_toNat
  have key : ν₀.IsLegalNonempty ∧ ν₀.case = .a ∧ (∃ s', ν₀.IsPhases s' s') ∧ ν₀.widthZ = u := by
    rcases hν₀ with rfl | rfl
    · exact ⟨hη, hca, ⟨s, hs⟩, hwZ⟩
    · refine ⟨hη.rotate, by rw [rotate_case, hca]; rfl, ⟨_, isPhases_rotate hη hs⟩, ?_⟩
      rw [widthZ_rotate, hwZ]
  obtain ⟨hνn, hνa, ⟨s', hs'⟩, hνw⟩ := key
  have hspanJ : span J = span A := by rw [hph.spanJ, hAs]
  have h2 : 2 ≤ span A := by rw [hAs]; omega
  have hτ : (τ : ℤ) = s' := by
    refine residue_phase_eq_of_literal hνn hA hph.connJ hνa hs' hspanJ h2
      (by exact_mod_cast hph.tau_pos) (by rw [hνw]; exact_mod_cast hph.tau_lt) v ?_
    have := hph.quot
    rw [hν₀p, ← hq, hE] at *
    exact this
  have hν₀ph : ν₀.IsPhases τ τ := by rw [hτ]; exact hs'
  -- the two transports are `ν₀` and `ν₀*`
  have hcases : ν = ν₀ ∨ ν = ν₀.rotate := by
    rcases hν with rfl | rfl <;> rcases hν₀ with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (MarkedInner.rotate_rotate _).symm
    · exact Or.inr rfl
    · exact Or.inl rfl
  rcases hcases with rfl | rfl
  · exact hν₀ph
  · have hrn : ν₀.rotate.IsLegalNonempty := hνn.rotate
    have hrca : ν₀.rotate.case = .a ∨ ν₀.rotate.case = .b := by
      rw [rotate_case, hνa]; exact Or.inl rfl
    have hrph := isPhases_rotate hνn hν₀ph
    have hC : IsConnectedSkew (ν₀.compose A) := hν₀l.isConnectedSkew_compose hA
    have hfw := first_window_iff hν₀l hA
    have hper : ν₀.rotate.period = (χ'.period.toNat : ℤ) := by
      rw [period_rotate, hν₀p, hq]
    have h2s : 2 * (ν₀.widthZ - τ) = ν₀.rotate.widthZ := by
      refine phase_eq_of_window hrn hrca hrph ?_ ?_
      · intro x hx h0 hlt
        rw [MarkedInner.rotate_E, SkewGluing.rotate_rotate] at hx
        rw [hper] at hlt
        have hxE : x ∈ betaX χ.ω.E := by
          rw [hE, mem_betaX_translate hC]
          exact (hfw.1 x h0 (by rw [hν₀p, ← hq]; exact hlt)).2 hx
        exact hX x hxE h0 hlt
      · intro y hy hlt
        rw [hper] at hlt
        rw [MarkedInner.rotate_E, SkewGluing.rotate_rotate]
        have hyE := hY y hy hlt
        rw [hE, mem_betaY_translate hC] at hyE
        exact (hfw.2 y (by rw [hν₀p, ← hq]; exact hlt)).1 hyE
    rw [widthZ_rotate] at h2s
    have : ν₀.widthZ - τ = τ := by omega
    rw [this] at hrph
    exact hrph

end SkewRibbonPeriod
