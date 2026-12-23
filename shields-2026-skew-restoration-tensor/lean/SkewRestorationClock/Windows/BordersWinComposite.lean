/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Windows/BordersWinComposite.lean (spanning ribbon head inclusions (prop:spanning chain))
import SkewRestorationClock.Windows.BordersWinParentCuts
import SkewRestorationClock.Strip.Bounds

/-!
# The cuts of a composite mate

Formalizes `shields-2026-skew-restoration-clock.tex`, «Whole components and the two end windows»
(`lem:windows`): "The cuts before `p` from each end hold in the parent."

For `ω.compose R` with `ω` legal of period `p ≥ 2` and `R` a connected row strip of span `N ≥ 1`,
the proper padded inverse of the profile has the cuts at `p` (`Strip.isCut_row_priv`, `j = 0`) and
at `span + 1 - p = (N - 1) p + w + 1` (`Strip.isCut_row_head`, `j = N - 1`):
`isCut_pair_composite`.  `Setting.parentCuts_of_composite`: if the profile of the mate is that of
`ω.compose R` (`cellProfile (ω.compose R) = ⟨n₂, P₂⟩`), `ParentCuts` follows from `p ≤ s`, `w ≤ s`
and the matching.

Sorry-free.
-/

namespace SkewRestorationClock.Windows

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Ribbon SkewRestorationClock.Words

/-- **The cuts of the profile of a composite with a row strip.** -/
theorem isCut_pair_composite {ω : MarkedInner} {R : Diagram} {p N : ℕ} (hω : ω.IsLegal)
    (hp : ω.period = p) (hf : 2 ≤ p) (hR : IsConnectedSkew R) (hspR : span R = N)
    (hRrow : ∀ i, 1 ≤ i → i ≤ N → wordY R i = 0) (hN : 1 ≤ N) :
    IsCut (Prof.properPaddedInverse (cellProfile (ω.compose R)).2) p ∧
      IsCut (Prof.properPaddedInverse (cellProfile (ω.compose R)).2)
        (Prof.span (cellProfile (ω.compose R)).2 + 1 - p) := by
  have hC' := hω.isConnectedSkew_compose hR
  have hsp := Domino.span_cellProfile hC'
  have hsc := Strip.span_compose_nat hω hp hR
  rw [hspR] at hsc
  constructor
  · have := Strip.isCut_row_priv hω hp hf hR hspR hRrow (j := 0) (by omega)
    simpa using this
  · obtain ⟨N', rfl⟩ : ∃ N', N = N' + 1 := ⟨N - 1, by omega⟩
    have := Strip.isCut_row_head hω hp hf hR hspR hRrow (j := N') (by omega)
    have h1 : Prof.span (cellProfile (ω.compose R)).2 + 1 - p = N' * p + ω.width + 1 := by
      rw [hsp, hsc]
      have : (N' + 1) * p = N' * p + p := by ring
      omega
    rw [h1]
    exact this

variable {n₁ n₂ : ℕ} {p w s : ℕ} {f : Lambda} {P₁ : Profile n₁} {P₂ : Profile n₂}

namespace Setting

variable (S : Setting p w s f P₁ P₂)

/-- **`ParentCuts` for a mate that is a composite with a row strip.** -/
theorem parentCuts_of_composite {ω : MarkedInner} {R : Diagram} {N : ℕ} (hmatch : S.MatchingC)
    (hws : w ≤ s) (hps : p ≤ s) (hω : ω.IsLegal) (hp : ω.period = p) (hf : 2 ≤ p)
    (hR : IsConnectedSkew R) (hspR : span R = N)
    (hRrow : ∀ i, 1 ≤ i → i ≤ N → wordY R i = 0) (hN : 1 ≤ N)
    (hcomp : cellProfile (ω.compose R) = ⟨n₂, P₂⟩) : S.ParentCuts := by
  obtain ⟨hF, hB⟩ := isCut_pair_composite hω hp hf hR hspR hRrow hN
  have e1 := congrArg (fun X : (n : ℕ) × Profile n =>
    IsCut (Prof.properPaddedInverse X.2) p) hcomp
  have e2 := congrArg (fun X : (n : ℕ) × Profile n =>
    IsCut (Prof.properPaddedInverse X.2) (Prof.span X.2 + 1 - p)) hcomp
  exact S.parentCuts_of_isCut hmatch hws hps (Eq.mp e1 hF) (Eq.mp e2 hB)

/-- **`lem:windows`, second clause**, for a mate that is a composite with a row strip. -/
theorem windows_of_composite {ω : MarkedInner} {R : Diagram} {N : ℕ} (hmatch : S.MatchingC)
    (hws : w ≤ s) (hps : p ≤ s) (hω : ω.IsLegal) (hp : ω.period = p) (hf : 2 ≤ p)
    (hR : IsConnectedSkew R) (hspR : span R = N)
    (hRrow : ∀ i, 1 ≤ i → i ≤ N → wordY R i = 0) (hN : 1 ≤ N)
    (hcomp : cellProfile (ω.compose R) = ⟨n₂, P₂⟩) (hends : S.SourceEnds) :
    ∀ k ≤ S.O₂.r, WindowsAgree p (S.cellOf k) P₂.cells :=
  S.windows_of_ends (S.parentCuts_of_composite hmatch hws hps hω hp hf hR hspR hRrow hN hcomp)
    hends

end Setting

end SkewRestorationClock.Windows
