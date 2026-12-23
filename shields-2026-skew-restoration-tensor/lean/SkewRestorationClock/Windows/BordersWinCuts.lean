/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Windows/BordersWinCuts.lean (closure of lem_windows_chart_source for the nonribbon chain)
import SkewRestorationClock.Windows.BordersWinPhase

/-!
# The length and the last gap of the parent

Formalizes `shields-2026-skew-restoration-clock.tex`, «Whole components and the two end windows»
(`lem:windows`): "Now `k_i - s` is a positive multiple of `p`."

From `p ≤ s` and the matching: the parent is longer than `p` (`span_ge`), and the last gap of the
mate, `span P₂ - e (r - 1)`, is a positive multiple of `p` (`last_gap`), since the span of the
parent and `e (r - 1) = a r + s` are both `≡ w` modulo `p`.  Hence `ParentCuts` reduces to
`p ≤ s` and the two balance conditions (`parentCuts_of_bal`).

Sorry-free.
-/

namespace SkewRestorationClock.Windows

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Ribbon

variable {n₁ n₂ : ℕ} {p w s : ℕ} {f : Lambda} {P₁ : Profile n₁} {P₂ : Profile n₂}

namespace Setting

variable (S : Setting p w s f P₁ P₂)

include S

theorem span_ge (hps : p ≤ s) : p ≤ Prof.span P₂ := by
  have hr := S.O₂.r_pos
  have h1 : S.O₂.e (S.O₂.r - 1) = S.O₂.a S.O₂.r + s := by
    have := S.O₂.e_eq (S.O₂.r - 1) (by omega)
    rwa [show S.O₂.r - 1 + 1 = S.O₂.r by omega] at this
  have h2 : S.O₂.e (S.O₂.r - 1) < S.O₂.e S.O₂.r :=
    S.O₂.flags.e_lt (show S.O₂.r - 1 < S.O₂.r by omega) le_rfl
  have h3 : S.O₂.e S.O₂.r = Prof.span P₂ := S.O₂.flags.e_last
  omega

/-- **The last gap of the mate is a positive multiple of `p`.** -/
theorem last_gap (hmatch : S.MatchingC) (hws : w ≤ s) :
    p ≤ Prof.span P₂ - S.O₂.e (S.O₂.r - 1) := by
  have hr := S.O₂.r_pos
  have hp := S.hp
  have h1 : S.O₂.e (S.O₂.r - 1) = S.O₂.a S.O₂.r + s := by
    have := S.O₂.e_eq (S.O₂.r - 1) (by omega)
    rwa [show S.O₂.r - 1 + 1 = S.O₂.r by omega] at this
  have h2 : S.O₂.e (S.O₂.r - 1) < S.O₂.e S.O₂.r :=
    S.O₂.flags.e_lt (show S.O₂.r - 1 < S.O₂.r by omega) le_rfl
  have h3 : S.O₂.e S.O₂.r = Prof.span P₂ := S.O₂.flags.e_last
  obtain ⟨j, hj⟩ := S.opens_on_grid hmatch (le_refl S.O₂.r)
  obtain ⟨t', ht'⟩ := S.span_phase hws
  obtain ⟨t, ht⟩ := S.parent_phase hmatch hws
  have hlt : j * p + (t' * p + w) < t * p + w := by
    rw [← hj, ← ht']; rw [← ht]; omega
  have hlt' : (j + t') * p < t * p := by nlinarith
  have hjt : j + t' < t := lt_of_mul_lt_mul_right hlt' (Nat.zero_le _)
  have h4 : (j + t' + 1) * p ≤ t * p := Nat.mul_le_mul_right p hjt
  have h5 : (j + t' + 1) * p = j * p + t' * p + p := by ring
  omega

/-- `ParentCuts` from `p ≤ s` and the two balance conditions. -/
theorem parentCuts_of_bal (hmatch : S.MatchingC) (hws : w ≤ s) (hps : p ≤ s)
    (hcutF : Bal (profRows P₂) (profCols P₂) p)
    (hcutT : Bal (profRows P₂.rotate) (profCols P₂.rotate) p) : S.ParentCuts :=
  ⟨hps, S.span_ge hps, hcutF, hcutT, S.last_gap hmatch hws⟩

end Setting

end SkewRestorationClock.Windows
