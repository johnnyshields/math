/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Grid.Calibration
import SkewRestorationClock.Grid.Extension

/-!
# Grid support through `S` in `lem:free-action`

Formalizes `shields-2026-skew-restoration-clock.tex`, «Compensated inputs and the last column»
(`sec:compensation`, `lem:free-action`, second sentence): "If `J_t` is covered in at least one read,
both ratios are gridded through `S`."  The proof: "If `J_t` is covered, `lem:extension` and
`lem:calibration` give grid support through `S` in that reading.  ...  Extend its own ratio by the
neutral part of `lem:extension`."

`gridded_through_S_of_covered`: a ratio gridded below `t p + 1` (the conclusion of
`lem:calibration`) that extends through every large interval, and a large interval `[a p, (a + l) p
+ w]` with `a ≤ t ≤ a + l` containing `J_t = [t p, t p + w]`, is gridded through `S = t p + w`.
`free_action_grid` assembles both reads: each read is either covered, or free with the neutral
extension of `lem_extension_free_head` at `a = t` (carried as the implication `hfree`, an instance
of `lem_extension_free_head`), after `lem_calibration`.

Sorry-free.
-/

namespace SkewRestorationClock.Compensation

open PowerSeries SkewRestorationClock.Grid

variable {K : Type*} [Field K] {p : ℕ}

/-- **A covered `J_t` is gridded through `S`.** -/
theorem gridded_through_S_of_covered {w t : ℕ} {large : ℕ → ℕ → Prop} {R : K⟦X⟧}
    (hext : ExtendsThrough p w large R) (hpos : ∀ a l, large a l → 0 < a)
    (hcal : GriddedBelow p (t * p + 1) R) {a l : ℕ} (hl : large a l) (hat : a ≤ t)
    (hta : t ≤ a + l) : GriddedThrough p (t * p + w) R := by
  have hbelow : GriddedBelow p (a * p) R :=
    hcal.mono (le_trans (Nat.mul_le_mul_right p hat) (Nat.le_succ _))
  have h := hext a l hl (hpos a l hl) hbelow
  exact h.mono (by
    have := Nat.mul_le_mul_right p hta
    omega)

/-- **`lem:free-action`, second sentence.**  Both ratios are gridded through `S = t p + w` when
each read is covered at `J_t` or free with the neutral extension available. -/
theorem free_action_grid {w t : ℕ} {largeP largeM : ℕ → ℕ → Prop}
    (hposP : ∀ a l, largeP a l → 0 < a) (hposM : ∀ a l, largeM a l → 0 < a)
    {Rp Rm : K⟦X⟧} (hp0 : constantCoeff Rp = 1) (hm0 : constantCoeff Rm = 1)
    (hprod : GriddedBelow p (t * p) (Rp * Rm)) (hextp : ExtendsThrough p w largeP Rp)
    (hextm : ExtendsThrough p w largeM Rm) (hex : DefectExcluded p w t largeP largeM Rp Rm)
    (hP : (∃ a l, largeP a l ∧ a ≤ t ∧ t ≤ a + l) ∨
      (GriddedBelow p (t * p) Rp → GriddedThrough p (t * p + w) Rp))
    (hM : (∃ a l, largeM a l ∧ a ≤ t ∧ t ≤ a + l) ∨
      (GriddedBelow p (t * p) Rm → GriddedThrough p (t * p + w) Rm)) :
    GriddedThrough p (t * p + w) Rp ∧ GriddedThrough p (t * p + w) Rm := by
  obtain ⟨hcp, hcm⟩ := lem_calibration hposP hposM hp0 hm0 hprod hextp hextm hex
  refine ⟨?_, ?_⟩
  · rcases hP with ⟨a, l, hl, h1, h2⟩ | hf
    · exact gridded_through_S_of_covered hextp hposP hcp hl h1 h2
    · exact hf (hcp.mono (Nat.le_succ _))
  · rcases hM with ⟨a, l, hl, h1, h2⟩ | hf
    · exact gridded_through_S_of_covered hextm hposM hcm hl h1 h2
    · exact hf (hcm.mono (Nat.le_succ _))

end SkewRestorationClock.Compensation
