/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Probes/NonribbonRuns.lean (spanning ribbon head inclusions (prop:spanning chain))
import SkewRestorationClock.Probes.Nonribbon
import SkewRestorationClock.Probes.PrivateRuns

/-!
# `NonribbonPrivate` from the three kinds of private window

Formalizes `shields-2026-skew-restoration-clock.tex`, «Calibration on the pitch grid»
(`lem:private-return`, proof) for a nonribbon outer.

`NonribbonRuns` records the proof as the data it uses: an inner `K` and a predicate `free` on the
private windows `I_i`, `i < M`, with

* covered windows carry the words of `K` ("the covered words were already known": the bare inverse
  on a whole large interval is that of the trial `T_K`, `Grid.private_return_projection`,
  `Grid.bare_inverse_eq_of_winSel`);
* a free window at the start or next to a covered window carries the words of `K` ("the two end
  private blocks on the mate agree separately in each read by `lem:windows`";
  `Windows.lem_windows_of_blocks`, `Windows.windows_inner_unique`);
* consecutive free windows have equal words (`Grid.privateRunWords`, from
  `Ribbon.mate_flags_stationary`: the chain data of the source and the equal end traces).

`nonribbonPrivate_of_runs` derives `NonribbonPrivate` from it.
-/

namespace SkewRestorationClock.Ribbon

open SkewGluing SkewRestorationClock.Words SkewRestorationClock

/-- The proof of `lem:private-return` for a nonribbon outer, as three kinds of private window. -/
def NonribbonRuns : Prop :=
  ∀ n : ℕ, (∀ m < n, ThmPitchAt m) →
    ∀ (F : Diagram) (χ : Chart) (p : ℕ), IsProperLegalOfPitch χ p → χ.IsChartOf F →
      F.card = n → ¬ IsRibbon χ.D → ∀ H : Diagram, IsConnectedSkew H →
        cellSchur H = cellSchur F →
        ∃ (K : Diagram) (free : ℕ → Prop),
          (∀ i < span χ.D, ¬ free i → Grid.PrivateWindowWords H K p χ.ω.width i) ∧
          (∀ i < span χ.D, free i → (i = 0 ∨ ¬ free (i - 1)) →
            Grid.PrivateWindowWords H K p χ.ω.width i) ∧
          (∀ i, i + 1 < span χ.D → free i → free (i + 1) → ∀ r, χ.ω.width < r → r < p →
            wordX H ((i + 1) * p + r) = wordX H (i * p + r) ∧
              wordY H ((i + 1) * p + r) = wordY H (i * p + r))

/-- **`NonribbonPrivate` from the private windows.** -/
theorem nonribbonPrivate_of_runs (h : NonribbonRuns) : NonribbonPrivate := by
  intro n ih F χ p hχ hF hn hD H hH hS
  obtain ⟨K, free, hcov, hstart, hstat⟩ := h n ih F χ p hχ hF hn hD H hH hS
  exact ⟨K, Grid.privateBits_of_runs free hcov hstart hstat⟩

/-- **`thm:pitch` from the head inclusions, the private windows and the native slots.** -/
theorem thmPitch_of_runs (hsel : RibbonSelIncl) (hR : NonribbonRuns) (hN : NonribbonNative) :
    ThmPitch :=
  thmPitch_of_inputs hsel (nonribbonPrivate_of_runs hR) hN

end SkewRestorationClock.Ribbon
