/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Probes/NonribbonHeads.lean (full module, needed by a sibling lane in addition to `freeHeadIsNative_twoMark`)
import SkewRestorationClock.Probes.NonribbonRuns
import SkewRestorationClock.Ribbon.AtMostTwoAssembly

/-!
# The two native slots as the difference of the end heads

Formalizes `shields-2026-skew-restoration-clock.tex`, the proof of `thm:pitch`: "At positive width
the preceding argument fixes every free head up to its two neutral choices; at width zero only the
two joining labels remain.  Thus only the two native slots can vary."

The paper does not name the slots.  `prop:two-slots` names them in its conclusion: every varying
labeled residue has support `1` at the initial head and `0` at the terminal head.  The native slots
are therefore the labeled residues in `headSupp H p w 0 \ headSupp H p w M`, the support pair of
the initial head minus that of the terminal head, and two of them exist when the head populations
are `w + 2` and `w` (`Ribbon.window_unit_count_common`, `Ribbon.headSupp_pop`).  What fixes every
other labeled residue is that each head lies between the two end heads:
`terminal ⊆ head j ⊆ initial` (the inclusions of `lem:include`).

* `NonribbonHeads`: the sandwich `headSupp M ⊆ headSupp j ⊆ headSupp 0` for the internal heads
  of the mate, and the populations `|headSupp 0| = |headSupp M| + 2`.
* `nonribbonStep_of_private_heads`: with the private words of `K`, these give at most two varying
  labeled residues.  `NonribbonHeads` replaces `NonribbonNative` and is the identification of the
  native slots.
-/

namespace SkewRestorationClock.Ribbon

open SkewGluing SkewRestorationClock.Words SkewRestorationClock

/-- The words of a connected diagram take the values `0` and `1`. -/
theorem word_binary {B : Diagram} (hB : IsConnectedSkew B) (k : ℕ) :
    (wordX B k = 0 ∨ wordX B k = 1) ∧ (wordY B k = 0 ∨ wordY B k = 1) := by
  obtain ⟨m, P, v, rfl⟩ := hB.exists_profile
  rw [Operators.wordX_translate v P.isConnectedSkew_cells,
    Operators.wordY_translate v P.isConnectedSkew_cells, Operators.Prof.wordX_cells,
    Operators.Prof.wordY_cells]
  constructor <;> split_ifs <;> simp

/-- **The native slots, for a nonribbon outer.**  The internal heads of the mate lie between the
terminal and the initial head, and the initial head has two more labeled residues in its support
than the terminal head. -/
def NonribbonHeads : Prop :=
  ∀ n : ℕ, (∀ m < n, ThmPitchAt m) →
    ∀ (F : Diagram) (χ : Chart) (p : ℕ), IsProperLegalOfPitch χ p → χ.IsChartOf F →
      F.card = n → ¬ IsRibbon χ.D → ∀ H : Diagram, IsConnectedSkew H →
        cellSchur H = cellSchur F →
        (∀ j, 1 ≤ j → j < span χ.D →
          headSupp H p χ.ω.width j ⊆ headSupp H p χ.ω.width 0 ∧
            headSupp H p χ.ω.width (span χ.D) ⊆ headSupp H p χ.ω.width j) ∧
        (headSupp H p χ.ω.width 0).card = (headSupp H p χ.ω.width (span χ.D)).card + 2

/-- **The sandwich of the internal heads of the mate** (the inclusions of `lem:include` for a
nonribbon outer): the head `j` contains the terminal head and lies in the initial head. -/
def NonribbonSandwich : Prop :=
  ∀ n : ℕ, (∀ m < n, ThmPitchAt m) →
    ∀ (F : Diagram) (χ : Chart) (p : ℕ), IsProperLegalOfPitch χ p → χ.IsChartOf F →
      F.card = n → ¬ IsRibbon χ.D → ∀ H : Diagram, IsConnectedSkew H →
        cellSchur H = cellSchur F → ∀ j, 1 ≤ j → j < span χ.D →
          headSupp H p χ.ω.width j ⊆ headSupp H p χ.ω.width 0 ∧
            headSupp H p χ.ω.width (span χ.D) ⊆ headSupp H p χ.ω.width j

/-- **The populations `w + 2` and `w` of the initial and terminal heads of the mate** (the unit
cuts), for a nonribbon outer. -/
def NonribbonPopulations : Prop :=
  ∀ n : ℕ, (∀ m < n, ThmPitchAt m) →
    ∀ (F : Diagram) (χ : Chart) (p : ℕ), IsProperLegalOfPitch χ p → χ.IsChartOf F →
      F.card = n → ¬ IsRibbon χ.D → ∀ H : Diagram, IsConnectedSkew H →
        cellSchur H = cellSchur F →
        (headSupp H p χ.ω.width 0).card = (headSupp H p χ.ω.width (span χ.D)).card + 2

theorem nonribbonHeads_of (h1 : NonribbonSandwich) (h2 : NonribbonPopulations) :
    NonribbonHeads :=
  fun n ih F χ p hχ hF hn hD H hH hS =>
    ⟨h1 n ih F χ p hχ hF hn hD H hH hS, h2 n ih F χ p hχ hF hn hD H hH hS⟩

/-- **`NonribbonStep` from the private words and the native slots.** -/
theorem nonribbonStep_of_private_heads (hP : NonribbonPrivate) (hH : NonribbonHeads) :
    NonribbonStep := by
  intro n ih F χ p hχ hF hn hD H hH' hS
  obtain ⟨K, hK⟩ := hP n ih F χ p hχ hF hn hD H hH' hS
  obtain ⟨hspanF, -, hM, hp2, hw⟩ := hχ.span_data hF
  have hFc : IsConnectedSkew F := by
    obtain ⟨t, ht⟩ := hF
    rw [ht]; exact isConnectedSkew_translate t (parentConnected hχ.1)
  have hspH : span H = span χ.D * p + χ.ω.width := by
    rw [← hspanF]; exact span_eq_of_cellSchur_eq hH' hFc hS
  obtain ⟨hincl, hpop⟩ := hH n ih F χ p hχ hF hn hD H hH' hS
  exact card_varies_le_two hM hw hspH (word_binary hH')
    (fun ℓ {r0} h1 h2 => not_varies_of_private hspH hK ℓ (by omega) h2) hincl hpop

/-- **`thm:pitch` from the head inclusions of the ribbon case, the private words and the native
slots of the nonribbon case.** -/
theorem thmPitch_of_heads (hsel : RibbonSelIncl) (hP : NonribbonPrivate)
    (hH : NonribbonHeads) : ThmPitch :=
  thmPitch_of_cases singleRowPitch hsel (nonribbonStep_of_private_heads hP hH)

end SkewRestorationClock.Ribbon
