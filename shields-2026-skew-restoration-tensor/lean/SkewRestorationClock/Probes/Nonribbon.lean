/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Probes/Nonribbon.lean (spanning ribbon head inclusions (prop:spanning chain))
import SkewRestorationClock.Probes.SingleRow
import SkewRestorationClock.Grid.PrivateReturn
import SkewRestorationClock.Windows.Assembly
import SkewRestorationClock.Cell.Admission

/-!
# `thm:pitch` for a nonribbon outer: the bridge to the varying residues

Formalizes `shields-2026-skew-restoration-clock.tex`, the proof of `thm:pitch` at the end of
«Compensated inputs and the last column» (`sec:compensation`), after `lem:windows`
(`sec:windows`), `prop:admission` (`sec:cell`) and `lem:private-return` (`sec:grid`).

The proof, sentence by sentence, with the statements that feed it:

1. "For a ribbon outer apply `prop:ribbon-outer`."  `Ribbon.RibbonSelIncl`, `Ribbon.thmPitch_of_cases`.
2. "In the other case `lem:windows` identifies the inner on the mate's large components from its
   true end windows."  `Windows.lem_windows_of_blocks` (opening on the grid, windows agree, the
   inners are translates of one diagram `K`), with `Windows.windows_inner_unique` and
   `Words.eq_translate_of_window_words` for the step from windows to `K`.
3. "A noncell chart supplies its mark."  The induction hypothesis `ThmPitchAt m`, `m < n`, applied
   to a proper noncell source component of area at most `n - N` (`prop:two-slots` gives the chart
   of pitch `p`).  Input of `NonribbonPrivate`.
4. "With only cell components use the horizontal edges at width zero and `prop:admission` at
   positive width."  `Cell.admitsLegalMark_of_inclusion` (from `lem:admit-test`) supplies a legal
   mark with inner `K`; its inputs are `lem:cell-blocks`, `lem:two-starts`, `lem:free-stop`
   (`Cell.lem_two_starts`, `Cell.lem_free_stop`).  Input of `NonribbonPrivate`.
5. "`lem:private-return` fixes all private positions."  `Grid.PrivateBitsFromK`: the closed words of
   `H` on every private interval are those of `K` (conclusion of `Grid.lem_private_return` with
   `Grid.FreeHeadCuts`).  Used by `not_varies_of_private`, proved here.
6. "At positive width the preceding argument fixes every free head up to its two neutral choices; at
   width zero only the two joining labels remain."  `lem:extension`, `lem:calibration`,
   `lem:free-action`, `lem:native-pair`, `lem:last-column` (`Grid.*`, `Compensation.*`).  The text
   does not say which two labeled residues are the native slots; `NativeSlots` records the
   sentence as a statement about the words of `H`.  Input of `NonribbonNative`.
7. "Thus only the two native slots can vary."  `varies_le_two_of_private_native`, proved here.
8. "`prop:two-slots` gives both descents and the legal chart."  `Ribbon.pitchConclusion_of_varies_le_two`.
-/

namespace SkewRestorationClock.Ribbon

open SkewGluing SkewRestorationClock.Words SkewRestorationClock

/-- **The two native slots.**  At most two labeled residues of the closed words of `H` in the
phases `r ≤ w` vary modulo `p`. -/
def NativeSlots (p w : ℕ) (H : Diagram) : Prop :=
  ∃ S : Finset (Label × ℕ), S.card ≤ 2 ∧ ∀ a : Label × ℕ, a.2 ≤ w → a ∈ diagramVariesSet H p → a ∈ S

/-- The private positions of `H` carry the words of `K`: no labeled residue in the private phases
`w < r < p` varies. -/
theorem not_varies_of_private {H K : Diagram} {p w M : ℕ} (hspan : span H = M * p + w)
    (hpriv : Grid.PrivateBitsFromK p w M H K) (ℓ : Label) {r : ℕ} (hr : w < r) (hrp : r < p) :
    ¬ Varies (span H) p (wordX H) (wordY H) ℓ r := by
  rw [not_varies_iff]
  have key : ∀ i, i ≤ span H → i % p = r → word (wordX H) (wordY H) ℓ i = word (wordX K) (wordY K) ℓ r := by
    intro i hi hir
    have hp : 0 < p := by omega
    have hdecomp : i = (i / p) * p + r := by
      have := Nat.div_add_mod i p
      rw [hir] at this
      linarith [mul_comm p (i / p)]
    have hlt : i / p < M := by
      by_contra hge
      push Not at hge
      have : M * p ≤ (i / p) * p := Nat.mul_le_mul_right p hge
      omega
    obtain ⟨hx, hy⟩ := hpriv (i / p) hlt r hr hrp
    rw [hdecomp]
    cases ℓ <;> simp [word, hx, hy]
  intro i j hi hj hir hjr
  rw [key i hi hir, key j hj hjr]

/-- **"Thus only the two native slots can vary."**  If the private positions of `H` carry the words
of an inner `K` and at most two labeled residues of the phases `r ≤ w` vary, at most two labeled
residues vary. -/
theorem varies_le_two_of_private_native {H K : Diagram} {p w M : ℕ}
    (hspan : span H = M * p + w) (hpriv : Grid.PrivateBitsFromK p w M H K)
    (hnat : NativeSlots p w H) : (diagramVariesSet H p).card ≤ 2 := by
  obtain ⟨S, hS, hsub⟩ := hnat
  refine le_trans (Finset.card_le_card (fun a ha => ?_)) hS
  by_cases hw : a.2 ≤ w
  · exact hsub a hw ha
  · exfalso
    have ha' := Finset.mem_filter.mp ha
    have hr : a.2 < p := (Finset.mem_range.mp (Finset.mem_product.mp ha'.1).2)
    exact not_varies_of_private hspan hpriv a.1 (by omega) hr ha'.2

/-- **The private positions, for a nonribbon outer.**  From `lem:windows`, the induction
hypothesis for the noncell source components, `prop:admission` for the cell components and
`lem:private-return`: the mate has an inner `K` whose words are those of `H` on every private
interval of the pitch grid. -/
def NonribbonPrivate : Prop :=
  ∀ n : ℕ, (∀ m < n, ThmPitchAt m) →
    ∀ (F : Diagram) (χ : Chart) (p : ℕ), IsProperLegalOfPitch χ p → χ.IsChartOf F →
      F.card = n → ¬ IsRibbon χ.D → ∀ H : Diagram, IsConnectedSkew H →
        cellSchur H = cellSchur F →
        ∃ K : Diagram, Grid.PrivateBitsFromK p χ.ω.width (span χ.D) H K

/-- **The free heads, for a nonribbon outer.**  The sentence "at positive width the preceding
argument fixes every free head up to its two neutral choices; at width zero only the two joining
labels remain": at most two labeled residues of the phases `r ≤ w` vary. -/
def NonribbonNative : Prop :=
  ∀ n : ℕ, (∀ m < n, ThmPitchAt m) →
    ∀ (F : Diagram) (χ : Chart) (p : ℕ), IsProperLegalOfPitch χ p → χ.IsChartOf F →
      F.card = n → ¬ IsRibbon χ.D → ∀ H : Diagram, IsConnectedSkew H →
        cellSchur H = cellSchur F → NativeSlots p χ.ω.width H

/-- **`NonribbonStep` from the private positions and the native slots.** -/
theorem nonribbonStep_of_private_native (hP : NonribbonPrivate) (hN : NonribbonNative) :
    NonribbonStep := by
  intro n ih F χ p hχ hF hn hD H hH hS
  obtain ⟨K, hK⟩ := hP n ih F χ p hχ hF hn hD H hH hS
  obtain ⟨hspanF, -, -, -, -⟩ := hχ.span_data hF
  have hFc : IsConnectedSkew F := by
    obtain ⟨t, ht⟩ := hF
    rw [ht]; exact isConnectedSkew_translate t (parentConnected hχ.1)
  have hspH : span H = span χ.D * p + χ.ω.width := by
    rw [← hspanF]; exact span_eq_of_cellSchur_eq hH hFc hS
  exact varies_le_two_of_private_native hspH hK (hN n ih F χ p hχ hF hn hD H hH hS)

/-- **`thm:pitch` from the four named inputs.**  Single-row parents, the head inclusions of the
ribbon case, the private positions and the native slots of the nonribbon case. -/
theorem thmPitch_of_inputs (hsel : RibbonSelIncl) (hP : NonribbonPrivate)
    (hN : NonribbonNative) : ThmPitch :=
  thmPitch_of_cases singleRowPitch hsel (nonribbonStep_of_private_native hP hN)

end SkewRestorationClock.Ribbon
