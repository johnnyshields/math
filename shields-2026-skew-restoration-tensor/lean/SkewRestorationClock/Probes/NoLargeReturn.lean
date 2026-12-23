/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Probes/NoLargeReturn.lean (private return on a chart source (privateReturnFinal_chart_source), N3 adapter)
import SkewRestorationClock.Probes.PackOfTrial
import SkewRestorationClock.Probes.ReadingTurn
import SkewRestorationClock.Windows.BordersWinTwoLayouts
import SkewRestorationClock.Grid.PrivateBands

/-!
# `lem:private-return` for a mate with no large component

Formalizes `shields-2026-skew-restoration-clock.tex`, «Private return» (`lem:private-return`).

A mate `H` whose positive components all have span below `p` has no large interval (`large := ∅`).  Then every head
is free, the cuts of the free heads come from the paired source sum (`freeHeadCuts_of_two_layouts`, with the
source crossing entries `hsrcS`, `hsrcE`), and everything else of `PrivateReturnFinal` follows from the cuts:

* `readingLayout_nolarge`: the row bounds `RowsOK`, `hrowsp` of a reading and its window cuts are the cuts at
  `(j + 1) p`, `p` and `j p + w + 1` of the board; no strip data of the mate is used (`StripHyp.rows` is the cut at
  the next head, `StripHyp.per`, `colsPriv` are not consumed);
* `privateReturnFinal_nolarge`: the conclusion of `lem:private-return` for `large := ∅` from the boards of the mate
  and of its composite source (`SFp`, `SFm`, `stp`, `stm`), `hΔ` (the end blocks of the mate) and the words of the
  first window.

The trial is not used: the formulas of `PrivateReturn` are vacuous for `large := ∅`.

Sorry-free.
-/

namespace SkewRestorationClock.Probes

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators SkewRestorationClock.Strip
  SkewRestorationClock.Windows SkewRestorationClock.Ribbon SkewRestorationClock.Domino
  SkewRestorationClock.Grid PowerSeries

/-- **The reading layout of a board all of whose heads are free** (`large := ∅`), from the cuts of the heads. -/
theorem readingLayout_nolarge {m : ℕ} {L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
    {C I : Finset (Fin (m + 1))} (hL : IsPaddedInverse (mulMat m jtSeries) L C I) (h0 : 0 ∉ C)
    (hlast : Fin.last m ∉ I) {p w Mw : ℕ} (hp : 0 < p) (hw : w + 1 ≤ p) (hMw : 1 ≤ Mw)
    (hc : ∀ j ≤ Mw, IsCut L (j * p) ∧ IsCut L (j * p + (w + 1))) :
    ReadingLayout (projOp m L jtSeries) (compN L) p w Mw (fun _ _ => False) := by
  obtain ⟨hL', h0', -⟩ := board_antiT hL h0 hlast
  have hH : constantCoeff jtSeries ≠ 0 := by rw [constantCoeff_jtSeries]; exact one_ne_zero
  have hU : constantCoeff (unitU m L jtSeries) ≠ 0 := by
    rw [constantCoeff_unitU _ _ (hL.row_eq_zero 0 h0)]; exact one_ne_zero
  have hU' : constantCoeff (unitU m (antiT L) jtSeries) ≠ 0 := by
    rw [constantCoeff_unitU _ _ (hL'.row_eq_zero 0 h0')]; exact one_ne_zero
  refine ⟨?_, ?_, ?_, ?_, fun a l h => h.elim, fun v _ a l h => h.elim, projOp_idem hL h0⟩
  · intro j hj i' k hi' hk
    exact ext_cut_proj L jtSeries (hc (j + 1) hj).1 _ _ (by rw [Nat.succ_mul]; omega) hk
  · intro d q hd hq
    exact ext_cut_proj L jtSeries (hc 1 hMw).1 d q (by omega) (by omega)
  · unfold compN
    rw [PowerSeries.constantCoeff_inv]
    exact inv_ne_zero (constantCoeff_wOf hH hU hU')
  · intro j hj _ k l hk hl
    exact ext_cut_proj L jtSeries (hc j (by omega)).2 k l hk hl

/-- The cuts of the heads of a board give those of its turn. -/
theorem cuts_antiT {m : ℕ} {L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField} {p w Mw : ℕ}
    (hm : m = Mw * p + w) (hw : w + 1 ≤ p) (hc : ∀ j ≤ Mw, IsCut L (j * p) ∧ IsCut L (j * p + (w + 1))) :
    ∀ j ≤ Mw, IsCut (antiT L) (j * p) ∧ IsCut (antiT L) (j * p + (w + 1)) := by
  intro j hj
  obtain ⟨k, rfl⟩ : ∃ k, Mw = j + k := ⟨Mw - j, by omega⟩
  have e1 : (j + k) * p = j * p + k * p := Nat.add_mul j k p
  refine ⟨isCut_antiT_of L (by omega) ?_, isCut_antiT_of L (by omega) ?_⟩
  · have := (hc k (by omega)).2
    rwa [show m + 1 - j * p = k * p + (w + 1) by omega]
  · have := (hc k (by omega)).1
    rwa [show m + 1 - (j * p + (w + 1)) = k * p by omega]

/-- **The row bound of `lem:strip` for the mate from the paired sum** (`MateStripFromPairedSum`).  For a board `L` of
span `M p + w` with layout `large`: if every free head has its two cuts (`FreeHeadCuts`, proved from the paired source
sum by `Windows.freeHeadCuts_of_two_layouts`) and every large interval has its two end cuts, then the projection
satisfies the row bound `StripRows`.  Proved for `large = ∅` (`mateStripFromPairedSum_nolarge`); for a large interval the
rows of its windows are the first conjunct of `PrivateRowsColumnsZero`, a consequence of the formulas of
`lem:private-return` and the strip of the trial, not of the cuts, and are not covered here. -/
def MateStripFromPairedSum {m : ℕ} (L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField) (p w M : ℕ)
    (large : ℕ → ℕ → Prop) : Prop :=
  FreeHeadCuts L p w M (fun i => ∃ a l, large a l ∧ a ≤ i ∧ i ≤ a + l) →
    (∀ a l, large a l → IsCut L (a * p) ∧ IsCut L (a * p + (l * p + w + 1))) →
    StripRows (projOp m L jtSeries) p M

theorem mateStripFromPairedSum_nolarge {m : ℕ} (L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField)
    {p w M : ℕ} (hp : 0 < p) (hw : w + 1 ≤ p) :
    MateStripFromPairedSum L p w M (fun _ _ => False) := by
  intro hfree _ k l hk hnd hl
  have hj : k / p + 1 ≤ M := by
    have : k / p < M := by rw [Nat.div_lt_iff_lt_mul hp]; exact hk
    omega
  have hkp : k % p ≠ 0 := fun h => hnd (Nat.dvd_of_mod_eq_zero h)
  have hdm : k / p * p + k % p = k := Nat.div_add_mod' k p
  have hlt := Nat.mod_lt k hp
  have hc := hfree (k / p + 1) hj (by rintro ⟨a, l', h, -⟩; exact h)
  have hc0 := hfree (k / p) (by omega) (by rintro ⟨a, l', h, -⟩; exact h)
  by_cases hr : k % p ≤ w
  · exact ext_cut_proj L jtSeries hc0.2 k l (by omega) (by rw [Nat.succ_mul] at hl; omega)
  · exact ext_cut_proj L jtSeries hc.1 k l (by rw [Nat.succ_mul]; omega) hl

section Main

variable {n : ℕ}

/-- **`lem:private-return` for a mate with no large component.**  `PH` is the profile of the mate, `LF` the proper
board of a Schur-equal source (padded inverse with the same value `χ` at the span); `hsrcS`, `hsrcE` are the source
crossing entries at every head start and head end (all heads are free), `SFp`, `SFm`, `stp`, `stm` the strip data of
the source, `hΔ` the equality of the end blocks of the mate, `hstart0` the words of its first window, and `hno` says that
no positive component of the mate has span `≥ p`. -/
theorem privateReturnFinal_nolarge (PH : Profile n) (K : Diagram)
    {LF : Matrix (Fin (Prof.span PH + 1)) (Fin (Prof.span PH + 1)) LambdaField}
    {CF IF : Finset (Fin (Prof.span PH + 1))}
    (hF : IsPaddedInverse (mulMat (Prof.span PH) jtSeries) LF CF IF)
    (h0F : 0 ∉ CF) (hlastF : Fin.last (Prof.span PH) ∉ IF)
    (hχ : coeff (Prof.span PH) (valueV (Prof.span PH) LF jtSeries) =
      coeff (Prof.span PH) (valueV (Prof.span PH) (Prof.properPaddedInverse PH) jtSeries))
    {p w Mw : ℕ} (hw : w + 2 ≤ p) (hMw : 2 ≤ Mw) (hm : Prof.span PH = Mw * p + w)
    {nFp nFm : LambdaField⟦X⟧}
    (SFp : StripHyp (projOp (Prof.span PH) LF jtSeries) nFp p w Mw)
    (SFm : StripHyp (projOp (Prof.span PH) (antiT LF) jtSeries) nFm p w Mw)
    (stp : ∀ i ≤ Mw - 1, blk (projOp (Prof.span PH) LF jtSeries) ((w + 1) + i * p)
      ((w + 1) + i * p) (p - w - 2 + 1) =
        blk (projOp (Prof.span PH) LF jtSeries) (w + 1) (w + 1) (p - w - 2 + 1))
    (stm : ∀ i ≤ Mw - 1, blk (projOp (Prof.span PH) (antiT LF) jtSeries) ((w + 1) + i * p)
      ((w + 1) + i * p) (p - w - 2 + 1) =
        blk (projOp (Prof.span PH) (antiT LF) jtSeries) (w + 1) (w + 1) (p - w - 2 + 1))
    (hΔ : ∀ v, v < p - w - 2 + 1 →
      Matrix.trace (shiftMat (p - w - 2 + 1) v *
          blk (projOp (Prof.span PH) (Prof.properPaddedInverse PH) jtSeries)
            ((w + 1) + (Mw - 1) * p) ((w + 1) + (Mw - 1) * p) (p - w - 2 + 1)) =
        Matrix.trace (shiftMat (p - w - 2 + 1) v *
          blk (projOp (Prof.span PH) (Prof.properPaddedInverse PH) jtSeries)
            ((w + 1) + 0 * p) ((w + 1) + 0 * p) (p - w - 2 + 1)))
    (hsrcS : ∀ i ≤ Mw, SourceCrossZero (projOp (Prof.span PH) LF jtSeries)
      (projOp (Prof.span PH) (antiT LF) jtSeries) (i * p) p)
    (hsrcE : ∀ i ≤ Mw, SourceCrossZero (projOp (Prof.span PH) LF jtSeries)
      (projOp (Prof.span PH) (antiT LF) jtSeries) (i * p + (w + 1)) p)
    (hstart0 : PrivateWindowWords PH.cells K p w 0)
    (hno : ∀ A B, IsPosComp (profRows PH, profCols PH) A B → B - A < p) :
    PrivateReturnFinal PH K (Prof.properPaddedInverse PH) 1 1 p w Mw (fun _ _ => False) := by
  have hp0 : 0 < p := by omega
  have hH := Prof.isPaddedInverse_properPaddedInverse (P := PH)
  have h0H := Prof.properPadded_zero_notMem (P := PH)
  have hlastH := Prof.properPadded_last_notMem (P := PH)
  have hlayP : LargeExtremes (projOp (Prof.span PH) (Prof.properPaddedInverse PH) jtSeries)
      (fun _ _ => False) p w :=
    largeExtremes_projOp PH hp0 (fun A B hAB hs => absurd hs (not_le.2 (hno A B hAB)))
  have hlayM : LargeExtremes (projOp (Prof.span PH) (antiT (Prof.properPaddedInverse PH)) jtSeries)
      (fun _ _ => False) p w :=
    largeExtremes_projOp_antiT PH hp0 (fun A B hAB hs => absurd hs (not_le.2 (hno A B hAB)))
  have hcuts : ∀ j ≤ Mw, IsCut (Prof.properPaddedInverse PH) (j * p) ∧
      IsCut (Prof.properPaddedInverse PH) (j * p + (w + 1)) := by
    obtain ⟨⟨eH, heH⟩, ⟨eH', heH'⟩⟩ := exists_sorted_pairings PH
    have := Windows.freeHeadCuts_of_two_layouts hF hH h0F h0H hlastF hlastH hχ eH heH eH' heH'
      hp0 (by omega) (fun _ _ => False) (fun _ _ => False) hlayP hlayM
      (fun i hi _ => ⟨hsrcS i hi, hsrcE i hi⟩)
    intro j hj
    exact this j hj (by rintro (⟨a, l, h, -⟩ | ⟨a, l, h, -⟩) <;> exact h)
  have Lp := readingLayout_nolarge hH h0H hlastH hp0 (by omega) (by omega) hcuts
  obtain ⟨hL', h0', hlast'⟩ := board_antiT hH h0H hlastH
  have Lm := readingLayout_nolarge hL' h0' hlast' hp0 (by omega) (by omega)
    (cuts_antiT hm (by omega) hcuts)
  have hup := blockChange_of_layout hF hH h0F h0H hlastF hlastH hχ hw hMw hm SFp SFm
    (fun _ _ => False) (fun _ _ => False) Lp Lm stp stm hΔ
  refine ⟨fun i hi _ => hcuts i hi, ?_, ⟨fun a l h => h.elim, fun a l h => h.elim, fun a l h => h.elim⟩,
    ?_, hup⟩
  · refine privateBits_of_upper PH K hw hMw hm hup.1 (fun _ _ => False)
      (fun j hj _ => hcuts j hj) (fun a l h => h.elim)
      (fun i _ ⟨a, l, h, _⟩ => h.elim) ?_
    intro i hi _ hs
    rcases hs with rfl | hs
    · exact hstart0
    · exact absurd (fun ⟨a, l, h, _⟩ => h) hs
  · intro i hi r hr1 hr2
    refine ⟨fun l' hl' => ?_, fun k hk => ?_⟩
    · exact ext_cut_proj (Prof.properPaddedInverse PH) jtSeries (hcuts (i + 1) (by omega)).1 _ _
        (by rw [Nat.succ_mul]; omega) hl'
    · exact ext_eq_zero_of_cutAt
        (cutAt_kOp (unitU (Prof.span PH) (Prof.properPaddedInverse PH) jtSeries)
          (unitU (Prof.span PH) (antiT (Prof.properPaddedInverse PH)) jtSeries)
          (hcuts i (by omega)).1) hk (by omega)

end Main

end SkewRestorationClock.Probes
