/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Windows/BordersWinTwoLayouts.lean (spanning ribbon head inclusions)
import SkewRestorationClock.Windows.BordersWinSettingRotate
import SkewRestorationClock.Probes.FreeHeadCutsFinal
import SkewRestorationClock.Operators.HeadsHalfTurn

/-!
# The free cuts from the layouts of the two readings

Formalizes `shields-2026-skew-restoration-clock.tex`, «Calibration on the pitch grid»
(`lem:private-return`, proof): "A cross-band upper entry of reach below `p` cannot run from a grid
opening to a phase-`w` close. Thus the paired source `K` vanishes there by at least one of the two
restrictions, and so does the contribution from any covering large component by the preceding
comparison.  Apply the bounded crossing assertion of `lem:paired` with `d = p` to obtain the free
cuts."

The turned reading of the proper board `L` of a profile `P` is the forward reading of the half-turn:
`projOp (antiT L) = projOp L'` for `L'` the proper board of `P.rotate`
(`properPaddedInverse_rotate`).  So the layout of the turned reading is the forward layout of
`P.rotate`, with its own large intervals `large'`, and no symmetry of the layout is needed:

* `largeExtremes_antiT_iff`: `LargeExtremes (projOp (antiT (proper P))) large p w` is
  `LargeExtremes (projOp (proper P.rotate)) large p w`.
* `freeHeadCuts_of_two_layouts`: the free cuts at every boundary free in BOTH layouts
  (`large` of the mate, `large'` of its half-turn), from the two forward layouts and the source
  crossing entries; this replaces `hsymm` (`LayoutSymmetric`, false in general).

Sorry-free.
-/

namespace SkewRestorationClock.Windows

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Ribbon SkewRestorationClock.Grid
  PowerSeries

variable {n : ℕ}

/-- **The turned layout of a profile is the forward layout of its half-turn.** -/
theorem largeExtremes_antiT_iff (P : Profile n) (large : ℕ → ℕ → Prop) (p w : ℕ) :
    LargeExtremes (projOp (Prof.span P) (antiT (Prof.properPaddedInverse P)) jtSeries) large p w ↔
      LargeExtremes (projOp (Prof.span P.rotate) (Prof.properPaddedInverse P.rotate) jtSeries)
        large p w := by
  have key : ∀ (m : ℕ) (hm : Prof.span P.rotate = m),
      LargeExtremes (projOp m (hm ▸ Prof.properPaddedInverse P.rotate) jtSeries) large p w ↔
        LargeExtremes (projOp (Prof.span P.rotate) (Prof.properPaddedInverse P.rotate) jtSeries)
          large p w := by
    intro m hm
    subst hm
    exact Iff.rfl
  have h := key (Prof.span P) (Domino.span_rotate_eq P)
  rw [Operators.properPaddedInverse_rotate P] at h
  exact h

/-- **The free cuts from the layouts of the two readings.**  The boundary `i` is free when no large
interval of the forward layout `large` and none of the turned layout `large'` covers it. -/
theorem freeHeadCuts_of_two_layouts {m : ℕ}
    {LF LH : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
    {CF IF CH IH : Finset (Fin (m + 1))}
    (hF : IsPaddedInverse (mulMat m jtSeries) LF CF IF)
    (hH : IsPaddedInverse (mulMat m jtSeries) LH CH IH)
    (h0F : 0 ∉ CF) (h0H : 0 ∉ CH) (hlastF : Fin.last m ∉ IF) (hlastH : Fin.last m ∉ IH)
    (hχ : coeff m (valueV m LF jtSeries) = coeff m (valueV m LH jtSeries))
    (eH : CH ≃ IH)
    (heH : ∀ c d : CH, ((c : Fin (m + 1)) : ℕ) < (d : Fin (m + 1)) →
      ((eH c : Fin (m + 1)) : ℕ) < ((eH d : Fin (m + 1)) : ℕ))
    (eH' : IH.map Fin.revPerm.toEmbedding ≃ CH.map Fin.revPerm.toEmbedding)
    (heH' : ∀ c d : IH.map Fin.revPerm.toEmbedding, ((c : Fin (m + 1)) : ℕ) < (d : Fin (m + 1)) →
      ((eH' c : Fin (m + 1)) : ℕ) < ((eH' d : Fin (m + 1)) : ℕ))
    {p w Mw : ℕ} (hp : 0 < p) (hw : w < p) (large large' : ℕ → ℕ → Prop)
    (hlayP : LargeExtremes (projOp m LH jtSeries) large p w)
    (hlayM : LargeExtremes (projOp m (antiT LH) jtSeries) large' p w)
    (hsrc : ∀ i ≤ Mw, ¬ ((∃ a l, large a l ∧ a ≤ i ∧ i ≤ a + l) ∨
        (∃ a l, large' a l ∧ a ≤ i ∧ i ≤ a + l)) →
      SourceCrossZero (projOp m LF jtSeries) (projOp m (antiT LF) jtSeries) (i * p) p ∧
        SourceCrossZero (projOp m LF jtSeries) (projOp m (antiT LF) jtSeries)
          (i * p + (w + 1)) p) :
    FreeHeadCuts LH p w Mw (fun i => (∃ a l, large a l ∧ a ≤ i ∧ i ≤ a + l) ∨
      (∃ a l, large' a l ∧ a ≤ i ∧ i ≤ a + l)) := by
  intro i hi hnc
  have hn1 : ¬ ∃ a l, large a l ∧ a ≤ i ∧ i ≤ a + l := fun h => hnc (Or.inl h)
  have hn2 : ¬ ∃ a l, large' a l ∧ a ≤ i ∧ i ≤ a + l := fun h => hnc (Or.inr h)
  exact ⟨isCut_of_free_head hF hH h0F h0H hlastF hlastH hχ eH heH eH' heH' (i * p) p
      (hsmall_start hp hw hlayP hn1) (hsmall_start hp hw hlayM hn2) (hsrc i hi hnc).1,
    isCut_of_free_head hF hH h0F h0H hlastF hlastH hχ eH heH eH' heH' (i * p + (w + 1)) p
      (hsmall_end hp hw hlayP hn1) (hsmall_end hp hw hlayM hn2) (hsrc i hi hnc).2⟩

/-- **The free cuts of the proper board of the mate, with the layout of the half-turn.**  The two
layouts are the forward layouts of `PH` (`large`) and of `PH.rotate` (`large'`); no symmetry of the
layout is assumed. -/
theorem freeHeadCuts_of_rotate_layouts (PH : Profile n)
    {LF : Matrix (Fin (Prof.span PH + 1)) (Fin (Prof.span PH + 1)) LambdaField}
    {CF IF : Finset (Fin (Prof.span PH + 1))}
    (hF : IsPaddedInverse (mulMat (Prof.span PH) jtSeries) LF CF IF) (h0F : 0 ∉ CF)
    (hlastF : Fin.last (Prof.span PH) ∉ IF)
    (hχ : coeff (Prof.span PH) (valueV (Prof.span PH) LF jtSeries) =
      coeff (Prof.span PH) (valueV (Prof.span PH) (Prof.properPaddedInverse PH) jtSeries))
    (eH : (Finset.univ.image (Prof.properCol PH)) ≃ (Finset.univ.image (Prof.properRow PH)))
    (heH : ∀ c d : (Finset.univ.image (Prof.properCol PH)),
      ((c : Fin (Prof.span PH + 1)) : ℕ) < (d : Fin (Prof.span PH + 1)) →
        ((eH c : Fin (Prof.span PH + 1)) : ℕ) < ((eH d : Fin (Prof.span PH + 1)) : ℕ))
    (eH' : (Finset.univ.image (Prof.properRow PH)).map Fin.revPerm.toEmbedding ≃
      (Finset.univ.image (Prof.properCol PH)).map Fin.revPerm.toEmbedding)
    (heH' : ∀ c d : (Finset.univ.image (Prof.properRow PH)).map Fin.revPerm.toEmbedding,
      ((c : Fin (Prof.span PH + 1)) : ℕ) < (d : Fin (Prof.span PH + 1)) →
        ((eH' c : Fin (Prof.span PH + 1)) : ℕ) < ((eH' d : Fin (Prof.span PH + 1)) : ℕ))
    {p w Mw : ℕ} (hp : 0 < p) (hw : w < p) (large large' : ℕ → ℕ → Prop)
    (hlayP : LargeExtremes (projOp (Prof.span PH) (Prof.properPaddedInverse PH) jtSeries) large p w)
    (hlayR : LargeExtremes
      (projOp (Prof.span PH.rotate) (Prof.properPaddedInverse PH.rotate) jtSeries) large' p w)
    (hsrc : ∀ i ≤ Mw, ¬ ((∃ a l, large a l ∧ a ≤ i ∧ i ≤ a + l) ∨
        (∃ a l, large' a l ∧ a ≤ i ∧ i ≤ a + l)) →
      SourceCrossZero (projOp (Prof.span PH) LF jtSeries) (projOp (Prof.span PH) (antiT LF) jtSeries)
          (i * p) p ∧
        SourceCrossZero (projOp (Prof.span PH) LF jtSeries)
          (projOp (Prof.span PH) (antiT LF) jtSeries) (i * p + (w + 1)) p) :
    FreeHeadCuts (Prof.properPaddedInverse PH) p w Mw (fun i =>
      (∃ a l, large a l ∧ a ≤ i ∧ i ≤ a + l) ∨ (∃ a l, large' a l ∧ a ≤ i ∧ i ≤ a + l)) :=
  freeHeadCuts_of_two_layouts hF (Prof.isPaddedInverse_properPaddedInverse PH) h0F
    (Prof.properPadded_zero_notMem PH) hlastF (Prof.properPadded_last_notMem PH) hχ eH heH eH' heH'
    hp hw large large' hlayP ((largeExtremes_antiT_iff PH large' p w).2 hlayR) hsrc

end SkewRestorationClock.Windows
