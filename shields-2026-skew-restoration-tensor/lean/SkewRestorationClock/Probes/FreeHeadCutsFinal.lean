/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Probes/FreeHeadCutsFinal.lean (spanning ribbon head inclusions)
import SkewRestorationClock.Grid.HsmallLayout
import SkewRestorationClock.Grid.PrivateReturn

/-!
# `Grid.FreeHeadCuts` from the layout and the source restrictions

Formalizes `shields-2026-skew-restoration-clock.tex`, «Calibration on the pitch grid»
(`lem:private-return`, proof): "Apply the bounded crossing assertion of `lem:paired` with `d = p` to
obtain the free cuts."  `freeHeadCuts_of_layout` assembles `Grid.FreeHeadCuts` from
`Grid.isCut_of_free_head` at the two ends `j p`, `j p + w + 1` of every free head `j`, with the layout
input `Grid.LargeExtremes` of the two readings of the mate (`hsmall_start`, `hsmall_end`) and the
source crossing entries `Grid.SourceCrossZero` at those boundaries as the named inputs.
-/

namespace SkewRestorationClock.Grid

open SkewRestorationClock.Operators SkewRestorationClock.Ribbon PowerSeries

variable {m : ℕ}

theorem freeHeadCuts_of_layout {LF LH : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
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
    {p w Mw : ℕ} (hp : 0 < p) (hw : w < p) (large : ℕ → ℕ → Prop)
    (hlayP : LargeExtremes (projOp m LH jtSeries) large p w)
    (hlayM : LargeExtremes (projOp m (antiT LH) jtSeries) large p w)
    (hsrc : ∀ i ≤ Mw, ¬ (∃ a l, large a l ∧ a ≤ i ∧ i ≤ a + l) →
      SourceCrossZero (projOp m LF jtSeries) (projOp m (antiT LF) jtSeries) (i * p) p ∧
        SourceCrossZero (projOp m LF jtSeries) (projOp m (antiT LF) jtSeries)
          (i * p + (w + 1)) p) :
    FreeHeadCuts LH p w Mw (fun i => ∃ a l, large a l ∧ a ≤ i ∧ i ≤ a + l) := by
  intro i hi hnc
  exact ⟨isCut_of_free_head hF hH h0F h0H hlastF hlastH hχ eH heH eH' heH' (i * p) p
      (hsmall_start hp hw hlayP hnc) (hsmall_start hp hw hlayM hnc) (hsrc i hi hnc).1,
    isCut_of_free_head hF hH h0F h0H hlastF hlastH hχ eH heH eH' heH' (i * p + (w + 1)) p
      (hsmall_end hp hw hlayP hnc) (hsmall_end hp hw hlayM hnc) (hsrc i hi hnc).2⟩

end SkewRestorationClock.Grid
