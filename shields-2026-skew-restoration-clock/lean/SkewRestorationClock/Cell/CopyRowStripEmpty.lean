/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Cell.CopyNoMate
import SkewRestorationClock.Cell.CopyRowDet

/-!
# A row-strip source has no mate with an occurrence of span at least `p`

Formalizes `shields-2026-skew-restoration-clock.tex`, «The whole cell and the first internal head»
(`sec:cell`): "Match each occurrence with a source component of the same function".

`no_mate_occurrence_rowStrip`: let `PF` have the cells of `ω ∘ R`, `R` a row outer, and let `PH` have
the same Schur function and span.  If `PH` has an occurrence `O : ProfileOcc PH f s` of a prime `f`
with `∂_s f ∉ (f)` and `p ≤ s`, contradiction: `f ∣ det proper (PF)` (`dvd_properDet_of_mate`) while
the proper determinant of a row strip has degree `0` in `h_s` (`not_dvd_properDet_rowStrip`).

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Windows SkewRestorationClock.Words SkewRestorationClock.Strip
  SkewRestorationClock.Operators MvPolynomial

theorem no_mate_occurrence_rowStrip {r n' : ℕ} (PF : Profile (r + 1)) {PH : Profile n'}
    {ω : MarkedInner} {p M : ℕ} (hω : ω.IsLegal) (hp : ω.period = p) (hf : 2 ≤ p)
    {R : Diagram} (hR : IsConnectedSkew R) (hspR : span R = M)
    (hRrow : ∀ i, 1 ≤ i → i ≤ M → wordY R i = 0) (hPF : PF.cells = ω.compose R)
    (hspan : Prof.span PF = M * p + ω.width) (hS : PF.schur = PH.schur) (hm : PH.xi 0 = PF.xi 0)
    {f : Lambda} (hfp : Prime f) {s : ℕ} (hs : p ≤ s)
    (hd : pderiv s.toPNat' f ∉ Ideal.span {f}) (O : ProfileOcc PH f s) : False := by
  have hs0 : 0 < s := by omega
  exact not_dvd_properDet_rowStrip PF hω hp hf hR hspR hRrow hPF hspan hfp hs hd
    (dvd_properDet_of_mate hfp hs0 hd O hS hm)

/-- The same with the spans as in the tied theorems (`hm : Prof.span PH = Prof.span PF`): the
hypotheses of `firstHeadBetween_tied_strip_of_heights` with `s' ≥ p` are contradictory. -/
theorem no_mate_occurrence_rowStrip_span {r n' : ℕ} (PF : Profile (r + 1)) {PH : Profile n'}
    {ω : MarkedInner} {p M : ℕ} (hω : ω.IsLegal) (hp : ω.period = p) (hf : 2 ≤ p)
    {R : Diagram} (hR : IsConnectedSkew R) (hspR : span R = M)
    (hRrow : ∀ i, 1 ≤ i → i ≤ M → wordY R i = 0) (hPF : PF.cells = ω.compose R)
    (hspan : Prof.span PF = M * p + ω.width) (hS : PF.schur = PH.schur)
    (hm : Prof.span PH = Prof.span PF)
    {f : Lambda} (hfp : Prime f) {s : ℕ} (hs : p ≤ s)
    (hd : pderiv s.toPNat' f ∉ Ideal.span {f}) (O : ProfileOcc PH f s) : False := by
  have hx : PH.xi 0 = PF.xi 0 := by
    have h1 := PH.xi_pos 0
    have h2 := PF.xi_pos 0
    unfold Prof.span at hm
    omega
  exact no_mate_occurrence_rowStrip PF hω hp hf hR hspR hRrow hPF hspan hS hx hfp hs hd O

end SkewRestorationClock.Cell
