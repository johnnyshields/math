/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Operators.Tied2BothSig
import SkewRestorationClock.Operators.Tied2CapDerive

/-!
# The one-read condition for small width

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`sec:heads`, `lem:unique-end`).  When no internal head of the mate spans, no internal head of the source
spans (`source_corners_zero_of_nospan`), so a signature of a source read has span `d < w`; two reads with
a signature of span `d` need `w >= 2 d + 1` (`both_sig_sep`).  Hence for `w <= 2` no head carries a
signature in both reads, and the input `hone` of `ribbonSelIncl_of_cases_free2` holds.

Sorry-free.
-/

namespace SkewRestorationClock.Operators

open Matrix SkewGluing SkewRestorationClock.Ribbon SkewRestorationClock.Words

/-- **Both reads carry a signature of span `d`** only if `2 d + 1 <= w`, at an internal head of a chart
with no spanning internal head of the mate. -/
theorem both_sig_le {F : Diagram} {χ : Chart} {p : ℕ}
    (hχ : IsProperLegalOfPitch χ p) (hF' : χ.IsChartOf F) (hD : IsRibbon χ.D) {r r' : ℕ}
    (PF : Profile (r + 1)) (PH : Profile (r' + 1)) (v : ℤ × ℤ) (hFeq : F = translate v PF.cells)
    (hS : PF.schur = PH.schur) (hm : Prof.span PH = Prof.span PF) (hw0 : 0 < χ.ω.width)
    (hnosp : ∀ t, 1 ≤ t → t < span χ.D →
      blk (hm ▸ Prof.properPaddedInverse PH) (t * p) (t * p) (χ.ω.width + 1) 0
        (Fin.last χ.ω.width) = 0 ∧
      blk (antiT (hm ▸ Prof.properPaddedInverse PH)) (t * p) (t * p) (χ.ω.width + 1) 0
        (Fin.last χ.ω.width) = 0)
    {t : ℕ} (ht1 : 1 ≤ t) (ht : t < span χ.D) {d : ℕ} (hd0 : 0 < d) (hdw : d ≤ χ.ω.width)
    (h1 : ReadSig (Prof.properPaddedInverse PF) (t * p) d)
    (h2 : ReadSig (antiT (Prof.properPaddedInverse PF)) (t * p) d) :
    2 * d + 1 ≤ χ.ω.width := by
  have hlt : d < χ.ω.width := by
    by_contra hge
    have : d = χ.ω.width := by omega
    subst this
    exact h1.2 (source_corners_zero_of_nospan hχ hF' hD PF PH v hFeq hS hm hw0 hnosp ht1 ht).1
  exact both_sig_sep hχ hF' hD PF PH v hFeq hS hm hw0 hnosp ht1 ht hd0 hlt h1 h2

/-- **`hone` for width at most `2`.** -/
theorem hone_of_width_le_two {F : Diagram} {χ : Chart} {p : ℕ}
    (hχ : IsProperLegalOfPitch χ p) (hF' : χ.IsChartOf F) (hD : IsRibbon χ.D) {r r' : ℕ}
    (PF : Profile (r + 1)) (PH : Profile (r' + 1)) (v : ℤ × ℤ) (hFeq : F = translate v PF.cells)
    (hS : PF.schur = PH.schur) (hm : Prof.span PH = Prof.span PF) (hw0 : 0 < χ.ω.width)
    (hnosp : ∀ t, 1 ≤ t → t < span χ.D →
      blk (hm ▸ Prof.properPaddedInverse PH) (t * p) (t * p) (χ.ω.width + 1) 0
        (Fin.last χ.ω.width) = 0 ∧
      blk (antiT (hm ▸ Prof.properPaddedInverse PH)) (t * p) (t * p) (χ.ω.width + 1) 0
        (Fin.last χ.ω.width) = 0)
    (hw2 : χ.ω.width ≤ 2) {t : ℕ} (ht1 : 1 ≤ t) (ht : t < span χ.D) :
    ∀ d : ℕ, 0 < d → d ≤ χ.ω.width →
      (∀ d', d < d' → d' ≤ χ.ω.width →
        ¬ ReadSig (Prof.properPaddedInverse PF) (t * p) d' ∧
          ¬ ReadSig (antiT (Prof.properPaddedInverse PF)) (t * p) d') →
      ¬ (ReadSig (Prof.properPaddedInverse PF) (t * p) d ∧
        ReadSig (antiT (Prof.properPaddedInverse PF)) (t * p) d) := by
  intro d hd0 hdw _ h
  have := both_sig_le hχ hF' hD PF PH v hFeq hS hm hw0 hnosp ht1 ht hd0 hdw h.1 h.2
  omega

end SkewRestorationClock.Operators
