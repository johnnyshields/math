/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Operators.Tied2OneRead

/-!
# Both source reads carrying a signature of span `d` forces `w >= 2d + 1`

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`sec:heads`, `lem:tied`): a signature of span `d` of the turned read at the internal head `t` is the
plain window having a component `[w - d, w]` (a cut at `(M - t) p + w - d` of the plain board).  Equal
blocks of the internal heads (`blk_head_eq`) and `isCut_transfer` move that cut into the window at
`t p`; the plain signature `[0, d]` has its entry `(0, d)` nonzero, so the cut at local `w - d` cannot
separate `0` from `d`: `d < w` gives `d < w - d`.

`both_sig_sep`: if both source reads of an internal head carry an initial signature of span `d < w`, then
`2 d + 1 <= w`.  Consequently the case of `LargestOnce` with a signature in both reads needs `w >= 2 d + 1`
(and `w >= 3`); with `w <= 2` the one-read condition `hone` holds in every `LargestOnce` branch whose span
is `< w`.

Sorry-free.
-/

namespace SkewRestorationClock.Operators

open Matrix SkewGluing SkewRestorationClock.Ribbon SkewRestorationClock.Words

theorem both_sig_sep {F : Diagram} {χ : Chart} {p : ℕ}
    (hχ : IsProperLegalOfPitch χ p) (hF' : χ.IsChartOf F) (hD : IsRibbon χ.D) {r r' : ℕ}
    (PF : Profile (r + 1)) (PH : Profile (r' + 1)) (v : ℤ × ℤ) (hFeq : F = translate v PF.cells)
    (hS : PF.schur = PH.schur) (hm : Prof.span PH = Prof.span PF) (hw0 : 0 < χ.ω.width)
    (hnosp : ∀ t, 1 ≤ t → t < span χ.D →
      blk (hm ▸ Prof.properPaddedInverse PH) (t * p) (t * p) (χ.ω.width + 1) 0
        (Fin.last χ.ω.width) = 0 ∧
      blk (antiT (hm ▸ Prof.properPaddedInverse PH)) (t * p) (t * p) (χ.ω.width + 1) 0
        (Fin.last χ.ω.width) = 0)
    {t : ℕ} (ht1 : 1 ≤ t) (ht : t < span χ.D) {d : ℕ} (hd0 : 0 < d) (hdw : d < χ.ω.width)
    (h1 : ReadSig (Prof.properPaddedInverse PF) (t * p) d)
    (h2 : ReadSig (antiT (Prof.properPaddedInverse PF)) (t * p) d) :
    2 * d + 1 ≤ χ.ω.width := by
  classical
  obtain ⟨hspanF, -, hM, hp, hwp⟩ := hχ.span_data hF'
  have hspanP : Prof.span PF = span χ.D * p + χ.ω.width := by
    rw [← hspanF, hFeq, SkewGluing.span_translate]
    unfold Prof.span
    exact (Prof.span_cells (P := PF)).symm
  obtain ⟨hm', cutsF, cutsG, -, -⟩ := chart_cut_families hχ hF' hD PF PH v hFeq hS
  obtain ⟨j, hj⟩ : ∃ j, span χ.D = t + j := ⟨span χ.D - t, by omega⟩
  have hj1 : 1 ≤ j := by omega
  have hjM : j < span χ.D := by omega
  obtain ⟨q1, -⟩ := blk_head_eq hχ hF' hD PF PH v hFeq hS hm hw0 hnosp ht1 ht hj1 hjM
  have hMp : span χ.D * p = t * p + j * p := by rw [hj, add_mul]
  -- the cut of the plain board from the turned signature
  have hcut := isCut_of_antiT_cut (Prof.properPaddedInverse PF) (d := t * p + (d + 1))
    (by omega) h2.1
  have hb : IsCut (Prof.properPaddedInverse PF) (j * p + (χ.ω.width - d)) := by
    have e : Prof.span PF + 1 - (t * p + (d + 1)) = j * p + (χ.ω.width - d) := by omega
    rwa [e] at hcut
  have hjt : ∃ j', j' ≤ span χ.D ∧ t * p = j' * p := ⟨t, ht.le, rfl⟩
  have hjj : ∃ j', j' ≤ span χ.D ∧ j * p = j' * p := ⟨j, hjM.le, rfl⟩
  have heq : ∀ i l : ℕ, i < χ.ω.width + 1 → l < χ.ω.width + 1 →
      ext (Prof.properPaddedInverse PF) (t * p + i) (t * p + l) =
        ext (Prof.properPaddedInverse PF) (j * p + i) (j * p + l) := by
    intro i l hi hl
    have := congrFun (congrFun q1 ⟨i, hi⟩) ⟨l, hl⟩
    simpa [blk] using this.symm
  have htr := isCut_transfer (n := χ.ω.width + 1) (e := χ.ω.width - d) (cutsF _ hjt).1
    (cutsF _ hjt).2 heq (by omega) hb
  -- the plain signature has a nonzero entry `(0, d)`
  by_contra hlt
  apply h1.2
  simp only [blk, Matrix.of_apply, Fin.val_zero, Fin.val_last, add_zero]
  exact htr (t * p) (t * p + d) (by omega) (by omega)

end SkewRestorationClock.Operators
