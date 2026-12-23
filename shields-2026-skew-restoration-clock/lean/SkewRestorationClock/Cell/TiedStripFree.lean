/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Cell.TiedStrip
import SkewRestorationClock.Cell.FreeFirstAssembly
import SkewRestorationClock.Compensation.Comp2SumProfiles

/-!
# The tied case for the strip source with `eq:free-first` from the border data

`firstHeadBetween_tied_strip_free_first` is `firstHeadBetween_tied_strip` with `hfree` replaced by
the identification of the end heads `E` of the mate with the principal blocks of the mate's
projection (`hB1`: `B_1^+` at the first internal head `p`; `hT1`: `T_+` at the terminal window
`M p`) and the border data of the positive read, `FreeFirstBorderDataAt` at `σ = 1`
(`freeFirst_at_of_border_data`); the turned read is not needed.

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Words
  SkewRestorationClock.Ribbon SkewRestorationClock.Windows SkewRestorationClock.Grid
  SkewRestorationClock.Strip SkewRestorationClock.Compensation Matrix PowerSeries

/-- **The tied case for a strip source.**  The inputs are the tied signature, the mate cuts after
the leading component, the window identification of the end heads and the border data of
`eq:free-first`. -/
theorem firstHeadBetween_tied_strip_free_first {r r' : ℕ} {PF : Profile (r + 1)}
    (PH : Profile (r' + 1))
    {ω : MarkedInner} {s t p M d : ℕ} (hω : ω.IsLegal) (hp : ω.period = p) (hf : 2 ≤ p)
    (hph : ω.HasPhases s t) {R : Diagram} (hR : IsConnectedSkew R) (hspR : span R = M)
    (hRrow : ∀ i, 1 ≤ i → i ≤ M → wordY R i = 0) (hM : 2 ≤ M) (hsep : 2 * d + 1 ≤ ω.width)
    (hPF : PF.cells = ω.compose R) (hspan : Prof.span PF = M * p + ω.width)
    (hS : PF.schur = PH.schur) (hd0 : 0 < d) (hm : Prof.span PH = Prof.span PF)
    (c1 : IsCut (hm ▸ Prof.properPaddedInverse PH) (p + (d + 1)))
    (c2 : IsCut (antiT (hm ▸ Prof.properPaddedInverse PH)) (p + (d + 1)))
    (hws : 1 * p + (d + 1) ≤ Prof.span PF + 1)
    (hspanp : ∀ CH IH : Finset (Fin (Prof.span PF + 1)),
      IsPaddedInverse (mulMat (Prof.span PF) jtSeries) (hm ▸ Prof.properPaddedInverse PH) CH IH →
      (0 : Fin (d + 1)) ∈ winSel (1 * p) d hws CH ∧ Fin.last d ∈ winSel (1 * p) d hws IH ∧
        NoStart (winSel (1 * p) d hws CH) (winSel (1 * p) d hws IH))
    (hspanm : ∀ CH' IH' : Finset (Fin (Prof.span PF + 1)),
      IsPaddedInverse (mulMat (Prof.span PF) jtSeries) (antiT (hm ▸ Prof.properPaddedInverse PH))
        CH' IH' →
      (0 : Fin (d + 1)) ∈ winSel (1 * p) d hws CH' ∧ Fin.last d ∈ winSel (1 * p) d hws IH' ∧
        NoStart (winSel (1 * p) d hws CH') (winSel (1 * p) d hws IH'))
    (hA1 : ∀ {n n' : ℕ} (P : Profile n) (P' : Profile n') (hs : Prof.span P = d)
      (hs' : Prof.span P' = d),
      Operators.blk (hm ▸ Prof.properPaddedInverse PH) (1 * p) (1 * p) (d + 1) =
        hs ▸ Prof.fullPaddedInverse P →
      Operators.blk (antiT (hm ▸ Prof.properPaddedInverse PH)) (1 * p) (1 * p) (d + 1) =
        hs' ▸ Prof.fullPaddedInverse P' → Associated P.schur P'.schur)
    {CH IH : Finset (Fin (Prof.span PF + 1))}
    (hH : IsPaddedInverse (mulMat (Prof.span PF) jtSeries) (hm ▸ Prof.properPaddedInverse PH)
      CH IH)
    (h0 : (0 : Fin (Prof.span PF + 1)) ∉ CH) (hlast : Fin.last (Prof.span PF) ∉ IH)
    {f : Lambda} (hf' : Prime f) {S : ℕ+} {m : ℕ}
    (hlift : ∀ x : LambdaField, LetterFree S x → FSmall f x → x = 0)
    (E : EndHeads LambdaField ω.width
      (boardW (Prof.span PF) (hm ▸ Prof.properPaddedInverse PH) jtSeries))
    (B1 : ℤˣ → Matrix (Fin (ω.width + 1)) (Fin (ω.width + 1)) LambdaField)
    (hB1 : B1 1 = Operators.blk
      (projOp (Prof.span PF) (hm ▸ Prof.properPaddedInverse PH) jtSeries) p p (ω.width + 1))
    (hT1 : E.T 1 = Operators.blk (projOp (Prof.span PF) (hm ▸ Prof.properPaddedInverse PH) jtSeries)
      (M * p) (M * p) (ω.width + 1))
    (hdata : FreeFirstBorderDataAt f S m p E B1 1) :
    FirstHeadBetween CH IH p (M * p) ω.width (by omega)
      (by have := Nat.le_mul_of_pos_left p (show 0 < M by omega); omega)
      (by have := Nat.le_mul_of_pos_left p (show 0 < M by omega); omega) := by
  obtain ⟨CH', IH', hH', h0', hl'⟩ := Compensation.isPaddedInverse_cast PH (Prof.span PF) hm
  have hW := constantCoeff_boardW_ne_zero hH' h0' hl'
  have hFF := freeFirst_at_of_border_data hf' hW hlift E B1 1 hdata
  exact firstHeadBetween_tied_strip PH hω hp hf hph hR hspR hRrow hM hsep hPF hspan hS hd0 hm c1 c2
    hws hspanp hspanm hA1 hH h0 hlast (by intro x hx; have := hFF x hx; rwa [hB1, hT1] at this)

end SkewRestorationClock.Cell
