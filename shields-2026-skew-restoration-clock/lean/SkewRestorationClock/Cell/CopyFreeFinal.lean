/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Cell.TiedStrip
import SkewRestorationClock.Cell.FreeFirstAssembly

/-!
# The tied case for the strip source from the named inputs of `eq:free-first`

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`lem:tied`) with «The whole cell and the first internal head» (`eq:free-first`).

`firstHeadBetween_tied_strip_of_inputs`: `firstHeadBetween_tied_strip` with its hypothesis `hfree`
(`eq:free-first` on `R_0` for the first internal head of the mate) replaced by the named inputs of
the border chain: the prime `f` and the lift `hlift`; the end heads `E` of the mate (`EndHeads` for
`W = boardW ..`), identified with the principal blocks of `projOp` of the mate board at the first
internal head (`hB1`) and at the terminal window `M p` (`hE`); and `FreeFirstBorderData`, the border
data of the plus read and every basis vector of `R_0` (`FreeFirstBorderDataAt ... 1`; the border
top `m` is the span of the border board, not that of the profile).

The end heads `E` and the identifications `hB1`, `hE` are constructed in `CopyFreeEnd`.  The border
data are the named inputs: the source border `B₁` and the mate border `B₂` of each read
(`BorderHeads`, from `Grid`'s border boards), `RegSer`/`SmallTo` of their `G`, the driver
`z^p b_j` (`driver_of_cell_at`), `hmate` (the gauge change `B_Y b = T_{-σ} b`, which for a cell with
the cut at `g + p` is `CopyGaugeCut`), `hsrc` (`hsrc_of_profiles`, `hneut_of_cap_pair`: the caps of
`capIdentification_strip_pair`) and letter-freeness.

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Words
  SkewRestorationClock.Ribbon SkewRestorationClock.Strip Matrix PowerSeries

theorem firstHeadBetween_tied_strip_of_inputs {r r' : ℕ} {PF : Profile (r + 1)} (PH : Profile (r' + 1))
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
    (E : EndHeads LambdaField ω.width
      (boardW (Prof.span PF) (hm ▸ Prof.properPaddedInverse PH) jtSeries))
    (B1 : ℤˣ → Matrix (Fin (ω.width + 1)) (Fin (ω.width + 1)) LambdaField)
    (hB1 : B1 1 = Operators.blk (projOp (Prof.span PF) (hm ▸ Prof.properPaddedInverse PH) jtSeries)
      p p (ω.width + 1))
    (hE : E.T 1 = Operators.blk (projOp (Prof.span PF) (hm ▸ Prof.properPaddedInverse PH) jtSeries)
      (M * p) (M * p) (ω.width + 1))
    {f : Lambda} (hprime : Prime f) {S : ℕ+}
    (hlift : ∀ x : LambdaField, SkewRestorationClock.Grid.LetterFree S x →
      SkewRestorationClock.Windows.FSmall f x → x = 0)
    {m : ℕ} (hdata : FreeFirstBorderDataAt f S m p E B1 1) :
    FirstHeadBetween CH IH p (M * p) ω.width (by omega)
      (by have := Nat.le_mul_of_pos_left p (show 0 < M by omega); omega)
      (by have := Nat.le_mul_of_pos_left p (show 0 < M by omega); omega) := by
  have hW := constantCoeff_boardW_ne_zero hH h0 hlast
  have hf1 := freeFirst_at_of_border_data hprime hW hlift E B1 1 hdata
  exact firstHeadBetween_tied_strip PH hω hp hf hph hR hspR hRrow hM hsep hPF hspan hS hd0 hm c1 c2
    hws hspanp hspanm hA1 hH h0 hlast (fun x hx => by
      have := hf1 x hx
      rwa [hB1, hE] at this)

end SkewRestorationClock.Cell
