/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Cell.CopyFreeFinal
import SkewRestorationClock.Cell.CopyEnds
import SkewRestorationClock.Cell.CopyPrime
import SkewRestorationClock.Cell.CopyGram
import SkewRestorationClock.Cell.CopyCuts

/-!
# The tied case for the strip source from the heights of the source strip

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`lem:tied`) with «The whole cell and the first internal head» (`eq:free-first`).

`firstHeadBetween_tied_strip_of_heights` is `firstHeadBetween_tied_strip_of_inputs` with its
constructed inputs removed:

* the end heads `E` of the mate board and the identifications `hB1`, `hE` are built
  (`exists_endHeads_of_board_caps`, with `B₁⁺` the block of `projOp` at the first internal head `p`);
  the cap pair of the strip and the initial sum come from `strip_cap_pair_for_mate`, given
  `LowEnds` of the mate selection;
  the four cuts of the mate board come from the heights `H(w) = 1` and `H(M p - 1) = 1` of the
  source strip (`four_cuts_of_heights`);
* the prime and the lift come from one occurrence `ProfileOcc PH f s` of the MATE (`hlift_of_profileOcc`);
  the strip source has none (a row strip carries no occurrence of a prime of span `p + w`,
  `Strip.no_occurrence_row_strip`), so the occurrence cannot be taken in `PF`;
* the border data of `eq:free-first` enter as one hypothesis `hdata`, over every pair of end heads
  with the two terminal blocks (`FreeFirstBorderDataAt` reads only `E.T`).

Hypotheses are contradictory for `s' ≥ p` when the source is a row strip (`no_mate_occurrence_rowStrip_span`); this is not a result about the paper's tied strip.  (`Cell/CopyRowStripEmpty`.)

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Words
  SkewRestorationClock.Ribbon SkewRestorationClock.Strip SkewRestorationClock.Windows
  SkewRestorationClock.Compensation Matrix
  PowerSeries

theorem firstHeadBetween_tied_strip_of_heights {r r' : ℕ} {PF : Profile (r + 1)}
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
    -- the mate selection has the first and the last window of the strip
    (hl : LowEnds CH IH ω p R)
    -- the prime and the lift
    {f : Lambda} {s' : ℕ} (hprime : Prime f)
    (O : ProfileOcc PH f s') (hs0 : 0 < s')
    (hd : MvPolynomial.pderiv s'.toPNat' f ∉ Ideal.span {f})
    -- the border data, for every pair of end heads with the two terminal blocks
    {m : ℕ}
    (hdata : ∀ E : EndHeads LambdaField ω.width
        (boardW (Prof.span PF) (hm ▸ Prof.properPaddedInverse PH) jtSeries),
      E.A 1 = Operators.blk (projOp (Prof.span PF) (hm ▸ Prof.properPaddedInverse PH) jtSeries)
        0 0 (ω.width + 1) →
      E.T 1 = Operators.blk (projOp (Prof.span PF) (hm ▸ Prof.properPaddedInverse PH) jtSeries)
        (M * p) (M * p) (ω.width + 1) →
      E.T (-1) = Operators.blk
        (projOp (Prof.span PF) (antiT (hm ▸ Prof.properPaddedInverse PH)) jtSeries)
        (M * p) (M * p) (ω.width + 1) →
      FreeFirstBorderDataAt f s'.toPNat' m p E
        (fun _ => Operators.blk
          (projOp (Prof.span PF) (hm ▸ Prof.properPaddedInverse PH) jtSeries) p p (ω.width + 1))
        1) :
    FirstHeadBetween CH IH p (M * p) ω.width (by omega)
      (by have := Nat.le_mul_of_pos_left p (show 0 < M by omega); omega)
      (by have := Nat.le_mul_of_pos_left p (show 0 < M by omega); omega) := by
  have hMp : 1 ≤ M * p := Nat.mul_pos (by omega) (by omega)
  have hMp2 : p ≤ M * p := Nat.le_mul_of_pos_left p (by omega)
  -- the heights of the source strip at `w` and `M p - 1`
  have hw1 : heightB PF.cells ω.width = 1 := by
    have := heightB_compose_head hω hp hf hR (j := 0) (by omega)
    rw [zero_mul, zero_add, heightB_row hR hspR hRrow (j := 0) (by omega)] at this
    rw [hPF]; exact this
  have hM1 : heightB PF.cells (M * p - 1) = 1 := by
    have := heightB_compose_private hω hp hf hR (j := M - 1) (by omega)
    rw [show M - 1 + 1 = M by omega, heightB_row hR hspR hRrow (j := M - 1) (by omega)] at this
    rw [hPF]; exact this
  -- the four cuts of the mate board from the source heights (`four_cuts_of_heights`)
  obtain ⟨-, cL, cT⟩ := four_cuts_of_heights PF PH hS hm (q := ω.width + 1) (by omega)
    (by omega) (by simpa using hw1) (by rw [show Prof.span PF - (ω.width + 1) = M * p - 1 by omega]; exact hM1)
  obtain ⟨-, dL, dT⟩ := four_cuts_of_heights PF PH hS hm (q := M * p) hMp (by omega)
    (by exact hM1) (by rw [show Prof.span PF - M * p = ω.width by omega]; exact hw1)
  obtain ⟨N, Nt, I', J, hBA, cA, cB, hsum⟩ := strip_cap_pair_for_mate PH hω hp hf hph hR hspR hRrow
    hM hPF hspan hS hm hH h0 hlast hl
  obtain ⟨E, hEA1, hET1, -, hET2⟩ := exists_endHeads_of_board_caps (by omega) hH h0 hlast cL cT dL dT
    N Nt I' J hBA cA cB hsum
  exact firstHeadBetween_tied_strip_of_inputs PH hω hp hf hph hR hspR hRrow hM hsep hPF hspan hS hd0
    hm c1 c2 hws hspanp hspanm hA1 hH h0 hlast E
    (fun _ => Operators.blk (projOp (Prof.span PF) (hm ▸ Prof.properPaddedInverse PH) jtSeries)
      p p (ω.width + 1)) rfl hET1 hprime
    (hlift_of_profileOcc hprime O hs0 hd) (hdata E hEA1 hET1 hET2)

end SkewRestorationClock.Cell
