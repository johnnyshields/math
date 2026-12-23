/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Compensation/Comp2SumProfiles.lean (closure of lem_windows_chart_source for the nonribbon chain)
import SkewRestorationClock.Compensation.Comp2InitialSums
import SkewRestorationClock.Operators.ChiValue
import SkewRestorationClock.Operators.Diagram

/-!
# The initial sums for the source and mate profiles

Formalizes `shields-2026-skew-restoration-clock.tex`, «Calibration on the pitch grid»
(`eq:two-frames`): "The initial and terminal sums are common on the two originals."

`head_sums_common_letters`: `head_sums_common` with the derivations `∂_{h_k}` and the variations
along `z^k` supplied (`exists_letter_derivation`, `exists_variation`).
`hsum_of_profiles`: for the source profile `PF` and the mate profile `PH` of equal span `w > 0` and
equal Schur function, the sums of the head blocks of the plus and minus readings at every window agree
(at the window `0` and length `w + 1`: `I + J = I' + J'`).  The mate board is the transport
`hm ▸ properPaddedInverse PH` along the equality of spans; its selection `(CH, IH)` is the image of the
proper columns and rows (hypothesis `hH`, as in the other uses of the transport).

Sorry-free.
-/

namespace SkewRestorationClock.Compensation

open SkewGluing PowerSeries Matrix SkewRestorationClock.Operators SkewRestorationClock.Ribbon

theorem head_sums_common_letters {m : ℕ} {LF LH : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
    {CF IF CH IH : Finset (Fin (m + 1))}
    (hF : IsPaddedInverse (mulMat m jtSeries) LF CF IF)
    (hH : IsPaddedInverse (mulMat m jtSeries) LH CH IH)
    (h0F : 0 ∉ CF) (h0H : 0 ∉ CH) (hlastF : Fin.last m ∉ IF) (hlastH : Fin.last m ∉ IH)
    (hχ : coeff m (valueV m LF jtSeries) = coeff m (valueV m LH jtSeries)) (a ℓ : ℕ) :
    Operators.blk (projOp m LF jtSeries) a a ℓ + Operators.blk (projOp m (antiT LF) jtSeries) a a ℓ =
      Operators.blk (projOp m LH jtSeries) a a ℓ +
        Operators.blk (projOp m (antiT LH) jtSeries) a a ℓ :=
  head_sums_common hF hH h0F h0H hlastF hlastH hχ (exists_letter_derivation m) (exists_variation m) a ℓ

/-- **The initial sums of the source and mate profiles agree.** -/
theorem hsum_of_profiles {n n' : ℕ} (PF : Profile n) (PH : Profile n')
    (hm : Prof.span PH = Prof.span PF) (hS : PF.schur = PH.schur) (hw0 : 0 < Prof.span PF)
    {CH IH : Finset (Fin (Prof.span PF + 1))}
    (hH : IsPaddedInverse (mulMat (Prof.span PF) jtSeries) (hm ▸ Prof.properPaddedInverse PH) CH IH)
    (h0H : (0 : Fin (Prof.span PF + 1)) ∉ CH) (hlastH : Fin.last (Prof.span PF) ∉ IH) (a ℓ : ℕ) :
    Operators.blk (projOp (Prof.span PF) (Prof.properPaddedInverse PF) jtSeries) a a ℓ +
        Operators.blk (projOp (Prof.span PF) (antiT (Prof.properPaddedInverse PF)) jtSeries) a a ℓ =
      Operators.blk (projOp (Prof.span PF) (hm ▸ Prof.properPaddedInverse PH) jtSeries) a a ℓ +
        Operators.blk (projOp (Prof.span PF) (antiT (hm ▸ Prof.properPaddedInverse PH)) jtSeries) a a
          ℓ :=
  head_sums_common_letters (Prof.isPaddedInverse_properPaddedInverse PF) hH
    (Prof.properPadded_zero_notMem PF) h0H (Prof.properPadded_last_notMem PF) hlastH
    (chi_eq_of_schur_eq PF PH rfl hm hS hw0) a ℓ

/-- **The transported proper board of a profile is a board.**  For `Prof.span PH = n` the transport
`h ▸ properPaddedInverse PH` is a padded inverse of `M_𝓗` on `Fin (n + 1)` with `0` not a selected column
and `n` not a selected row. -/
theorem isPaddedInverse_cast {n' : ℕ} (PH : Profile n') (n : ℕ) (h : Prof.span PH = n) :
    ∃ CH IH : Finset (Fin (n + 1)),
      IsPaddedInverse (mulMat n jtSeries) (h ▸ Prof.properPaddedInverse PH) CH IH ∧
        (0 : Fin (n + 1)) ∉ CH ∧ Fin.last n ∉ IH := by
  subst h
  exact ⟨_, _, Prof.isPaddedInverse_properPaddedInverse PH, Prof.properPadded_zero_notMem PH,
    Prof.properPadded_last_notMem PH⟩

/-- **The initial sums of the source and mate profiles agree, without the board hypotheses.** -/
theorem hsum_of_profiles' {n n' : ℕ} (PF : Profile n) (PH : Profile n')
    (hm : Prof.span PH = Prof.span PF) (hS : PF.schur = PH.schur) (hw0 : 0 < Prof.span PF)
    (a ℓ : ℕ) :
    Operators.blk (projOp (Prof.span PF) (Prof.properPaddedInverse PF) jtSeries) a a ℓ +
        Operators.blk (projOp (Prof.span PF) (antiT (Prof.properPaddedInverse PF)) jtSeries) a a ℓ =
      Operators.blk (projOp (Prof.span PF) (hm ▸ Prof.properPaddedInverse PH) jtSeries) a a ℓ +
        Operators.blk (projOp (Prof.span PF) (antiT (hm ▸ Prof.properPaddedInverse PH)) jtSeries) a a
          ℓ := by
  obtain ⟨CH, IH, hH, h0H, hlastH⟩ := isPaddedInverse_cast PH (Prof.span PF) hm
  exact hsum_of_profiles PF PH hm hS hw0 hH h0H hlastH a ℓ

end SkewRestorationClock.Compensation
