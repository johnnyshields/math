/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonRecognition.Comparison.RowMark
import SkewRibbonRecognition.Comparison.TwoCopySplice
import SkewRibbonRecognition.Comparison.SpliceSubst

/-!
# The rectangular splice

Formalizes `shields-2026-skew-ribbon-recognition.tex`, appendix "Whole currents and the first
complete grade" (`app:physical`, `ph:rectangular-splice`) as one statement.

For a legal horizontal row mark `ω` of case (a) and width `w ≥ 0` on a connected `A = ω.E` of
span `S`, with `Q = S - w`:

* the two-copy diagram `F = Row₂ ∘_ω A` has the beta lists `X_F = (Q + X) ∪ (X \ {S})`,
  `Y_F = (Q + (Y \ {0})) ∪ Y` and the rectangular shape condition (`TwoCopyFlags`);
* its skew Schur function is `s_F = ∑ ℓ_x R_y h_{Q+x-y}`, the global scalar `𝒢_Q`;
* if the row labels are closed under subtracting `r` at positive results and contain no multiple
  of `r`, the substitution `h_i ↦ h_i + z h_{i-r}` fixes every `R_y`, sends `ℓ_x` to
  `∑_j (-z)^j ℓ_{x+jr}`, and the coefficient of `z^{L+1}` in `s_F` is
  `(-1)^L ∑_{b=1}^r ℓ_{b+Lr} ∑_y R_y h_{S+b-r-w-y}`.

`rectangularSplice_proved` is the unconditional proof.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewRibbonRecognition.Comparison Matrix

/-- **`ph:rectangular-splice`.** -/
def RectangularSplice : Prop :=
  ∀ {ω : MarkedInner}, IsRowMark ω → ω.IsLegal → ω.case = .a → IsConnectedSkew ω.E →
    ∀ {n : ℕ} {P : Profile n}, cellProfile ω.E = ⟨n, P⟩ →
      let Q : ℤ := (span ω.E : ℤ) - ω.width
      ((∀ k j : Fin n, P.xi k.succ - P.zeta j.castSucc < Q) ∧
        ∃ P' : Profile (n + n), cellProfile (twoCopy ω) = ⟨n + n, P'⟩ ∧
          (∀ a, P'.xi a = flagRow P Q (Fin.cast (by omega) a)) ∧
            ∀ a, P'.zeta a = flagCol P Q (Fin.cast (by omega) a)) ∧
      cellSchur (twoCopy ω) = ∑ i, ∑ j, adjugate (Comparison.jtMatrix P 0) (Fin.last n) i * Comparison.jtMatrix P Q i j *
        adjugate (Comparison.jtMatrix P 0) j 0 ∧
      ∀ {r : ℕ}, 0 < r → ShiftClosed P r →
        (∀ y : Fin (n + 1),
          shiftSub r (adjugate (Comparison.jtMatrix P 0) y 0) = Polynomial.C (adjugate (Comparison.jtMatrix P 0) y 0)) ∧
        (∀ i : Fin (n + 1), shiftSub r (adjugate (Comparison.jtMatrix P 0) (Fin.last n) i) =
          ∑ j ∈ Finset.range (shiftBound P),
            (-(Polynomial.X : Polynomial Lambda)) ^ j * Polynomial.C (ellAt P (P.xi i + j * r))) ∧
        ∀ L : ℕ, (shiftSub r (cellSchur (twoCopy ω))).coeff (L + 1) =
          (-1) ^ L * ∑ b ∈ Finset.Icc (1 : ℤ) r, ellAt P (b + L * r) *
            ∑ y, hh (Q + b - r - P.zeta y) * adjugate (Comparison.jtMatrix P 0) y 0

/-- **`ph:rectangular-splice`, proved.** -/
theorem rectangularSplice_proved : RectangularSplice := by
  unfold RectangularSplice
  intro ω hrow hl hc hA n P hP Q
  have hF := twoCopyFlags_of_rowMark hrow
  refine ⟨hF hl hc hA n P hP, ?_, fun {r} hr hcl => ⟨?_, ?_, ?_⟩⟩
  · rw [cellSchur_twoCopy_of_rowMark hrow hl hc hA hP, globalScalar_eq_sum]
  · exact shiftSub_adjugate_col P hr hcl
  · exact shiftSub_adjugate_row P hr hcl
  · intro L
    have := coeff_cellSchur_twoCopy_shift hF hl hc hA hP hr hcl L
    exact this

end SkewRibbonRecognition
