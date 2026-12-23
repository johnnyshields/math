/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Probes/MixedEnd.lean (spanning ribbon head inclusions)
import SkewRestorationClock.Probes.MixedCut
import SkewRestorationClock.Operators.ConjWindow

/-!
# The end cut of a head free in one reading and covered in the other, by the half-turn

Formalizes `shields-2026-skew-restoration-clock.tex`, «Calibration on the pitch grid»
(`lem:private-return`, proof): "the contribution from any covering large component by the preceding
comparison".

A cut of the forward board at `i p + w + 1` is a cut of the turned board at `m + 1 - (i p + w + 1) = (M - i) p`
(`m = M p + w`).  So the end cut of a head `i` is the START cut, in the turned board, of the head `j = M - i`.
When `j` is free in the turned layout and covered by an interval of the forward layout, the start cut of
the turned board is `isCut_start_of_turned_zero` for the turned boards (`board_antiT`, `chi_antiT`), with
the roles of the readings exchanged: the turned small extremes at `j p`, the forward `CoveredBlock`
crossing zeros (`CoveredBlock.crossZero`) and the source crossing zeros at `j p`.  `isCut_end_of_forward_covered`
is this statement; it replaces the end-cut input of a mixed head when the turned layout is the reflection of the
forward layout.

Sorry-free.
-/

namespace SkewRestorationClock.Probes

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Ribbon SkewRestorationClock.Grid
  PowerSeries

theorem isCut_end_of_forward_covered {m : ℕ}
    {LF LH : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
    {CF IF CH IH : Finset (Fin (m + 1))}
    (hF : IsPaddedInverse (mulMat m jtSeries) LF CF IF)
    (hH : IsPaddedInverse (mulMat m jtSeries) LH CH IH)
    (h0F : 0 ∉ CF) (h0H : 0 ∉ CH) (hlastF : Fin.last m ∉ IF) (hlastH : Fin.last m ∉ IH)
    (hχ : coeff m (valueV m LF jtSeries) = coeff m (valueV m LH jtSeries))
    {p w M i j : ℕ} (hm : m = M * p + w) (hij : i + j = M)
    (hsmallT : ∀ a b : Fin (m + 1), (a : ℕ) < j * p → j * p ≤ (b : ℕ) →
      projOp m (antiT LH) jtSeries a b ≠ 0 → (b : ℕ) - (a : ℕ) < p)
    {T : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField} {S R : LambdaField⟦X⟧} {a0 l w' Mt : ℕ}
    (hC : CoveredBlock (projOp m LH jtSeries) T S R p a0 l w' Mt) (h1 : a0 ≤ j) (h2 : j ≤ a0 + l)
    (hsrc : SourceCrossZero (projOp m LF jtSeries) (projOp m (antiT LF) jtSeries) (j * p) p) :
    IsCut LH (i * p + (w + 1)) := by
  obtain ⟨hF', h0F', hlastF'⟩ := board_antiT hF h0F hlastF
  obtain ⟨hH', h0H', hlastH'⟩ := board_antiT hH h0H hlastH
  have hχ' : coeff m (valueV m (antiT LF) jtSeries) = coeff m (valueV m (antiT LH) jtSeries) := by
    rw [chi_antiT, chi_antiT]; exact hχ
  have hcut : IsCut (antiT LH) (j * p) := by
    refine isCut_start_of_turned_zero hF' hH' h0F' h0H' hlastF' hlastH' hχ' (j * p) p hsmallT ?_ ?_
    · intro a b ha hb hr
      rw [antiT_antiT]
      have := hC.crossZero h1 h2 (k := a) (j := b) ha hb hr
      rwa [Operators.ext_fin] at this
    · intro a b ha hb hr
      rw [antiT_antiT]
      exact ⟨(hsrc a b ha hb hr).2, (hsrc a b ha hb hr).1⟩
  have hd : i * p + (w + 1) ≤ m + 1 := by
    have : i * p ≤ M * p := Nat.mul_le_mul_right p (by omega)
    omega
  have e : m + 1 - (i * p + (w + 1)) = j * p := by
    have : (i + j) * p = i * p + j * p := by ring
    rw [hij] at this
    omega
  have := isCut_antiT_of (antiT LH) hd (by rw [e]; exact hcut)
  rwa [antiT_antiT] at this

end SkewRestorationClock.Probes
