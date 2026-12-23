/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Strip/WordsClosed.lean (dependency closure of the cell admission)
import SkewRestorationClock.Strip.WordsDir

/-!
# `lem:free-action` for the strip setting

Formalizes `shields-2026-skew-restoration-clock.tex`, «Compensated inputs and the last column»
(`lem:free-action`).

`free_action_final_strip_closed` is `free_action_final_strip_profiles` with the right end data the
half-turn of the left one (`EndData.turn`), the Gram series `W = H U U'` of the board `LH`, its low
gauges supplied by `W_low_eq_of_lowEnds` (`LowEnds`: the board has the first and last window
selections of the strips of the left source and of the child), the directions supplied by
`hdir_of_variation`, and the constants of the three signals derived.

Remaining inputs, in the statement: `hLc'` (coarse board of the turned outer), `hm`, `hS` (equal
span and Schur function of the child and the source composites), `LowEnds` for the two strips,
`hspan`, `hD` (derivations with a small value at the prime and the variation `f°`), `hY` (strip
hypotheses of the child along `f°`), `hloc`, `hnb`, `hfree`, and the board `LH` with its cut.

Sorry-free.
-/

namespace SkewRestorationClock.Strip

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators
  SkewRestorationClock.Domino SkewRestorationClock.Ribbon SkewRestorationClock.Compensation
  SkewRestorationClock.Windows SkewRestorationClock.Grid PowerSeries Matrix

theorem constantCoeff_childU {p a : ℕ} {fpr : Lambda} (hf : Prime fpr)
    (E : EndData p a ⊕ TermData fpr p a) : constantCoeff (childOf hf E).U = 1 := by
  cases E <;> exact constantCoeff_diagU _

/-- **`free_action_final` for the strip setting.**  See the module docstring. -/
theorem free_action_final_strip_closed {p a : ℕ} {fpr : Lambda} {S : ℕ+} {c r : Lambda}
    (hf : Prime fpr) (hfe : fpr = c * MvPolynomial.X S + r) (hc : c ≠ 0) (hcS : S ∉ c.vars)
    (hr : S ∉ r.vars) {m : ℕ} (EL : EndData p a) (EY : EndData p a ⊕ TermData fpr p a)
    (hK : (childOf hf EY).n = EL.ω.width)
    {Lc' : Matrix (Fin (Prof.span (cellProfile (rotate EL.A)).2 + 1))
      (Fin (Prof.span (cellProfile (rotate EL.A)).2 + 1)) LambdaField}
    (hLc' : IsPaddedInverse (mulMat (Prof.span (cellProfile (rotate EL.A)).2) EL.c') Lc'
      (Finset.univ.image (Prof.properCol (cellProfile (rotate EL.A)).2))
      (Finset.univ.image (Prof.properRow (cellProfile (rotate EL.A)).2)))
    (hm : Prof.span (cellProfile (EL.ω.compose EL.A)).2 =
      Prof.span (cellProfile ((childω EY).compose (childA EY))).2)
    (hS : (cellProfile ((childω EY).compose (childA EY))).2.schur =
      (cellProfile (EL.ω.compose EL.A)).2.schur)
    (hw : a * p + (EL.ω.width + 1) ≤ m + 1)
    {CH IH : Finset (Fin (m + 1))} {LH : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
    (hLH : IsPaddedInverse (mulMat m jtSeries) LH CH IH) (h0H : (0 : Fin (m + 1)) ∉ CH)
    (lH : Fin.last m ∉ IH) (cH : IsCut LH (a * p + (EL.ω.width + 1)))
    (hLowL : LowEnds CH IH EL.ω p EL.R) (hLowK : LowEnds CH IH (childω EY) p (childR EY))
    (hspan : Prof.span (cellProfile (EL.ω.compose EL.R)).2 ≤ m)
    (hloc : LocSeries fpr (a * p + EL.ω.width) (unitU m LH jtSeries) ∧
      LocSeries fpr (a * p + EL.ω.width) (childOf hf EY).U ∧
      LocSeries fpr (a * p + EL.ω.width) EL.signal ∧
      LocSeries fpr (a * p + EL.ω.width) (EL.turn hLc').signal)
    (hnb : SmallSeries fpr (a * p + EL.ω.width)
      (unitU m LH jtSeries * (childOf hf EY).U - EL.signal * (EL.turn hLc').signal))
    (hD : ∀ x : Fin (EL.ω.width + 1) → Lambda,
      rhoRow EL.ω.width (jtSeries * unitU m LH jtSeries * unitU m (antiT LH) jtSeries) ⬝ᵥ lamVec x = 0 →
      ∃ D : DerOn LambdaField, Direction fpr m (a * p) (lamVec x) D
        (fcirc (jtSeries * gammaPair (EL.ω.compose EL.R)) (jtSeries * unitU m LH jtSeries * unitU m (antiT LH) jtSeries) EL.ω.width a p (lamVec x)))
    (hY : ∀ x : Fin (EL.ω.width + 1) → Lambda,
      rhoRow EL.ω.width (jtSeries * unitU m LH jtSeries * unitU m (antiT LH) jtSeries) ⬝ᵥ lamVec x = 0 →
      ∀ D : DerOn LambdaField,
        IsVariation D m jtSeries
          (fcirc (jtSeries * gammaPair (EL.ω.compose EL.R)) (jtSeries * unitU m LH jtSeries * unitU m (antiT LH) jtSeries) EL.ω.width a p (lamVec x)) →
        (childOf hf EY).Dir D
          (fcirc (jtSeries * gammaPair (EL.ω.compose EL.R)) (jtSeries * unitU m LH jtSeries * unitU m (antiT LH) jtSeries) EL.ω.width a p (lamVec x)))
    (hfree : ∀ x : Fin (EL.ω.width + 1) → Lambda,
      rhoRow EL.ω.width (jtSeries * unitU m LH jtSeries * unitU m (antiT LH) jtSeries) ⬝ᵥ lamVec x = 0 →
      ∀ j : Fin (EL.ω.width + 1),
      LetterFree S ((neutralHead EL.ω EL.R p a *ᵥ lamVec x) j +
        (castMat (MarkedInner.width_rotate EL.ω)
          (neutralHead (EL.turn hLc').ω (EL.turn hLc').R p a) *ᵥ lamVec x) j -
        (Operators.blk (projOp m LH jtSeries) (a * p) (a * p) (EL.ω.width + 1) *ᵥ lamVec x) j -
        (castMat hK (childOf hf EY).Bm *ᵥ lamVec x) j)) :
    AgreesOnR0 (jtSeries * unitU m LH jtSeries * unitU m (antiT LH) jtSeries)
      (adj (Operators.gram EL.ω.width
        (jtSeries * unitU m LH jtSeries * unitU m (antiT LH) jtSeries))
        (castMat hK (childOf hf EY).Bm))
      (Operators.blk (projOp m LH jtSeries) (a * p) (a * p) (EL.ω.width + 1)) := by
  obtain ⟨sK, tK, NK, hωK, hpK, hf2K, hphK, hAK, hRK, -, -, -, -⟩ := childStrip EY
  have hwK : (childω EY).width = EL.ω.width := (childOf_n hf EY).symm.trans hK
  have hwm : EL.ω.width ≤ m := by omega
  have hU : constantCoeff (unitU m LH jtSeries) = 1 := unitU_const hLH h0H
  have h0H' : (0 : Fin (m + 1)) ∉ IH.map Fin.revPerm.toEmbedding := by
    rw [Finset.mem_map_equiv]; simpa using lH
  have hU' : constantCoeff (unitU m (antiT LH) jtSeries) = 1 :=
    unitU_const (isPaddedInverse_antiT hLH) h0H'
  have hW0 : constantCoeff (jtSeries * unitU m LH jtSeries * unitU m (antiT LH) jtSeries) ≠ 0 := by
    rw [map_mul, map_mul, constantCoeff_jtSeries, hU, hU']; simp
  have hWL := W_low_eq_of_lowEnds hLH h0H lH EL.hω EL.hp EL.hf2 EL.hR hwm hLowL
  have hWK := W_low_eq_of_lowEnds hLH h0H lH hωK hpK hf2K hRK (by omega) hLowK
  rw [hwK] at hWK
  exact free_action_final_strip_profiles (ER := EL.turn hLc') hf hfe hc hcS hr EL EY hK
    (MarkedInner.width_rotate EL.ω) rfl rfl rfl hm hS hw hW0 hWL hWK hLH h0H lH cH
    (constantCoeff_childU hf EY) (constantCoeff_diagU _) (constantCoeff_diagU _) hloc hnb
    (hdir_of_variation hf EL EY hLc' hspan hD hY) hfree

end SkewRestorationClock.Strip
