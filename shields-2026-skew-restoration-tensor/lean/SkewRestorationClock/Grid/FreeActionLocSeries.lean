/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Grid/FreeActionLocSeries.lean (full module, restored from the slim version for the cell admission closure)
import SkewRestorationClock.Grid.FreeActionClosedLf
import SkewRestorationClock.Grid.LowCut
import SkewRestorationClock.Strip.WordsCellCuts

/-!
# Regularity at the prime of the four series of `lem:free-action` below the pole letter

Formalizes `shields-2026-skew-restoration-clock.tex`, «Compensated inputs and the last column»
(`lem:free-action`, proof): "For a parent end the ordinary identity specializes on the regular
prefix before the first selected occurrence; no later denominator is needed."

For a prime `f = c h_S + r` and a window `a p` with `a p + w < S`, the series `U` of a board with a cut
at `a p + w + 1` has coefficients through degree `a p + w` free of `h_S` (`lowCoeffs_of_isCut`), hence
regular at `f`.  `locSeries_unitU_of_cut` is this statement for a board;
`locSeries_endData_signal` for the signal of a strip end `ω ∘ A` with the base height
`heightB A a = 1` (the cut `isCut_compose_head`); `locSeries_childU` for the child of either kind.
`hloc_of_heights` assembles the hypothesis `hloc` of `free_action_final_strip_closed_lf` for
`a p + w < S`, a non-terminal child (`a < span` of its outer), and the base heights of the outers of
the left source, of its turn and of the child at `a`.

The case `a p + w = S` (the terminal head of a maximum whole) is not covered: the block of the board
through degree `S` contains `h_S`, and regularity there is a statement about the minor of the
block, not about the letters.

Sorry-free.
-/

namespace SkewRestorationClock.Grid

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators
  SkewRestorationClock.Domino SkewRestorationClock.Ribbon SkewRestorationClock.Compensation
  SkewRestorationClock.Strip SkewRestorationClock.Windows PowerSeries Matrix

/-- **A board with a cut at `q ≤ S` has regular coefficients through degree `q - 1`.** -/
theorem locSeries_unitU_of_cut {S : ℕ+} {f c r : Lambda} (hf : Prime f)
    (hfe : f = c * MvPolynomial.X S + r) (hc : c ≠ 0) (hcS : S ∉ c.vars) (hrS : S ∉ r.vars)
    {m : ℕ} {L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField} {C I : Finset (Fin (m + 1))}
    (hL : IsPaddedInverse (mulMat m jtSeries) L C I) (h0 : (0 : Fin (m + 1)) ∉ C) {q : ℕ}
    (hq0 : 0 < q) (hq : q ≤ m + 1) (hcut : IsCut L q) (hqS : q ≤ (S : ℕ)) :
    LocSeries f (q - 1) (unitU m L jtSeries) :=
  (lowCoeffs_of_isCut hL h0 hq0 hq hcut hqS).locSeries hf hfe hc hcS hrS

/-- **The input of a board with the cut after the head `a p` is regular through the head.** -/
theorem locSeries_board_head {S : ℕ+} {f c r : Lambda} (hf : Prime f)
    (hfe : f = c * MvPolynomial.X S + r) (hc : c ≠ 0) (hcS : S ∉ c.vars) (hrS : S ∉ r.vars)
    {m a w : ℕ} {L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField} {C I : Finset (Fin (m + 1))}
    (hL : IsPaddedInverse (mulMat m jtSeries) L C I) (h0 : (0 : Fin (m + 1)) ∉ C)
    (hw : a + (w + 1) ≤ m + 1) (cH : IsCut L (a + (w + 1))) (hlt : a + w < (S : ℕ)) :
    LocSeries f (a + w) (unitU m L jtSeries) := by
  have := locSeries_unitU_of_cut hf hfe hc hcS hrS hL h0 (q := a + (w + 1)) (by omega) hw cH
    (by omega)
  rwa [show a + (w + 1) - 1 = a + w by omega] at this

variable {p : ℕ}

/-- **The signal of a strip end is regular through the head `a p`** when the outer has the cut
after the head and `a p + w < S`. -/
theorem locSeries_diagU_head {S : ℕ+} {f c r : Lambda} (hf : Prime f)
    (hfe : f = c * MvPolynomial.X S + r) (hc : c ≠ 0) (hcS : S ∉ c.vars) (hrS : S ∉ r.vars)
    {ω : MarkedInner} (hω : ω.IsLegal) (hp : ω.period = p) (hf2 : 2 ≤ p) {A : Diagram}
    (hA : IsConnectedSkew A) {a : ℕ} (haM : a < span A) (hb : heightB A a = 1)
    (hlt : a * p + ω.width < (S : ℕ)) :
    LocSeries f (a * p + ω.width) (diagU (ω.compose A)) := by
  obtain ⟨hL, h0, -⟩ := bdL_facts (ω.compose A)
  have hsp := strip_span hω hp hA
  have hcut := isCut_compose_head hω hp hf2 hA haM hb
  have hmul : a * p ≤ span A * p := Nat.mul_le_mul_right p haM.le
  have := locSeries_unitU_of_cut hf hfe hc hcS hrS hL h0 (q := a * p + ω.width + 1) (by omega)
    (by omega) hcut (by omega)
  rwa [show a * p + ω.width + 1 - 1 = a * p + ω.width by omega] at this

theorem childOf_U_eq {fpr : Lambda} {a : ℕ} (hf : Prime fpr)
    (E : EndData p a ⊕ TermData fpr p a) :
    (childOf hf E).U = diagU ((childω E).compose (childA E)) := by
  cases E <;> rfl

/-- **`hloc` of `free_action_final_strip_closed_lf` below the pole letter.**  For `a p + w < S`, a
board with the cut after the head `a p`, and the base heights `heightB A a = 1` of the outers of the
left source, of its turn and of the child (a non-terminal one: `a < span` of its outer). -/
theorem hloc_of_heights {S : ℕ+} {f c r : Lambda} (hf : Prime f)
    (hfe : f = c * MvPolynomial.X S + r) (hc : c ≠ 0) (hcS : S ∉ c.vars) (hrS : S ∉ r.vars)
    {a m : ℕ} (EL : EndData p a) (EY : EndData p a ⊕ TermData f p a)
    (hK : (childOf hf EY).n = EL.ω.width)
    {Lc' : Matrix (Fin (Prof.span (cellProfile (rotate EL.A)).2 + 1))
      (Fin (Prof.span (cellProfile (rotate EL.A)).2 + 1)) LambdaField}
    (hLc' : IsPaddedInverse (mulMat (Prof.span (cellProfile (rotate EL.A)).2) EL.c') Lc'
      (Finset.univ.image (Prof.properCol (cellProfile (rotate EL.A)).2))
      (Finset.univ.image (Prof.properRow (cellProfile (rotate EL.A)).2)))
    {CH IH : Finset (Fin (m + 1))} {LH : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
    (hLH : IsPaddedInverse (mulMat m jtSeries) LH CH IH) (h0H : (0 : Fin (m + 1)) ∉ CH)
    (hw : a * p + (EL.ω.width + 1) ≤ m + 1) (cH : IsCut LH (a * p + (EL.ω.width + 1)))
    (hlt : a * p + EL.ω.width < (S : ℕ))
    (hbL : heightB EL.A a = 1) (hbR : heightB (rotate EL.A) a = 1)
    (haY : a < span (childA EY)) (hbY : heightB (childA EY) a = 1) :
    LocSeries f (a * p + EL.ω.width) (unitU m LH jtSeries) ∧
      LocSeries f (a * p + EL.ω.width) (childOf hf EY).U ∧
      LocSeries f (a * p + EL.ω.width) EL.signal ∧
      LocSeries f (a * p + EL.ω.width) (EL.turn hLc').signal := by
  obtain ⟨sK, tK, NK, hωK, hpK, hf2K, hphK, hAK, hRK, -, -, -, -⟩ := childStrip EY
  have hwK : (childω EY).width = EL.ω.width := (childOf_n hf EY).symm.trans hK
  refine ⟨locSeries_board_head hf hfe hc hcS hrS hLH h0H hw cH hlt, ?_, ?_, ?_⟩
  · rw [childOf_U_eq]
    have := locSeries_diagU_head hf hfe hc hcS hrS hωK hpK hf2K hAK haY hbY
      (by rw [hwK]; exact hlt)
    rwa [hwK] at this
  · exact locSeries_diagU_head hf hfe hc hcS hrS EL.hω EL.hp EL.hf2 EL.hA
      (by have := EL.haM; rw [EL.hspA]; exact this) hbL hlt
  · have hwR : (EL.turn hLc').ω.width = EL.ω.width := MarkedInner.width_rotate EL.ω
    have := locSeries_diagU_head hf hfe hc hcS hrS (EL.turn hLc').hω (EL.turn hLc').hp
      (EL.turn hLc').hf2 (EL.turn hLc').hA
      (by have := (EL.turn hLc').haM; rw [(EL.turn hLc').hspA]; exact this) hbR
      (by rw [hwR]; exact hlt)
    rwa [hwR] at this

end SkewRestorationClock.Grid
