/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Cell/CopyEnds.lean (spanning ribbon head inclusions (prop:spanning chain))
import SkewRestorationClock.Cell.CopyEndHeads
import SkewRestorationClock.Cell.CopyInputs
import SkewRestorationClock.Strip.NeutralHead
import SkewRestorationClock.Operators.HeadsHalfTurn
import SkewRestorationClock.Strip.Band

/-!
# The inputs of the end heads of the mate: cuts, the common initial sum, the cell selection

Formalizes `shields-2026-skew-restoration-clock.tex`, «The whole cell and the first internal
head» (`eq:free-first`) and «Admitting a mark on a single copy» (`lem:admit-test`: "the cuts of `K`
give `H_K(w) = H_K(p - 1) = 1`").

* `endCuts_of_heights`: the four end cuts of the mate board `hm ▸ properPaddedInverse PH`
  (`IsCut L (w + 1)`, `IsCut (antiT L) (w + 1)`, `IsCut L a`, `IsCut (antiT L) a`) from the heights
  `H(w) = H(a - 1) = 1` of `PH` and of its half-turn `PH.rotate` (`isCut_properPadded_generic`,
  `properPaddedInverse_rotate`).
* `hsum_strip`: the common initial sum `E.A 1 + E.A (-1) = I + J` of `exists_endHeads_of_board_caps`
  for the heads `I = neutralHead ω A p 0`, `J = neutralHeadTurn ω A p 0` of the strip `ω ∘ A`
  (`Compensation.hsum_of_profiles'` at window `0`, equal Schur function and span).
* `CellSelLink`: the link between the selection of a cell board and the occurrence data of a mate
  (`child_sel`).

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Windows SkewRestorationClock.Words
  SkewRestorationClock.Strip SkewRestorationClock.Domino Matrix

/-- A cast along a span equality does not change the cut. -/
theorem isCut_cast {a b : ℕ} (h : a = b) (X : Matrix (Fin (a + 1)) (Fin (a + 1)) LambdaField)
    (d : ℕ) : IsCut (h ▸ X) d ↔ IsCut X d := by
  subst h; rfl

/-- **The four end cuts of the mate board from heights.** -/
theorem endCuts_of_heights {n n' : ℕ} (PF : Profile n) (PH : Profile n')
    (hm : Prof.span PH = Prof.span PF) {w a : ℕ} (hw : w + 1 ≤ Prof.span PH) (ha1 : 1 ≤ a)
    (ha : a ≤ Prof.span PH) (hh1 : heightB PH.cells w = 1) (hh2 : heightB PH.cells (a - 1) = 1)
    (hr1 : heightB PH.rotate.cells w = 1) (hr2 : heightB PH.rotate.cells (a - 1) = 1) :
    IsCut (hm ▸ Prof.properPaddedInverse PH) (w + 1) ∧
      IsCut (antiT (hm ▸ Prof.properPaddedInverse PH)) (w + 1) ∧
      IsCut (hm ▸ Prof.properPaddedInverse PH) a ∧
      IsCut (antiT (hm ▸ Prof.properPaddedInverse PH)) a := by
  have key : ∀ (m : ℕ) (hm' : Prof.span PH = m),
      IsCut (hm' ▸ Prof.properPaddedInverse PH) (w + 1) ∧
      IsCut (antiT (hm' ▸ Prof.properPaddedInverse PH)) (w + 1) ∧
      IsCut (hm' ▸ Prof.properPaddedInverse PH) a ∧
      IsCut (antiT (hm' ▸ Prof.properPaddedInverse PH)) a := by
    intro m hm'
    subst hm'
    have hrot := properPaddedInverse_rotate PH
    have hsr : Prof.span PH.rotate = Prof.span PH := span_rotate_eq PH
    have c1 : IsCut (Prof.properPaddedInverse PH) (w + 1) :=
      Strip.isCut_properPadded_generic PH (by omega) hw hh1
    have c3 : IsCut (Prof.properPaddedInverse PH) a :=
      Strip.isCut_properPadded_generic PH ha1 ha hh2
    have c2 : IsCut (antiT (Prof.properPaddedInverse PH)) (w + 1) := by
      rw [← hrot, isCut_cast]
      exact Strip.isCut_properPadded_generic PH.rotate (by omega) (by rw [hsr]; exact hw) hr1
    have c4 : IsCut (antiT (Prof.properPaddedInverse PH)) a := by
      rw [← hrot, isCut_cast]
      exact Strip.isCut_properPadded_generic PH.rotate ha1 (by rw [hsr]; exact ha) hr2
    exact ⟨c1, c2, c3, c4⟩
  exact key _ hm

theorem neutralHead_zero (ω : MarkedInner) (A : Diagram) (p : ℕ) :
    neutralHead ω A p 0 = Operators.blk (projOp (Prof.span (cellProfile (ω.compose A)).2)
      (Prof.properPaddedInverse (cellProfile (ω.compose A)).2) jtSeries) 0 0 (ω.width + 1) := by
  unfold neutralHead
  rw [Nat.zero_mul]

theorem neutralHeadTurn_zero (ω : MarkedInner) (A : Diagram) (p : ℕ) :
    neutralHeadTurn ω A p 0 = Operators.blk (projOp (Prof.span (cellProfile (ω.compose A)).2)
      (antiT (Prof.properPaddedInverse (cellProfile (ω.compose A)).2)) jtSeries) 0 0
      (ω.width + 1) := by
  unfold neutralHeadTurn
  rw [Nat.zero_mul]

/-- **The common initial sum of the strip `ω ∘ A` and the mate** (`hsum` of
`exists_endHeads_of_board_caps`). -/
theorem hsum_strip {ω : MarkedInner} {A : Diagram} {p r' : ℕ} (PH : Profile (r' + 1))
    (hm : Prof.span PH = Prof.span (cellProfile (ω.compose A)).2)
    (hS : (cellProfile (ω.compose A)).2.schur = PH.schur)
    (hw0 : 0 < Prof.span (cellProfile (ω.compose A)).2) :
    Operators.blk (projOp (Prof.span (cellProfile (ω.compose A)).2)
        (hm ▸ Prof.properPaddedInverse PH) jtSeries) 0 0 (ω.width + 1) +
      Operators.blk (projOp (Prof.span (cellProfile (ω.compose A)).2)
        (antiT (hm ▸ Prof.properPaddedInverse PH)) jtSeries) 0 0 (ω.width + 1) =
      neutralHead ω A p 0 + neutralHeadTurn ω A p 0 := by
  rw [neutralHead_zero, neutralHeadTurn_zero]
  exact (Compensation.hsum_of_profiles' (cellProfile (ω.compose A)).2 PH hm hS hw0 0
    (ω.width + 1)).symm

/-- **The link between the selection of a cell board and the occurrence data of a mate.**  The cell
`[g, y]`, `y = g + s`, of a board with the selection `(C, I)` is the occurrence `k` of the mate
`D` (`MateData f s`) placed at the offset `t` (`t + g = a_{k+1}`): on `[g, y]` the column set is
`{a_{k+1}} ∪ Q_c` and the row set `{e_k} ∪ Q_r`, shifted by `t` (the occurrence minor of `D` has
the opening column `a_{k+1}` and the closing row `e_k` inserted).  Producers: the window
selections of the border boards (`Grid.window_board_sel`, `first_border_G_agree_profile`, lane-grid1)
and the profile windows of the cell (`winInv_eq_proper`, lane-windows1). -/
structure CellSelLink {f : Lambda} {s : ℕ} (D : MateData f s) (k : ℕ) {n : ℕ}
    (C I : Finset (Fin n)) (g y : Fin n) : Prop where
  hk : k < D.r
  hy : (y : ℕ) = g + s
  shift : ∃ t : ℕ, t + (g : ℕ) = D.a (k + 1) ∧
    (∀ z : Fin n, (g : ℕ) ≤ z → (z : ℕ) ≤ y →
      (z ∈ C ↔ t + (z : ℕ) ∈ insert (D.a (k + 1)) D.Qc)) ∧
    (∀ z : Fin n, (g : ℕ) ≤ z → (z : ℕ) ≤ y →
      (z ∈ I ↔ t + (z : ℕ) ∈ insert (D.e k) D.Qr))

/-- **The child board is the shifted proper inverse of the cell**, from the link. -/
theorem CellSelLink.compInv_eq_child {f : Lambda} {s : ℕ} {D : MateData f s} {k : ℕ} {n : ℕ}
    {C I : Finset (Fin n)} {g y : Fin n} (hl : CellSelLink D k C I g y)
    {L : Matrix (Fin n) (Fin n) LambdaField}
    (h : CompData (toep n jtSeries) L C I g y)
    {LY : Matrix (Fin (s + 1)) (Fin (s + 1)) LambdaField} {CY IY : Finset (Fin (s + 1))}
    (hCh : Grid.IsChildBoard D k LY CY IY) (x z : Fin (s + 1)) :
    LY x z = compInv L g y ⟨g + x, by have := y.2; have := hl.hy; omega⟩
      ⟨g + z, by have := y.2; have := hl.hy; omega⟩ := by
  obtain ⟨t, hg, hC, hI⟩ := hl.shift
  exact compInv_eq_child_of_isChildBoard D hl.hk h t hg hl.hy hC hI hCh rfl x z

end SkewRestorationClock.Cell
