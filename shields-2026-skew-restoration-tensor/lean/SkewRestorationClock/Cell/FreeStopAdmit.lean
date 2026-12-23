/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Cell/FreeStopAdmit.lean (full module, restored from the slim version for the cell admission closure)
import SkewRestorationClock.Cell.FreeStopSpan

/-!
# `prop:admission` when neither read starts a cell at the first head

Formalizes `shields-2026-skew-restoration-clock.tex`, «Admitting a mark on a single copy»
(`prop:admission`): "By the one-start argument and `lem:two-starts`, only the two free first heads
remain.  It suffices that the first internal head in one read lie between its actual caps."

`FirstRowZero`, `FirstRowUnit`, `FirstRowSingle`, `FirstRowStop` are the four signature cases of the
first rows of the two first heads, each with its hypotheses; `incl_mate_of_cases` gives the initial
inclusion from any of them.  `admission_of_profiles_none` is the end-to-end statement for a pair of
Schur-equal profiles: `EnterBoardData` for the proper boards, one signature case, `eq:free-first`
for the first head, the cuts of the cell and the windows of `lem:windows` give
`AdmitsLegalMark p w Q.cells`.

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing PowerSeries Matrix SkewRestorationClock.Operators

variable {m w s : ℕ}

/-- Absence or two unit signatures: the first rows of the two first heads agree. -/
def FirstRowZero (D : EnterBoardData m w s) : Prop :=
  ∀ j, Operators.blk (projOp m D.LH jtSeries) s s (w + 1) 0 j =
    Operators.blk (projOp m (antiT D.LH) jtSeries) s s (w + 1) 0 j

/-- A single unit signature: the first rows differ at the entry `0` only; the diagonal of
`lem:unique-end`. -/
def FirstRowUnit (D : EnterBoardData m w s) : Prop :=
  (∀ k : Fin (w + 1), 0 < (k : ℕ) →
    Operators.blk (projOp m D.LH jtSeries) s s (w + 1) 0 k =
      Operators.blk (projOp m (antiT D.LH) jtSeries) s s (w + 1) 0 k) ∧ UniqueEndDiag D 0

/-- A single greatest signature `d > 0`: the first rows at `s` and at the mirror window `s'` end
at `d` with nonzero entry `d`; the `d`-diagonal of `lem:unique-end`. -/
def FirstRowSingle (D : EnterBoardData m w s) : Prop :=
  ∃ (s' d c : ℕ) (_ : s + (w + 1) + s' = m + 1) (hcd : c + d = w), 0 < d ∧
    (∀ k : Fin (w + 1), d < (k : ℕ) →
      Operators.blk (projOp m D.LH jtSeries) s s (w + 1) 0 k =
        Operators.blk (projOp m (antiT D.LH) jtSeries) s s (w + 1) 0 k) ∧
    Operators.blk (projOp m D.LH jtSeries) s s (w + 1) 0 ⟨d, by omega⟩ ≠
      Operators.blk (projOp m (antiT D.LH) jtSeries) s s (w + 1) 0 ⟨d, by omega⟩ ∧
    (∀ k : Fin (w + 1), d < (k : ℕ) →
      Operators.blk (projOp m D.LH jtSeries) s' s' (w + 1) 0 k =
        Operators.blk (projOp m (antiT D.LH) jtSeries) s' s' (w + 1) 0 k) ∧
    Operators.blk (projOp m D.LH jtSeries) s' s' (w + 1) 0 ⟨d, by omega⟩ ≠
      Operators.blk (projOp m (antiT D.LH) jtSeries) s' s' (w + 1) 0 ⟨d, by omega⟩ ∧
    UniqueEndDiag D d

/-- A stop `k >= 1` with the pivot of the initial heads and the free-stop conclusion. -/
def FirstRowStop (D : EnterBoardData m w s) : Prop :=
  ∃ (d c : ℕ) (hcd : c + d = w) (hc : 1 ≤ c), 0 < d ∧
    (∀ k : Fin (w + 1), d < (k : ℕ) →
      Operators.blk (projOp m D.LH jtSeries) s s (w + 1) 0 k -
        Operators.blk (projOp m (antiT D.LH) jtSeries) s s (w + 1) 0 k = 0) ∧
    Operators.blk (projOp m D.LH jtSeries) s s (w + 1) 0 ⟨d, by omega⟩ -
      Operators.blk (projOp m (antiT D.LH) jtSeries) s s (w + 1) 0 ⟨d, by omega⟩ ≠ 0 ∧
    Vz ((Operators.blk (projOp m D.LH jtSeries) 0 0 (w + 1) -
      Operators.blk (projOp m (antiT D.LH) jtSeries) 0 0 (w + 1)) *ᵥ mono w w) c ∧
    ((Operators.blk (projOp m D.LH jtSeries) 0 0 (w + 1) -
      Operators.blk (projOp m (antiT D.LH) jtSeries) 0 0 (w + 1)) *ᵥ mono w w) ⟨c, by omega⟩ =
      -(Operators.blk (projOp m D.LH jtSeries) s s (w + 1) 0 ⟨d, by omega⟩ -
        Operators.blk (projOp m (antiT D.LH) jtSeries) s s (w + 1) 0 ⟨d, by omega⟩) ∧
    (∀ k, 2 ≤ k → StopAt D k → ∀ Y, EnterOut m w s D.LH Y →
      (Y *ᵥ mono w w) ⟨c, by omega⟩ = 0) ∧
    UniqueEndDiag D d ∧ ∃ k, 1 ≤ k ∧ StopAt D k

/-- **The initial inclusion at the first internal head from any signature case.** -/
theorem incl_mate_of_cases (D : EnterBoardData m w s) (hw0 : 0 + (w + 1) ≤ m + 1)
    (h : FirstRowZero D ∨ FirstRowUnit D ∨ FirstRowSingle D ∨ FirstRowStop D) :
    Incl w s hw0 D.hws D.CH D.IH := by
  rcases h with h | ⟨h1, h2⟩ | ⟨s', d, c, hmws, hcd, hd, h1, h2, h3, h4, h5⟩ |
    ⟨d, c, hcd, hc, hd, h1, h2, h3, h4, h5, h6, h7⟩
  · exact incl_mate_zero_row D hw0 h
  · exact incl_mate_unit D hw0 h1 h2
  · exact incl_mate_single D hw0 hmws hcd hd h1 h2 h3 h4 h5
  · exact incl_mate_dichotomy D hw0 hcd hc hd h1 h2 h3 h4 h5 h6 h7

/-- The selection of a transported proper board is the transported selection. -/
theorem castBoard_sel {n : ℕ} (P : Profile n) {m' : ℕ} (h : Prof.span P = m')
    {C I : Finset (Fin (m' + 1))}
    (hP : IsPaddedInverse (mulMat m' jtSeries) (castBoard P h) C I) :
    C = h ▸ Finset.univ.image (Prof.properCol P) ∧
      I = h ▸ Finset.univ.image (Prof.properRow P) := by
  subst h
  exact padded_sel_unique hP (Prof.isPaddedInverse_properPaddedInverse P)

/-- **`prop:admission`, the free-first-heads branch, for a pair of Schur-equal profiles.**
`D` is the board data for the proper boards of `PF` (source) and `PH` (mate) at the first internal
window `p` (`exists_enterBoardData_of_profiles`); one signature case holds; `eq:free-first` holds
for the first head (`hfree`, producer `hfree_of_windows`); `b` is the terminal window; `Q` is the
cell with the windows of `lem:windows`. -/
theorem admission_of_profiles_none {r r' k : ℕ} (PF : Profile (r + 1)) (PH : Profile (r' + 1))
    (Q : Profile k) (hk : 1 ≤ k) (hm : Prof.span PH = Prof.span PF) {w p b : ℕ} (hp : 2 ≤ p)
    (hw : w < p) (hb : p ≤ b) (hbm : b + w = Prof.span PF)
    (hw0 : 0 + (w + 1) ≤ Prof.span PF + 1) (D : EnterBoardData (Prof.span PF) w p)
    (hLH : D.LH = castBoard PH hm)
    (hcase : FirstRowZero D ∨ FirstRowUnit D ∨ FirstRowSingle D ∨ FirstRowStop D)
    (cb : IsCut D.LH b)
    (hfree : ∀ x, rhoRow w (boardW (Prof.span PF) D.LH jtSeries) ⬝ᵥ x = 0 →
      Operators.blk (projOp (Prof.span PF) D.LH jtSeries) p p (w + 1) *ᵥ x =
        Operators.blk (projOp (Prof.span PF) D.LH jtSeries) b b (w + 1) *ᵥ x)
    (hconn : SkewGluing.IsConnectedSkew Q.cells) (hspan : Prof.span Q = p + w)
    (c0' : IsCut (Prof.properPaddedInverse Q) (w + 1))
    (cp : IsCut (Prof.properPaddedInverse Q) p)
    (hWA : Windows.WindowsAgree p Q.cells PH.cells) :
    AdmitsLegalMark p w Q.cells := by
  have hH' : IsPaddedInverse (mulMat (Prof.span PF) jtSeries) (castBoard PH hm) D.CH D.IH := by
    rw [← hLH]; exact D.hH
  obtain ⟨hC, hI⟩ := castBoard_sel PH hm hH'
  exact admission_of_enter_incl PH Q hk hm D hp hw hb hbm hw0 hLH.symm hC.symm hI.symm cb
    (incl_mate_of_cases D hw0 hcase) hfree hconn hspan c0' cp hWA

end SkewRestorationClock.Cell
