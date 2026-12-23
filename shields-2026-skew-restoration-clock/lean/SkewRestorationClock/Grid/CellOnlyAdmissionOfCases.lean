/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Grid.NonribbonPrivateInduction
import SkewRestorationClock.Cell.FreeStopAdmitLow
import SkewRestorationClock.Cell.AdmitProfile

/-!
# `CellOnlyAdmission` from the case inputs of `prop:admission`

Formalizes `shields-2026-skew-restoration-clock.tex`, «Admitting a mark on a single copy»
(`prop:admission`: "By the one-start argument and `lem:two-starts`, only the two free first heads remain").

For an occurrence cell `Q` of a Schur mate `P₂` (source `P₁`), `CellRoutes` is the disjunction of the two
ways `prop:admission` is assembled in `Cell`:

* `StartsRoute`: the inputs of `Cell.admission_of_start_cases_low`: the private singletons `H_Q(w) = H_Q(p - 1) = 1`,
  the end heads `E` of the board of `Q` with the paired end equalities, a subfield `F` containing the row `ρ`,
  `OneStartCase` for precisely one cell-starting first head of the mate, the low-field `StartVariation` for two,
  and `TerminalInInitial` for none;
* `FreeFirstRoute`: the inputs of `Cell.admission_of_profiles_none` (the free-first-heads branch): the board data
  `D` of the source and the mate at the first internal window, one of the four first-row signatures, the cut and the
  equality `eq:free-first`, the cuts of the cell and the windows of `lem:windows`.

* `HopRoute`: the heights `H_Q(w) = H_Q(p - 1) = 1` and the operator condition `π (A - T)|_{R_0} = 0` of
  `lem:admit-test` for the plus read of `Q` alone (`Cell.admitsLegalMark_of_heights`); each case of the proof of
  `prop:admission` ends in this condition, and the held cell of the `p = 4` pair has it as a theorem.

A one-row cell (`Profile 0`) is its own case: its legal mark is an input.

`cellOnlyAdmission_of_routes`: if every occurrence cell of a Schur mate whose large components are all cells
satisfies `CellRoutes`, then `CellOnlyAdmission` holds, so `NonribbonPrivate` follows
(`nonribbonPrivate_of_induction`).  The theorem is conditional on those inputs.

Sorry-free.
-/

namespace SkewRestorationClock.Grid

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Windows
  SkewRestorationClock.Ribbon SkewRestorationClock.Words SkewRestorationClock.Cell Matrix

/-- **The inputs of `Cell.admission_of_start_cases_low` for the cell `Q` of the mate `P`.** -/
def StartsRoute {n r : ℕ} (P : Profile n) (Q : Profile (r + 1)) (p w : ℕ) : Prop :=
  heightB Q.cells w = 1 ∧ heightB Q.cells (p - 1) = 1 ∧
  ∃ E : EndHeads LambdaField w (boardW (Prof.span Q) (Prof.properPaddedInverse Q) jtSeries),
    E.A 1 = headA (Prof.span Q) w (Prof.properPaddedInverse Q) jtSeries ∧
    E.T 1 = headT (Prof.span Q) w p (Prof.properPaddedInverse Q) jtSeries ∧
    ∃ F : Subfield LambdaField,
      (∀ j, rhoRow w (boardW (Prof.span Q) (Prof.properPaddedInverse Q) jtSeries) j ∈ F) ∧
      (∀ σ : ℤˣ, StartsCell P p w σ → ¬ StartsCell P p w (-σ) → OneStartCase E) ∧
      (StartsCell P p w 1 → StartsCell P p w (-1) → ∀ u, LowVec F u →
        rhoRow w (boardW (Prof.span Q) (Prof.properPaddedInverse Q) jtSeries) ⬝ᵥ u = 0 →
          Nonempty (StartVariation E u)) ∧
      (¬ StartsCell P p w 1 → ¬ StartsCell P p w (-1) → TerminalInInitial p w Q.cells)

/-- **The inputs of `Cell.admission_of_profiles_none` (free first heads) for the cell `Q` of the mate `PH`
with source `PF`.** -/
def FreeFirstRoute {r r' k : ℕ} (PF : Profile (r + 1)) (PH : Profile (r' + 1)) (Q : Profile k)
    (p w : ℕ) : Prop :=
  1 ≤ k ∧ ∃ (hm : Prof.span PH = Prof.span PF) (b : ℕ), p ≤ b ∧ b + w = Prof.span PF ∧
    ∃ (hw0 : 0 + (w + 1) ≤ Prof.span PF + 1) (D : EnterBoardData (Prof.span PF) w p),
      D.LH = castBoard PH hm ∧
      (FirstRowZero D ∨ FirstRowUnit D ∨ FirstRowSingle D ∨ FirstRowStop D) ∧
      IsCut D.LH b ∧
      (∀ x, rhoRow w (boardW (Prof.span PF) D.LH jtSeries) ⬝ᵥ x = 0 →
        Operators.blk (projOp (Prof.span PF) D.LH jtSeries) p p (w + 1) *ᵥ x =
          Operators.blk (projOp (Prof.span PF) D.LH jtSeries) b b (w + 1) *ᵥ x) ∧
      IsCut (Prof.properPaddedInverse Q) (w + 1) ∧ IsCut (Prof.properPaddedInverse Q) p ∧
      Windows.WindowsAgree p Q.cells PH.cells

/-- **The operator condition of `lem:admit-test` for the cell `Q`**: the heights at `w` and `p - 1` are one
and `π (A - T)|_{R_0} = 0` for the plus read. -/
def HopRoute {r : ℕ} (Q : Profile (r + 1)) (p w : ℕ) : Prop :=
  heightB Q.cells w = 1 ∧ heightB Q.cells (p - 1) = 1 ∧
  ∀ x, rhoRow w (boardW (Prof.span Q) (Prof.properPaddedInverse Q) jtSeries) ⬝ᵥ x = 0 →
    InKe w ((headA (Prof.span Q) w (Prof.properPaddedInverse Q) jtSeries -
      headT (Prof.span Q) w p (Prof.properPaddedInverse Q) jtSeries) *ᵥ x)

/-- **The routes of `prop:admission` for a cell.**  A one-row cell has its legal mark as an input. -/
def CellRoutes {r : ℕ} (P₁ P₂ : Profile (r + 1)) (p w : ℕ) : ∀ {n' : ℕ}, Profile n' → Prop
  | 0, Q => AdmitsLegalMark p w Q.cells
  | _ + 1, Q => StartsRoute P₂ Q p w ∨ FreeFirstRoute P₁ P₂ Q p w ∨ HopRoute Q p w

/-- **A cell with a route admits a legal mark.** -/
theorem admits_of_routes {r n' : ℕ} {P₁ P₂ : Profile (r + 1)} {p w : ℕ} (Q : Profile n')
    (hp : 2 ≤ p) (hw : w < p) (hspan : Prof.span Q = p + w) (h : CellRoutes P₁ P₂ p w Q) :
    AdmitsLegalMark p w Q.cells := by
  cases n' with
  | zero => exact h
  | succ r' =>
    rcases h with ⟨hHw, hHp, E, hA, hT, F, hρF, hone, htwo, hnone⟩ | ⟨hk, hm, b, hb, hbm, hw0, D, hLH,
        hcase, cb, hfree, c0', cp, hWA⟩ | ⟨hHw, hHp, hop⟩
    · exact admission_of_start_cases_low P₂ Q hp hw Q.isConnectedSkew_cells hspan hHw hHp E hA hT F
        hρF hone htwo hnone
    · exact admission_of_profiles_none P₁ P₂ Q hk hm hp hw hb hbm hw0 D hLH hcase cb hfree
        Q.isConnectedSkew_cells hspan c0' cp hWA
    · exact admitsLegalMark_of_heights Q hp hw Q.isConnectedSkew_cells hspan hHw hHp hop

/-- **`CellOnlyAdmission` from the routes of `prop:admission`.**  Conditional on `CellRoutes` for every
occurrence cell of every Schur mate whose large components are all cells, at every nonribbon chart with
`0 < w` and `w + 2 ≤ p`. -/
theorem cellOnlyAdmission_of_routes
    (h : ∀ (F : Diagram) (χ : Chart) (p : ℕ), IsProperLegalOfPitch χ p → χ.IsChartOf F →
      ¬ IsRibbon χ.D → 0 < χ.ω.width → χ.ω.width + 2 ≤ p →
        ∀ (m : ℕ) (P₁ P₂ : Profile (m + 1)) (u : ℤ × ℤ),
        F = translate u P₁.cells → P₂.schur = P₁.schur →
        (∀ (A B : ℕ) (_ : IsPosComp (profRows P₂, profCols P₂) A B), p ≤ B - A →
          B - A = p + χ.ω.width) →
        ∀ (A B : ℕ) (h0 : IsPosComp (profRows P₂, profCols P₂) A B), p ≤ B - A →
          ∀ (S : Setting p χ.ω.width (B - A) (compProfile h0).schur P₁ P₂) (k : ℕ), 1 ≤ k →
            k ≤ S.O₂.r → ∀ (n' : ℕ) (Q : Profile n'), Q.cells = S.cellOf k →
              CellRoutes P₁ P₂ p χ.ω.width Q) :
    CellOnlyAdmission := by
  intro F χ p hχ hF hD hpos hw2 m P₁ P₂ u hu hS hcells A B h0 hl S k hk1 hk2
  obtain ⟨-, -, -, hp2, hwp⟩ := hχ.span_data hF
  obtain ⟨i, rfl⟩ : ∃ i, k = i + 1 := ⟨k - 1, by omega⟩
  have hi : i < S.O₂.r := by omega
  have hcell : S.cellOf (i + 1) = (compProfile (S.O₂.flags.comp i hi)).cells := by
    simp only [Setting.cellOf, hi, dite_true]
  have hspan : Prof.span (compProfile (S.O₂.flags.comp i hi)) = p + χ.ω.width := by
    have e1 : span (compProfile (S.O₂.flags.comp i hi)).cells =
        Prof.span (compProfile (S.O₂.flags.comp i hi)) := Prof.span_cells
    have e2 : span (S.cellOf (i + 1)) = B - A := by
      rw [S.span_cellOf (i + 1) hk2, if_neg (by omega)]
    rw [← e1, ← hcell, e2]
    exact hcells A B h0 hl
  have key := admits_of_routes (P₁ := P₁) (P₂ := P₂) (compProfile (S.O₂.flags.comp i hi)) hp2 hwp
    hspan (h F χ p hχ hF hD hpos hw2 m P₁ P₂ u hu hS hcells A B h0 hl S (i + 1) hk1 hk2 _ _ hcell.symm)
  rw [hcell]
  exact key

/-- **`NonribbonPrivate` from the routes of `prop:admission` for the cells.** -/
theorem nonribbonPrivate_of_routes
    (h : ∀ (F : Diagram) (χ : Chart) (p : ℕ), IsProperLegalOfPitch χ p → χ.IsChartOf F →
      ¬ IsRibbon χ.D → 0 < χ.ω.width → χ.ω.width + 2 ≤ p →
        ∀ (m : ℕ) (P₁ P₂ : Profile (m + 1)) (u : ℤ × ℤ),
        F = translate u P₁.cells → P₂.schur = P₁.schur →
        (∀ (A B : ℕ) (_ : IsPosComp (profRows P₂, profCols P₂) A B), p ≤ B - A →
          B - A = p + χ.ω.width) →
        ∀ (A B : ℕ) (h0 : IsPosComp (profRows P₂, profCols P₂) A B), p ≤ B - A →
          ∀ (S : Setting p χ.ω.width (B - A) (compProfile h0).schur P₁ P₂) (k : ℕ), 1 ≤ k →
            k ≤ S.O₂.r → ∀ (n' : ℕ) (Q : Profile n'), Q.cells = S.cellOf k →
              CellRoutes P₁ P₂ p χ.ω.width Q) :
    Ribbon.NonribbonPrivate :=
  nonribbonPrivate_of_induction (cellOnlyAdmission_of_routes h)

end SkewRestorationClock.Grid
