-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Empty/ExitRows.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Empty/ExitRows.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Empty/ExitRows.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Empty.ExitFactors

/-!
# The outer factors of `lem:empty-seams` from row divisibility

Formalizes `shields-2026-skew-ribbon-period.tex`, section "Empty overlaps and zero span remainder"
(`app:empty`, proof of `lem:empty-seams`, last paragraph): "the two actual line periods on `R_F`
make its ribbon bits vanish outside … the multiples of `AB` … Reading the original rows then gives
`eq:empty-outer-factors`".

If the ribbon outers `D`, `C` have at least two rows (in a row or a column orientation each) and
every row length of `D` is divisible by `B`, every row length of `C` by `A`, then
`D = T ∘_∅ V_B` and `C = T' ∘_∅ V_A` (`outerLineSplit_of_rows`, from `ribbon_row_decomp`), the
ribbons `T`, `T'` have equally many cells by the span law, and `empty_exit_of_outer_factors`
excludes the comparison (`empty_exit_of_rows`).

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing SkewGluing.MarkedInner

/-- All row lengths of `D`, read as a row diagram or after antitransposition, are divisible by
`B`, and `D` has at least two rows in that reading. -/
def RowsDivisible (D : Diagram) (B : ℕ) : Prop :=
  (∃ (n : ℕ) (P : Profile n), cellProfile D = ⟨n, P⟩ ∧ 1 ≤ n ∧ ∀ i, B ∣ P.r i) ∨
    (∃ (n : ℕ) (P : Profile n), cellProfile (antitranspose D) = ⟨n, P⟩ ∧ 1 ≤ n ∧ ∀ i, B ∣ P.r i)

/-- `D = T ∘_∅ V` for a proper ribbon `T` and a line `V` of `B` cells. -/
def OuterLineSplit (D : Diagram) (B : ℕ) : Prop :=
  ∃ (T V : Diagram) (v : ℤ × ℤ), IsConnectedSkew T ∧ interior T = ∅ ∧ 2 ≤ T.card ∧
    IsConnectedSkew V ∧ IsLine V ∧ V.card = B ∧ D = translate v ((emptyMarkH V).compose T)

/-- A connected diagram with empty interior is a ribbon. -/
theorem isRibbon_of_interior {D : Diagram} (hD : IsConnectedSkew D) (hI : interior D = ∅) :
    GaugeExample.IsRibbon D := by
  refine ⟨hD, fun x hx h => ?_⟩
  have : x ∈ interior D := Finset.mem_filter.mpr ⟨hx, by simpa [eCell] using h.2.2⟩
  rw [hI] at this
  exact absurd this (Finset.notMem_empty _)

theorem isLine_rowCells {B : ℕ} : IsLine (rowCells 0 (B : ℤ)) :=
  Or.inl ⟨0, fun x hx => (mem_rowCells.mp (show (x.1, x.2) ∈ rowCells 0 (B : ℤ) from hx)).1⟩

/-- **Reading the rows**: a ribbon all of whose row lengths are divisible by `B ≥ 2` splits. -/
theorem outerLineSplit_of_rows {D : Diagram} (hD : IsConnectedSkew D) (hI : interior D = ∅)
    {B : ℕ} (hB : 2 ≤ B) (h : RowsDivisible D B) : OuterLineSplit D B := by
  have hV : IsConnectedSkew (rowCells 0 (B : ℤ)) := isConnectedSkew_rowCells (by omega)
  have hVB : (rowCells 0 (B : ℤ)).card = B := by have := card_rowCells B; simpa using this
  rcases h with ⟨n, P, hP, hn, hd⟩ | ⟨n, P, hP, hn, hd⟩
  · obtain ⟨T, v, hT, hTI, hT2, hv⟩ := ribbon_row_decomp hD hI hB hP hn hd
    exact ⟨T, _, v, hT, hTI, hT2, hV, isLine_rowCells, hVB, hv⟩
  · obtain ⟨T, v, hT, hTI, hT2, hv⟩ := ribbon_col_decomp hD hI hB hP hn hd
    refine ⟨T, _, v, hT, hTI, hT2, isConnectedSkew_antitranspose hV,
      isLine_antitranspose isLine_rowCells, by rw [card_antitranspose]; exact hVB, hv⟩

/-- The span law of the horizontal empty composite. -/
theorem span_emptyMarkH_compose {X D : Diagram} (hX : IsConnectedSkew X) (hD : IsConnectedSkew D) :
    span ((emptyMarkH X).compose D) = span D * span X := by
  have h := span_compose hD (emptyMarkH_isLegal hX)
  have hw : (emptyMarkH X).width = 0 := by
    simp [MarkedInner.width, emptyMarkH, span, contents]
  rw [hw, period_emptyMarkH hX] at h
  push_cast at h
  exact_mod_cast h

/-- The span of the parent of an empty-kind chart. -/
theorem span_parent_empty {χ : Chart} {F : Diagram} (hχ : χ.IsProperLegal) (hF : χ.IsChartOf F)
    (hk : markKind χ.ω = .empty) : span F = span χ.D * span χ.ω.E := by
  obtain ⟨s, rfl⟩ := hF
  rw [span_translate, Chart.parent, eq_emptyMarkH_of_markKind hχ hk]
  exact span_emptyMarkH_compose hχ.2.2.2.1.1 hχ.1

/-- The span of a split outer is `|T| B`. -/
theorem span_of_split {D T V : Diagram} {v : ℤ × ℤ} (hT : IsConnectedSkew T)
    (hTI : interior T = ∅) (hV : IsConnectedSkew V) (hVl : IsLine V)
    (hD : D = translate v ((emptyMarkH V).compose T)) : span D = T.card * V.card := by
  rw [hD, span_translate, span_emptyMarkH_compose hV hT, card_eq_span_of_line hVl,
    IsRibbon.card_eq_span (isRibbon_of_interior hT hTI)]

/-- **`prop:empty-exit`, case `μ ≥ 2`**, from split outers. -/
theorem empty_exit_of_splits {n : ℕ} {F H : Diagram} {χ χ' : Chart}
    (c : Comparison n F H χ χ') (h1 : markKind χ.ω = .empty) (h2 : markKind χ'.ω = .empty)
    {A B : ℕ} (hB : 2 ≤ B) (hA : 2 ≤ A) (hper : B * c.p = A * c.q)
    (sD : OuterLineSplit χ.D B) (sC : OuterLineSplit χ'.D A) : False := by
  obtain ⟨T, V, tD, hT, hTI, hT2, hV, hVl, hVB, hD⟩ := sD
  obtain ⟨T', V', tC, hT', hT'I, hT'2, hV', hV'l, hV'A, hC⟩ := sC
  have hFc := connected_of_isChartOf c.minF.1 c.minF.2.1
  have hHc := connected_of_isChartOf c.minH.1 c.minH.2.1
  have hsp := span_eq_of_cellSchur_eq hFc hHc c.schur
  rw [span_parent_empty c.minF.1 c.minF.2.1 h1, span_parent_empty c.minH.1 c.minH.2.1 h2,
    span_of_split hT hTI hV hVl hD, span_of_split hT' hT'I hV' hV'l hC, hVB, hV'A] at hsp
  have hp : (c.p : ℤ) = span χ.ω.E := by
    rw [span_eq_period_of_markKind c.minF.1 h1]
    exact Int.toNat_of_nonneg c.minF.1.2.2.2.period_pos.le
  have hq : (c.q : ℤ) = span χ'.ω.E := by
    rw [span_eq_period_of_markKind c.minH.1 h2]
    exact Int.toNat_of_nonneg c.minH.1.2.2.2.period_pos.le
  have hp' : c.p = span χ.ω.E := by exact_mod_cast hp
  have hq' : c.q = span χ'.ω.E := by exact_mod_cast hq
  rw [← hp', ← hq'] at hsp
  have hAq : 0 < A * c.q := Nat.mul_pos (by omega) c.q_pos
  have hcard : T'.card = T.card := by
    have e : T.card * (B * c.p) = T'.card * (A * c.q) := by
      calc T.card * (B * c.p) = T.card * B * c.p := by ring
        _ = T'.card * A * c.q := hsp
        _ = _ := by ring
    rw [hper] at e
    exact (Nat.eq_of_mul_eq_mul_right hAq e).symm
  exact empty_exit_of_outer_factors c h1 h2 (isRibbon_of_interior hT hTI)
    (isRibbon_of_interior hT' hT'I) hT2 hcard hV hV' hVl hV'l hVB hV'A hB hA hper hD hC

/-- **`prop:empty-exit`, case `μ ≥ 2`**, from row divisibility of the two ribbon outers. -/
theorem empty_exit_of_rows {n : ℕ} {F H : Diagram} {χ χ' : Chart}
    (c : Comparison n F H χ χ') (h1 : markKind χ.ω = .empty) (h2 : markKind χ'.ω = .empty)
    {A B : ℕ} (hB : 2 ≤ B) (hA : 2 ≤ A) (hper : B * c.p = A * c.q)
    (hCI : interior χ'.D = ∅) (hD : RowsDivisible χ.D B) (hC : RowsDivisible χ'.D A) : False :=
  empty_exit_of_splits c h1 h2 hB hA hper
    (outerLineSplit_of_rows c.minF.1.1 c.ribbon hB hD)
    (outerLineSplit_of_rows c.minH.1.1 hCI hA hC)

end SkewRibbonPeriod
