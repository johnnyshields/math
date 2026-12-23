/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Domino/HeadLayoutAssembly.lean (full module, restored from the slim version for the cell admission closure)
import SkewRestorationClock.Domino.CoveredMateComponent
import SkewRestorationClock.Grid.CoveredHeadRepair
import SkewRestorationClock.Grid.RouteFinal

/-!
# `NonribbonHeadLayoutP` from the free heads and the sandwich of the cells

Formalizes `shields-2026-skew-restoration-clock.tex`, «Whole components and the two end windows»
(`lem:windows`) and «Admitting a mark on a single copy» (`prop:admission`).

`NonribbonHeadLayoutP` (`Grid/CoveredHeadRepair`) asks, for a proper legal chart of nonribbon outer
and every connected Schur mate `H`, a predicate `large` on `(a, l)` such that every head of a large
interval is a `CoveredHeadAtP` head and every head outside all large intervals has
`FirstHeadBetween`.

`LargeMateComp H p w a l`: `H` has, for a profile `PH`, a positive component `[A, B]` of its proper
flags with `p ≤ B - A`, `A = a p`, `B = (a + l) p + w`.  With this `large`:

* the covered clause is proved (`covered_of_mate_component`, `coveredHeadAtP_translate`), from the
  named input `CellSandwichInput` for the cell components `l = 1` only (for `l ≥ 2` the sandwich is
  the induction hypothesis in `coveredHeadAt'_of_P`, not part of `CoveredHeadAtP`);
* the free clause is the named input `FreeHeadsBetweenInput`.

`nonribbon_headLayoutP_of_inputs`: `NonribbonHeadLayoutP` from these two inputs.  The induction
hypothesis `ThmPitchAt m`, `m < n`, of `NonribbonHeadLayoutP` is not used.

Sorry-free.
-/

namespace SkewRestorationClock.Domino

open SkewGluing SkewRestorationClock SkewRestorationClock.Operators SkewRestorationClock.Ribbon
  SkewRestorationClock.Windows SkewRestorationClock.Grid SkewRestorationClock.Words

/-- **The large intervals of a mate**: `H` has a positive component of span at least `p` with
opening `a p` and closing `(a + l) p + w`. -/
def LargeMateComp (H : Diagram) (p w a l : ℕ) : Prop :=
  ∃ (r : ℕ) (P : Profile (r + 1)) (v : ℤ × ℤ), H = translate v P.cells ∧
    ∃ (A B : ℕ) (_ : IsPosComp (profRows P, profCols P) A B), p ≤ B - A ∧ A = a * p ∧
      B = (a + l) * p + w

/-- **The sandwich of the cell components** (`prop:admission`): for a proper legal chart of
nonribbon outer, every connected Schur mate and every profile of it. -/
def CellSandwichInput : Prop :=
  ∀ (F : Diagram) (χ : Chart) (p : ℕ), IsProperLegalOfPitch χ p → χ.IsChartOf F →
    ¬ IsRibbon χ.D → ∀ H : Diagram, IsConnectedSkew H → cellSchur H = cellSchur F →
    ∀ {r : ℕ} (PH : Profile (r + 1)) (v : ℤ × ℤ), H = translate v PH.cells →
      CellSandwich χ.ω.E PH.cells p χ.ω.width

/-- **`FirstHeadBetween` at the heads outside every large interval of the mate.** -/
def FreeHeadsBetweenInput : Prop :=
  ∀ (F : Diagram) (χ : Chart) (p : ℕ), IsProperLegalOfPitch χ p → χ.IsChartOf F →
    ¬ IsRibbon χ.D → ∀ H : Diagram, IsConnectedSkew H → cellSchur H = cellSchur F →
    ∀ j, 1 ≤ j → j < span χ.D →
      (∀ a l, LargeMateComp H p χ.ω.width a l → ¬ (a ≤ j ∧ j ≤ a + l)) →
      ∀ {r : ℕ} (PH : Profile (r + 1)) (v : ℤ × ℤ), H = translate v PH.cells →
        ∀ (hw0 : 0 + (χ.ω.width + 1) ≤ Prof.span PH + 1)
          (hws : j * p + (χ.ω.width + 1) ≤ Prof.span PH + 1)
          (hbm : span χ.D * p + χ.ω.width = Prof.span PH),
          Cell.FirstHeadBetween (Finset.univ.image (Prof.properCol PH))
            (Finset.univ.image (Prof.properRow PH)) (j * p) (span χ.D * p) χ.ω.width hbm hw0 hws

/-- **`NonribbonHeadLayoutP` from the sandwich of the cells and `FirstHeadBetween` at the free
heads.** -/
theorem nonribbon_headLayoutP_of_inputs (hC : CellSandwichInput) (hB : FreeHeadsBetweenInput) :
    NonribbonHeadLayoutP := by
  intro n _ F χ p hχ hF hn hD H hH hS
  refine ⟨fun a l => LargeMateComp H p χ.ω.width a l, ?_,
    fun j hj1 hjM hfree {r} PH v hHeq hw0 hws hbm =>
      hB F χ p hχ hF hD H hH hS j hj1 hjM hfree PH v hHeq hw0 hws hbm⟩
  intro a l hl j haj hjl
  obtain ⟨r, PH, v, hHeq, A, B, h0, hlarge, hAa, hBb⟩ := hl
  -- a profile of the source with the row count of the mate
  have hFc : IsConnectedSkew F := by
    obtain ⟨t, ht⟩ := hF
    rw [ht]; exact isConnectedSkew_translate t (parentConnected hχ.1)
  obtain ⟨m, PF, u, hFeq⟩ := hFc.exists_profile
  have hrows : m = r + 1 := by
    have h1 : numRows F = m + 1 := by rw [hFeq]; exact numRows_translate_cells PF u
    have h2 : numRows H = r + 1 + 1 := by rw [hHeq]; exact numRows_translate_cells PH v
    have := numRows_eq_of_cellSchur_eq hH hFc hS
    omega
  subst hrows
  have hSch : PF.schur = PH.schur := by
    have h1 : cellSchur F = PF.schur := by rw [hFeq, cellSchur_translate, cellSchur_cells]
    have h2 : cellSchur H = PH.schur := by rw [hHeq, cellSchur_translate, cellSchur_cells]
    rw [← h1, ← h2, hS]
  obtain ⟨t, ht⟩ := hF
  have hPF : PF.cells = translate (-u + t) χ.parent := by
    rw [eq_translate_symm hFeq, ht, translate_translate_eq]
  obtain ⟨a', l', hl1, hA', hB', hcov⟩ := covered_of_mate_component hχ rfl hPF hSch
    (hC F χ p hχ ⟨t, ht⟩ hD H hH hS PH v hHeq) h0 hlarge
  have hpp : 0 < p := by
    obtain ⟨-, -, -, hp2, -⟩ := hχ.span_data ⟨t, ht⟩
    omega
  have haa : a = a' := Nat.eq_of_mul_eq_mul_right hpp (by rw [← hAa, hA'])
  have hll : l = l' := by
    have : (a + l) * p = (a' + l') * p := by
      have := hBb.symm.trans hB'
      omega
    have := Nat.eq_of_mul_eq_mul_right hpp this
    omega
  subst haa; subst hll
  have hcard : χ.parent.card = n := by
    rw [← hn, ht, card_translate]
  have := coveredHeadAtP_translate PH.isConnectedSkew_cells v (hcov j haj hjl)
  rw [hcard] at this
  rwa [← hHeq] at this

/-- **`ThmPitch` from the route inputs with the head layout replaced by its two named inputs.** -/
theorem thmPitch_of_route_inputs_layout (hsel : RibbonSelIncl) (hP : NonribbonPrivate)
    (hI : NonribbonThinIncl) (hC : CellSandwichInput) (hB : FreeHeadsBetweenInput) : ThmPitch :=
  thmPitch_of_route_inputs hsel hP hI (nonribbon_headLayoutP_of_inputs hC hB)

end SkewRestorationClock.Domino
