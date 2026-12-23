/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Domino/ThinLowerAssembly.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Domino.ThinBranchA
import SkewRestorationClock.Grid.ThinInclChart
import SkewRestorationClock.Grid.NativeThinHead

/-!
# `NonribbonThinLower` from the zero-corner thin heads

Formalizes `shields-2026-skew-restoration-clock.tex`, «Compensated inputs and the last column»
(`lem:native-pair`, `lem:last-column`) and «The end inclusions for ribbon outers» (`lem:span-head`)
at the thin heads of a nonribbon outer.

At a thin head `j` of a nonribbon chart one of two cases holds for a source `PF`:
one of the two source corners `blk L (j p) (j p) (w + 1) 0 w` (plain, turned) is nonzero (branch A,
`thinLower_of_source_corners`), or both vanish (branch B).

`ThinBranchBNative`: in branch B, for every Schur mate, the rows `i ≥ 1` of the principal block at
the window `j p` of the proper board, and at the window `(M - j) p` of its turn, are those of the
initial block (`WindowRowsAgree`, the content of `NativeThinHead` at one head).  The mate corners
vanish there as well (`corner_pair_of_cuts`).

`thinLowerAt_of_branchB`, `nonribbonThinLower_of_branchB`: `ThinLowerAt` and `NonribbonThinLower`
from `ThinBranchBNative` alone; branch A and the case of width zero are proved.

Sorry-free.
-/

namespace SkewRestorationClock.Domino

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Ribbon
  SkewRestorationClock.Words SkewRestorationClock.Grid Matrix

/-- **The zero-corner thin heads are native.** -/
def ThinBranchBNative : Prop :=
  ∀ (F : Diagram) (χ : Chart) (p : ℕ), IsProperLegalOfPitch χ p → χ.IsChartOf F → ¬ IsRibbon χ.D →
    ∀ {n r' : ℕ} (PF : Profile (n + 1)) (u : ℤ × ℤ), F = translate u PF.cells →
    ∀ (PH : Profile (r' + 1)), PF.schur = PH.schur →
    ∀ {M' : ℕ}, span χ.D = M' + 1 → ∀ j, 1 ≤ j → j < M' + 1 → ThinAt χ.D j → 0 < χ.ω.width →
      blk (Prof.properPaddedInverse PF) (j * p) (j * p) (χ.ω.width + 1) 0
        (Fin.last χ.ω.width) = 0 →
      blk (antiT (Prof.properPaddedInverse PF)) (j * p) (j * p) (χ.ω.width + 1) 0
        (Fin.last χ.ω.width) = 0 →
      WindowRowsAgree χ.ω.width (j * p) (Prof.properPaddedInverse PH) ∧
        WindowRowsAgree χ.ω.width ((M' + 1 - j) * p) (antiT (Prof.properPaddedInverse PH))

/-- **`ThinLowerAt` at a chart from `ThinBranchBNative`.** -/
theorem thinLowerAt_of_branchB (hB : ThinBranchBNative) {F : Diagram} {χ : Chart} {p : ℕ}
    (hχ : IsProperLegalOfPitch χ p) (hF : χ.IsChartOf F) (hD : ¬ IsRibbon χ.D) :
    ThinLowerAt F χ p := by
  classical
  intro H hH hS r PH v hHeq M' hM' j hj1 hjM hth
  have hFc : IsConnectedSkew F := by
    obtain ⟨t, ht⟩ := hF
    rw [ht]; exact isConnectedSkew_translate t (parentConnected hχ.1)
  obtain ⟨m, PF, u, hFeq⟩ := hFc.exists_profile
  have hrows : numRows F = m + 1 := by rw [hFeq]; exact numRows_translate_cells PF u
  have hrowsH : numRows H = r + 1 + 1 := by rw [hHeq]; exact numRows_translate_cells PH v
  have hrowsEq : numRows H = numRows F := numRows_eq_of_cellSchur_eq hH hFc hS
  obtain rfl : m = r + 1 := by omega
  have hSch : PF.schur = PH.schur := by
    have h1 : cellSchur F = PF.schur := by rw [hFeq, cellSchur_translate, cellSchur_cells]
    have h2 : cellSchur H = PH.schur := by rw [hHeq, cellSchur_translate, cellSchur_cells]
    rw [← h1, ← h2, hS]
  rcases Nat.eq_zero_or_pos χ.ω.width with hw | hw0
  · have triv : ∀ (s : ℕ) (L : Matrix (Fin (Prof.span PH + 1)) (Fin (Prof.span PH + 1))
        LambdaField), EnterDeviationLower (m := Prof.span PH) (w := χ.ω.width) (s := s) L := by
      intro s L Y hY0 _ i j hij
      have hi : (i : ℕ) = 0 := by have := i.2; omega
      have hj0 : (j : ℕ) = 0 := by have := j.2; omega
      have : i = 0 := Fin.ext hi
      have : j = 0 := Fin.ext hj0
      subst_vars
      exact hY0 0
    exact ⟨triv _ _, triv _ _⟩
  by_cases hxy : blk (Prof.properPaddedInverse PF) (j * p) (j * p) (χ.ω.width + 1) 0
      (Fin.last χ.ω.width) ≠ 0 ∨
    blk (antiT (Prof.properPaddedInverse PF)) (j * p) (j * p) (χ.ω.width + 1) 0
      (Fin.last χ.ω.width) ≠ 0
  · exact thinLower_of_source_corners hχ hF PF u hFeq PH hSch hM' hj1 hjM hth hw0 hxy
  · push Not at hxy
    obtain ⟨h1, h2⟩ := hB F χ p hχ hF hD PF u hFeq PH hSch hM' j hj1 hjM hth hw0 hxy.1 hxy.2
    exact ⟨(enterDeviationLower_iff _).mpr (windowUpperAgree_of_rows h1),
      (enterDeviationLower_iff _).mpr (windowUpperAgree_of_rows h2)⟩

/-- **`NonribbonThinLower` from `ThinBranchBNative`.** -/
theorem nonribbonThinLower_of_branchB (hB : ThinBranchBNative) : NonribbonThinLower := by
  intro F χ p hχ hF hD H hH hS r PH v hHeq M' hM' j hj1 hjM hth
  exact thinLowerAt_of_branchB hB hχ hF hD H hH hS PH v hHeq hM' j hj1 hjM hth

end SkewRestorationClock.Domino
