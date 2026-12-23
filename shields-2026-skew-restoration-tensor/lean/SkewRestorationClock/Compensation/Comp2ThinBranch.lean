/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Compensation/Comp2ThinBranch.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Compensation.Comp2HeadDev
import SkewRestorationClock.Compensation.Comp2ThinEquiv
import SkewRestorationClock.Domino.ThinLowerAssembly
import SkewRestorationClock.Domino.NativeOfIncl

/-!
# `NonribbonThinIncl` at a chart: nonzero source corner and the zero-corner statement

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`lem:include`, `lem:enter`, `lem:lower-entry`) and «The nonspanning reference on a free pair»
(`lem:native-pair`) at the thin heads of a nonribbon chart.

* `headDev_eq_zero_iff_windowRowsAgree`: `headDev L p w j = 0` is `WindowRowsAgree w (j p) L`.  So
  `NativeThinHead` is the statement that the deviation vanishes at every thin head, in both readings
  (`nativeThinHead_iff_headDev`).
* `ThinBranchBAt F χ p`: the zero-corner statement `Domino.ThinBranchBNative` for one chart.
* `thinInclAt_of_branchBAt`: `NonribbonThinInclAt` at every mate of the chart from `ThinBranchBAt`
  alone; a thin head with a nonzero source corner needs no hypothesis
  (`Domino.thinLower_of_source_corners`).
* `thinInclAt_of_corners`: if every thin head of the chart has a nonzero source corner, then
  `NonribbonThinInclAt` holds at every mate, with the corners as the only hypothesis.
* `nonribbonThinIncl_of_branchB`: `Domino.ThinBranchBNative` implies `NonribbonThinIncl`.

Sorry-free.
-/

namespace SkewRestorationClock.Ribbon

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Words PowerSeries Matrix
  SkewRestorationClock.Cell SkewRestorationClock.Domino SkewRestorationClock.Grid

/-- **The deviation vanishes iff the rows `i ≥ 1` of the head block agree with the initial
block.** -/
theorem headDev_eq_zero_iff_windowRowsAgree {M : ℕ}
    (L : Matrix (Fin (M + 1)) (Fin (M + 1)) LambdaField) (p w j : ℕ) :
    headDev L p w j = 0 ↔ WindowRowsAgree w (j * p) L := by
  unfold headDev WindowRowsAgree
  constructor
  · intro h i k hi
    have := congrFun (congrFun h i) k
    have hi0 : i ≠ 0 := fun h' => by rw [h'] at hi; simp at hi
    simp only [Matrix.sub_apply, Matrix.vecMulVec_apply, coeffVec_one_eq_e0, e0, Pi.single_apply,
      hi0, ↓reduceIte, zero_mul, sub_zero, Matrix.zero_apply] at this
    exact sub_eq_zero.mp this
  · intro h
    ext i k
    simp only [Matrix.sub_apply, Matrix.vecMulVec_apply, coeffVec_one_eq_e0, e0, Pi.single_apply,
      Matrix.zero_apply]
    by_cases hi : i = 0
    · subst hi; simp
    · have hi1 : 1 ≤ (i : ℕ) := Nat.one_le_iff_ne_zero.mpr (fun h' => hi (Fin.ext h'))
      simp [hi, h i k hi1]

/-- **`NativeThinHead` is the vanishing of the deviation at every thin head.** -/
theorem nativeThinHead_iff_headDev : NativeThinHead ↔
    ∀ (F : Diagram) (χ : Chart) (p : ℕ), IsProperLegalOfPitch χ p → χ.IsChartOf F →
      ¬ IsRibbon χ.D → ∀ (H : Diagram), IsConnectedSkew H → cellSchur H = cellSchur F →
      ∀ {r : ℕ} (PH : Profile (r + 1)) (v : ℤ × ℤ), H = translate v PH.cells →
      ∀ {M' : ℕ}, span χ.D = M' + 1 → ∀ j, 1 ≤ j → j < M' + 1 → ThinAt χ.D j →
        headDev (Prof.properPaddedInverse PH) p χ.ω.width j = 0 ∧
          headDev (antiT (Prof.properPaddedInverse PH)) p χ.ω.width (M' + 1 - j) = 0 := by
  unfold NativeThinHead
  simp only [headDev_eq_zero_iff_windowRowsAgree]

/-- **The zero-corner thin-head statement at one chart.** -/
def ThinBranchBAt (F : Diagram) (χ : Chart) (p : ℕ) : Prop :=
  ∀ {n r' : ℕ} (PF : Profile (n + 1)) (u : ℤ × ℤ), F = translate u PF.cells →
    ∀ (PH : Profile (r' + 1)), PF.schur = PH.schur →
    ∀ {M' : ℕ}, span χ.D = M' + 1 → ∀ j, 1 ≤ j → j < M' + 1 → ThinAt χ.D j → 0 < χ.ω.width →
      blk (Prof.properPaddedInverse PF) (j * p) (j * p) (χ.ω.width + 1) 0
        (Fin.last χ.ω.width) = 0 →
      blk (antiT (Prof.properPaddedInverse PF)) (j * p) (j * p) (χ.ω.width + 1) 0
        (Fin.last χ.ω.width) = 0 →
      headDev (Prof.properPaddedInverse PH) p χ.ω.width j = 0 ∧
        headDev (antiT (Prof.properPaddedInverse PH)) p χ.ω.width (M' + 1 - j) = 0

/-- **`ThinLowerAt` at a chart from the zero-corner statement at that chart.** -/
theorem thinLowerAt_of_branchBAt {F : Diagram} {χ : Chart} {p : ℕ}
    (hχ : IsProperLegalOfPitch χ p) (hF : χ.IsChartOf F) (hB : ThinBranchBAt F χ p) :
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
    obtain ⟨h1, h2⟩ := hB PF u hFeq PH hSch hM' j hj1 hjM hth hw0 hxy.1 hxy.2
    exact ⟨(enterDeviationLower_iff _).mpr
        (windowUpperAgree_of_rows ((headDev_eq_zero_iff_windowRowsAgree _ p _ j).mp h1)),
      (enterDeviationLower_iff _).mpr
        (windowUpperAgree_of_rows ((headDev_eq_zero_iff_windowRowsAgree _ p _ (M' + 1 - j)).mp h2))⟩

/-- **`NonribbonThinInclAt` at every mate of a chart, from the zero-corner statement at that
chart.**  A thin head with a nonzero source corner needs no hypothesis. -/
theorem thinInclAt_of_branchBAt {F : Diagram} {χ : Chart} {p : ℕ}
    (hχ : IsProperLegalOfPitch χ p) (hF : χ.IsChartOf F) (hB : ThinBranchBAt F χ p)
    (H : Diagram) (hH : IsConnectedSkew H) (hS : cellSchur H = cellSchur F) {r : ℕ}
    (PH : Profile (r + 1)) (v : ℤ × ℤ) (hHeq : H = translate v PH.cells) {M' : ℕ}
    (hM' : span χ.D = M' + 1) : NonribbonThinInclAt χ p PH M' :=
  nonribbonThinIncl_chart hχ hF (thinLowerAt_of_branchBAt hχ hF hB) H hH hS PH v hHeq hM'

/-- **`NonribbonThinInclAt` with the nonzero source corners as the only hypothesis**: every thin
head of the chart has a nonzero source corner in one of the two readings. -/
theorem thinInclAt_of_corners {F : Diagram} {χ : Chart} {p : ℕ}
    (hχ : IsProperLegalOfPitch χ p) (hF : χ.IsChartOf F)
    (hcorner : ∀ {n : ℕ} (PF : Profile (n + 1)) (u : ℤ × ℤ), F = translate u PF.cells →
      ∀ {M' : ℕ}, span χ.D = M' + 1 → ∀ j, 1 ≤ j → j < M' + 1 → ThinAt χ.D j →
        0 < χ.ω.width →
        blk (Prof.properPaddedInverse PF) (j * p) (j * p) (χ.ω.width + 1) 0
          (Fin.last χ.ω.width) ≠ 0 ∨
        blk (antiT (Prof.properPaddedInverse PF)) (j * p) (j * p) (χ.ω.width + 1) 0
          (Fin.last χ.ω.width) ≠ 0)
    (H : Diagram) (hH : IsConnectedSkew H) (hS : cellSchur H = cellSchur F) {r : ℕ}
    (PH : Profile (r + 1)) (v : ℤ × ℤ) (hHeq : H = translate v PH.cells) {M' : ℕ}
    (hM' : span χ.D = M' + 1) : NonribbonThinInclAt χ p PH M' := by
  refine thinInclAt_of_branchBAt hχ hF ?_ H hH hS PH v hHeq hM'
  intro n r' PF u hFeq PH' hSch M'' hM'' j hj1 hjM hth hw0 h1 h2
  rcases hcorner PF u hFeq hM'' j hj1 hjM hth hw0 with h | h
  · exact absurd h1 h
  · exact absurd h2 h

/-- **`NonribbonThinIncl` from the zero-corner statement alone.** -/
theorem nonribbonThinIncl_of_branchB (hB : ThinBranchBNative) : NonribbonThinIncl :=
  nonribbonThinIncl_of_lower (nonribbonThinLower_of_branchB hB)

end SkewRestorationClock.Ribbon
