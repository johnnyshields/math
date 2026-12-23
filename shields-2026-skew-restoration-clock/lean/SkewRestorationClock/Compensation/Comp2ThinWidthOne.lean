/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Compensation.Comp2ZeroRowChart
import SkewRestorationClock.Operators.HeadsPairChart

/-!
# Width one: `SrcZeroRow` is the agreement of the unit entries

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`lem:include`, `lem:unique-end`) at the thin heads of a chart of width `w = 1`.

At width one the first row of a window block has two entries, the unit entry `(0, 0)` and the corner
`(0, 1)`.  At a thin head with both source corners zero the first rows vanish above `0`
(`hc1`, `hc2`, and by the reflection `corner_blk_antiT` at the mirror window), so `SrcZeroRow` at
the two windows is the agreement of the unit entries of the two readings (`UnitAgree`).

* `thinBranchBAt_of_unitAgree`: for a chart of width `1`, `ThinBranchBAt F χ p` follows from
  `UnitAgree` of the proper board of every profile of the source at the thin windows.

Sorry-free.
-/

namespace SkewRestorationClock.Compensation

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Ribbon
  SkewRestorationClock.Words SkewRestorationClock.Grid SkewRestorationClock.Cell PowerSeries

/-- The unit entries of the window blocks of a board and of its turn at `s` agree. -/
def UnitAgree {m : ℕ} (L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField) (s w : ℕ) : Prop :=
  Operators.blk L s s (w + 1) 0 0 = Operators.blk (antiT L) s s (w + 1) 0 0

theorem eq_last_of_pos {w : ℕ} (hw : w = 1) (y : Fin (w + 1)) (hy : 0 < (y : ℕ)) :
    y = Fin.last w := by
  subst hw; fin_cases y <;> simp_all

/-- **`SrcZeroRow` at width one from the zero corners and the agreement of the unit entries.** -/
theorem srcZeroRow_of_corners {m w s : ℕ} (hw : w = 1)
    (L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField)
    (h1 : Operators.blk L s s (w + 1) 0 (Fin.last w) = 0)
    (h2 : Operators.blk (antiT L) s s (w + 1) 0 (Fin.last w) = 0) (hu : UnitAgree L s w) :
    SrcZeroRow L s w :=
  ⟨fun y hy => by rw [eq_last_of_pos hw y hy]; exact h1,
    fun y hy => by rw [eq_last_of_pos hw y hy]; exact h2, hu⟩

/-- **`ThinBranchBAt` for a chart of width one from the agreement of the unit entries of the
source.** -/
theorem thinBranchBAt_of_unitAgree {F : Diagram} {χ : Chart} {p : ℕ}
    (hχ : IsProperLegalOfPitch χ p) (hF : χ.IsChartOf F) (hw : χ.ω.width = 1)
    (hagree : ∀ {n : ℕ} (PF : Profile (n + 1)) (u : ℤ × ℤ), F = translate u PF.cells →
      ∀ {M' : ℕ}, span χ.D = M' + 1 → ∀ j, 1 ≤ j → j < M' + 1 → ThinAt χ.D j →
        UnitAgree (Prof.properPaddedInverse PF) (j * p) χ.ω.width ∧
          UnitAgree (Prof.properPaddedInverse PF) ((M' + 1 - j) * p) χ.ω.width) :
    ThinBranchBAt F χ p := by
  refine thinBranchBAt_of_zeroRow hχ hF ?_
  intro n PF u hFeq M' hM' j hj1 hjM hth hw0 hc1 hc2
  obtain ⟨hspan, -⟩ := thin_heights hχ hF PF u hFeq hM' hj1 hjM hth
  obtain ⟨ha1, ha2⟩ := hagree PF u hFeq hM' j hj1 hjM hth
  have hsum : j * p + (χ.ω.width + 1) + (M' + 1 - j) * p = Prof.span PF + 1 := by
    have : j + (M' + 1 - j) = M' + 1 := by omega
    have e : j * p + (M' + 1 - j) * p = (M' + 1) * p := by rw [← Nat.add_mul, this]
    omega
  have c1' : Operators.blk (antiT (Prof.properPaddedInverse PF)) ((M' + 1 - j) * p)
      ((M' + 1 - j) * p) (χ.ω.width + 1) 0 (Fin.last χ.ω.width) = 0 := by
    rw [corner_blk_antiT hsum]; exact hc1
  have c2' : Operators.blk (Prof.properPaddedInverse PF) ((M' + 1 - j) * p)
      ((M' + 1 - j) * p) (χ.ω.width + 1) 0 (Fin.last χ.ω.width) = 0 := by
    have := corner_blk_antiT hsum (antiT (Prof.properPaddedInverse PF))
    rw [Operators.antiT_antiT] at this
    rw [this]; exact hc2
  exact ⟨srcZeroRow_of_corners hw _ hc1 hc2 ha1, srcZeroRow_of_corners hw _ c2' c1' ha2⟩

end SkewRestorationClock.Compensation
