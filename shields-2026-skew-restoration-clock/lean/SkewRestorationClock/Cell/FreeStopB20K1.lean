/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Cell.FreeStopB20Chart
import SkewRestorationClock.Cell.FreeStopLargest

/-!
# The signature hypothesis of `lem:free-stop` at the `N = 20`b pair

Formalizes `shields-2026-skew-restoration-clock.tex`, «Admitting a mark on a single copy»
(`lem:free-stop`): "Suppose a greatest signature before the stop occurs exactly once."

`b20_largestOnceAt`: at the window `3` of the source `b20Partner` the greatest signature of the pair
of reads has span `d = 1`: the turned read has the cut at `5` and a nonzero entry `L_{16,17}`
(`ReadSig`), the plain read has the entry `L_{3,4}` zero (so it has no signature of span one), and
neither read has a signature of span two.

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Ribbon SkewRestorationClock.Grid
  SkewRestorationClock.Words PowerSeries Matrix

set_option synthInstance.maxHeartbeats 1000000

/-- **A greatest signature of span one occurs once at the window `3` of the `N = 20`b source.** -/
theorem b20_largestOnceAt :
    LargestOnceAt (Prof.properPaddedInverse b20Partner)
      (antiT (Prof.properPaddedInverse b20Partner)) 3 2 1 := by
  have hsp : Prof.span b20Partner = 20 := b20Partner_span
  have c4 := b20Partner_cuts.2.1
  have t5 := b20Partner_cuts.2.2.2.2.2.1
  have h34 : Operators.blk (Prof.properPaddedInverse b20Partner) 3 3 (1 + 1) 0 (Fin.last 1) = 0 :=
    c4 3 4 (by norm_num) (by norm_num)
  refine ⟨by norm_num, by norm_num, Or.inr ⟨t5, ?_⟩, ?_, ?_⟩
  · have := b20P_L1617
    show Operators.blk (antiT b20L) 3 3 (1 + 1) 0 (Fin.last 1) ≠ 0
    simp only [Operators.blk, Matrix.of_apply, Fin.val_zero, Fin.val_last, add_zero]
    rw [show (3 + 1 : ℕ) = 4 from rfl]
    intro hz
    apply this
    have e := ext_fin (antiT b20L) ⟨3, by rw [hsp]; norm_num⟩ ⟨4, by rw [hsp]; norm_num⟩
    have hz' : antiT b20L ⟨3, by rw [hsp]; norm_num⟩ ⟨4, by rw [hsp]; norm_num⟩ = 0 :=
      e.symm.trans hz
    rw [antiT_apply] at hz'
    have f1 : Fin.rev (⟨4, by rw [hsp]; norm_num⟩ : Fin (Prof.span b20Partner + 1)) =
        ⟨16, by rw [hsp]; norm_num⟩ := Fin.ext (by simp [Fin.val_rev]; omega)
    have f2 : Fin.rev (⟨3, by rw [hsp]; norm_num⟩ : Fin (Prof.span b20Partner + 1)) =
        ⟨17, by rw [hsp]; norm_num⟩ := Fin.ext (by simp [Fin.val_rev]; omega)
    rw [f1, f2] at hz'
    exact hz'
  · intro d' h1 h2
    have : d' = 2 := by omega
    subst this
    obtain ⟨cp, cm⟩ := b20Partner_corner_zero
    exact ⟨fun h => h.2 cp, fun h => h.2 cm⟩
  · rintro ⟨hp, -, -⟩
    exact hp.2 h34

end SkewRestorationClock.Cell
