/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Probes.IntervalProjection
import SkewRestorationClock.Probes.ParentCutsWitness

/-!
# Non-vacuity of `blk_projOpOf_conj`

Formalizes `shields-2026-skew-restoration-clock.tex`, «Private return» (`lem:private-return`).

The source of the width-zero pair has the large component `[4, 6]` (heights `1,1,1,1,2,2,1,1`):
the cuts of its proper padded inverse at `4` and `7` are the heights `1` at `3` and `6`.  At this
interval `blk_projOpOf_conj` applies, with the gauge ratio `R = 1`.

Sorry-free.
-/

namespace SkewRestorationClock.Probes

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators SkewRestorationClock.Strip
  SkewRestorationClock.Ribbon PowerSeries Matrix

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 400000 in
theorem w0S_height3 : heightB w0S 3 = 1 := by decide +kernel

section Abstract

variable {n₁ : ℕ} {P₁ : Profile n₁} (h₁ : cellProfile w0S = ⟨n₁, P₁⟩)

include h₁ in
theorem w0_interval_projection (H U : LambdaField⟦X⟧) :
    blk (projOpOf (Prof.properPaddedInverse P₁) H U) 4 4 3 =
      mulMat 2 (1 : LambdaField⟦X⟧)⁻¹ * projOpOf (blk (Prof.properPaddedInverse P₁) 4 4 3) H U *
        mulMat 2 1 := by
  have e1 := w0_n1 h₁
  subst e1
  obtain ⟨v, hv⟩ := w0_hv1 h₁
  have hs1 := w0_span1 h₁
  have hc : span P₁.cells = 8 := by rw [Prof.span_cells]; exact hs1
  have hH : ∀ k, k ≤ 7 → heightB P₁.cells k = heightB w0S k := by
    intro k hk
    rw [hv, heightB_translate P₁.isConnectedSkew_cells v (by omega)]
  obtain ⟨-, g6⟩ := w0S_heights
  have c4 : IsCut (Prof.properPaddedInverse P₁) 4 :=
    isCut_properPadded P₁ (by omega) (by omega)
      (by rw [show 4 - 1 = 3 by rfl, hH 3 (by omega)]; exact w0S_height3)
  have c7 : IsCut (Prof.properPaddedInverse P₁) (4 + (2 + 1)) :=
    isCut_properPadded P₁ (by omega) (by omega) (by rw [hH 6 (by omega)]; exact g6)
  exact blk_projOpOf_conj (Prof.properPaddedInverse P₁) H U U 1 (by omega) c4 c7 (by simp)

end Abstract

end SkewRestorationClock.Probes
