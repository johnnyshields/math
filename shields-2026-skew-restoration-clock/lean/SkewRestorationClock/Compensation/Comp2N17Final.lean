/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Cell.N17Unique
import SkewRestorationClock.Cell.PairN17Cuts
import SkewRestorationClock.Compensation.Comp2DiffGen
import SkewRestorationClock.Compensation.Comp2WindowGen

/-!
# The initial inclusions at the first internal head of the `N = 17` pair, unconditionally

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`lem:unique-end`).

`n17_incl_final` is `n17_incl_unique` with its eight arguments supplied by the generic modules
`Comp2DiffGen` (`hrd`, `hD0`, `hD1`: the profile `n17Partner` meets `DiffHyps`) and `Comp2WindowGen`
(`hrP`, `hrM`, `hrS`, `hrT`: the corners `L[3, 5] = 0`; `hst`: the profile meets `StartHyps`).  The
hypotheses left are the data of the transported board (a padded inverse with an order-paired weak
selection) and of the source (an order-paired weak selection).

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Ribbon
  SkewRestorationClock.Windows Matrix PowerSeries

/-- The partner `n17Partner` has the finite facts that determine `D` at the window `[3, 5]`. -/
theorem n17Partner_diffHyps : DiffHyps n17Partner := by
  have hsp : Prof.span n17Partner = 17 := n17Partner_span
  obtain ⟨c3, c6, c15, t3, t6⟩ := n17Partner_cuts
  refine ⟨by omega, c3, c6, t3, t6, ?_, n17Partner_corner_zero, n17Partner_corner_zero_turn, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show Prof.span n17Partner - 2 = 15 by omega]; exact c15
  · simp [n17Partner_rows]
  · rw [show Prof.span n17Partner - 4 = 13 by omega]; simp [n17Partner_rows]
  · simp [n17Partner_cols]
  · simp [n17Partner_rows]
  · intro i hi hne
    rw [n17Partner_rows] at hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    omega
  · rw [show Prof.span n17Partner - 4 = 13 by omega]; simp [n17Partner_cols]
  · rw [show Prof.span n17Partner - 3 = 14 by omega]; simp [n17Partner_rows]
  · intro i hi hne
    rw [n17Partner_rows] at hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    omega

/-- The columns and rows of the partner in the windows `[3, 5]` and `[0, 2]`. -/
theorem n17Partner_startHyps : StartHyps n17Partner := by
  refine ⟨fun j hj => ?_, fun j hj => ?_, fun j hj => ?_, fun j hj => ?_⟩
  · rw [n17Partner_cols]; interval_cases j <;> simp
  · rw [n17Partner_rows]; interval_cases j <;> simp
  · rw [n17Partner_cols]; interval_cases j <;> simp
  · rw [n17Partner_rows]; interval_cases j <;> simp

/-- **The initial inclusions of both readings of the partner `n17Partner` at the first internal
window `s = 3`**, with no further input. -/
theorem n17_incl_final (hm : Prof.span n17Partner = Prof.span n17Mate)
    {CH IH : Finset (Fin (Prof.span n17Mate + 1))}
    (hH : IsPaddedInverse (mulMat (Prof.span n17Mate) jtSeries) (n17LH hm) CH IH)
    {e : CH ≃ IH}
    (he : ∀ c d : CH, ((c : Fin (Prof.span n17Mate + 1)) : ℕ) <
      (d : Fin (Prof.span n17Mate + 1)) →
      ((e c : Fin (Prof.span n17Mate + 1)) : ℕ) < ((e d : Fin (Prof.span n17Mate + 1)) : ℕ))
    (hweak : ∀ c : CH, ((c : Fin (Prof.span n17Mate + 1)) : ℕ) ≤
      ((e c : Fin (Prof.span n17Mate + 1)) : ℕ))
    {eF : n17C ≃ n17I}
    (heF : ∀ c d : n17C, ((c : Fin (Prof.span n17Mate + 1)) : ℕ) <
      (d : Fin (Prof.span n17Mate + 1)) →
      ((eF c : Fin (Prof.span n17Mate + 1)) : ℕ) < ((eF d : Fin (Prof.span n17Mate + 1)) : ℕ))
    (hwF : ∀ c : n17C, ((c : Fin (Prof.span n17Mate + 1)) : ℕ) ≤
      ((eF c : Fin (Prof.span n17Mate + 1)) : ℕ)) :
    Incl 2 3 n17_hw0 n17_hws CH IH ∧
      Incl 2 3 n17_hw0 n17_hws (IH.map Fin.revPerm.toEmbedding) (CH.map Fin.revPerm.toEmbedding) :=
  n17_incl_unique hm hH he hweak heF hwF
    (ofWindow_row_zero he hweak hH n17_hws _ _ (by
      unfold n17LH; rw [blk_castBoard n17Partner hm]; exact n17Partner_corner_zero))
    (ofWindow_row_zero _ _ _ n17_hws _ _ (by
      unfold n17LH; rw [blk_antiT_castBoard n17Partner hm]; exact n17Partner_corner_zero_turn))
    (ofWindow_row_zero _ _ _ n17_hws _ _ n17Mate_corner_zero)
    (ofWindow_row_zero _ _ _ n17_hws _ _ n17Mate_corner_zero_turn)
    (fun E _ _ l => start_eq_gen n17Partner_startHyps hm hH he hweak n17_hws n17_hw0
      (n17LH_cuts hm).1 (n17LH_cuts hm).2.1 (isCut_zero (n17LH hm))
      (by simpa using (n17LH_cuts hm).1) E.hirr l)
    (diff_hrd n17Partner_diffHyps hm) (diff_hD0 n17Partner_diffHyps hm)
    (diff_hD1 n17Partner_diffHyps hm)

end SkewRestorationClock.Cell
