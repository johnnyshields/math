/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Domino/InitPlain.lean (spanning ribbon head inclusions)
import SkewRestorationClock.Operators.HeadsSwap
import SkewRestorationClock.Operators.HeadsInitBlock
import SkewRestorationClock.Windows.BordersWinMateEnds
import SkewRestorationClock.Windows.BordersWinOrientation

/-!
# The initial block and `W` of the mate from the agreement of the inputs of the source

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`sec:heads`, `lem:transverse`) with `lem:windows`: "Both ratios equal `1` below `p`".

`UAgreeBelow p PF PH` (the forward and turned inputs of the boards of `PF` and `PH` agree below `p`)
gives, for `w < p` and `PH` a mate of `PF` with `span PH = span PF`:

* `initBlock_plain_of_uAgree`: the initial principal projection block of the mate board is that of
  the source board (`endSelAgree_of_uAgree` for the first window, `blk_projOp_zero_eq_of_posSet`);
* `wAgree_plain_of_uAgree`: `W = H U U'` of the two boards agree through degree `w`
  (`UAgreeBelow.wOf`).

Sorry-free.
-/

namespace SkewRestorationClock.Domino

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Ribbon
  SkewRestorationClock.Windows PowerSeries Matrix

theorem mem_posSet_iff_natSet {m c : ℕ} (C : Finset (Fin (m + 1))) :
    c ∈ posSet C ↔ c ∈ natSet C := by
  constructor
  · rintro ⟨h, hc⟩
    exact (mem_natSet_iff C ⟨c, h⟩).2 hc
  · intro hc
    obtain ⟨x, hx, rfl⟩ := (mem_natSet C _).1 hc
    exact ⟨x.2, by simpa using hx⟩

theorem unitU_cast_pair {a b : ℕ} (e : a = b) (X : Matrix (Fin (a + 1)) (Fin (a + 1)) LambdaField) :
    unitU b (e ▸ X) jtSeries = unitU a X jtSeries ∧
      unitU b (antiT (e ▸ X)) jtSeries = unitU a (antiT X) jtSeries := by
  subst e; exact ⟨rfl, rfl⟩

/-- **The initial principal projection block of the mate is that of the source** (plain
orientation). -/
theorem initBlock_plain_of_uAgree {r r' : ℕ} (PF : Profile (r + 1)) (PH : Profile (r' + 1))
    (hS : PF.schur = PH.schur) (hm : Prof.span PH = Prof.span PF) {p w : ℕ} (hwp : w < p)
    (hwF : w < Prof.span PF) (hU : UAgreeBelow p PF PH)
    (hc₁ : IsCut (hm ▸ Prof.properPaddedInverse PH) (0 + (w + 1)))
    (hc₂ : IsCut (Prof.properPaddedInverse PF) (0 + (w + 1)))
    (hw : 0 + (w + 1) ≤ Prof.span PF + 1) :
    blk (projOp (Prof.span PF) (hm ▸ Prof.properPaddedInverse PH) jtSeries) 0 0 (w + 1) =
      blk (projOp (Prof.span PF) (Prof.properPaddedInverse PF) jtSeries) 0 0 (w + 1) := by
  classical
  have hE := endSelAgree_of_uAgree hwp hwF (by omega) hU
  obtain ⟨CF, IF, CH, IH, hF, hH, h0F, h0H, -⟩ := span_head_boards PF PH hS hm
  obtain ⟨e1, e2⟩ := padded_sel_unique hF (Prof.isPaddedInverse_properPaddedInverse PF)
  obtain ⟨hc', hi'⟩ := natSet_sel_cast hm (Prof.isPaddedInverse_properPaddedInverse PH) hH
  subst e1 e2
  refine blk_projOp_zero_eq_of_posSet hH hF h0H h0F hw hc₁ hc₂ ?_ ?_
  · intro c hc
    rw [mem_posSet_iff_natSet, hc', ← mem_posSet_iff_natSet, posSet_col, posSet_col]
    by_cases h0 : c = 0
    · subst h0
      exact ⟨fun h => absurd h (not_colAt_zero _), fun h => absurd h (not_colAt_zero _)⟩
    · exact (hE.col c (by omega) (by omega)).symm
  · intro c hc
    rw [mem_posSet_iff_natSet, hi', ← mem_posSet_iff_natSet, posSet_row, posSet_row]
    by_cases h0 : c = 0
    · subst h0
      exact ⟨fun h => absurd h (not_rowAt_zero _), fun h => absurd h (not_rowAt_zero _)⟩
    · exact (hE.row c (by omega) (by omega)).symm

/-- **`W = H U U'` of the mate board and of the source board agree through degree `w`** (plain
orientation), `w < p`. -/
theorem wAgree_plain_of_uAgree {r r' : ℕ} (PF : Profile (r + 1)) (PH : Profile (r' + 1))
    (hm : Prof.span PH = Prof.span PF) {p w : ℕ} (hwp : w < p) (hU : UAgreeBelow p PF PH) :
    ∀ n ≤ w,
      coeff n (jtSeries * unitU (Prof.span PF) (Prof.properPaddedInverse PF) jtSeries *
          unitU (Prof.span PF) (antiT (Prof.properPaddedInverse PF)) jtSeries) =
        coeff n (jtSeries * unitU (Prof.span PF) (hm ▸ Prof.properPaddedInverse PH) jtSeries *
          unitU (Prof.span PF) (antiT (hm ▸ Prof.properPaddedInverse PH)) jtSeries) := by
  intro n hn
  have h := hU.wOf (i := n) (by omega)
  unfold Operators.wOf at h
  have e := unitU_cast_pair hm (Prof.properPaddedInverse PH)
  rw [e.1, e.2]
  simpa [mul_assoc] using h

end SkewRestorationClock.Domino
