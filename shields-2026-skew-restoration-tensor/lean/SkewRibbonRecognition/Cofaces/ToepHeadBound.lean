-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/ToepHeadBound.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/ToepHeadBound.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/ToepHeadBound.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Aligned.Lift.Lists

/-!
# A height bound on the head of the cleared children

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:two-copy-equation`.  The child `S` of a
profile `P` has the rows of `P` in `(0, H]` and the columns of `P` in `[0, H]` except one column
`c ≤ H`.  The height of `S` at `j < H` is the height of `P` at `j` minus one once `c ≤ j`, and it is
positive, so `H ≤ j` whenever `P` has height one at some `j ≥ c`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewRibbonPeriod

variable {n m : ℕ}

/-- **The head of a child sits at or below any height-one place of the parent above its column.** -/
theorem head_le_of_height_one {P : Profile n} {S : Profile m} {c : ℤ}
    (hSx : ∀ x, (∃ i, S.xi i = x) ↔ 0 < x ∧ x ≤ S.xi 0 ∧ ∃ i, P.xi i = x)
    (hSz : ∀ y, (∃ j, S.zeta j = y) ↔ 0 ≤ y ∧ y ≤ S.xi 0 ∧ y ≠ c ∧ ∃ j, P.zeta j = y)
    (hc : ∃ j, P.zeta j = c) {j0 : ℤ} (hcj : c ≤ j0)
    (hh : SkewRibbonPeriod.height (Finset.univ.image P.xi) (Finset.univ.image P.zeta) j0 = 1) :
    S.xi 0 ≤ j0 := by
  by_contra hlt
  push Not at hlt
  have hc0 : 0 ≤ c := by obtain ⟨j, hj⟩ := hc; rw [← hj]; exact P.zeta_nonneg j
  have hpos := SkewRibbonPeriod.height_pos_of_profile S (j := j0) (by omega) hlt
  have hcmem : c ∈ Finset.univ.image P.zeta := by
    obtain ⟨j, hj⟩ := hc; exact Finset.mem_image.2 ⟨j, Finset.mem_univ _, hj⟩
  have hXe : (Finset.univ.image S.xi).filter (· ≤ j0) =
      (Finset.univ.image P.xi).filter (· ≤ j0) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hx, hxj⟩
      have := (hSx x).1 hx
      exact ⟨this.2.2, hxj⟩
    · rintro ⟨hx, hxj⟩
      refine ⟨(hSx x).2 ⟨?_, by omega, hx⟩, hxj⟩
      obtain ⟨i, hi⟩ := hx; rw [← hi]; exact P.xi_pos i
  have hYe : (Finset.univ.image S.zeta).filter (· ≤ j0) =
      ((Finset.univ.image P.zeta).filter (· ≤ j0)).erase c := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_erase]
    constructor
    · rintro ⟨hy, hyj⟩
      have := (hSz y).1 hy
      exact ⟨this.2.2.1, this.2.2.2, hyj⟩
    · rintro ⟨hyc, hy, hyj⟩
      refine ⟨(hSz y).2 ⟨?_, by omega, hyc, hy⟩, hyj⟩
      obtain ⟨j, hj⟩ := hy; rw [← hj]; exact P.zeta_nonneg j
  unfold SkewRibbonPeriod.height at hpos hh
  rw [hXe, hYe, Finset.card_erase_of_mem (by simp only [Finset.mem_filter]; exact ⟨hcmem, hcj⟩)]
    at hpos
  have : 1 ≤ ((Finset.univ.image P.zeta).filter (· ≤ j0)).card :=
    Finset.card_pos.2 ⟨c, by simp only [Finset.mem_filter]; exact ⟨hcmem, hcj⟩⟩
  omega

end SkewRibbonRecognition
