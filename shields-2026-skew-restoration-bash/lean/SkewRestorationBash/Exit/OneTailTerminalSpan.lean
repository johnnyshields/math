/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.OrdinaryOneTailCalibration

/-!
# Column labels of a connected mark lie below its top row

The first step of the terminal-span estimate at a genuine one-tail source: the full mark
has an actual row at its span but no actual column there.  Every column label is strictly
below the largest row label, so the largest row label is not a column label.
-/

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction
open SkewRibbonPeriod (betaX betaY)

/-- Every column label of a diagram lies strictly below the largest row label. -/
theorem betaY_lt_top_row (D : Diagram) :
    ∀ y ∈ betaY D, y < (cellProfile D).2.xi 0 := by
  intro y hy
  change y ∈ Finset.univ.image (cellProfile D).2.zeta at hy
  obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hy
  have h1 := (cellProfile D).2.xi_sub_zeta j
  have h2 := (cellProfile D).2.r_pos j
  have h3 := (cellProfile D).2.xi_strictAnti.antitone (Fin.zero_le j)
  omega

/-- The largest row label is not a column label. -/
theorem top_row_not_mem_betaY (D : Diagram) : (cellProfile D).2.xi 0 ∉ betaY D :=
  fun h => lt_irrefl _ (betaY_lt_top_row D _ h)

/-- A row label at least as large as every other row label is not a column label. -/
theorem not_mem_betaY_of_top {D : Diagram} {x : ℤ}
    (htop : ∀ x' ∈ betaX D, x' ≤ x) : x ∉ betaY D := by
  intro hy
  have h0 : (cellProfile D).2.xi 0 ∈ betaX D :=
    Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩
  have h1 := htop _ h0
  have h2 := betaY_lt_top_row D x hy
  omega


/-- When the span of the mark is its top row label, every column seat of its closed flags lies
strictly below seat \(w\). -/
theorem OneTailClosedFlags.col_lt_span {D : Diagram} {w : ℕ} (A : OneTailClosedFlags D w)
    (hw : (w : ℤ) = (cellProfile D).2.xi 0) {c : Fin (w + 1)} (hc : c ∈ A.cols) :
    c.val < w := by
  have h1 : (c.val : ℤ) ∈ betaY D := by
    rw [← A.col_labels]
    exact Finset.mem_image_of_mem _ hc
  have h2 := betaY_lt_top_row D _ h1
  have h3 := c.isLt
  omega

/-- A cap with the exterior column deleted keeps all its columns strictly between seats \(0\)
and \(w\), so the last component of the cap does not start at a detached unit seat. -/
theorem OneTailClosedFlags.OmitsRow.col_mem_open {D : Diagram} {w : ℕ}
    {A : OneTailClosedFlags D w} {C : OrdinaryGapBoard (rawBeforePole w)} {s : Fin (w + 1)}
    (h : A.OmitsRow C s) (hw : (w : ℤ) = (cellProfile D).2.xi 0) {c : Fin (w + 1)}
    (hc : c ∈ C.cols) : 0 < c.val ∧ c.val < w := by
  rw [h.2.2] at hc
  obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hc
  refine ⟨Nat.pos_of_ne_zero fun h0 => hne (Fin.ext h0), A.col_lt_span hw hmem⟩

end SkewRestorationBash
