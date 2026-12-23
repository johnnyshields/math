-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Reduction/RowLayer.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Reduction/RowLayer.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Reduction/RowLayer.lean (dependency closure of the cell admission)
import SkewGluing.MainTheorems
import SkewGluing.RowInvariants

/-!
# The row layer of a row-line action

Formalizes `shields-2026-skew-ribbon-period.tex`, section "Reduction of the original comparison"
(`sec:reduction`, `lem:fresh-descent`, `prop:line-entry`, `prop:coprime-exit`), the "row-layer
comparison" read at a terminal line alternative.

For a placed row mark `ω_{q,w}` and a connected outer `D` with profile `(r_i; g_j)`, the composite
has the profile `(q r_i + w; q g_j + w)` (`SkewGluing.MarkedInner.IsRowMark.cellProfile_compose`).
`rowLayer_eq` compares two such composites with equal Schur functions: the outers have the same
number of rows, and the multisets of the lifted row lengths `q r_i + w` and of the lifted
overlaps `q g_j + w` agree.  Row and overlap multisets are Schur invariants.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing

theorem rowLayer_eq {ω ω' : MarkedInner} {s s' : RowShift} {u u' : ℤ × ℤ}
    (h : ω.IsRowMark s u) (h' : ω'.IsRowMark s' u') {D D' : Diagram}
    (hD : IsConnectedSkew D) (hD' : IsConnectedSkew D')
    (hs : cellSchur (ω.compose D) = cellSchur (ω'.compose D')) {n n' : ℕ}
    {P : Profile n} {P' : Profile n'} (hP : cellProfile D = ⟨n, P⟩)
    (hP' : cellProfile D' = ⟨n', P'⟩) :
    n = n' ∧ (P.rowMultiset.map fun x => s.q * x + s.w) =
        (P'.rowMultiset.map fun x => s'.q * x + s'.w) ∧
      (n = n' → ∀ (e : n = n'), (P.gapMultiset.map fun x => s.q * x + s.w) =
        ((e ▸ P').gapMultiset.map fun x => s'.q * x + s'.w)) := by
  obtain ⟨c1, c2⟩ := h.cellProfile_compose hD
  obtain ⟨c1', c2'⟩ := h'.cellProfile_compose hD'
  rw [hP] at c2
  rw [hP'] at c2'
  have hs' := hs
  rw [cellSchur_of_isConnectedSkew c1, cellSchur_of_isConnectedSkew c1', c2, c2'] at hs'
  simp only at hs'
  obtain ⟨hn, hr⟩ := Profile.rows_eq_of_schur_eq hs'
  refine ⟨hn, ?_, ?_⟩
  · rw [← Profile.rowMultiset_lift, ← Profile.rowMultiset_lift]; exact hr
  · intro _ e
    subst e
    rw [← Profile.gapMultiset_lift, ← Profile.gapMultiset_lift]
    exact Profile.gaps_eq_of_schur_eq hs'

end SkewRibbonPeriod
