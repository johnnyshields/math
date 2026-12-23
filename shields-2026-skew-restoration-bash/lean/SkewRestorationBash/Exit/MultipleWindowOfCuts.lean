/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.MultipleSlotValues

/-!
# A residue window from two square cuts

A full embedded profile `(rows, cols, inverse)` with square cuts at `a` and `a + len` has a
`ResidueChildWindow` on `[a, a + len)`: the in-window flags are the labels `J` of the retained rows
in the window, and by the cuts the columns of those labels are in the window too.  The inverse is
the one of the whole profile; the window's own sub-inverse is then `child_receipt`.  This is the
truncation (`a = 0`) of `grid_unknowns_coarse_of_cut`, and the gap windows of the run.
-/

namespace SkewRestorationBash

open SkewCornerDescent.Matrix

/-- **A residue window of a profile with two square cuts.** -/
noncomputable def residueWindowOfCuts {X : CornerGluing.Diagram} {hX : CornerGluing.IsConnectedSkew X}
    (c : SelectedCoordinate X hX) {N : ℕ} {I : Type*} [Fintype I] [DecidableEq I]
    (rows cols : I ↪ Fin N) (inverse : Matrix I I (OtherField c.top))
    (hAB : (residuePhysicalRawMatrix c N).submatrix rows cols * inverse = 1)
    (hBA : inverse * (residuePhysicalRawMatrix c N).submatrix rows cols = 1)
    {a len : ℕ} (h : a + len ≤ N)
    (hL : HasSquareCutBefore (fun i => (rows i).val) (fun i => (cols i).val) a)
    (hR : HasSquareCutBefore (fun i => (rows i).val) (fun i => (cols i).val) (a + len)) :
    ResidueChildWindow c N len I {i : I // a ≤ (rows i).val ∧ (rows i).val < a + len}
      (⟨fun j => ⟨(rows j.val).val - a, by have := j.property; omega⟩, by
          intro j j' hjj
          have := congrArg Fin.val hjj
          have hj := j.property
          have hj' := j'.property
          apply Subtype.ext
          apply rows.injective
          apply Fin.ext
          simp only at this
          omega⟩)
      (⟨fun j => ⟨(cols j.val).val - a, by
          have hj := j.property
          have h1 : (rows j.val).val < a ↔ (cols j.val).val < a := hL j.val
          have h2 : (rows j.val).val < a + len ↔ (cols j.val).val < a + len := hR j.val
          have : ¬ (cols j.val).val < a := fun hc => by have := h1.mpr hc; omega
          have : (cols j.val).val < a + len := h2.mp hj.2
          omega⟩, by
          intro j j' hjj
          have := congrArg Fin.val hjj
          have hj := j.property
          have hj' := j'.property
          have hc1 : a ≤ (cols j.val).val := by
            by_contra hc; have h1 : (rows j.val).val < a ↔ (cols j.val).val < a := hL j.val; have := h1.mpr (by omega); omega
          have hc2 : a ≤ (cols j'.val).val := by
            by_contra hc; have h1 : (rows j'.val).val < a ↔ (cols j'.val).val < a := hL j'.val; have := h1.mpr (by omega); omega
          apply Subtype.ext
          apply cols.injective
          apply Fin.ext
          simp only at this
          omega⟩) where
  start := a
  fits := h
  rows := rows
  cols := cols
  inverse := inverse
  raw_mul_inverse := hAB
  inverse_mul_raw := hBA
  first_cut := hL
  last_cut := hR
  index := ⟨Subtype.val, Subtype.val_injective⟩
  index_range := by
    intro i
    constructor
    · intro hi; exact ⟨⟨i, hi⟩, rfl⟩
    · rintro ⟨j, rfl⟩; exact j.property
  row_at := by
    intro j
    apply Fin.ext
    have := j.property
    change a + ((rows j.val).val - a) = (rows j.val).val
    omega
  col_at := by
    intro j
    apply Fin.ext
    have hj := j.property
    have hc1 : a ≤ (cols j.val).val := by
      by_contra hc; have h1 : (rows j.val).val < a ↔ (cols j.val).val < a := hL j.val; have := h1.mpr (by omega); omega
    change a + ((cols j.val).val - a) = (cols j.val).val
    omega

end SkewRestorationBash
