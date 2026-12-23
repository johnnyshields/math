/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Cell/FreeStopMirror.lean (full module, restored from the slim version for the cell admission closure)
import SkewRestorationClock.Cell.FreeStopIncl
import SkewRestorationClock.Cell.Pivot

/-!
# The pivot at an internal head from the mirror head, by adjunction

Formalizes `shields-2026-skew-restoration-clock.tex`, «Admitting a mark on a single copy»
(`prop:admission`): "By adjunction the first-row difference at `M - i` gives `D e_w` of exact order
`w - d` at `i`."

* `pivot_of_adj_first_row`: for a matrix `D` whose adjoint `N = D^*` (for the form of `W`) has a
  first row ending at `d`, `D e_w` has order `c = w - d` and its coefficient `[z^c]` is `N_{0,d}`.
* `mirror_adj`: for a board `L` with the cuts of both readings at the windows `s` and
  `s' = m + 1 - s - (w + 1)`, the adjoint of `B^+_s - B^-_s` is `B^-_{s'} - B^+_{s'}` (star
  duality for `L` and for its turn).
* `incl_of_enterOut_mirror`: a single greatest signature `d > 0`: the first rows of the differences
  at the window `s` and at the mirror window `s'` end at `d`, the entry `d` of the second is
  nonzero; the exact order of `D e_w` follows, and `Incl w s` follows from `lem:lower-entry` and the
  `d`-diagonal `hdiag` (`lem:unique-end`).

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing PowerSeries Matrix SkewRestorationClock.Operators

section Pivot

variable {K : Type*} [Field K] {w : ℕ} {W : K⟦X⟧}

/-- **The pivot from the first row of the adjoint.** -/
theorem pivot_of_adj_first_row (hW : constantCoeff W ≠ 0)
    (D : Matrix (Fin (w + 1)) (Fin (w + 1)) K) {d c : ℕ} (hcd : c + d = w)
    (hn : ∀ j : Fin (w + 1), d < (j : ℕ) → adj (gram w W) D 0 j = 0) :
    Vz (D *ᵥ mono w w) c ∧
      (D *ᵥ mono w w) ⟨c, by omega⟩ = adj (gram w W) D 0 ⟨d, by omega⟩ := by
  set v := D *ᵥ mono w w with hv
  have hpair : ∀ j : ℕ, ∀ hj : j ≤ w,
      bilG W (mono w j) v = constantCoeff W * adj (gram w W) D 0 ⟨j, by omega⟩ := by
    intro j hj
    rw [hv, ← bilG_adj hW, bilG_mono_right_top, mulVec_mono _ hj]
  have hz : ∀ b : ℕ, (hb : b < c) → v ⟨b, by omega⟩ = 0 := by
    intro b
    induction b using Nat.strong_induction_on with
    | _ b ih =>
      intro hb
      have h1 := bilG_mono_pair W (b := b) (by omega) v
        (fun k' hk' => ih k' hk' (by omega))
      rw [hpair (w - b) (by omega)] at h1
      have h2 : adj (gram w W) D 0 ⟨w - b, by omega⟩ = 0 :=
        hn _ (by change d < w - b; omega)
      rw [h2, mul_zero] at h1
      exact (mul_eq_zero.mp h1.symm).resolve_left hW
  refine ⟨fun i hi => hz i hi, ?_⟩
  have h1 := bilG_mono_pair W (b := c) (by omega) v (fun k' hk' => hz k' hk')
  have e : w - c = d := by omega
  have hp := hpair d (by omega)
  rw [e] at h1
  rw [hp] at h1
  exact mul_left_cancel₀ hW h1.symm

end Pivot

section Board

variable {m w s s' : ℕ} {C I : Finset (Fin (m + 1))}
  {L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}

/-- **Star duality for the difference of the two readings.** -/
theorem mirror_adj (hmws : s + (w + 1) + s' = m + 1)
    (hL : IsPaddedInverse (mulMat m jtSeries) L C I) (h0 : (0 : Fin (m + 1)) ∉ C)
    (hlast : Fin.last m ∉ I)
    (c1 : IsCut L s) (c2 : IsCut L (s + (w + 1)))
    (k1 : IsCut (antiT L) s) (k2 : IsCut (antiT L) (s + (w + 1)))
    (d1 : IsCut L s') (d2 : IsCut L (s' + (w + 1)))
    (e1 : IsCut (antiT L) s') (e2 : IsCut (antiT L) (s' + (w + 1))) :
    adj (gram w (boardW m L jtSeries))
        (Operators.blk (projOp m L jtSeries) s s (w + 1) -
          Operators.blk (projOp m (antiT L) jtSeries) s s (w + 1)) =
      Operators.blk (projOp m (antiT L) jtSeries) s' s' (w + 1) -
        Operators.blk (projOp m L jtSeries) s' s' (w + 1) := by
  obtain ⟨hL', h0', hlast'⟩ := Ribbon.board_antiT hL h0 hlast
  have hU : constantCoeff (unitU m L jtSeries) ≠ 0 := by
    rw [Domino.constantCoeff_unitU hL h0]; exact one_ne_zero
  have hU' : constantCoeff (unitU m (antiT L) jtSeries) ≠ 0 := by
    rw [Domino.constantCoeff_unitU hL' h0']; exact one_ne_zero
  have a1 := blk_projOp_antiT_adj (w := w) (m := m) (a := s) (a' := s') hmws c1 c2 e1 e2 hU hU'
  have a2 := blk_projOp_antiT_adj (w := w) (m := m) (L := antiT L) (a := s) (a' := s') hmws k1 k2
    (by rw [Operators.antiT_antiT]; exact d1) (by rw [Operators.antiT_antiT]; exact d2) hU'
    (by rw [Operators.antiT_antiT]; exact hU)
  rw [Operators.antiT_antiT] at a2
  have hW : jtSeries * unitU m (antiT L) jtSeries * unitU m L jtSeries =
      jtSeries * unitU m L jtSeries * unitU m (antiT L) jtSeries := by ring
  rw [hW] at a2
  have hb : boardW m L jtSeries = jtSeries * unitU m L jtSeries * unitU m (antiT L) jtSeries := by
    unfold boardW wOf; ring
  rw [hb, adj_sub, ← a1, ← a2]

/-- **A single greatest signature `d > 0`: the pivot from the mirror head.**  The first rows of
`B^+_s - B^-_s` and of `B^+_{s'} - B^-_{s'}` end at `d` (the second at exactly `d`), `Y` is the
deviation of `lem:enter` at `s`, and `hdiag` is the `d`-diagonal of `lem:unique-end`: the selection
of the initial window is included in that of the window `s`. -/
theorem incl_of_enterOut_mirror (hmws : s + (w + 1) + s' = m + 1)
    (hL : IsPaddedInverse (mulMat m jtSeries) L C I) (h0 : (0 : Fin (m + 1)) ∉ C)
    (hlast : Fin.last m ∉ I) (hw0 : 0 + (w + 1) ≤ m + 1) (hws : s + (w + 1) ≤ m + 1)
    (cH0 : IsCut L (0 + (w + 1)))
    (c1 : IsCut L s) (c2 : IsCut L (s + (w + 1)))
    (k1 : IsCut (antiT L) s) (k2 : IsCut (antiT L) (s + (w + 1)))
    (d1 : IsCut L s') (d2 : IsCut L (s' + (w + 1)))
    (e1 : IsCut (antiT L) s') (e2 : IsCut (antiT L) (s' + (w + 1)))
    {Y : Matrix (Fin (w + 1)) (Fin (w + 1)) LambdaField} (hY : EnterOut m w s L Y)
    {d c : ℕ} (hcd : c + d = w) (hd : 0 < d)
    (hrz : ∀ k : Fin (w + 1), d < (k : ℕ) →
      Operators.blk (projOp m L jtSeries) s s (w + 1) 0 k =
        Operators.blk (projOp m (antiT L) jtSeries) s s (w + 1) 0 k)
    (hrd : Operators.blk (projOp m L jtSeries) s s (w + 1) 0 ⟨d, by omega⟩ ≠
      Operators.blk (projOp m (antiT L) jtSeries) s s (w + 1) 0 ⟨d, by omega⟩)
    (hrzM : ∀ k : Fin (w + 1), d < (k : ℕ) →
      Operators.blk (projOp m L jtSeries) s' s' (w + 1) 0 k =
        Operators.blk (projOp m (antiT L) jtSeries) s' s' (w + 1) 0 k)
    (hrdM : Operators.blk (projOp m L jtSeries) s' s' (w + 1) 0 ⟨d, by omega⟩ ≠
      Operators.blk (projOp m (antiT L) jtSeries) s' s' (w + 1) 0 ⟨d, by omega⟩)
    (hdiag : ∀ i j : Fin (w + 1), (i : ℕ) + d = (j : ℕ) → Y i j = 0) :
    Incl w s hw0 hws C I := by
  have hmir := mirror_adj hmws hL h0 hlast c1 c2 k1 k2 d1 d2 e1 e2
  have hW := constantCoeff_boardW_ne_zero hL h0 hlast
  obtain ⟨hv0, hvc⟩ := pivot_of_adj_first_row hW
    (Operators.blk (projOp m L jtSeries) s s (w + 1) -
      Operators.blk (projOp m (antiT L) jtSeries) s s (w + 1)) hcd (d := d)
    (fun j hj => by
      rw [hmir, Matrix.sub_apply]
      exact sub_eq_zero.mpr (hrzM j hj).symm)
  refine incl_of_enterOut_pivot hL h0 hw0 hws cH0 c1 c2 hY hcd hd hrz hrd ?_ ?_ hdiag
  · intro i hi
    have := hv0 i hi
    rwa [mulVec_mono _ le_rfl] at this
  · intro h
    have h2 : (Operators.blk (projOp m L jtSeries) s s (w + 1) -
        Operators.blk (projOp m (antiT L) jtSeries) s s (w + 1)) ⟨c, by omega⟩ ⟨w, by omega⟩ =
        (Operators.blk (projOp m (antiT L) jtSeries) s' s' (w + 1) -
          Operators.blk (projOp m L jtSeries) s' s' (w + 1)) 0 ⟨d, by omega⟩ := by
      rw [← hmir, ← hvc, mulVec_mono _ le_rfl]
    have h3 : (Fin.last w : Fin (w + 1)) = ⟨w, by omega⟩ := rfl
    rw [h3] at h
    rw [h2, Matrix.sub_apply] at h
    exact hrdM (sub_eq_zero.mp h).symm

end Board

end SkewRestorationClock.Cell
