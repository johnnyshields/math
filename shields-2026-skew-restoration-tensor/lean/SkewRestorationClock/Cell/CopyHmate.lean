/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Cell/CopyHmate.lean (full module, restored from the slim version for the cell admission closure)
import SkewRestorationClock.Cell.SourceHeads
import SkewRestorationClock.Cell.CopyEndHeads
import SkewRestorationClock.Cell.CopyBorder
import SkewRestorationClock.Cell.CopyCuts

/-!
# The first windows of the mate board and of the board of the first occurrence

Formalizes `shields-2026-skew-restoration-clock.tex`, «The whole cell and the first internal head»
(`lem:cell-blocks`, `eq:free-first`, `lem:windows`): the first window of the mate agrees with that
of the cell.

`hmate_first` (`Cell/MateHeads`) gives the head sum of the mate border as `B_1^+ + T(-1)` when the
initial head of the mate board is that of the child board and the multipliers `W` agree through
degree `w`.  `window_heads_of_sel` proves these two hypotheses from the equality of the selections
of the two boards (and of their turns) in the first `w + 1` rows and columns, with the cuts at
`w + 1` (`bigP_prefix_eq`, `uSer_prefix`).

`window_heads_of_sel` is a statement about two boards.  Its use for the first border of a mate whose source is a row strip is vacuous: no such mate carries an occurrence of span `s ≥ p` (`no_mate_occurrence_rowStrip_span`).

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Compensation
  SkewRestorationClock.Domino Matrix PowerSeries

theorem isCut_fin {m : ℕ} {L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField} {d : ℕ}
    (h : IsCut L d) (x z : Fin (m + 1)) (hx : (x : ℕ) < d) (hz : d ≤ (z : ℕ)) : L x z = 0 := by
  have := h x z hx hz
  rwa [Operators.ext_fin] at this

/-- **`U` of two boards with a cut and the same selection below it agree** through the cut. -/
theorem coeff_uSer_eq_of_prefix {n n' t : ℕ} [NeZero n] [NeZero n']
    {L : Matrix (Fin n) (Fin n) LambdaField} {L' : Matrix (Fin n') (Fin n') LambdaField}
    {C I : Finset (Fin n)} {C' I' : Finset (Fin n')}
    (hL : IsPaddedInverse (toep n jtSeries) L C I) (hL' : IsPaddedInverse (toep n' jtSeries) L' C' I')
    (ht : t < n) (ht' : t < n')
    (hcut : ∀ x z : Fin n, (x : ℕ) ≤ t → t < (z : ℕ) → L x z = 0)
    (hcut' : ∀ x z : Fin n', (x : ℕ) ≤ t → t < (z : ℕ) → L' x z = 0)
    (hC : ∀ x : Fin (t + 1), Fin.castLE (by omega : t + 1 ≤ n) x ∈ C ↔
      Fin.castLE (by omega : t + 1 ≤ n') x ∈ C')
    (hI : ∀ x : Fin (t + 1), Fin.castLE (by omega : t + 1 ≤ n) x ∈ I ↔
      Fin.castLE (by omega : t + 1 ≤ n') x ∈ I')
    {c : ℕ} (hc : c ≤ t) : coeff c (uSer jtSeries L) = coeff c (uSer jtSeries L') := by
  have h1 := prefix_inv hL ht hcut
  have h2 := prefix_inv hL' ht' hcut'
  have eC : prefC C ht = prefC C' ht' := by
    ext c; rw [mem_prefC, mem_prefC]; exact hC c
  have eI : prefC I ht = prefC I' ht' := by
    ext c; rw [mem_prefC, mem_prefC]; exact hI c
  rw [← eC, ← eI] at h2
  have e : prefL L ht = prefL L' ht' := h1.unique h2
  rw [uSer_prefix ht hcut hc, uSer_prefix ht' hcut' hc, e]

/-- **The initial heads and the multipliers of the mate board and of the board of the first
occurrence from the equality of their first windows.**  The first `w + 1` rows and columns of the
board `L` and of the child board `LY` have the same selection, and so do the first `w + 1` of their
turns (the first and the last windows of the mate, `lem:windows`); the two boards and the two turns
have the cut at `w + 1`.  Then the initial heads agree and `W = H U U^*` agree through degree `w`
(the hypotheses `hA` and `hgram` of `hmate_first`). -/
theorem window_heads_of_sel {m' s p w : ℕ} (hps : p + w = s) (hwm' : w ≤ m')
    {L : Matrix (Fin (m' + 1)) (Fin (m' + 1)) LambdaField} {C I : Finset (Fin (m' + 1))}
    (hL : IsPaddedInverse (mulMat m' jtSeries) L C I) (h0M : (0 : Fin (m' + 1)) ∉ C)
    {LY : Matrix (Fin (s + 1)) (Fin (s + 1)) LambdaField} {CY IY : Finset (Fin (s + 1))}
    (hY : IsPaddedInverse (mulMat s jtSeries) LY CY IY) (h0 : (0 : Fin (s + 1)) ∉ CY)
    (c1 : IsCut LY (w + 1)) (c2 : IsCut LY p)
    (cM : IsCut L (w + 1)) (cMT : IsCut (antiT L) (w + 1))
    (hCF : ∀ x : Fin (w + 1), Fin.castLE (by omega : w + 1 ≤ m' + 1) x ∈ C ↔
      Fin.castLE (by omega : w + 1 ≤ s + 1) x ∈ CY)
    (hIF : ∀ x : Fin (w + 1), Fin.castLE (by omega : w + 1 ≤ m' + 1) x ∈ I ↔
      Fin.castLE (by omega : w + 1 ≤ s + 1) x ∈ IY)
    (hCT : ∀ x : Fin (w + 1), Fin.castLE (by omega : w + 1 ≤ m' + 1) x ∈
        I.map Fin.revPerm.toEmbedding ↔
      Fin.castLE (by omega : w + 1 ≤ s + 1) x ∈ IY.map Fin.revPerm.toEmbedding)
    (hIT : ∀ x : Fin (w + 1), Fin.castLE (by omega : w + 1 ≤ m' + 1) x ∈
        C.map Fin.revPerm.toEmbedding ↔
      Fin.castLE (by omega : w + 1 ≤ s + 1) x ∈ CY.map Fin.revPerm.toEmbedding) :
    Operators.blk (projOp m' L jtSeries) 0 0 (w + 1) =
        Operators.blk (projOp s LY jtSeries) 0 0 (w + 1) ∧
      ∀ i, i ≤ w → coeff i (boardW s LY jtSeries) = coeff i (boardW m' L jtSeries) := by
  have hwm : w < m' + 1 := by omega
  have hws : w < s + 1 := by omega
  have hLm : IsPaddedInverse (toep (m' + 1) jtSeries) L C I := by
    rw [toep_eq_mulMat_gen]; exact hL
  have hYt : IsPaddedInverse (toep (s + 1) jtSeries) LY CY IY := by
    rw [toep_eq_mulMat_gen]; exact hY
  have hLT := Windows.isPaddedInverse_antiT (H := jtSeries) hL
  have hYT := Windows.isPaddedInverse_antiT (H := jtSeries) hY
  have hLTt : IsPaddedInverse (toep (m' + 1) jtSeries) (antiT L)
      (I.map Fin.revPerm.toEmbedding) (C.map Fin.revPerm.toEmbedding) := by
    rw [toep_eq_mulMat_gen]; exact hLT
  have hYTt : IsPaddedInverse (toep (s + 1) jtSeries) (antiT LY)
      (IY.map Fin.revPerm.toEmbedding) (CY.map Fin.revPerm.toEmbedding) := by
    rw [toep_eq_mulMat_gen]; exact hYT
  obtain ⟨-, k1, -, -⟩ := endCuts_of_two_cuts hps LY c1 c2
  refine ⟨?_, fun n hn => ?_⟩
  · have hP := bigP_prefix_eq (t := w) hLm hYt h0M h0 hwm hws
      (fun x z hx hz => isCut_fin cM x z (by omega) (by omega))
      (fun x z hx hz => isCut_fin c1 x z (by omega) (by omega)) hCF hIF
    have hb := blk_eq_of_prefix (p := 0) (w := w) hwm hws (by omega) (fun x z => hP x z)
    rw [← cblk_eq_blk, ← cblk_eq_blk, ← bigP_eq_projOp, ← bigP_eq_projOp]
    exact hb
  · have hUF : ∀ c, c ≤ w → coeff c (unitU s LY jtSeries) = coeff c (unitU m' L jtSeries) := by
      intro c hc
      rw [← uSer_eq_unitU, ← uSer_eq_unitU]
      exact coeff_uSer_eq_of_prefix hYt hLm hws hwm
        (fun x z hx hz => isCut_fin c1 x z (by omega) (by omega))
        (fun x z hx hz => isCut_fin cM x z (by omega) (by omega)) (fun x => (hCF x).symm)
        (fun x => (hIF x).symm) hc
    have hUT : ∀ c, c ≤ w → coeff c (unitU s (antiT LY) jtSeries) =
        coeff c (unitU m' (antiT L) jtSeries) := by
      intro c hc
      rw [← uSer_eq_unitU, ← uSer_eq_unitU]
      exact coeff_uSer_eq_of_prefix hYTt hLTt hws hwm
        (fun x z hx hz => isCut_fin k1 x z (by omega) (by omega))
        (fun x z hx hz => isCut_fin cMT x z (by omega) (by omega)) (fun x => (hCT x).symm)
        (fun x => (hIT x).symm) hc
    unfold boardW wOf
    exact coeff_mul_congr_both (fun i _ => rfl) (fun i hi => by
      exact coeff_mul_congr_both (fun j hj => hUF j (by omega)) (fun j hj => hUT j (by omega)))

end SkewRestorationClock.Cell
