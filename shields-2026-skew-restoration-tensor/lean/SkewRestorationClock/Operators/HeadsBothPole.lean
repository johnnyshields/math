/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Operators/HeadsBothPole.lean (spanning ribbon head inclusions)
import SkewRestorationClock.Operators.HeadsPoleFlags
import SkewRestorationClock.Operators.EnterHyps
import SkewRestorationClock.Operators.HeadsCornerStat
import SkewRestorationClock.Operators.HeadsNeighborsBoth

/-!
# Regularity of the projection blocks of a board at the pole

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`sec:heads`, `lem:neighbors`, third case): "All end matrices are regular at `χ = 0`.  Their
diagonal
components have span below `w`, and the exterior gauges have low denominators and unit heads."

At a window `a` of a board with cuts at `a` and `a + (w + 1)` the principal projection block is
`M_{1/U} L_a M_{H U}` with `U` the unit of the initial window (`blk_projOp_local_unit`).  If the
corner
of the block is zero it is regular at the pole (`proj_blk_regM`); if the plain inclusions hold, its
rows
below the first are those of the initial block, so the entries of its last column below the first
row
are regular (`proj_blk_col_regular`).

Sorry-free.
-/

namespace SkewRestorationClock.Operators

open SkewRestorationClock.Ribbon SkewGluing HahnSeries MvPolynomial Matrix PowerSeries

/-- **The principal projection block at a window is the projection of the window block with the unit
of
the initial window.** -/
theorem blk_projOp_local_unit {m w a : ℕ} {C I : Finset (Fin (m + 1))}
    {L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
    (hL : IsPaddedInverse (mulMat m jtSeries) L C I) (h0 : (0 : Fin (m + 1)) ∉ C)
    (hw : a + (w + 1) ≤ m + 1) (c1 : IsCut L a) (c2 : IsCut L (a + (w + 1)))
    (c0 : IsCut L (w + 1)) :
    blk (projOp m L jtSeries) a a (w + 1) =
      projOpOf (blk L a a (w + 1)) jtSeries (unitU w (blk L 0 0 (w + 1)) jtSeries) := by
  have hU0 : constantCoeff (unitU m L jtSeries) ≠ 0 := by
    rw [constantCoeff_unitU _ _ (hL.row_eq_zero 0 h0)]; exact one_ne_zero
  unfold projOp
  exact blk_projOpOf_local L jtSeries (unitU m L jtSeries) hw c1 c2 _
    (unitU_blk_agree (H := jtSeries) L (w := w) (by omega) c0) hU0

/-- **The initial window block of a board omitting column `0` has corner zero.** -/
theorem blk_init_corner_zero {m w : ℕ} {C I : Finset (Fin (m + 1))}
    {L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
    (hL : IsPaddedInverse (mulMat m jtSeries) L C I) (h0 : (0 : Fin (m + 1)) ∉ C)
    (hw : w + 1 ≤ m + 1) : blk L 0 0 (w + 1) 0 (Fin.last w) = 0 := by
  have hw' : 0 + (w + 1) ≤ m + 1 := by omega
  rw [blk_apply_win _ hw']
  exact hL.row_eq_zero _ (by simpa [winEmb] using h0) _

/-- **A block with corner `0` has a regular projection block at the pole.**  `ι` is the expansion at
the
pole coordinate of `h_w`. -/
theorem proj_blk_regM {m w a : ℕ} (hw0 : 0 < w) (ι : LambdaField →+* LaurentSeries KK) (c : KK)
    (hι : ∀ p : Lambda, ι (algebraMap Lambda LambdaField p) = expandHom ⟨w, hw0⟩ c p)
    {C I : Finset (Fin (m + 1))} {L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
    (hL : IsPaddedInverse (mulMat m jtSeries) L C I) (h0 : (0 : Fin (m + 1)) ∉ C)
    (hw : a + (w + 1) ≤ m + 1) (c1 : IsCut L a) (c2 : IsCut L (a + (w + 1)))
    (c0 : IsCut L (w + 1))
    (hz : blk (projOp m L jtSeries) a a (w + 1) 0 (Fin.last w) = 0) :
    RegM ι (blk (projOp m L jtSeries) a a (w + 1)) := by
  have hw1 : w + 1 ≤ m + 1 := by omega
  have hw0' : 0 + (w + 1) ≤ m + 1 := by omega
  have hb := isPaddedInverse_blk hL hw c1 c2
  have hb0 := isPaddedInverse_blk hL hw0' (fun _ _ hk _ => absurd hk (Nat.not_lt_zero _))
    (by simpa using c0)
  rw [corner_projOp_blk hL h0 hw c1 c2] at hz
  rw [blk_projOp_local_unit hL h0 hw c1 c2 c0]
  have h00 : (0 : Fin (w + 1)) ∉ Finset.univ.filter fun j => winEmb 0 w hw0' j ∈ C := by
    simpa [winEmb] using h0
  exact projOpOf_regM hw0 ι c hι hb0 hb h00 (blk_init_corner_zero hL h0 hw1) hz

/-- **The entries of the last column below the first row of a block with the plain inclusions are
regular at the pole.** -/
theorem proj_blk_col_regular {m w a : ℕ} (hw0 : 0 < w) (ι : LambdaField →+* LaurentSeries KK) (c :
    KK)
    (hι : ∀ p : Lambda, ι (algebraMap Lambda LambdaField p) = expandHom ⟨w, hw0⟩ c p)
    {C I C' I' : Finset (Fin (m + 1))} {L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
    (hL : IsPaddedInverse (mulMat m jtSeries) L C I)
    (hL' : IsPaddedInverse (mulMat m jtSeries) (antiT L) C' I')
    (h0 : (0 : Fin (m + 1)) ∉ C) (h0' : (0 : Fin (m + 1)) ∉ C')
    (hwa : a + (w + 1) ≤ m + 1) (hc1 : IsCut L a) (hc2 : IsCut L (a + (w + 1)))
    (hc0 : IsCut L (w + 1))
    (hI : (Finset.univ.filter fun j => winEmb 0 w (by omega) j ∈ I) ⊆
      Finset.univ.filter fun j => winEmb a w hwa j ∈ I)
    (hC : (Finset.univ.filter fun j => winEmb a w hwa j ∈ C) ⊆
      insert 0 (Finset.univ.filter fun j => winEmb 0 w (by omega) j ∈ C)) :
    ∀ i : Fin (w + 1), i ≠ 0 →
      Regular (ι (blk (projOp m L jtSeries) a a (w + 1) i (Fin.last w))) := by
  intro i hi
  have hw1 : w + 1 ≤ m + 1 := by omega
  have hw0' : 0 + (w + 1) ≤ m + 1 := by omega
  rw [proj_blk_row_eq hL hL' h0 h0' hwa hc1 hc2 hc0 hI hC i hi (Fin.last w)]
  have hz0 : blk (projOp m L jtSeries) 0 0 (w + 1) 0 (Fin.last w) = 0 := by
    rw [corner_projOp_blk (a := 0) hL h0 hw0' (fun _ _ hk _ => absurd hk (Nat.not_lt_zero _))
      (by simpa using hc0)]
    exact blk_init_corner_zero hL h0 hw1
  have := proj_blk_regM (a := 0) hw0 ι c hι hL h0 hw0' (fun _ _ hk _ => absurd hk (Nat.not_lt_zero
    _))
    (by simpa using hc0) hc0 hz0
  exact this i (Fin.last w)

/-- **`lem:neighbors`, third case, at the level of projection blocks** (tex lines 423 to 427).  The
mate's plain read spans at the window `s` (a pole in the corner of its projection block), the end
windows
`a` and `a + s` are doubly nonspanning and the source blocks there agree; then the mate's projection
blocks at `a` and `a + s` are equal.  The inputs are the cuts at the six windows, the corner facts,
the
plain inclusions at `s` for the mate and the source (rows below the first of the head are those of
the
initial window), the equal source blocks in both reads, and the pole (`hpole`: `ι` is the expansion
at a
root of the monic `χ` of the spanning component). -/
theorem proj_eq_of_pole {m w a s : ℕ} (hw0 : 0 < w) (ι : LambdaField →+* LaurentSeries KK) (c : KK)
    (hι : ∀ p : Lambda, ι (algebraMap Lambda LambdaField p) = expandHom ⟨w, hw0⟩ c p)
    {LF LH : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
    {CF IF CH IH : Finset (Fin (m + 1))}
    (hF : IsPaddedInverse (mulMat m jtSeries) LF CF IF)
    (hH : IsPaddedInverse (mulMat m jtSeries) LH CH IH)
    (h0F : 0 ∉ CF) (h0H : 0 ∉ CH) (hlastF : Fin.last m ∉ IF) (hlastH : Fin.last m ∉ IH)
    (hχ : coeff m (valueV m LF jtSeries) = coeff m (valueV m LH jtSeries))
    (hws : a + s + (w + 1) ≤ m + 1) (hs' : s + (w + 1) ≤ m + 1) (hs1 : 1 ≤ s)
    (c1 : Cuts4 LF LH s) (c2 : Cuts4 LF LH (s + (w + 1))) (c3 : Cuts4 LF LH a)
    (c4 : Cuts4 LF LH (a + s + (w + 1))) (c5 : Cuts4 LF LH (a + (w + 1)))
    (c6 : Cuts4 LF LH (a + s)) (c0 : Cuts4 LF LH (w + 1))
    (hvar : ∀ k, 1 ≤ k → k ≤ m → ∃ D : DerL, IsVariation D m jtSeries ((X : LambdaField⟦X⟧) ^ k))
    -- the end windows of the mate are doubly nonspanning
    (zk : blk (projOp m LH jtSeries) (a + s) (a + s) (w + 1) 0 (Fin.last w) = 0)
    (zk' : blk (projOp m (antiT LH) jtSeries) (a + s) (a + s) (w + 1) 0 (Fin.last w) = 0)
    (zj : blk (projOp m LH jtSeries) a a (w + 1) 0 (Fin.last w) = 0)
    (zj' : blk (projOp m (antiT LH) jtSeries) a a (w + 1) 0 (Fin.last w) = 0)
    -- the head at `s`: a pole in the plain read, corner zero in the other
    (hpole : ¬ Regular (ι (blk (projOp m LH jtSeries) s s (w + 1) 0 (Fin.last w))))
    (zs' : blk (projOp m (antiT LH) jtSeries) s s (w + 1) 0 (Fin.last w) = 0)
    -- the source blocks at the end windows (corner zero) agree in both reads
    (zF : blk (projOp m LF jtSeries) a a (w + 1) 0 (Fin.last w) = 0)
    (zF' : blk (projOp m (antiT LF) jtSeries) a a (w + 1) 0 (Fin.last w) = 0)
    (hFeq : blk (projOp m LF jtSeries) (a + s) (a + s) (w + 1) =
      blk (projOp m LF jtSeries) a a (w + 1))
    (hFeq' : blk (projOp m (antiT LF) jtSeries) (a + s) (a + s) (w + 1) =
      blk (projOp m (antiT LF) jtSeries) a a (w + 1))
    -- plain inclusions at `s` (rows below the first of the head are those of the initial block)
    (hIH : (Finset.univ.filter fun j => winEmb 0 w (by omega) j ∈ IH) ⊆
      Finset.univ.filter fun j => winEmb s w hs' j ∈ IH)
    (hCH : (Finset.univ.filter fun j => winEmb s w hs' j ∈ CH) ⊆
      insert 0 (Finset.univ.filter fun j => winEmb 0 w (by omega) j ∈ CH))
    (hIF : (Finset.univ.filter fun j => winEmb 0 w (by omega) j ∈ IF) ⊆
      Finset.univ.filter fun j => winEmb s w hs' j ∈ IF)
    (hCF : (Finset.univ.filter fun j => winEmb s w hs' j ∈ CF) ⊆
      insert 0 (Finset.univ.filter fun j => winEmb 0 w (by omega) j ∈ CF))
    (hIF' : (Finset.univ.filter fun j => winEmb 0 w (by omega) j ∈ CF.map Fin.revPerm.toEmbedding) ⊆
      Finset.univ.filter fun j => winEmb s w hs' j ∈ CF.map Fin.revPerm.toEmbedding)
    (hCF' : (Finset.univ.filter fun j => winEmb s w hs' j ∈ IF.map Fin.revPerm.toEmbedding) ⊆
      insert 0 (Finset.univ.filter fun j => winEmb 0 w (by omega) j ∈
        IF.map Fin.revPerm.toEmbedding)) :
    blk (projOp m LH jtSeries) a a (w + 1) = blk (projOp m LH jtSeries) (a + s) (a + s) (w + 1) :=
      by
  obtain ⟨hH', h0H', hlH'⟩ := board_antiT hH h0H hlastH
  obtain ⟨hF'x, h0F'x, hlF'x⟩ := board_antiT hF h0F hlastF
  obtain ⟨hF''x, h0F''x, -⟩ := board_antiT hF'x h0F'x hlF'x
  have hwa : a + (w + 1) ≤ m + 1 := by omega
  have hw1 : w + 1 ≤ m + 1 := by omega
  have hw0' : 0 + (w + 1) ≤ m + 1 := by omega
  have hsum := edge_pair_common hF hH h0F h0H hlastF hlastH hχ hws hs' hs1 c1 c2 c3 c4 hvar
    ((X : LambdaField⟦X⟧) ^ w)
  -- regularity of the end blocks
  have hBk := proj_blk_regM hw0 ι c hι hH h0H hws c6.2.2.1 c4.2.2.1 c0.2.2.1 zk
  have hBj := proj_blk_regM hw0 ι c hι hH h0H hwa c3.2.2.1 c5.2.2.1 c0.2.2.1 zj
  have hBk' := proj_blk_regM hw0 ι c hι hH' h0H' (by omega : a + s + (w + 1) ≤ m + 1)
    c6.2.2.2 c4.2.2.2 c0.2.2.2 zk'
  have hBj' := proj_blk_regM hw0 ι c hι hH' h0H' hwa c3.2.2.2 c5.2.2.2 c0.2.2.2 zj'
  have hFj := proj_blk_regM hw0 ι c hι hF h0F hwa c3.1 c5.1 c0.1 zF
  have hFj' := proj_blk_regM hw0 ι c hι hF'x h0F'x hwa c3.2.1 c5.2.1 c0.2.1 zF'
  have hFk : RegM ι (blk (projOp m LF jtSeries) (a + s) (a + s) (w + 1)) := by rw [hFeq]; exact hFj
  have hFk' : RegM ι (blk (projOp m (antiT LF) jtSeries) (a + s) (a + s) (w + 1)) := by
    rw [hFeq']; exact hFj'
  have hBs := proj_blk_col_regular hw0 ι c hι hH hH' h0H h0H' hs' c1.2.2.1 c2.2.2.1 c0.2.2.1 hIH hCH
  have hBs' : ∀ i : Fin (w + 1),
      Regular (ι (blk (projOp m (antiT LH) jtSeries) s s (w + 1) i (Fin.last w))) := fun i =>
    proj_blk_regM hw0 ι c hι hH' h0H' hs' c1.2.2.2 c2.2.2.2 c0.2.2.2 zs' i (Fin.last w)
  have hFs := proj_blk_col_regular hw0 ι c hι hF hF'x h0F h0F'x hs' c1.1 c2.1 c0.1 hIF hCF
  have hFs' := proj_blk_col_regular hw0 ι c hι hF'x hF''x h0F'x h0F''x hs' c1.2.1 c2.2.1 c0.2.1
    hIF' hCF'
  have hev := pole_value_eq _ _ _ _ _ _ _ _ _ _ _ _ hsum hBk hBj hBk' hBj' hFk hFk' hBs hBs' hFs
    hFs'
    hpole hFeq hFeq'
  -- undo the gauges and the flags
  have hb0 := isPaddedInverse_blk hH hw0' (fun _ _ hk _ => absurd hk (Nat.not_lt_zero _))
    (by simpa using c0.2.2.1)
  have hb1 := isPaddedInverse_blk hH hwa c3.2.2.1 c5.2.2.1
  have hb2 := isPaddedInverse_blk hH hws c6.2.2.1 c4.2.2.1
  have h00 : (0 : Fin (w + 1)) ∉ Finset.univ.filter fun j => winEmb 0 w hw0' j ∈ CH := by
    simpa [winEmb] using h0H
  have hLe := lblock_eq_of_ev hw0 ι c hι hb0 hb1 hb2 h00 (blk_init_corner_zero hH h0H hw1)
    (by rw [← corner_projOp_blk hH h0H hwa c3.2.2.1 c5.2.2.1]; exact zj)
    (by rw [← corner_projOp_blk hH h0H hws c6.2.2.1 c4.2.2.1]; exact zk)
    (by
      rw [blk_projOp_local_unit hH h0H hwa c3.2.2.1 c5.2.2.1 c0.2.2.1,
        blk_projOp_local_unit hH h0H hws c6.2.2.1 c4.2.2.1 c0.2.2.1] at hev
      funext i j
      exact hev i j)
  rw [blk_projOp_local_unit hH h0H hwa c3.2.2.1 c5.2.2.1 c0.2.2.1,
    blk_projOp_local_unit hH h0H hws c6.2.2.1 c4.2.2.1 c0.2.2.1, hLe]

/-- **`hboth` for a plus-spanning head, from the projection blocks** (`lem:neighbors`, tex lines 423
to
427): if the actual heads of the split at the indices `1` and `k` are the projection blocks of the
mate
at the windows `a` and `a + s`, and these are equal (`proj_eq_of_pole`), then `X_k = X_1`. -/
theorem neighbors_both_of_blocks_eq {K : Type*} [Field K] {w : ℕ} {W : K⟦X⟧} {M : ℕ}
    (hW : constantCoeff W ≠ 0) (S : HeadSplit w W M) {k : ℕ} {B1 Bk : Matrix (Fin (w + 1)) (Fin (w +
    1)) K}
    (h1 : S.Bp 1 = B1) (hk : S.Bp k = Bk) (hB : B1 = Bk) : S.X k = S.X 1 :=
  (X_eq_of_Bp_eq hW S (by rw [h1, hk, hB])).symm

end SkewRestorationClock.Operators
