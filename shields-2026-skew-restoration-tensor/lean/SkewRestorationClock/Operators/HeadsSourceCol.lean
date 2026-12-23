/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Operators/HeadsSourceCol.lean (private-count and pole-threshold route for the ribbon private words)
import SkewRestorationClock.Operators.HeadsRegular
import SkewRestorationClock.Operators.SpanHeadResidue
import SkewRestorationClock.Operators.KBlockSupport
import SkewRestorationClock.Operators.SourceBlock
import SkewRestorationClock.Operators.SourceResidue

/-!
# The last column of a source head

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`sec:heads`, `lem:neighbors`): the source reading at the unique spanning site has a last column
`T⁻¹ e_0` plus a regular term; at a nonspanning site it is regular.

`source_last_col`: for a source board `L` (the proper padded inverse or its turn) with the
inclusions of `lem:include` at the window `a`, the last column of the head of the projection is
regular off the corner `(0, w)`, and the corner is the corner of the window block.  With
`SourceResidue.srcSpans_corner` (corner `T⁻¹`) or `omit_corner` (corner `0`) this is the input
`hCsa` or `hCsb` of `neighbors_both`.

Sorry-free.
-/

namespace SkewRestorationClock.Operators

open Matrix HahnSeries PowerSeries SkewGluing SkewRestorationClock.Ribbon

theorem source_last_col {m w a : ℕ} (hwpos : 0 < w) (ι : LambdaField →+* LaurentSeries KK) (c : KK)
    (hι : ∀ p : Lambda, ι (algebraMap Lambda LambdaField p) = expandHom ⟨w, hwpos⟩ c p)
    {L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField} {C I : Finset (Fin (m + 1))}
    (hL : IsPaddedInverse (mulMat m jtSeries) L C I) (h0C : (0 : Fin (m + 1)) ∉ C)
    (hlastI : Fin.last m ∉ I) (hw : a + (w + 1) ≤ m + 1) (hc1 : IsCut L a)
    (hc2 : IsCut L (a + (w + 1))) (hc0 : IsCut L (w + 1))
    (hI : (Finset.univ.filter fun j => winEmb 0 w (by omega) j ∈ I) ⊆
      Finset.univ.filter fun j => winEmb a w hw j ∈ I)
    (hC : (Finset.univ.filter fun j => winEmb a w hw j ∈ C) ⊆
      insert 0 (Finset.univ.filter fun j => winEmb 0 w (by omega) j ∈ C))
    (k : KK)
    (hcorner : ι (blk L a a (w + 1) 0 (Fin.last w)) =
      single (-1 : ℤ) (1 : KK) * ofPowerSeries ℤ KK (PowerSeries.C k))
    (j : Fin (w + 1)) :
    IsReg (ι (blk (projOp m L jtSeries) a a (w + 1) j (Fin.last w)) -
      if j = 0 then single (-1 : ℤ) (1 : KK) * ofPowerSeries ℤ KK (PowerSeries.C k) else 0) := by
  obtain ⟨hL', h0C', -⟩ := board_antiT hL h0C hlastI
  have hUc : constantCoeff (unitU m L jtSeries) = 1 := constantCoeff_unitU _ _ (hL.row_eq_zero 0 h0C)
  have hUc' : constantCoeff (unitU m (antiT L) jtSeries) = 1 :=
    constantCoeff_unitU _ _ (hL'.row_eq_zero 0 h0C')
  have hW : ∀ b : ℕ, constantCoeff (unitU m (antiT L) jtSeries * (jtSeries * unitU m L jtSeries)) = 1 :=
    fun _ => by rw [map_mul, map_mul, hUc, hUc', constantCoeff_jtSeries]; norm_num
  have hw0 : 0 + (w + 1) ≤ m + 1 := by omega
  have hcut0 : IsCut L 0 := fun k l hk _ => absurd hk (Nat.not_lt_zero _)
  have hcut0' : IsCut L (0 + (w + 1)) := by simpa using hc0
  have hlast := fun (b : ℕ) (hwb : b + (w + 1) ≤ m + 1) (h1 : IsCut L b) (h2 : IsCut L (b + (w + 1))) =>
    blk_projOpOf_last_col L jtSeries (unitU m L jtSeries) (unitU m (antiT L) jtSeries) hwb h1 h2
      (by rw [hUc]; exact one_ne_zero) (by rw [hUc']; exact one_ne_zero) (hW b)
  by_cases hj : j = 0
  · subst hj
    have e := hlast a hw hc1 hc2 0
    have e2 : blk (projOp m L jtSeries) a a (w + 1) 0 (Fin.last w) =
        blk (kOp L (unitU m L jtSeries) (unitU m (antiT L) jtSeries)) a a (w + 1) 0 (Fin.last w) := e
    rw [e2, blk_kOp L _ _ (by rw [hUc]; exact one_ne_zero) hw hc1 hc2,
      kOp_corner _ _ _ hUc hUc', hcorner]
    simpa using (IsReg.zero : IsReg (0 : LaurentSeries KK))
  · -- off the corner: the head of the initial window
    have h0win : (0 : Fin (w + 1)) ∉ Finset.univ.filter fun j => winEmb 0 w hw0 j ∈ C := by
      intro h
      exact h0C (by simpa [winEmb] using (Finset.mem_filter.mp h).2)
    have hL₀ := isPaddedInverse_blk hL hw0 hcut0 hcut0'
    have hLreg := paddedInv_regular_window hwpos ι c hι hL₀ h0win
    have hagree := unitU_blk_agree (H := jtSeries) L (w := w) (by omega) hc0
    have hjt : ∀ j : ℕ, Regular (ι (coeff j jtSeries)) := regular_jt_coeff ι _ c hι
    have hUloc : ∀ n ≤ w, Regular (ι (coeff n (unitU m L jtSeries))) := by
      intro n hn
      rw [hagree n hn]
      exact regular_unitU ι _ jtSeries hLreg (fun j => hjt j) n (by omega)
    have hreg0 := head_regMat hwpos ι c hι hL h0C hw0 hcut0 hcut0' h0win hUloc
    have step := kblock_first_row hL h0C hw hc1 hc2 hc0 (unitU m L jtSeries)
      (unitU m (antiT L) jtSeries) hagree hI hC j hj (Fin.last w)
    have e1 : blk (projOp m L jtSeries) a a (w + 1) j (Fin.last w) =
        kOp (blk L 0 0 (w + 1)) (unitU m L jtSeries) (unitU m (antiT L) jtSeries) j (Fin.last w) := by
      have := hlast a hw hc1 hc2 j
      have e2 : blk (projOp m L jtSeries) a a (w + 1) j (Fin.last w) =
          blk (kOp L (unitU m L jtSeries) (unitU m (antiT L) jtSeries)) a a (w + 1) j
            (Fin.last w) := this
      rw [e2, blk_kOp L _ _ (by rw [hUc]; exact one_ne_zero) hw hc1 hc2, step]
    have e0 : blk (projOp m L jtSeries) 0 0 (w + 1) j (Fin.last w) =
        kOp (blk L 0 0 (w + 1)) (unitU m L jtSeries) (unitU m (antiT L) jtSeries) j (Fin.last w) := by
      have := hlast 0 hw0 hcut0 hcut0' j
      have e2 : blk (projOp m L jtSeries) 0 0 (w + 1) j (Fin.last w) =
          blk (kOp L (unitU m L jtSeries) (unitU m (antiT L) jtSeries)) 0 0 (w + 1) j
            (Fin.last w) := this
      rw [e2, blk_kOp L _ _ (by rw [hUc]; exact one_ne_zero) hw0 hcut0 hcut0']
    rw [e1, ← e0, if_neg hj, sub_zero]
    exact hreg0 j (Fin.last w)

end SkewRestorationClock.Operators
