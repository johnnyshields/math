/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Cell/CopyLetterFree.lean (full module, restored from the slim version for the cell admission closure)
import SkewRestorationClock.Cell.CopyInputs
import SkewRestorationClock.Cell.CopyFreeHead
import SkewRestorationClock.Cell.SourceHeads
import SkewRestorationClock.Cell.CopyHmate

/-!
# Letter-freeness of the heads and of `ρ` for the mate board

Formalizes `shields-2026-skew-restoration-clock.tex`, «The whole cell and the first internal head»
(`eq:free-first`): "The matrices and the basis use only letters through `w < S`, so the equality
lifts to the original field."

For a board `L` of span `m` with a balanced cut at `p` (`w < p ≤ S`) and the turned board with a
balanced cut at `p`, the inputs `U`, `U^*` have the coefficients through `w` free of `h_S`
(`lowCoeffs_unitU_of_bal`), hence `W = H U U^*` does (`lowCoeffs_boardW`) and so do the ratios
`ρ_j / ρ_w`.  A head block of `projOp` at a window with the cuts at both ends is free of `h_S`
(`blk_projOp_letterFree`).

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Windows
  SkewRestorationClock.Grid SkewRestorationClock.Domino Matrix PowerSeries Finset

/-- **`W = H U U^*` has the coefficients through `w` free of `h_S`** when `U` and `U^*` do. -/
theorem lowCoeffs_boardW {S : ℕ+} {m w : ℕ} (L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField)
    (hwS : w < (S : ℕ)) (hU : LowCoeffs S w (unitU m L jtSeries))
    (hU' : LowCoeffs S w (unitU m (antiT L) jtSeries)) : LowCoeffs S w (boardW m L jtSeries) := by
  intro j hj
  unfold boardW wOf
  exact (LowCoeffs.mul (lowCoeffs_jt hwS) (LowCoeffs.mul hU hU')) j hj

/-- **The head block of `projOp` at a window with the cuts at both ends is free of `h_S`.** -/
theorem blk_projOp_letterFree {S : ℕ+} {m a w p : ℕ} (hw : w < p) (hpS : p ≤ (S : ℕ))
    {L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField} {C I : Finset (Fin (m + 1))}
    (hL : IsPaddedInverse (mulMat m jtSeries) L C I) (h0 : (0 : Fin (m + 1)) ∉ C)
    (hp0 : 0 < p) (hp : p ≤ m + 1) (hbal : Bal (valSet I) (valSet C) p) (hwin : a + w < m + 1)
    (hc1 : IsCut L a) (hc2 : IsCut L (a + (w + 1))) (i j : Fin (w + 1)) :
    LetterFree S (Operators.blk (projOp m L jtSeries) a a (w + 1) i j) := by
  have := bigP_head_letterFree_of_bal (S := S) (a := a) hw hpS hL h0 hp0 hp hbal hwin
    (fun x z hx hz => isCut_fin hc1 x z hx hz) (fun x z hx hz => isCut_fin hc2 x z hx hz) i j
  rwa [cblk_eq_blk, bigP_eq_projOp] at this

/-- **`ρ_j / ρ_w` is free of `h_S`** for the `W` of a board with balanced cuts at `p` of the board and
of its turn. -/
theorem rho_ratio_letterFree_of_bal {S : ℕ+} {m w p : ℕ} (hw : w < p) (hpS : p ≤ (S : ℕ))
    {L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField} {C I : Finset (Fin (m + 1))}
    (hL : IsPaddedInverse (mulMat m jtSeries) L C I) (h0 : (0 : Fin (m + 1)) ∉ C)
    (hlast : Fin.last m ∉ I) (hp0 : 0 < p) (hp : p ≤ m + 1) (hbal : Bal (valSet I) (valSet C) p)
    (hbalT : Bal (valSet (C.map Fin.revPerm.toEmbedding)) (valSet (I.map Fin.revPerm.toEmbedding)) p)
    (j : Fin (w + 1)) :
    LetterFree S (rhoRow w (boardW m L jtSeries) j / rhoRow w (boardW m L jtSeries) (Fin.last w)) := by
  have hLT := isPaddedInverse_antiT (H := jtSeries) hL
  have h0T : (0 : Fin (m + 1)) ∉ I.map Fin.revPerm.toEmbedding := by
    intro h
    rw [mem_map_rev, Fin.rev_zero] at h
    exact hlast h
  exact letterFree_rho_ratio (lowCoeffs_boardW L (by omega)
    (lowCoeffs_unitU_of_bal hL h0 hp0 hp hbal hpS hw)
    (lowCoeffs_unitU_of_bal hLT h0T hp0 hp hbalT hpS hw)) j

/-- **The terminal heads of the end heads are free of `h_S`**, from the cuts of the board and of
its turn at the window `a` and the balanced cuts at `p`. -/
theorem endHeads_T_letterFree {S : ℕ+} {m w p a : ℕ} (hw : w < p) (hpS : p ≤ (S : ℕ))
    {L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField} {C I : Finset (Fin (m + 1))}
    (hL : IsPaddedInverse (mulMat m jtSeries) L C I) (h0 : (0 : Fin (m + 1)) ∉ C)
    (hlast : Fin.last m ∉ I) (hp0 : 0 < p) (hp : p ≤ m + 1) (hbal : Bal (valSet I) (valSet C) p)
    (hbalT : Bal (valSet (C.map Fin.revPerm.toEmbedding)) (valSet (I.map Fin.revPerm.toEmbedding)) p)
    (hwin : a + w < m + 1) (cL : IsCut L a) (cL' : IsCut L (a + (w + 1)))
    (cT : IsCut (antiT L) a) (cT' : IsCut (antiT L) (a + (w + 1)))
    {W : LambdaField⟦X⟧} (E : EndHeads LambdaField w W)
    (hT1 : E.T 1 = Operators.blk (projOp m L jtSeries) a a (w + 1))
    (hT2 : E.T (-1) = Operators.blk (projOp m (antiT L) jtSeries) a a (w + 1)) (τ : ℤˣ)
    (i k : Fin (w + 1)) : LetterFree S (E.T τ i k) := by
  have hLT := isPaddedInverse_antiT (H := jtSeries) hL
  have h0T : (0 : Fin (m + 1)) ∉ I.map Fin.revPerm.toEmbedding := by
    intro h
    rw [mem_map_rev, Fin.rev_zero] at h
    exact hlast h
  rcases Int.units_eq_one_or τ with rfl | rfl
  · rw [hT1]
    exact blk_projOp_letterFree hw hpS hL h0 hp0 hp hbal hwin cL cL' i k
  · rw [hT2]
    exact blk_projOp_letterFree hw hpS hLT h0T hp0 hp hbalT hwin cT cT' i k

end SkewRestorationClock.Cell
