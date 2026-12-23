/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Cell/SourceNeutralIncl.lean (full module, restored from the slim version for the cell admission closure)
import SkewRestorationClock.Cell.AdmissionPaired
import SkewRestorationClock.Operators.SourceResidue

/-!
# The neutral head of a source from the inclusions of `lem:include`

Formalizes `shields-2026-skew-restoration-clock.tex`, «Heads» (`sec:heads`, l. 229): "A neutral step is a
head with `x_i = y_i`.  Either neutral choice lies between the two full end pairs.  Its projection thus
agrees with the initial one modulo the first row and, by reflection, with the terminal one on `R_0`",
used at l. 587 of «Admitting a mark on a single copy».

`sourceNeutral_of_incl` takes a board `L` of the source with padded-inverse selection `(C, I)`, an internal
cut head at the window `a` whose selection satisfies the inclusions `Incl` of `lem:include` against the
initial window in the plus reading, and, in the minus reading, against the initial window of the turned
board (the window `a'` with `a + (w + 1) + a' = m + 1`).  It gives `NeutralRows` in both readings, for
`rho = rhoRow w W` with `W` the series of the board.  The functional `rho` is `e^T G`, so the adjoint of
`e f` vanishes on `R_0`: `adj_vecMulVec_e_mulVec`.

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Operators PowerSeries Matrix

/-- The adjoint of a matrix `e f` vanishes on `R_0 = ker rho`. -/
theorem adj_vecMulVec_e_mulVec {w : ℕ} (W : LambdaField⟦X⟧) (f : Fin (w + 1) → LambdaField)
    (x : Fin (w + 1) → LambdaField) (hx : rhoRow w W ⬝ᵥ x = 0) :
    adj (Operators.gram w W) (Matrix.vecMulVec (coeffVec w (1 : LambdaField⟦X⟧)) f) *ᵥ x = 0 := by
  unfold adj
  rw [Matrix.transpose_vecMulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  have h0 : (Operators.gram w W *ᵥ x) 0 = rhoRow w W ⬝ᵥ x := by
    simp only [Matrix.mulVec, dotProduct, Operators.gram, rhoRow, Matrix.of_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    have : ((0 : Fin (w + 1)) : ℕ) + j ≤ w := by simp; omega
    have hj : (j : ℕ) ≤ w := by omega
    simp [this, hj]
  have h1 : Matrix.vecMulVec f (coeffVec w (1 : LambdaField⟦X⟧)) *ᵥ (Operators.gram w W *ᵥ x) = 0 := by
    rw [Matrix.vecMulVec_mulVec, coeffVec_one_eq_single, single_dotProduct, one_mul, h0, hx]
    simp
  rw [h1]; simp

/-- **The intermediate neutral head of a source** (`sec:heads`, l. 229; used at l. 587).  A board `L`
of the source (span `m`, selection `(C, I)`) has the cuts of the windows `w + 1`, `a`, `a + (w + 1)` in
the plus reading and `w + 1`, `a'`, `a' + (w + 1)` in the minus reading (`a + (w + 1) + a' = m + 1`).
If the selection at the window `a` satisfies the inclusions of `lem:include` against the initial
window in each reading, the head at `a` agrees with the initial head off the first row and, by
reflection, with the terminal head on `R_0`, in both readings. -/
theorem sourceNeutral_of_incl {m w a a' : ℕ} (hmwa : a + (w + 1) + a' = m + 1)
    {L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField} {C I : Finset (Fin (m + 1))}
    (hL : IsPaddedInverse (mulMat m jtSeries) L C I) (h0 : (0 : Fin (m + 1)) ∉ C)
    (hlast : Fin.last m ∉ I)
    (c0 : IsCut L (w + 1)) (c1 : IsCut L a) (c2 : IsCut L (a + (w + 1)))
    (k0 : IsCut (antiT L) (w + 1)) (k1 : IsCut (antiT L) a') (k2 : IsCut (antiT L) (a' + (w + 1)))
    (hIp : Incl w a (by omega) (by omega) C I)
    (hIm : Incl w a' (by omega) (by omega) (I.map Fin.revPerm.toEmbedding)
      (C.map Fin.revPerm.toEmbedding)) :
    NeutralRows (rhoRow w (boardW m L jtSeries))
      (Operators.blk (projOp m L jtSeries) 0 0 (w + 1))
      (Operators.blk (projOp m L jtSeries) (a + a') (a + a') (w + 1)) ∧
    NeutralRows (rhoRow w (boardW m L jtSeries))
      (Operators.blk (projOp m (antiT L) jtSeries) 0 0 (w + 1))
      (Operators.blk (projOp m (antiT L) jtSeries) (a + a') (a + a') (w + 1)) := by
  obtain ⟨hL', h0L', hlL'⟩ := Ribbon.board_antiT hL h0 hlast
  have hU : constantCoeff (unitU m L jtSeries) = 1 := Domino.constantCoeff_unitU hL h0
  have hU' : constantCoeff (unitU m (antiT L) jtSeries) = 1 :=
    Domino.constantCoeff_unitU hL' h0L'
  have hw0 : w + 1 ≤ m + 1 := by omega
  have hwa : a + (w + 1) ≤ m + 1 := by omega
  have hwa' : a' + (w + 1) ≤ m + 1 := by omega
  -- `b = a + a'` is the last window
  have cb : IsCut L (a + a') := by
    have := Cell.isCut_antiT_of (antiT L) (d := a + a') (by
      have e : m + 1 - (a + a') = w + 1 := by omega
      rw [e]; exact k0)
    rwa [antiT_antiT] at this
  have kb : IsCut (antiT L) (a + a') :=
    Cell.isCut_antiT_of L (d := a + a') (by
      have e : m + 1 - (a + a') = w + 1 := by omega
      rw [e]; exact c0)
  have hbw : a + a' + (w + 1) = m + 1 := by omega
  -- the two inclusions
  have hinc := lem_include_blocks (H := jtSeries) (L := L) hL h0 hwa c1 c2 c0
    (unitU m L jtSeries) (unitU_blk_agree (H := jtSeries) L hw0 c0) hIp.1 hIp.2
  have hinc' := lem_include_blocks (H := jtSeries) (L := antiT L) hL' h0L' hwa' k1 k2 k0
    (unitU m (antiT L) jtSeries) (unitU_blk_agree (H := jtSeries) (antiT L) hw0 k0) hIm.1 hIm.2
  -- the turned heads
  have hW : jtSeries * unitU m L jtSeries * unitU m (antiT L) jtSeries = boardW m L jtSeries := by
    unfold boardW wOf; ring
  have key1 := blk_projOp_antiT_adj (w := w) (m := m) (a := a) (a' := a') (L := L) hmwa c1 c2 k1 k2
    (by rw [hU]; exact one_ne_zero) (by rw [hU']; exact one_ne_zero)
  have key2 := blk_projOp_antiT_adj (w := w) (m := m) (a := a + a') (a' := 0) (L := L)
    (by omega) cb (by rw [hbw]; exact isCut_top L) (fun k l hk _ => absurd hk (Nat.not_lt_zero _))
    (by simpa using k0) (by rw [hU]; exact one_ne_zero) (by rw [hU']; exact one_ne_zero)
  have key3 := blk_projOp_antiT_adj (w := w) (m := m) (a := 0) (a' := a + a') (L := L)
    (by omega) (fun k l hk _ => absurd hk (Nat.not_lt_zero _)) (by simpa using c0) kb
    (by rw [hbw]; exact isCut_top _) (by rw [hU]; exact one_ne_zero) (by rw [hU']; exact one_ne_zero)
  rw [hW] at key1 key2 key3
  have hWc : constantCoeff (boardW m L jtSeries) ≠ 0 := by
    unfold boardW wOf
    rw [map_mul, map_mul, constantCoeff_jtSeries, hU, hU']; simp
  have hG := isUnit_det_gram (w := w) hWc
  have hsym := gram_symm (w := w) (K := LambdaField) (boardW m L jtSeries)
  set G := Operators.gram w (boardW m L jtSeries) with hGdef
  set A := Operators.blk (projOp m L jtSeries) 0 0 (w + 1) with hA
  set B := Operators.blk (projOp m L jtSeries) a a (w + 1) with hB
  set T := Operators.blk (projOp m L jtSeries) (a + a') (a + a') (w + 1) with hT
  set A' := Operators.blk (projOp m (antiT L) jtSeries) 0 0 (w + 1) with hA'
  set B' := Operators.blk (projOp m (antiT L) jtSeries) a' a' (w + 1) with hB'
  set T' := Operators.blk (projOp m (antiT L) jtSeries) (a + a') (a + a') (w + 1) with hT'
  have e1 : B - A = Matrix.vecMulVec (coeffVec w (1 : LambdaField⟦X⟧)) (B 0) := hinc
  have e2 : B' - A' = Matrix.vecMulVec (coeffVec w (1 : LambdaField⟦X⟧)) (B' 0) := hinc'
  have rows : ∀ (X Y : Matrix (Fin (w + 1)) (Fin (w + 1)) LambdaField) (f : Fin (w + 1) → LambdaField),
      X - Y = Matrix.vecMulVec (coeffVec w (1 : LambdaField⟦X⟧)) f →
      ∀ i : Fin (w + 1), i ≠ 0 → ∀ j, X i j = Y i j := by
    intro X Y f h i hi j
    have := congrFun (congrFun h i) j
    rw [Matrix.sub_apply] at this
    have hv : (Matrix.vecMulVec (coeffVec w (1 : LambdaField⟦X⟧)) f) i j = 0 := by
      simp [Matrix.vecMulVec_apply, coeffVec_one_eq_single, hi]
    rw [hv] at this
    exact sub_eq_zero.mp this
  refine ⟨⟨B, rows B A _ e1, fun x hx => ?_⟩, ⟨B', rows B' A' _ e2, fun x hx => ?_⟩⟩
  · have : B - T = adj G (B' - A') := by
      rw [adj_sub, key1, key2, adj_adj hG hsym, adj_adj hG hsym]
    have h := adj_vecMulVec_e_mulVec (boardW m L jtSeries) (B' 0) x hx
    rw [← e2, ← this, Matrix.sub_mulVec, sub_eq_zero] at h
    exact h
  · have : B' - T' = adj G (B - A) := by
      rw [adj_sub, key1, key3]
    have h := adj_vecMulVec_e_mulVec (boardW m L jtSeries) (B 0) x hx
    rw [← e1, ← this, Matrix.sub_mulVec, sub_eq_zero] at h
    exact h

/-- **The paired end equality of the heads of `K` from the windows and the inclusions of the source**
(tex l. 586-589): `paired_cell_of_windows` with the source's neutral heads derived from the inclusions
`Incl` at an internal window `a` in both readings (`sourceNeutral_of_incl`).  `hW` is the
agreement of the series `W` of the source board with that of `K` through degree `w` (the parents of
`eq:operators`). -/
theorem paired_cell_of_incl {n n' k : ℕ} (PF : Profile n) (PH : Profile n') (K : Profile k)
    (hm : Prof.span PH = Prof.span PF) (hS : PF.schur = PH.schur) (hw0 : 0 < Prof.span PF)
    {w b p a a' : ℕ} (hbm : b + w = Prof.span PF) (hps : p + w = Prof.span K)
    (hmwa : a + (w + 1) + a' = Prof.span PF + 1) (hba : b = a + a')
    {CH IH : Finset (Fin (Prof.span PF + 1))}
    (hH : IsPaddedInverse (mulMat (Prof.span PF) jtSeries) (hm ▸ Prof.properPaddedInverse PH) CH IH)
    (h0H : (0 : Fin (Prof.span PF + 1)) ∉ CH) (hlastH : Fin.last (Prof.span PF) ∉ IH)
    (c1 : IsCut (Prof.properPaddedInverse K) (w + 1)) (c2 : IsCut (Prof.properPaddedInverse K) p)
    (cM : IsCut (hm ▸ Prof.properPaddedInverse PH) (w + 1))
    (cMT : IsCut (antiT (hm ▸ Prof.properPaddedInverse PH)) (w + 1))
    (hCF : ∀ x : Fin (w + 1), Fin.castLE (by omega : w + 1 ≤ Prof.span PF + 1) x ∈ CH ↔
      Fin.castLE (by omega : w + 1 ≤ Prof.span K + 1) x ∈ Finset.univ.image (Prof.properCol K))
    (hIF : ∀ x : Fin (w + 1), Fin.castLE (by omega : w + 1 ≤ Prof.span PF + 1) x ∈ IH ↔
      Fin.castLE (by omega : w + 1 ≤ Prof.span K + 1) x ∈ Finset.univ.image (Prof.properRow K))
    (hCT : ∀ x : Fin (w + 1), Fin.castLE (by omega : w + 1 ≤ Prof.span PF + 1) x ∈
        IH.map Fin.revPerm.toEmbedding ↔
      Fin.castLE (by omega : w + 1 ≤ Prof.span K + 1) x ∈
        (Finset.univ.image (Prof.properRow K)).map Fin.revPerm.toEmbedding)
    (hIT : ∀ x : Fin (w + 1), Fin.castLE (by omega : w + 1 ≤ Prof.span PF + 1) x ∈
        CH.map Fin.revPerm.toEmbedding ↔
      Fin.castLE (by omega : w + 1 ≤ Prof.span K + 1) x ∈
        (Finset.univ.image (Prof.properCol K)).map Fin.revPerm.toEmbedding)
    (hW : ∀ i, i ≤ w → coeff i (boardW (Prof.span PF) (Prof.properPaddedInverse PF) jtSeries) =
      coeff i (boardW (Prof.span K) (Prof.properPaddedInverse K) jtSeries))
    (s0 : IsCut (Prof.properPaddedInverse PF) (w + 1)) (s1 : IsCut (Prof.properPaddedInverse PF) a)
    (s2 : IsCut (Prof.properPaddedInverse PF) (a + (w + 1)))
    (t0 : IsCut (antiT (Prof.properPaddedInverse PF)) (w + 1))
    (t1 : IsCut (antiT (Prof.properPaddedInverse PF)) a')
    (t2 : IsCut (antiT (Prof.properPaddedInverse PF)) (a' + (w + 1)))
    (hIp : Incl w a (by omega) (by omega) (Finset.univ.image (Prof.properCol PF))
      (Finset.univ.image (Prof.properRow PF)))
    (hIm : Incl w a' (by omega) (by omega)
      ((Finset.univ.image (Prof.properRow PF)).map Fin.revPerm.toEmbedding)
      ((Finset.univ.image (Prof.properCol PF)).map Fin.revPerm.toEmbedding)) :
    ∀ x, rhoRow w (boardW (Prof.span K) (Prof.properPaddedInverse K) jtSeries) ⬝ᵥ x = 0 →
      InKe w (((headA (Prof.span K) w (Prof.properPaddedInverse K) jtSeries -
          headT (Prof.span K) w p (Prof.properPaddedInverse K) jtSeries) -
        adj (gram w (boardW (Prof.span K) (Prof.properPaddedInverse K) jtSeries))
          (headA (Prof.span K) w (Prof.properPaddedInverse K) jtSeries -
            headT (Prof.span K) w p (Prof.properPaddedInverse K) jtSeries)) *ᵥ x) := by
  subst hba
  obtain ⟨hnp, hnm⟩ := sourceNeutral_of_incl hmwa (Prof.isPaddedInverse_properPaddedInverse PF)
    (Prof.properPadded_zero_notMem PF) (Prof.properPadded_last_notMem PF) s0 s1 s2 t0 t1 t2 hIp hIm
  have hρ : rhoRow w (boardW (Prof.span PF) (Prof.properPaddedInverse PF) jtSeries) =
      rhoRow w (boardW (Prof.span K) (Prof.properPaddedInverse K) jtSeries) := rhoRow_congr hW
  rw [hρ] at hnp hnm
  exact paired_cell_of_windows PF PH K hm hS hw0 hbm hps hH h0H hlastH c1 c2 cM cMT hCF hIF hCT hIT
    hnp hnm

/-- **The paired end equality of the heads of a cell board, for boards** (tex l. 586-589), from the
three boards themselves.  `LS` is a board of the source (span `m`), `LM` one of the mate (span `m`),
`LY` the board of the cell `K` (span `s = p + w`).  The mate and the cell have equal selections on the
first window in both readings and the cuts of `mateHeads_of_sel`; the source has the cuts and
inclusions of `sourceNeutral_of_incl` at an internal window `a` (`a + (w + 1) + a' = m + 1`,
`b = a + a'`); the end sums of the source and the mate agree at the windows `0` and `b`
(`lem:paired`), and the series `W` of the source board agrees with that of `LY` through degree `w`. -/
theorem paired_board_of_incl {m s w b p a a' : ℕ} (hbm : b + w = m) (hps : p + w = s)
    (hmwa : a + (w + 1) + a' = m + 1) (hba : b = a + a')
    {LS LM : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField} {CS IS CH IH : Finset (Fin (m + 1))}
    (hS : IsPaddedInverse (mulMat m jtSeries) LS CS IS) (h0S : (0 : Fin (m + 1)) ∉ CS)
    (hlS : Fin.last m ∉ IS)
    (hH : IsPaddedInverse (mulMat m jtSeries) LM CH IH) (h0H : (0 : Fin (m + 1)) ∉ CH)
    (hlH : Fin.last m ∉ IH)
    {LY : Matrix (Fin (s + 1)) (Fin (s + 1)) LambdaField} {CY IY : Finset (Fin (s + 1))}
    (hY : IsPaddedInverse (mulMat s jtSeries) LY CY IY) (h0Y : (0 : Fin (s + 1)) ∉ CY)
    (hlY : Fin.last s ∉ IY)
    (c1 : IsCut LY (w + 1)) (c2 : IsCut LY p)
    (cM : IsCut LM (w + 1)) (cMT : IsCut (antiT LM) (w + 1))
    (hCF : ∀ x : Fin (w + 1), Fin.castLE (by omega : w + 1 ≤ m + 1) x ∈ CH ↔
      Fin.castLE (by omega : w + 1 ≤ s + 1) x ∈ CY)
    (hIF : ∀ x : Fin (w + 1), Fin.castLE (by omega : w + 1 ≤ m + 1) x ∈ IH ↔
      Fin.castLE (by omega : w + 1 ≤ s + 1) x ∈ IY)
    (hCT : ∀ x : Fin (w + 1), Fin.castLE (by omega : w + 1 ≤ m + 1) x ∈
        IH.map Fin.revPerm.toEmbedding ↔
      Fin.castLE (by omega : w + 1 ≤ s + 1) x ∈ IY.map Fin.revPerm.toEmbedding)
    (hIT : ∀ x : Fin (w + 1), Fin.castLE (by omega : w + 1 ≤ m + 1) x ∈
        CH.map Fin.revPerm.toEmbedding ↔
      Fin.castLE (by omega : w + 1 ≤ s + 1) x ∈ CY.map Fin.revPerm.toEmbedding)
    (sum0 : Operators.blk (projOp m LM jtSeries) 0 0 (w + 1) +
        Operators.blk (projOp m (antiT LM) jtSeries) 0 0 (w + 1) =
      Operators.blk (projOp m LS jtSeries) 0 0 (w + 1) +
        Operators.blk (projOp m (antiT LS) jtSeries) 0 0 (w + 1))
    (sumb : Operators.blk (projOp m LM jtSeries) b b (w + 1) +
        Operators.blk (projOp m (antiT LM) jtSeries) b b (w + 1) =
      Operators.blk (projOp m LS jtSeries) b b (w + 1) +
        Operators.blk (projOp m (antiT LS) jtSeries) b b (w + 1))
    (hW : ∀ i, i ≤ w → coeff i (boardW m LS jtSeries) = coeff i (boardW s LY jtSeries))
    (s0 : IsCut LS (w + 1)) (s1 : IsCut LS a) (s2 : IsCut LS (a + (w + 1)))
    (t0 : IsCut (antiT LS) (w + 1)) (t1 : IsCut (antiT LS) a')
    (t2 : IsCut (antiT LS) (a' + (w + 1)))
    (hIp : Incl w a (by omega) (by omega) CS IS)
    (hIm : Incl w a' (by omega) (by omega) (IS.map Fin.revPerm.toEmbedding)
      (CS.map Fin.revPerm.toEmbedding)) :
    ∀ x, rhoRow w (boardW s LY jtSeries) ⬝ᵥ x = 0 →
      InKe w (((Operators.blk (projOp s LY jtSeries) 0 0 (w + 1) -
          Operators.blk (projOp s LY jtSeries) p p (w + 1)) -
        adj (gram w (boardW s LY jtSeries))
          (Operators.blk (projOp s LY jtSeries) 0 0 (w + 1) -
            Operators.blk (projOp s LY jtSeries) p p (w + 1))) *ᵥ x) := by
  subst hba
  obtain ⟨hAp, -, hTp, hAm, hTm⟩ := mateHeads_of_sel hps hbm (by omega) hH h0H hlH hY h0Y hlY
    c1 c2 cM cMT hCF hIF hCT hIT
  obtain ⟨hnp, hnm⟩ := sourceNeutral_of_incl hmwa hS h0S hlS s0 s1 s2 t0 t1 t2 hIp hIm
  have hρ : rhoRow w (boardW m LS jtSeries) = rhoRow w (boardW s LY jtSeries) := rhoRow_congr hW
  rw [hρ] at hnp hnm
  exact paired_of_source_neutral _ _ _ _ _ _ _ _ _ _ _ _ sum0 sumb hnp hnm hAp hTp hAm hTm rfl rfl

end SkewRestorationClock.Cell
