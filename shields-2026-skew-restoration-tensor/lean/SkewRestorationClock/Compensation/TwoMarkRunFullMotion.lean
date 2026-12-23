/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Compensation/TwoMarkRunFullMotion.lean (full module, restored from the slim version for the cell admission closure)
import SkewRestorationClock.Compensation.Comp2Direction
import SkewRestorationClock.Compensation.TwoMarkRunOut

/-!
# Edge motion with the full compensated driver

Formalizes `eq:local-motion` and the paired comparison in `eq:outgoing` of
`shields-2026-skew-restoration-clock.tex` (`sec:compensation`).  The driver at the first head is
read from the full projected series, not from its principal block on a truncated input.
-/

namespace SkewRestorationClock.Compensation

open PowerSeries Matrix SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Ribbon
  SkewRestorationClock.Cell SkewRestorationClock.Domino SkewRestorationClock.Words

/-- Dividing the truncated numerator by the weight restores the original low input, without
requiring the quotient to be truncated. -/
theorem coeffVec_compensated_driver {K : Type*} [Field K] {w : ℕ} {W : K⟦X⟧}
    (hW : constantCoeff W ≠ 0) (v : Fin (w + 1) → K) :
    coeffVec w (bSeries W w v * W⁻¹) = v := by
  have hb : coeffVec w (bSeries W w v) = mulMat w W *ᵥ v := by
    calc
      coeffVec w (bSeries W w v) = coeffVec w (W * ofVec w v) := by
        ext i
        simp [coeffVec, bSeries, Nat.lt_succ_iff.mp i.isLt]
      _ = mulMat w W *ᵥ v := by rw [← mulMat_mulVec, coeffVec_ofVec]
  rw [mul_comm (bSeries W w v), ← mulMat_mulVec, hb, Matrix.mulVec_mulVec, ← mulMat_mul,
    PowerSeries.inv_mul_cancel _ hW, Operators.mulMat_one, Matrix.one_mulVec]

/-- The weight of a proper padded board has nonzero constant coefficient after transport. -/
theorem castBoard_weight_nonzero {r m : ℕ} (PH : Profile (r + 1))
    (hspan : Prof.span PH = m) : constantCoeff (bW m (castBoard PH hspan)) ≠ 0 := by
  obtain ⟨_, _, _, hH, h0H, hlH, _, _⟩ := castBoardPair PH hspan
  obtain ⟨hK, h0K, _⟩ := board_antiT hH h0H hlH
  rw [bW, map_mul, map_mul, constantCoeff_jtSeries,
    constantCoeff_unitU _ _ (hH.row_eq_zero 0 h0H),
    constantCoeff_unitU _ _ (hK.row_eq_zero 0 h0K), mul_one, mul_one]
  exact one_ne_zero

/-- First-head outputs of the full compensated driver on the chart source and its mate.
The source reference heads have the positive rows of the corresponding initial caps. -/
def FullDriverAgrees {m w : ℕ} (LF LH : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField)
    (p : ℕ) (A B : Matrix (Fin (w + 1)) (Fin (w + 1)) LambdaField) : Prop :=
  ∃ AF BF : Matrix (Fin (w + 1)) (Fin (w + 1)) LambdaField,
    InitialCap (pB m LF 0 w) AF ∧ InitialCap (pB m (antiT LF) 0 w) BF ∧
    ∀ v : Fin (w + 1) → LambdaField, rhoRow w (bW m LH) ⬝ᵥ v = 0 →
      let u := bSeries (bW m LH) w v * (bW m LH)⁻¹
      Zmat (projOp m LF jtSeries) u p (w + 1) = mulMat w (ofVec w (AF *ᵥ v)) ∧
      Zmat (projOp m (antiT LF) jtSeries) u p (w + 1) = mulMat w (ofVec w (BF *ᵥ v)) ∧
      Zmat (projOp m LH jtSeries) u p (w + 1) = mulMat w (ofVec w (A *ᵥ v)) ∧
      Zmat (projOp m (antiT LH) jtSeries) u p (w + 1) = mulMat w (ofVec w (B *ᵥ v))

private theorem full_edge_block {m w s a : ℕ}
    {L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField} {C I : Finset (Fin (m + 1))}
    (hL : IsPaddedInverse (mulMat m jtSeries) L C I) (h0 : 0 ∉ C)
    (hlast : Fin.last m ∉ I) (hcut : EdgeCutSet3W L w s a) (hw : a + s + (w + 1) ≤ m + 1)
    {D : DerL} {u : LambdaField⟦X⟧} (hD : IsVariation D m jtSeries ((X : LambdaField⟦X⟧) ^ s * u))
    {B : Matrix (Fin (w + 1)) (Fin (w + 1)) LambdaField}
    (hZ : Zmat (projOp m L jtSeries) u s (w + 1) = mulMat w (act B u)) :
    RowEq (blk (matD D (projOp m L jtSeries)) (a + s) a (w + 1))
      (Cell.edgeGen (blk (projOp m L jtSeries) (a + s) (a + s) (w + 1))
        (blk (projOp m L jtSeries) a a (w + 1)) B u) := by
  rw [motion_of_board hL h0 hlast hD]
  have he := edge_block_row (edgeCutsPolyW u hcut) hw
  rw [tmat_eq_mulMat, hZ] at he
  exact he

/-- Equality of the paired outgoing expressions in positive rows, using the first output of
`P(z^s u)` on every board.  The four `Zmat` identifications concern the full input series. -/
theorem twoMark_edge_sum_full_driver {m w s a : ℕ}
    {LF LH : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
    {CF IF CH IH : Finset (Fin (m + 1))}
    (hF : IsPaddedInverse (mulMat m jtSeries) LF CF IF)
    (hH : IsPaddedInverse (mulMat m jtSeries) LH CH IH)
    (h0F : 0 ∉ CF) (h0H : 0 ∉ CH) (hlastF : Fin.last m ∉ IF) (hlastH : Fin.last m ∉ IH)
    (hχ : coeff m (valueV m LF jtSeries) = coeff m (valueV m LH jtSeries))
    (hs : 0 < s) (hw : a + s + (w + 1) ≤ m + 1)
    (cF : EdgeCutSet3W LF w s a) (cG : EdgeCutSet3W (antiT LF) w s a)
    (cH : EdgeCutSet3W LH w s a) (cK : EdgeCutSet3W (antiT LH) w s a)
    (u : LambdaField⟦X⟧) {AF BF AH BH : Matrix (Fin (w + 1)) (Fin (w + 1)) LambdaField}
    (hZF : Zmat (projOp m LF jtSeries) u s (w + 1) = mulMat w (act AF u))
    (hZG : Zmat (projOp m (antiT LF) jtSeries) u s (w + 1) = mulMat w (act BF u))
    (hZH : Zmat (projOp m LH jtSeries) u s (w + 1) = mulMat w (act AH u))
    (hZK : Zmat (projOp m (antiT LH) jtSeries) u s (w + 1) = mulMat w (act BH u)) :
    RowEq (Cell.edgeGen (pB m LH (a + s) w) (pB m LH a w) AH u +
      Cell.edgeGen (pB m (antiT LH) (a + s) w) (pB m (antiT LH) a w) BH u)
      (Cell.edgeGen (pB m LF (a + s) w) (pB m LF a w) AF u +
        Cell.edgeGen (pB m (antiT LF) (a + s) w) (pB m (antiT LF) a w) BF u) := by
  have hJT0 : constantCoeff (jtSeries : LambdaField⟦X⟧) ≠ 0 := by
    rw [constantCoeff_jtSeries]; exact one_ne_zero
  have hsum := common_P_sum hF hH h0F h0H hlastF hlastH hJT0 hχ
    (exists_letter_derivation m) (exists_variation m)
  obtain ⟨D, hD⟩ := exists_variation_series m ((X : LambdaField⟦X⟧) ^ s * u) (by
    rw [map_mul, map_pow, constantCoeff_X, zero_pow hs.ne', zero_mul])
  obtain ⟨hF', h0F', hlastF'⟩ := board_antiT hF h0F hlastF
  obtain ⟨hH', h0H', hlastH'⟩ := board_antiT hH h0H hlastH
  have eF := full_edge_block hF h0F hlastF cF hw hD hZF
  have eG := full_edge_block hF' h0F' hlastF' cG hw hD hZG
  have eH := full_edge_block hH h0H hlastH cH hw hD hZH
  have eK := full_edge_block hH' h0H' hlastH' cK hw hD hZK
  have heq :
      blk (matD D (projOp m LH jtSeries)) (a + s) a (w + 1) +
        blk (matD D (projOp m (antiT LH) jtSeries)) (a + s) a (w + 1) =
      blk (matD D (projOp m LF jtSeries)) (a + s) a (w + 1) +
        blk (matD D (projOp m (antiT LF) jtSeries)) (a + s) a (w + 1) := by
    rw [← blk_add, ← blk_add, ← matD_add, ← matD_add, hsum]
  refine ((eH.add'' eK).symm').trans' ?_
  rw [heq]
  exact eF.add'' eG

/-- The outgoing expression with the full driver, compared to the two mate reference heads.
The source driver heads need only the positive rows of the initial caps. -/
theorem twoMark_edge_rowEq_of_full_driver {r p w M l : ℕ} {PF PH : Profile (r + 1)}
    {χ : Chart} (hχ : χ.IsProperLegal) (hper : χ.period = p) (hch : χ.IsChartOf PF.cells)
    (hS : PF.schur = PH.schur) (hspan : Prof.span PH = Prof.span PF)
    (hmM : Prof.span PF = M * p + w) (hp : 0 < p)
    (hwid : χ.ω.width = w) (hspD : span χ.D = M) (hl1 : 1 ≤ l) (hl2 : l + 1 < M)
    (hcut0 : IsCut (Prof.properPaddedInverse PF) (w + 1) ∧
      IsCut (antiT (Prof.properPaddedInverse PF)) (w + 1) ∧
      IsCut (castBoard PH hspan) (w + 1) ∧ IsCut (antiT (castBoard PH hspan)) (w + 1))
    (cF : EdgeCutSet3W (Prof.properPaddedInverse PF) w (1 * p) (l * p))
    (cG : EdgeCutSet3W (antiT (Prof.properPaddedInverse PF)) w (1 * p) (l * p))
    (cH : EdgeCutSet3W (castBoard PH hspan) w (1 * p) (l * p))
    (cK : EdgeCutSet3W (antiT (castBoard PH hspan)) w (1 * p) (l * p))
    {AH BH : Matrix (Fin (w + 1)) (Fin (w + 1)) LambdaField}
    (hAH : InitialCap (pB (Prof.span PF) (castBoard PH hspan) 0 w) AH)
    (hBH : InitialCap (pB (Prof.span PF) (antiT (castBoard PH hspan)) 0 w) BH)
    (hdriver : FullDriverAgrees (Prof.properPaddedInverse PF) (castBoard PH hspan) p AH BH)
    (hW : constantCoeff (bW (Prof.span PF) (castBoard PH hspan)) ≠ 0)
    (lamP lamM muP muM : LambdaField) (W u : LambdaField⟦X⟧)
    (hu : rhoRow w (bW (Prof.span PF) (castBoard PH hspan)) ⬝ᵥ coeffVec w u = 0) :
    RowEq
      (Cell.edgeGen (pB (Prof.span PF) (castBoard PH hspan) ((l + 1) * p) w)
        (pB (Prof.span PF) (castBoard PH hspan) (l * p) w) AH u +
       Cell.edgeGen (pB (Prof.span PF) (antiT (castBoard PH hspan)) ((l + 1) * p) w)
        (pB (Prof.span PF) (antiT (castBoard PH hspan)) (l * p) w) BH u)
      (Cell.edgeGen (AH + muP • E0 w W) (AH + lamP • E0 w W) AH u +
        Cell.edgeGen (BH + muM • E0 w W) (BH + lamM • E0 w W) BH u) := by
  set m := Prof.span PF
  set LF := Prof.properPaddedInverse PF
  set LH := castBoard PH hspan
  let F := properBoardPair PF
  obtain ⟨CH, IH, -, hH, h0H, hlastH, -, -⟩ := castBoardPair PH hspan
  have hval : coeff m (valueV m LF jtSeries) = coeff m (valueV m LH jtSeries) :=
    chi_of_profiles PF PH hS hspan
  have he : l * p + p = (l + 1) * p := by rw [Nat.add_mul, one_mul]
  have hbound := Nat.mul_le_mul_right p (show l + 1 ≤ M by omega)
  have hw : l * p + p + (w + 1) ≤ m + 1 := by omega
  obtain ⟨AF, BF, hAF, hBF, hD⟩ := hdriver
  let uFull := bSeries (bW m LH) w (coeffVec w u) * (bW m LH)⁻¹
  have hcoeff : coeffVec w uFull = coeffVec w u := coeffVec_compensated_driver hW _
  have hprefix (n : ℕ) (hn : n ≤ w) : coeff n uFull = coeff n u :=
    congrFun hcoeff ⟨n, by omega⟩
  obtain ⟨hZF, hZG, hZH, hZK⟩ := hD (coeffVec w u) hu
  have hpair := twoMark_edge_sum_full_driver F.hL hH F.h0 h0H F.hlast hlastH hval hp hw
    (by simpa only [one_mul] using cF) (by simpa only [one_mul] using cG)
    (by simpa only [one_mul] using cH) (by simpa only [one_mul] using cK) uFull
    (by simpa only [act, hcoeff] using hZF) (by simpa only [act, hcoeff] using hZG)
    (by simpa only [act, hcoeff] using hZH) (by simpa only [act, hcoeff] using hZK)
  rw [he] at hpair
  simp only [Cell.edgeGen_congr _ _ _ hprefix] at hpair
  have hdev (j : ℕ) (hj1 : 1 ≤ j) (hjM : j < M) :
      Cell.headDev LF p w j = 0 ∧ Cell.headDev (antiT LF) p w j = 0 := by
    have h := Grid.source_headDev_zero hχ hper hch hj1 (by rwa [hspD])
    rwa [hwid] at h
  have hsrcP (j : ℕ) (hj1 : 1 ≤ j) (hjM : j < M) :
      InitialCap (pB m LF 0 w) (pB m LF (j * p) w) := by
    obtain ⟨v, hv⟩ := firstRow_of_headDev LF p w j (hdev j hj1 hjM).1
    exact initialCap_of_firstRow_diff hv
  have hsrcM (j : ℕ) (hj1 : 1 ≤ j) (hjM : j < M) :
      InitialCap (pB m (antiT LF) 0 w) (pB m (antiT LF) (j * p) w) := by
    obtain ⟨v, hv⟩ := firstRow_of_headDev (antiT LF) p w j (hdev j hj1 hjM).2
    exact initialCap_of_firstRow_diff hv
  have hFP := edgeGen_initialCap_congr (hsrcP (l + 1) (by omega) hl2)
    (hsrcP l hl1 (by omega)) hAF u
  have hFM := edgeGen_initialCap_congr (hsrcM (l + 1) (by omega) hl2)
    (hsrcM l hl1 (by omega)) hBF u
  have hinit := twoMark_initial_triple_sum_rowEq F.hL hH F.h0 h0H F.hlast hlastH hval
    (by omega) hcut0.1 hcut0.2.1 hcut0.2.2.1 hcut0.2.2.2 u
  have hshift {I A : Matrix (Fin (w + 1)) (Fin (w + 1)) LambdaField}
      (hA : InitialCap I A) (c : LambdaField) : InitialCap I (A + c • E0 w W) := by
    intro i j hi
    have hzero : (c • E0 w W) i j = 0 := by
      simp [E0, Matrix.vecMulVec_apply, e0, hi]
    simp [hA i j hi, hzero]
  have hHP := edgeGen_initialCap_congr (hshift hAH muP) (hshift hAH lamP) hAH u
  have hHM := edgeGen_initialCap_congr (hshift hBH muM) (hshift hBH lamM) hBH u
  exact hpair.trans' ((hFP.add'' hFM).trans' (hinit.symm'.trans' (hHP.add'' hHM).symm'))

end SkewRestorationClock.Compensation
