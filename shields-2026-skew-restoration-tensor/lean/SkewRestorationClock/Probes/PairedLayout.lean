/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Probes/PairedLayout.lean (private return on a chart source (privateReturnFinal_chart_source), N3 adapter)
import SkewRestorationClock.Probes.PairedChain
import SkewRestorationClock.Probes.PrivateReturnFinal4
import SkewRestorationClock.Probes.MotionStrip

/-!
# `lem:private-return`: the upper triangles from the single chain, with a layout of the cuts only

Formalizes `shields-2026-skew-restoration-clock.tex`, «Calibration on the pitch grid»
(`lem:private-return`, proof): "The paired principal sums agree and are stationary by the source strip.
For fixed `v` the multiplier `Z` in each read is the same on every edge.  The two global end blocks
`A_0, A_{M-1}` on the mate agree separately in each read by `lem:windows` ...  Thus the
greatest-displacement trace argument of `lem:stationary` telescopes over the single chain
`I_0, …, I_{M-1}`, with zero source value."

`ReadingLayoutP` collects, for one reading of the mate, only what the compensated edge test needs at
every window: the rows of the private windows past their band, the rows above `p`, the unit `N`, the
compensated columns of the window before its start, and idempotence.  It has no cut field, no covered
pack and no boundary identity between a large interval and the next window (`ReadingLayout.hbdry`):
the edge identity is the paired one (`pairedEdge_of_comp`), whose locality is that of the common paired
derivative, equal to the source's.

`blockChange_paired` concludes the upper triangles of the changes of the principal blocks of both
mate readings between consecutive private windows.  `ReadingLayout.toP` shows that a `ReadingLayout`
gives a `ReadingLayoutP`.

Sorry-free.
-/

namespace SkewRestorationClock.Probes

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Ribbon
  SkewRestorationClock.Words SkewRestorationClock.Domino SkewRestorationClock.Grid PowerSeries
  Matrix

/-- **The layout data of one reading of the mate for the paired comparison.** -/
structure ReadingLayoutP {K : Type*} [Field K] {m : ℕ} (P : Matrix (Fin (m + 1)) (Fin (m + 1)) K)
    (n : K⟦X⟧) (p w Mw : ℕ) : Prop where
  hrows : ∀ j, j + 1 ≤ Mw → RowsOK P p w j
  hrowsp : ∀ d q, d < p → p ≤ q → ext P d q = 0
  hn : constantCoeff n ≠ 0
  hcols : ∀ j, j + 1 ≤ Mw → ColsOK P n p w j
  hPP : P * P = P

/-- A `ReadingLayout` gives a `ReadingLayoutP`. -/
theorem ReadingLayout.toP {K : Type*} [Field K] {m : ℕ} {P : Matrix (Fin (m + 1)) (Fin (m + 1)) K}
    {n : K⟦X⟧} {p w Mw : ℕ} {large : ℕ → ℕ → Prop} (L : ReadingLayout P n p w Mw large) :
    ReadingLayoutP P n p w Mw :=
  ⟨L.hrows, L.hrowsp, L.hn, fun j hj k l hl1 hl2 hk =>
    colsOK_of_layout large (L.hcut j hj) L.hpack k l hl1 hl2 hk, L.hPP⟩

section Boards

variable {m : ℕ} {LF LH : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
  {CF IF CH IH : Finset (Fin (m + 1))}

/-- **The sum of the two mate motions is the sum of the two source motions** (the common paired
derivative). -/
theorem sum_motion_common
    (hF : IsPaddedInverse (mulMat m jtSeries) LF CF IF)
    (hH : IsPaddedInverse (mulMat m jtSeries) LH CH IH)
    (h0F : 0 ∉ CF) (h0H : 0 ∉ CH) (hlastF : Fin.last m ∉ IF) (hlastH : Fin.last m ∉ IH)
    (hχ : coeff m (valueV m LF jtSeries) = coeff m (valueV m LH jtSeries))
    {u : LambdaField⟦X⟧} {s : ℕ} {D : DerOn LambdaField}
    (hD : IsVariation D m jtSeries ((X : LambdaField⟦X⟧) ^ s * u)) :
    motionExpr (projOp m LH jtSeries) u s + motionExpr (projOp m (antiT LH) jtSeries) u s =
      motionExpr (projOp m LF jtSeries) u s + motionExpr (projOp m (antiT LF) jtSeries) u s := by
  obtain ⟨hF', h0F', hlF'⟩ := board_antiT hF h0F hlastF
  obtain ⟨hH', h0H', hlH'⟩ := board_antiT hH h0H hlastH
  have hH0 : constantCoeff jtSeries ≠ 0 := by rw [constantCoeff_jtSeries]; exact one_ne_zero
  have hsum := common_P_sum hF hH h0F h0H hlastF hlastH hH0 hχ (exists_letter_derivation m)
    (exists_variation m)
  have m1 : matD D (projOp m LH jtSeries) = motionExpr (projOp m LH jtSeries) u s :=
    motion_of_board hH h0H hlastH hD
  have m2 : matD D (projOp m (antiT LH) jtSeries) =
      motionExpr (projOp m (antiT LH) jtSeries) u s := motion_of_board hH' h0H' hlH' hD
  have m3 : matD D (projOp m LF jtSeries) = motionExpr (projOp m LF jtSeries) u s :=
    motion_of_board hF h0F hlastF hD
  have m4 : matD D (projOp m (antiT LF) jtSeries) =
      motionExpr (projOp m (antiT LF) jtSeries) u s := motion_of_board hF' h0F' hlF' hD
  rw [← m1, ← m2, ← m3, ← m4, ← matD_add, ← matD_add, hsum]

/-- **The paired edge identity at one window of the mate**, from the compensated cuts of the two
readings and the locality of the two source motions. -/
theorem pairedEdge_boards
    (hF : IsPaddedInverse (mulMat m jtSeries) LF CF IF)
    (hH : IsPaddedInverse (mulMat m jtSeries) LH CH IH)
    (h0F : 0 ∉ CF) (h0H : 0 ∉ CH) (hlastF : Fin.last m ∉ IF) (hlastH : Fin.last m ∉ IH)
    (hχ : coeff m (valueV m LF jtSeries) = coeff m (valueV m LH jtSeries))
    {u n : LambdaField⟦X⟧} {s ℓ a : ℕ} {D : DerOn LambdaField}
    (hD : IsVariation D m jtSeries ((X : LambdaField⟦X⟧) ^ s * u))
    (cP : CompCuts (projOp m LH jtSeries) n s ℓ a)
    (cQ : CompCuts (projOp m (antiT LH) jtSeries) n s ℓ a) (hn : constantCoeff n ≠ 0)
    (hsP : ∀ k, k < s → coeff k (drive (projOp m LH jtSeries) u s) = 0)
    (hsQ : ∀ k, k < s → coeff k (drive (projOp m (antiT LH) jtSeries) u s) = 0)
    (hw : a + s + ℓ ≤ m + 1)
    (lF : ∀ i k, i < ℓ → a + ℓ ≤ k → ext (motionExpr (projOp m LF jtSeries) u s) (a + s + i) k = 0)
    (lF' : ∀ i k, i < ℓ → a + ℓ ≤ k →
      ext (motionExpr (projOp m (antiT LF) jtSeries) u s) (a + s + i) k = 0) :
    blk (motionExpr (projOp m LH jtSeries) u s) (a + s) a ℓ +
        blk (motionExpr (projOp m (antiT LH) jtSeries) u s) (a + s) a ℓ =
      edgeRHS (projOp m LH jtSeries) u s ℓ a + edgeRHS (projOp m (antiT LH) jtSeries) u s ℓ a := by
  refine pairedEdge_of_comp cP cQ hn hsP hsQ hw fun i k hi hk => ?_
  rw [sum_motion_common hF hH h0F h0H hlastF hlastH hχ hD, ext_add, lF i k hi hk, lF' i k hi hk,
    add_zero]

end Boards

section Chain

variable {m : ℕ} {LF LH : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
  {CF IF CH IH : Finset (Fin (m + 1))}

/-- **The upper triangles of the changes of the principal blocks of the mate, from the single chain.**
The source supplies the strip restrictions and the stationary blocks; the mate supplies the
`ReadingLayoutP` of its two readings (with the same compensation `nH`) and the equal end blocks. -/
theorem blockChange_paired
    (hF : IsPaddedInverse (mulMat m jtSeries) LF CF IF)
    (hH : IsPaddedInverse (mulMat m jtSeries) LH CH IH)
    (h0F : 0 ∉ CF) (h0H : 0 ∉ CH) (hlastF : Fin.last m ∉ IF) (hlastH : Fin.last m ∉ IH)
    (hχ : coeff m (valueV m LF jtSeries) = coeff m (valueV m LH jtSeries))
    {p w Mw : ℕ} (hw : w + 2 ≤ p) (hMw : 2 ≤ Mw) (hm : m = Mw * p + w)
    {nFp nFm nH : LambdaField⟦X⟧}
    (SFp : StripHyp (projOp m LF jtSeries) nFp p w Mw)
    (SFm : StripHyp (projOp m (antiT LF) jtSeries) nFm p w Mw)
    (Lp : ReadingLayoutP (projOp m LH jtSeries) nH p w Mw)
    (Lm : ReadingLayoutP (projOp m (antiT LH) jtSeries) nH p w Mw)
    (stp : ∀ i ≤ Mw - 1, blk (projOp m LF jtSeries) ((w + 1) + i * p) ((w + 1) + i * p)
      (p - w - 2 + 1) = blk (projOp m LF jtSeries) (w + 1) (w + 1) (p - w - 2 + 1))
    (stm : ∀ i ≤ Mw - 1, blk (projOp m (antiT LF) jtSeries) ((w + 1) + i * p) ((w + 1) + i * p)
      (p - w - 2 + 1) = blk (projOp m (antiT LF) jtSeries) (w + 1) (w + 1) (p - w - 2 + 1))
    (hΔ : ∀ v, v < p - w - 2 + 1 →
      Matrix.trace (shiftMat (p - w - 2 + 1) v *
          blk (projOp m LH jtSeries) ((w + 1) + (Mw - 1) * p) ((w + 1) + (Mw - 1) * p)
            (p - w - 2 + 1)) =
        Matrix.trace (shiftMat (p - w - 2 + 1) v *
          blk (projOp m LH jtSeries) ((w + 1) + 0 * p) ((w + 1) + 0 * p) (p - w - 2 + 1))) :
    (∀ i < Mw - 1, ∀ x y : Fin (p - w - 2 + 1), x ≤ y →
      (blk (projOp m LH jtSeries) ((w + 1) + (i + 1) * p) ((w + 1) + (i + 1) * p)
          (p - w - 2 + 1) -
        blk (projOp m LH jtSeries) ((w + 1) + i * p) ((w + 1) + i * p) (p - w - 2 + 1)) x y
        = 0) ∧
    (∀ i < Mw - 1, ∀ x y : Fin (p - w - 2 + 1), x ≤ y →
      (blk (projOp m (antiT LH) jtSeries) ((w + 1) + (i + 1) * p) ((w + 1) + (i + 1) * p)
          (p - w - 2 + 1) -
        blk (projOp m (antiT LH) jtSeries) ((w + 1) + i * p) ((w + 1) + i * p)
          (p - w - 2 + 1)) x y = 0) := by
  have hp : 0 < p := by omega
  have hw1 : w + 1 ≤ p := by omega
  have e1 : p - (w + 1) = p - w - 2 + 1 := by omega
  have hMp : 2 * p ≤ Mw * p := Nat.mul_le_mul_right p hMw
  have rb : ∀ {L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField} {C I : Finset (Fin (m + 1))}
      {n : LambdaField⟦X⟧}, IsPaddedInverse (mulMat m jtSeries) L C I → 0 ∉ C →
      Fin.last m ∉ I → StripHyp (projOp m L jtSeries) n p w Mw → ∀ v, 1 ≤ v → v < p - w - 2 + 1 →
        ∀ i < Mw - 1,
          ReadingBlocks (projOp m L jtSeries) ((X : LambdaField⟦X⟧) ^ v) p (p - w - 2 + 1)
            ((w + 1) + i * p) := by
    intro L C I n hL h0 hl S v hv hvl i hi
    have := readingBlocks_of_board hL h0 hl n (v := v) (M := Mw) (i := i) hp hw1 hm (by omega)
      S.rows S.per S.colsPriv S.row0 S.unit hv (by omega)
    rwa [e1, show i * p + (w + 1) = (w + 1) + i * p by ring] at this
  have rb0 : ∀ {P : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField} {n : LambdaField⟦X⟧},
      StripHyp P n p w Mw → ∀ i < Mw - 1,
        ReadingBlocks0 P p (p - w - 2 + 1) ((w + 1) + i * p) := by
    intro P n S i hi
    have := readingBlocks0_of_strip P n (M := Mw) (i := i) hp hw1 hm (by omega) S.idem
      S.rows S.per S.colsPriv S.row0 S.unit
    rwa [e1, show i * p + (w + 1) = (w + 1) + i * p by ring] at this
  have hpm : p ≤ m := by omega
  obtain ⟨hF', h0F', hlF'⟩ := board_antiT hF h0F hlastF
  obtain ⟨hH', h0H', hlH'⟩ := board_antiT hH h0H hlastH
  -- the self blocks of a mate reading
  have selfP : ∀ {L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField} {C I : Finset (Fin (m + 1))}
      {n : LambdaField⟦X⟧}, IsPaddedInverse (mulMat m jtSeries) L C I → 0 ∉ C →
      Fin.last m ∉ I → ReadingLayoutP (projOp m L jtSeries) n p w Mw → ∀ v, 1 ≤ v →
      v < p - w - 2 + 1 → ∀ i < Mw - 1,
        EdgeBlockEq (projOp m L jtSeries) ((X : LambdaField⟦X⟧) ^ v) 0 (p - w - 2 + 1)
          ((w + 1) + i * p) ∧
        EdgeBlockEq (projOp m L jtSeries) ((X : LambdaField⟦X⟧) ^ v) 0 (p - w - 2 + 1)
          ((w + 1) + i * p + p) := by
    intro L C I n hL h0 hl Lr v hv1 hvl i hi
    obtain ⟨D, hD⟩ := exists_variation m v hv1 (by omega)
    have hD' : IsVariation D m jtSeries ((X : LambdaField⟦X⟧) ^ 0 * (X : LambdaField⟦X⟧) ^ v) := by
      simpa using hD
    have hmot : matD D (projOp m L jtSeries) =
        motionExpr (projOp m L jtSeries) ((X : LambdaField⟦X⟧) ^ v) 0 :=
      motion_of_board hL h0 hl hD'
    have hj : ∀ j, j + 1 ≤ Mw →
        EdgeBlockEq (projOp m L jtSeries) ((X : LambdaField⟦X⟧) ^ v) 0 (p - (w + 1))
          (j * p + (w + 1)) := by
      intro j hj
      have hjM : (j + 1) * p ≤ Mw * p := Nat.mul_le_mul_right p hj
      have e : (j + 1) * p = j * p + p := by ring
      exact edge_self_of_win (projOp m L jtSeries) n _ D hmot (Lr.hrows j hj) (Lr.hcols j hj) Lr.hn
        (by omega)
    constructor
    · have := hj i (by omega)
      rwa [e1, show i * p + (w + 1) = (w + 1) + i * p by ring] at this
    · have := hj (i + 1) (by omega)
      rwa [e1, show (i + 1) * p + (w + 1) = (w + 1) + i * p + p by ring] at this
  have idemP : ∀ {n : LambdaField⟦X⟧} {P : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField},
      ReadingLayoutP P n p w Mw → ∀ i < Mw - 1,
        (blk P ((w + 1) + i * p) ((w + 1) + i * p) (p - w - 2 + 1) *
            blk P ((w + 1) + i * p) ((w + 1) + i * p) (p - w - 2 + 1) =
          blk P ((w + 1) + i * p) ((w + 1) + i * p) (p - w - 2 + 1)) ∧
        (blk P ((w + 1) + i * p + p) ((w + 1) + i * p + p) (p - w - 2 + 1) *
            blk P ((w + 1) + i * p + p) ((w + 1) + i * p + p) (p - w - 2 + 1) =
          blk P ((w + 1) + i * p + p) ((w + 1) + i * p + p) (p - w - 2 + 1)) := by
    intro n P Lr i hi
    have idem : ∀ j, j + 1 ≤ Mw →
        blk P (j * p + (w + 1)) (j * p + (w + 1)) (p - (w + 1)) *
          blk P (j * p + (w + 1)) (j * p + (w + 1)) (p - (w + 1)) =
          blk P (j * p + (w + 1)) (j * p + (w + 1)) (p - (w + 1)) := by
      intro j hj
      have hjM : (j + 1) * p ≤ Mw * p := Nat.mul_le_mul_right p hj
      have e : (j + 1) * p = j * p + p := by ring
      exact blk_idem_comp P n Lr.hn Lr.hPP _ _ (by omega)
        (fun i' k hi' hk => Lr.hrows j hj i' k hi' (by omega))
        (fun k l' hl1 hl2 hk => Lr.hcols j hj k l' hl1 hl2 hk)
    constructor
    · have := idem i (by omega)
      rwa [e1, show i * p + (w + 1) = (w + 1) + i * p by ring] at this
    · have := idem (i + 1) (by omega)
      rwa [e1, show (i + 1) * p + (w + 1) = (w + 1) + i * p + p by ring] at this
  -- the paired edge identity
  have compCuts : ∀ {P : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField} {n : LambdaField⟦X⟧},
      ReadingLayoutP P n p w Mw → ∀ i < Mw - 1,
        CompCuts P n p (p - (w + 1)) (i * p + (w + 1)) := by
    intro P n Lr i hi
    have e : (i + 1) * p = i * p + p := by ring
    have e2 : (i + 1 + 1) * p = i * p + p + p := by ring
    refine ⟨fun i' k hi' hk => Lr.hrows i (by omega) i' k hi' (by omega),
      fun i' k hi' hk => ?_, fun k l' hl1 hl2 hk => Lr.hcols i (by omega) k l' hl1 hl2 hk⟩
    have := Lr.hrows (i + 1) (by omega) i' k hi' (by omega)
    rwa [show (i + 1) * p + (w + 1) + i' = i * p + (w + 1) + p + i' by ring] at this
  have pairedAt : ∀ (v : ℕ), v < p - w - 2 + 1 → ∀ i < Mw - 1,
      blk (motionExpr (projOp m LH jtSeries) ((X : LambdaField⟦X⟧) ^ v) p) ((w + 1) + i * p + p)
          ((w + 1) + i * p) (p - w - 2 + 1) +
        blk (motionExpr (projOp m (antiT LH) jtSeries) ((X : LambdaField⟦X⟧) ^ v) p)
          ((w + 1) + i * p + p) ((w + 1) + i * p) (p - w - 2 + 1) =
      edgeRHS (projOp m LH jtSeries) ((X : LambdaField⟦X⟧) ^ v) p (p - w - 2 + 1)
          ((w + 1) + i * p) +
        edgeRHS (projOp m (antiT LH) jtSeries) ((X : LambdaField⟦X⟧) ^ v) p (p - w - 2 + 1)
          ((w + 1) + i * p) := by
    intro v hvl i hi
    obtain ⟨D, hD⟩ := exists_variation m (p + v) (by omega) (by omega)
    have hD' : IsVariation D m jtSeries ((X : LambdaField⟦X⟧) ^ p * (X : LambdaField⟦X⟧) ^ v) := by
      rwa [← pow_add]
    have hMi : (i + 2) * p ≤ Mw * p := Nat.mul_le_mul_right p (by omega)
    have e2 : (i + 2) * p = i * p + p + p := by ring
    have key := pairedEdge_boards hF hH h0F h0H hlastF hlastH hχ (u := (X : LambdaField⟦X⟧) ^ v)
      (n := nH) (s := p) (ℓ := p - (w + 1)) (a := i * p + (w + 1)) hD'
      (compCuts Lp i hi) (compCuts Lm i hi) Lp.hn
      (drive_start_of_rows _ _ Lp.hrowsp) (drive_start_of_rows _ _ Lm.hrowsp) (by omega)
      (fun i' k hi' hk => motionRowsLocal_of_strip (projOp m LF jtSeries) _ hp hw1 SFp.rows SFp.per
        (by omega) (by omega) SFp.row0 i' k hi' hk)
      (fun i' k hi' hk => motionRowsLocal_of_strip (projOp m (antiT LF) jtSeries) _ hp hw1
        SFm.rows SFm.per (by omega) (by omega) SFm.row0 i' k hi' hk)
    rwa [e1, show i * p + (w + 1) = (w + 1) + i * p by ring] at key
  have pairedAt0 : ∀ i < Mw - 1,
      blk (motionExpr (projOp m LH jtSeries) 1 p) ((w + 1) + i * p + p) ((w + 1) + i * p)
          (p - w - 2 + 1) +
        blk (motionExpr (projOp m (antiT LH) jtSeries) 1 p) ((w + 1) + i * p + p)
          ((w + 1) + i * p) (p - w - 2 + 1) =
      edgeRHS (projOp m LH jtSeries) 1 p (p - w - 2 + 1) ((w + 1) + i * p) +
        edgeRHS (projOp m (antiT LH) jtSeries) 1 p (p - w - 2 + 1) ((w + 1) + i * p) := by
    intro i hi
    simpa using pairedAt 0 (by omega) i hi
  have hs0 : 1 ≤ p := hp
  exact mate_blocks_upper_stationary_P hF hH h0F h0H hlastF hlastH hχ (s := p)
    (ℓ := p - w - 2 + 1) (a := w + 1) (M := Mw - 1) hp (by omega)
    (fun v hv hvl i hi => rb hF h0F hlastF SFp v hv hvl i hi)
    (fun v hv hvl i hi => rb hF' h0F' hlF' SFm v hv hvl i hi)
    (fun v hv hvl i hi => selfP hH h0H hlastH Lp v hv hvl i hi)
    (fun v hv hvl i hi => selfP hH' h0H' hlH' Lm v hv hvl i hi)
    (fun v hv hvl i hi => pairedAt v hvl i hi)
    (fun i hi => rb0 SFp i hi) (fun i hi => rb0 SFm i hi)
    (fun i hi => idemP Lp i hi) (fun i hi => idemP Lm i hi) pairedAt0 stp stm hΔ

end Chain

end SkewRestorationClock.Probes
