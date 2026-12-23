/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Cell/FreeStopChartSig.lean (full module, restored from the slim version for the cell admission closure)
import SkewRestorationClock.Cell.FreeStopSignature
import SkewRestorationClock.Operators.Tied2SigS
import SkewRestorationClock.Operators.Tied2Hsep
import SkewRestorationClock.Operators.Tied2UniqueChart

/-!
# Distinct first-row entries of a source pair from the largest signature

Formalizes `shields-2026-skew-restoration-clock.tex`, «Heads» (nonspanning heads): "the difference of
the first rows ends at `d`: there is either a single reciprocal monic there or the difference of two
distinct reciprocal monics."

`row0_ne_zero_iff_readSig`: with no initial signature of span above `d`, the entry `(0, d)` of the window
block of a head is nonzero exactly when the read has an initial signature of span `d`.
`source_row0_ne_of_largestOnce`: a largest signature of span `d` occurring just once in the pair
(`LargestOnce`) gives distinct entries `(0, d)` of the two window blocks, the hypothesis `hne` of
`firstRowSigAt_of_data` and `firstRowSigAt_mirror_of_data` for the source heads.

`uniqueEndDiag_of_startInd`: the `d`-diagonal of `lem:unique-end` from the equality, at every color of
span `d`, of the start indicators of the head at `t' p` and of the initial head
(`startInd_eq_of_loss_hoth`: the loss path of the selected color, and the colors of span `d` other than
the selected one).  `firstRowSingle_of_source_ne` assembles `FirstRowSingle` from these and the
signature facts at the two windows.

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing PowerSeries Matrix SkewRestorationClock.Operators SkewRestorationClock.Ribbon

/-- The entry `(0, d)` of the window block is the corner of the block of size `d + 1`. -/
theorem blk_row0_eq_corner {m : ℕ} (L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField)
    (a w d : ℕ) (hdw : d < w + 1) :
    Operators.blk L a a (w + 1) 0 ⟨d, hdw⟩ = Operators.blk L a a (d + 1) 0 (Fin.last d) := by
  simp [Operators.blk]

/-- **The entry at `d` of the first row is nonzero exactly at an initial signature of span `d`**
when no initial signature has larger span. -/
theorem row0_ne_zero_iff_readSig {m : ℕ} {C I : Finset (Fin (m + 1))} {e : C ≃ I}
    (he : ∀ c d : C, ((c : Fin (m + 1)) : ℕ) < (d : Fin (m + 1)) →
      ((e c : Fin (m + 1)) : ℕ) < ((e d : Fin (m + 1)) : ℕ))
    (hweak : ∀ c : C, ((c : Fin (m + 1)) : ℕ) ≤ ((e c : Fin (m + 1)) : ℕ))
    {L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
    (hL : IsPaddedInverse (mulMat m jtSeries) L C I) {a w : ℕ} (hca : IsCut L a)
    (hcaw : IsCut L (a + (w + 1))) {d : ℕ} (hd : 0 < d) (hdw : d < w + 1)
    (hno : ∀ d', d < d' → d' ≤ w → ¬ ReadSig L a d') :
    Operators.blk L a a (w + 1) 0 ⟨d, hdw⟩ ≠ 0 ↔ ReadSig L a d := by
  constructor
  · intro hne
    by_contra hR
    refine hne (row0_vanish_above_of_maximal he hweak hL hca hcaw (b := d - 1) ?_ ⟨d, hdw⟩
      (by simp; omega))
    intro d' hd' hdw' hr
    rcases lt_or_eq_of_le (show d ≤ d' by omega) with h | h
    · exact hno d' h hdw' hr
    · exact hR (h ▸ hr)
  · intro hR
    rw [blk_row0_eq_corner L a w d hdw]
    exact hR.2

/-- **A largest signature that occurs once gives distinct first-row entries at `d`.** -/
theorem source_row0_ne_of_largestOnce {m : ℕ} {C I C' I' : Finset (Fin (m + 1))}
    {e : C ≃ I} {e' : C' ≃ I'}
    (he : ∀ c d : C, ((c : Fin (m + 1)) : ℕ) < (d : Fin (m + 1)) →
      ((e c : Fin (m + 1)) : ℕ) < ((e d : Fin (m + 1)) : ℕ))
    (hweak : ∀ c : C, ((c : Fin (m + 1)) : ℕ) ≤ ((e c : Fin (m + 1)) : ℕ))
    (he' : ∀ c d : C', ((c : Fin (m + 1)) : ℕ) < (d : Fin (m + 1)) →
      ((e' c : Fin (m + 1)) : ℕ) < ((e' d : Fin (m + 1)) : ℕ))
    (hweak' : ∀ c : C', ((c : Fin (m + 1)) : ℕ) ≤ ((e' c : Fin (m + 1)) : ℕ))
    {L L' : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
    (hL : IsPaddedInverse (mulMat m jtSeries) L C I)
    (hL' : IsPaddedInverse (mulMat m jtSeries) L' C' I') {a w : ℕ}
    (hca : IsCut L a) (hcaw : IsCut L (a + (w + 1)))
    (hca' : IsCut L' a) (hcaw' : IsCut L' (a + (w + 1)))
    {d : ℕ} (hd : 0 < d) (hdw : d < w + 1)
    (hR : ReadSig L a d ∨ ReadSig L' a d)
    (hno : ∀ d', d < d' → d' ≤ w → ¬ ReadSig L a d' ∧ ¬ ReadSig L' a d')
    (honce : ¬ (ReadSig L a d ∧ ReadSig L' a d ∧
      Operators.blk L a a (d + 1) 0 (Fin.last d) = Operators.blk L' a a (d + 1) 0 (Fin.last d))) :
    Operators.blk L a a (w + 1) 0 ⟨d, hdw⟩ ≠ Operators.blk L' a a (w + 1) 0 ⟨d, hdw⟩ := by
  intro heq
  have i1 := row0_ne_zero_iff_readSig he hweak hL hca hcaw hd hdw (fun d' h1 h2 => (hno d' h1 h2).1)
  have i2 := row0_ne_zero_iff_readSig he' hweak' hL' hca' hcaw' hd hdw
    (fun d' h1 h2 => (hno d' h1 h2).2)
  rw [heq] at i1
  have hboth : ReadSig L a d ∧ ReadSig L' a d := by
    rcases hR with h | h
    · exact ⟨h, i2.mp (i1.mpr h)⟩
    · exact ⟨i1.mp (i2.mpr h), h⟩
  apply honce
  refine ⟨hboth.1, hboth.2, ?_⟩
  rw [← blk_row0_eq_corner L a w d hdw, ← blk_row0_eq_corner L' a w d hdw, heq]

variable {m w s s' : ℕ}

/-- **The start indicators of the colors of span `d` at the first head and the initial head**: the
loss path of the selected color `s₀` (equal indicators at every position along the internal
windows, except the terminal copy) for the associates of `s₀`; the other colors of span `d` are
the hypothesis `hoth`. -/
theorem startInd_eq_of_loss_hoth {m' : ℕ} {C I : Finset (Fin (m' + 1))} (e : C ≃ I)
    {p M w' c t' d : ℕ} {s₀ : Lambda} (ht' : t' < M)
    (hloss : ∀ i < M, ∀ l ∈ Finset.range (w' + 1), ¬ (i = M - 1 ∧ l = c) →
      startInd (startsColor e s₀) p (i + 1) l = startInd (startsColor e s₀) p i l)
    (hoth : ∀ E : PoleExp, (E.b : ℕ) = d → ¬ Associated E.s s₀ → ∀ l, l ≤ w' →
      startInd (startsColor e E.s) p t' l = startInd (startsColor e E.s) p 0 l)
    (E : PoleExp) (hE : (E.b : ℕ) = d) {l : ℕ} (hl : l ≤ w') :
    startInd (startsColor e E.s) p t' l = startInd (startsColor e E.s) p 0 l := by
  by_cases hass : Associated E.s s₀
  · rw [startsColor_congr_assoc e hass]
    exact startInd_chain hloss ht' hl
  · exact hoth E hE hass l hl

/-- **`UniqueEndDiag` from equal start indicators of the colors of span `d`** at the first head
`s = t' p` and the initial head, and the span bound on the source heads. -/
theorem uniqueEndDiag_of_startInd (D : EnterBoardData m w s) (hw0 : 0 + (w + 1) ≤ m + 1) {d : ℕ}
    (hd : 0 < d) (hdw : d < w + 1)
    {e : D.CH ≃ D.IH}
    (he : ∀ c d : D.CH, ((c : Fin (m + 1)) : ℕ) < (d : Fin (m + 1)) →
      ((e c : Fin (m + 1)) : ℕ) < ((e d : Fin (m + 1)) : ℕ))
    (hweak : ∀ c : D.CH, ((c : Fin (m + 1)) : ℕ) ≤ ((e c : Fin (m + 1)) : ℕ))
    {eF : D.CF ≃ D.IF}
    (heF : ∀ c d : D.CF, ((c : Fin (m + 1)) : ℕ) < (d : Fin (m + 1)) →
      ((eF c : Fin (m + 1)) : ℕ) < ((eF d : Fin (m + 1)) : ℕ))
    (hwF : ∀ c : D.CF, ((c : Fin (m + 1)) : ℕ) ≤ ((eF c : Fin (m + 1)) : ℕ))
    (hnoP : ∀ d', d < d' → d' ≤ w → ¬ ReadSig D.LF s d')
    (hnoT : ∀ d', d < d' → d' ≤ w → ¬ ReadSig (antiT D.LF) s d')
    {p t' : ℕ} (hs : s = t' * p)
    (hSI : ∀ E : PoleExp, (E.b : ℕ) = d → ∀ l, l ≤ w →
      startInd (startsColor e E.s) p t' l = startInd (startsColor e E.s) p 0 l) :
    UniqueEndDiag D d := by
  have hst : ∀ E : PoleExp, (E.b : ℕ) = d → ∀ l, l ≤ w →
      (HeadBoard.ofWindow he hweak D.hH D.hws D.cH1 D.cH2).start E.s l =
        (HeadBoard.ofWindow he hweak D.hH hw0 (Strip.isCut_zero' D.LH)
          (by simpa using D.cH0)).start E.s l := by
    intro E hE l hl
    rw [head_start_eq_startInd he hweak D.hH D.hws D.cH1 D.cH2 E.hirr hs hl,
      head_start_eq_startInd (i := 0) (p := p) he hweak D.hH hw0 _ _ E.hirr (by simp) hl]
    exact hSI E hE l hl
  exact uniqueEndDiag_of_maximal D hw0 hd hdw he hweak heF hwF hnoP hnoT
    (fun E hE => Finset.sum_congr rfl fun l hl =>
      hst E hE l (Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)))
    (fun E hE => hst E hE 0 (Nat.zero_le _))

/-- **`FirstRowSingle` from the first rows of the sources and the start indicators.**  At the windows
`s` and `s'` the bare first rows of the source heads vanish above `d` and differ at `d`
(`source_row0_ne_of_largestOnce` at a chart source, where the internal source blocks are stationary),
and the colors of span `d` have equal start indicators at the first head and the initial head. -/
theorem firstRowSingle_of_source_ne (D : EnterBoardData m w s) (hw0 : 0 + (w + 1) ≤ m + 1)
    (hmws : s + (w + 1) + s' = m + 1) (hs' : 1 ≤ s') {d c : ℕ} (hcd : c + d = w) (hd : 0 < d)
    (hdw : d < w + 1)
    {e : D.CH ≃ D.IH}
    (he : ∀ c d : D.CH, ((c : Fin (m + 1)) : ℕ) < (d : Fin (m + 1)) →
      ((e c : Fin (m + 1)) : ℕ) < ((e d : Fin (m + 1)) : ℕ))
    (hweak : ∀ c : D.CH, ((c : Fin (m + 1)) : ℕ) ≤ ((e c : Fin (m + 1)) : ℕ))
    {eF : D.CF ≃ D.IF}
    (heF : ∀ c d : D.CF, ((c : Fin (m + 1)) : ℕ) < (d : Fin (m + 1)) →
      ((eF c : Fin (m + 1)) : ℕ) < ((eF d : Fin (m + 1)) : ℕ))
    (hwF : ∀ c : D.CF, ((c : Fin (m + 1)) : ℕ) ≤ ((eF c : Fin (m + 1)) : ℕ))
    (hrS : ∀ y : Fin (w + 1), d < (y : ℕ) →
      (HeadBoard.ofWindow heF hwF D.hF D.hws D.cF1 D.cF2).L 0 y = 0)
    (hrT : ∀ y : Fin (w + 1), d < (y : ℕ) →
      (HeadBoard.ofWindow (turnPair_mono eF heF) (turnPair_weak eF hwF)
        (board_antiT D.hF D.h0F D.hlastF).1 D.hws D.cG1 D.cG2).L 0 y = 0)
    (hne : (HeadBoard.ofWindow heF hwF D.hF D.hws D.cF1 D.cF2).L 0 ⟨d, hdw⟩ ≠
      (HeadBoard.ofWindow (turnPair_mono eF heF) (turnPair_weak eF hwF)
        (board_antiT D.hF D.h0F D.hlastF).1 D.hws D.cG1 D.cG2).L 0 ⟨d, hdw⟩)
    (hws' : s' + (w + 1) ≤ m + 1)
    (hrS' : ∀ y : Fin (w + 1), d < (y : ℕ) →
      (HeadBoard.ofWindow heF hwF D.hF hws'
        (mirror_cuts_of_cuts D.LF hmws D.cF1 D.cF2 D.cG1 D.cG2).1
        (mirror_cuts_of_cuts D.LF hmws D.cF1 D.cF2 D.cG1 D.cG2).2.1).L 0 y = 0)
    (hrT' : ∀ y : Fin (w + 1), d < (y : ℕ) →
      (HeadBoard.ofWindow (turnPair_mono eF heF) (turnPair_weak eF hwF)
        (board_antiT D.hF D.h0F D.hlastF).1 hws'
        (mirror_cuts_of_cuts D.LF hmws D.cF1 D.cF2 D.cG1 D.cG2).2.2.1
        (mirror_cuts_of_cuts D.LF hmws D.cF1 D.cF2 D.cG1 D.cG2).2.2.2).L 0 y = 0)
    (hne' : (HeadBoard.ofWindow heF hwF D.hF hws'
        (mirror_cuts_of_cuts D.LF hmws D.cF1 D.cF2 D.cG1 D.cG2).1
        (mirror_cuts_of_cuts D.LF hmws D.cF1 D.cF2 D.cG1 D.cG2).2.1).L 0 ⟨d, hdw⟩ ≠
      (HeadBoard.ofWindow (turnPair_mono eF heF) (turnPair_weak eF hwF)
        (board_antiT D.hF D.h0F D.hlastF).1 hws'
        (mirror_cuts_of_cuts D.LF hmws D.cF1 D.cF2 D.cG1 D.cG2).2.2.1
        (mirror_cuts_of_cuts D.LF hmws D.cF1 D.cF2 D.cG1 D.cG2).2.2.2).L 0 ⟨d, hdw⟩)
    (hnoP : ∀ d', d < d' → d' ≤ w → ¬ ReadSig D.LF s d')
    (hnoT : ∀ d', d < d' → d' ≤ w → ¬ ReadSig (antiT D.LF) s d')
    {p t' : ℕ} (hs : s = t' * p)
    (hSI : ∀ E : PoleExp, (E.b : ℕ) = d → ∀ l, l ≤ w →
      startInd (startsColor e E.s) p t' l = startInd (startsColor e E.s) p 0 l) :
    FirstRowSingle D :=
  firstRowSingle_of_sig D hmws hcd hd
    (firstRowSigAt_of_data D hd hdw he hweak heF hwF hrS hrT hne)
    (firstRowSigAt_mirror_of_data D hmws hs' hd hdw he hweak heF hwF hws' hrS' hrT' hne')
    (uniqueEndDiag_of_startInd D hw0 hd hdw he hweak heF hwF hnoP hnoT hs hSI)

/-- **A head is determined by its gauged block**: equal gauged blocks of a board at two windows have
equal bare blocks (the gauges are those of the board, invertible with constant term `1`). -/
theorem blk_eq_of_projOp_eq {m' : ℕ} {C I : Finset (Fin (m' + 1))}
    {L : Matrix (Fin (m' + 1)) (Fin (m' + 1)) LambdaField}
    (hL : IsPaddedInverse (mulMat m' jtSeries) L C I) (h0 : (0 : Fin (m' + 1)) ∉ C) {a a' w' : ℕ}
    (hw : a + (w' + 1) ≤ m' + 1) (hw' : a' + (w' + 1) ≤ m' + 1)
    (c1 : IsCut L a) (c2 : IsCut L (a + (w' + 1))) (c1' : IsCut L a') (c2' : IsCut L (a' + (w' + 1)))
    (hst : Operators.blk (projOp m' L jtSeries) a' a' (w' + 1) =
      Operators.blk (projOp m' L jtSeries) a a (w' + 1)) :
    Operators.blk L a' a' (w' + 1) = Operators.blk L a a (w' + 1) := by
  have hu : constantCoeff (unitU m' L jtSeries) = 1 := unitU_const hL h0
  have hv : constantCoeff (jtSeries * unitU m' L jtSeries) = 1 := by
    rw [map_mul, constantCoeff_jtSeries, hu, one_mul]
  have hu' : constantCoeff (unitU m' L jtSeries)⁻¹ = 1 := by
    rw [PowerSeries.constantCoeff_inv, hu]; simp
  have hv' : constantCoeff (jtSeries * unitU m' L jtSeries)⁻¹ = 1 := by
    rw [PowerSeries.constantCoeff_inv, hv]; simp
  rw [blk_projOp_head L hw' c1' c2', blk_projOp_head L hw c1 c2] at hst
  have l1 : mulMat w' (unitU m' L jtSeries) * mulMat w' (unitU m' L jtSeries)⁻¹ = 1 := by
    exact Operators.mulMat_mul_inv (by rw [hu]; exact one_ne_zero)
  have r1 : mulMat w' (jtSeries * unitU m' L jtSeries) *
      mulMat w' (jtSeries * unitU m' L jtSeries)⁻¹ = 1 := by
    exact Operators.mulMat_mul_inv (by rw [hv]; exact one_ne_zero)
  have h2 := congrArg (fun X => mulMat w' (unitU m' L jtSeries) * X *
    mulMat w' (jtSeries * unitU m' L jtSeries)⁻¹) hst
  have key : ∀ B : Matrix (Fin (w' + 1)) (Fin (w' + 1)) LambdaField,
      mulMat w' (unitU m' L jtSeries) * (mulMat w' (unitU m' L jtSeries)⁻¹ * B *
        mulMat w' (jtSeries * unitU m' L jtSeries)) *
        mulMat w' (jtSeries * unitU m' L jtSeries)⁻¹ = B := by
    intro B
    calc _ = (mulMat w' (unitU m' L jtSeries) * mulMat w' (unitU m' L jtSeries)⁻¹) * B *
          (mulMat w' (jtSeries * unitU m' L jtSeries) *
            mulMat w' (jtSeries * unitU m' L jtSeries)⁻¹) := by simp only [Matrix.mul_assoc]
      _ = B := by rw [l1, r1]; simp
  rw [key, key] at h2
  exact h2

/-- **`FirstRowSingle` at a chart source**: the source heads at the mirror window are those at `s`
(stationary internal windows), so the first-row facts of the source at `s` give those at `s'`. -/
theorem firstRowSingle_of_source_stat (D : EnterBoardData m w s) (hw0 : 0 + (w + 1) ≤ m + 1)
    (hmws : s + (w + 1) + s' = m + 1) (hs' : 1 ≤ s') {d c : ℕ} (hcd : c + d = w) (hd : 0 < d)
    (hdw : d < w + 1)
    {e : D.CH ≃ D.IH}
    (he : ∀ c d : D.CH, ((c : Fin (m + 1)) : ℕ) < (d : Fin (m + 1)) →
      ((e c : Fin (m + 1)) : ℕ) < ((e d : Fin (m + 1)) : ℕ))
    (hweak : ∀ c : D.CH, ((c : Fin (m + 1)) : ℕ) ≤ ((e c : Fin (m + 1)) : ℕ))
    {eF : D.CF ≃ D.IF}
    (heF : ∀ c d : D.CF, ((c : Fin (m + 1)) : ℕ) < (d : Fin (m + 1)) →
      ((eF c : Fin (m + 1)) : ℕ) < ((eF d : Fin (m + 1)) : ℕ))
    (hwF : ∀ c : D.CF, ((c : Fin (m + 1)) : ℕ) ≤ ((eF c : Fin (m + 1)) : ℕ))
    (hne : (HeadBoard.ofWindow heF hwF D.hF D.hws D.cF1 D.cF2).L 0 ⟨d, hdw⟩ ≠
      (HeadBoard.ofWindow (turnPair_mono eF heF) (turnPair_weak eF hwF)
        (board_antiT D.hF D.h0F D.hlastF).1 D.hws D.cG1 D.cG2).L 0 ⟨d, hdw⟩)
    (hws' : s' + (w + 1) ≤ m + 1)
    (hstF : Operators.blk (projOp m D.LF jtSeries) s' s' (w + 1) =
      Operators.blk (projOp m D.LF jtSeries) s s (w + 1))
    (hstG : Operators.blk (projOp m (antiT D.LF) jtSeries) s' s' (w + 1) =
      Operators.blk (projOp m (antiT D.LF) jtSeries) s s (w + 1))
    (hnoP : ∀ d', d < d' → d' ≤ w → ¬ ReadSig D.LF s d')
    (hnoT : ∀ d', d < d' → d' ≤ w → ¬ ReadSig (antiT D.LF) s d')
    {p t' : ℕ} (hs : s = t' * p)
    (hSI : ∀ E : PoleExp, (E.b : ℕ) = d → ∀ l, l ≤ w →
      startInd (startsColor e E.s) p t' l = startInd (startsColor e E.s) p 0 l) :
    FirstRowSingle D := by
  obtain ⟨c1, c2, k1, k2⟩ := mirror_cuts_of_cuts D.LF hmws D.cF1 D.cF2 D.cG1 D.cG2
  obtain ⟨hL', h0', -⟩ := board_antiT D.hF D.h0F D.hlastF
  have bF := blk_eq_of_projOp_eq D.hF D.h0F D.hws hws' D.cF1 D.cF2 c1 c2 hstF
  have bG := blk_eq_of_projOp_eq hL' h0' D.hws hws' D.cG1 D.cG2 k1 k2 hstG
  have hrS : ∀ y : Fin (w + 1), d < (y : ℕ) →
      (HeadBoard.ofWindow heF hwF D.hF D.hws D.cF1 D.cF2).L 0 y = 0 :=
    fun y hy => row0_vanish_above_of_maximal heF hwF D.hF D.cF1 D.cF2 hnoP y hy
  have hrT : ∀ y : Fin (w + 1), d < (y : ℕ) →
      (HeadBoard.ofWindow (turnPair_mono eF heF) (turnPair_weak eF hwF)
        (board_antiT D.hF D.h0F D.hlastF).1 D.hws D.cG1 D.cG2).L 0 y = 0 :=
    fun y hy => row0_vanish_above_of_maximal (turnPair_mono eF heF) (turnPair_weak eF hwF)
      (board_antiT D.hF D.h0F D.hlastF).1 D.cG1 D.cG2 hnoT y hy
  refine firstRowSingle_of_source_ne D hw0 hmws hs' hcd hd hdw he hweak heF hwF hrS hrT hne hws'
    ?_ ?_ ?_ hnoP hnoT hs hSI
  · intro y hy
    show Operators.blk D.LF s' s' (w + 1) 0 y = 0
    rw [bF]; exact hrS y hy
  · intro y hy
    show Operators.blk (antiT D.LF) s' s' (w + 1) 0 y = 0
    rw [bG]; exact hrT y hy
  · intro hh
    apply hne
    have h1 : (HeadBoard.ofWindow heF hwF D.hF hws' c1 c2).L = Operators.blk D.LF s s (w + 1) := bF
    have h2 : (HeadBoard.ofWindow (turnPair_mono eF heF) (turnPair_weak eF hwF)
        (board_antiT D.hF D.h0F D.hlastF).1 hws' k1 k2).L =
        Operators.blk (antiT D.LF) s s (w + 1) := bG
    rw [h1, h2] at hh
    exact hh

/-- **Stationary internal windows**: the one-step stationarity at the multiples `j p`,
`1 ≤ j`, `j + 1 < M`, gives equality across all internal windows. -/
theorem stat_chain {α : Type*} (f : ℕ → α) {p M : ℕ}
    (hstep : ∀ j, 1 ≤ j → j + 1 < M → f (j * p + p) = f (j * p)) {j j' : ℕ} (hj : 1 ≤ j)
    (hjM : j < M) (hj' : 1 ≤ j') (hj'M : j' < M) : f (j' * p) = f (j * p) := by
  have key : ∀ k, 1 ≤ k → k < M → f (k * p) = f (1 * p) := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => intro _; rfl
    | succ n hn ih =>
      intro hnM
      have := hstep n hn hnM
      rw [← Nat.succ_mul] at this
      rw [this]
      exact ih (by omega)
  rw [key j' hj' hj'M, key j hj hjM]

end SkewRestorationClock.Cell
