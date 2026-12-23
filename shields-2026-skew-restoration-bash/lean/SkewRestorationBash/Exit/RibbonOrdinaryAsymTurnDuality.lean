/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.RibbonOrdinaryAsymTurnAlgebra
import SkewRestorationBash.Exit.RibbonOrdinaryAsymMinorBoard
import SkewRestorationBash.TerminalNativeDictionary

/-!
# The window of the turned reading is the half-turn of the mirror window

For a connected diagram `D` and a window of the turned reading `rotate D` at `t'`, the window of `D`
at `t` with `t' + t + w = span D` has the half-turned embedded inverse: both normalized windows come
from one embedded board, in their own gauges.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction SkewRibbonPeriod
open SkewCoframeRigidity.Coframe (CohField)

/-- The raw matrix is invariant under the half-turn. -/
theorem physicalRaw_wturn (m : ℕ) : wturn (physicalRawMatrix m) = physicalRawMatrix m :=
  wturn_toeplitz _

/-- The window of the turned reading at `t'` and of the reading at `t`, `t' + t + w = span`. -/
theorem window_turn_duality (D : Diagram) (hD : IsConnectedSkew D) {n : ℕ}
    (hN : (cellProfile D).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hNr : (cellProfile (rotate D)).2.xi 0 = ((n + 1 : ℕ) : ℤ)) {t t' w : ℕ}
    (h1 : 1 ≤ t) (h1' : 1 ≤ t') (ht : t + (w + 1) ≤ n + 1) (ht' : t' + (w + 1) ≤ n + 1)
    (hsum : t' + t + w = n + 1)
    (hl : HasPhysicalSquareCutBefore D t) (hr : HasPhysicalSquareCutBefore D (t + (w + 1)))
    (hl' : HasPhysicalSquareCutBefore (rotate D) t')
    (hr' : HasPhysicalSquareCutBefore (rotate D) (t' + (w + 1))) :
    ∃ (hg : wholeCreationCoefficients (cellProfile D).2 hN 0 = 1)
      (hg' : wholeCreationCoefficients (cellProfile (rotate D)).2 hNr 0 = 1)
      (E : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField),
      (emptyRibbonPhysicalQ D hN).submatrix (strideWindow ht) (strideWindow ht) =
        normalizedInverse (toeplitzGaugeUnit (w + 1) hg) E ∧
      (emptyRibbonPhysicalQ (rotate D) hNr).submatrix (strideWindow ht') (strideWindow ht') =
        normalizedInverse (toeplitzGaugeUnit (w + 1) hg') (wturn E) := by
  have hDr : IsConnectedSkew (rotate D) := isConnectedSkew_rotate hD
  have hspan : (span D : ℤ) = ((n + 1 : ℕ) : ℤ) := (span_eq_xi_zero hD).trans hN
  obtain ⟨hg, S, r, c, V, iAB, iBA, hR, hC, hQ, -, -⟩ := link_window_data' D hN ht hl hr
  obtain ⟨hg', S', r', c', V', iAB', iBA', hR', hC', hQ', -, -⟩ :=
    link_window_data' (rotate D) hNr ht' hl' hr'
  have rowD : ∀ (x : Fin (w + 1)), strideWindow ht x ∈
      Set.range (wholeProperRows (cellProfile D).2 hN) ↔ Xw D ((t + x.val : ℕ) : ℤ) = 1 :=
    fun x => proper_row_mem_iff_Xw D hD hN (p := t + x.val) (by omega) (by omega) (by omega)
  have colD : ∀ (x : Fin (w + 1)), strideWindow ht x ∈
      Set.range (wholeProperCols (cellProfile D).2 hN) ↔ Yw D ((t + x.val : ℕ) : ℤ) = 1 :=
    fun x => proper_col_mem_iff_Yw D hD hN (p := t + x.val) (by omega) (by omega) (by omega)
  have rowR : ∀ (x : Fin (w + 1)), strideWindow ht' x ∈
      Set.range (wholeProperRows (cellProfile (rotate D)).2 hNr) ↔
        Xw (rotate D) ((t' + x.val : ℕ) : ℤ) = 1 :=
    fun x => proper_row_mem_iff_Xw (rotate D) hDr hNr (p := t' + x.val) (by omega) (by omega)
      (by omega)
  have colR : ∀ (x : Fin (w + 1)), strideWindow ht' x ∈
      Set.range (wholeProperCols (cellProfile (rotate D)).2 hNr) ↔
        Yw (rotate D) ((t' + x.val : ℕ) : ℤ) = 1 :=
    fun x => proper_col_mem_iff_Yw (rotate D) hDr hNr (p := t' + x.val) (by omega) (by omega)
      (by omega)
  -- the turned words at `t' + x` are the words of `D` at `t + (w - x)`
  have turnW : ∀ x : Fin (w + 1),
      Xw (rotate D) ((t' + x.val : ℕ) : ℤ) = Yw D ((t + x.rev.val : ℕ) : ℤ) ∧
      Yw (rotate D) ((t' + x.val : ℕ) : ℤ) = Xw D ((t + x.rev.val : ℕ) : ℤ) := by
    intro x
    have hx : ((t + x.rev.val : ℕ) : ℤ) ≤ span D := by
      have := x.rev.isLt; rw [hspan]; exact_mod_cast (by omega : t + x.rev.val ≤ n + 1)
    have := terminal_closed_words_rotate hD (x := ((t + x.rev.val : ℕ) : ℤ)) (by positivity) hx
    have e : (span D : ℤ) - ((t + x.rev.val : ℕ) : ℤ) = ((t' + x.val : ℕ) : ℤ) := by
      rw [hspan, Fin.val_rev]
      have := x.isLt
      push_cast
      omega
    rw [e] at this
    exact this
  -- ranges
  have hr_rng : Set.range r' = Set.range (c.trans Fin.revPerm.toEmbedding) := by
    ext x
    rw [hR' x, rowR x, (turnW x).1]
    simp only [Set.mem_range, Function.Embedding.trans_apply, Equiv.coe_toEmbedding,
      Fin.revPerm_apply]
    have := (hC x.rev)
    rw [colD x.rev] at this
    constructor
    · intro hy
      obtain ⟨j, hj⟩ := this.mpr hy
      exact ⟨j, by rw [hj, Fin.rev_rev]⟩
    · rintro ⟨j, hj⟩
      apply this.mp
      exact ⟨j, by rw [← hj, Fin.rev_rev]⟩
  have hc_rng : Set.range c' = Set.range (r.trans Fin.revPerm.toEmbedding) := by
    ext x
    rw [hC' x, colR x, (turnW x).2]
    simp only [Set.mem_range, Function.Embedding.trans_apply, Equiv.coe_toEmbedding,
      Fin.revPerm_apply]
    have := (hR x.rev)
    rw [rowD x.rev] at this
    constructor
    · intro hy
      obtain ⟨j, hj⟩ := this.mpr hy
      exact ⟨j, by rw [hj, Fin.rev_rev]⟩
    · rintro ⟨j, hj⟩
      apply this.mp
      exact ⟨j, by rw [← hj, Fin.rev_rev]⟩
  have hW : ∀ i j : Fin (w + 1), physicalRawMatrix (w + 1) j.rev i.rev =
      physicalRawMatrix (w + 1) i j := by
    intro i j
    have := congrFun (congrFun (physicalRaw_wturn (w + 1)) i) j
    simpa [wturn_apply] using this
  have hA : (physicalRawMatrix (w + 1)).submatrix (c.trans Fin.revPerm.toEmbedding)
      (r.trans Fin.revPerm.toEmbedding) =
      ((physicalRawMatrix (w + 1)).submatrix r c).transpose := by
    ext p q
    simp only [Matrix.submatrix_apply, Function.Embedding.trans_apply, Equiv.coe_toEmbedding,
      Fin.revPerm_apply, Matrix.transpose_apply]
    exact hW (r q) (c p)
  have hVA : V.transpose * (physicalRawMatrix (w + 1)).submatrix
      (c.trans Fin.revPerm.toEmbedding) (r.trans Fin.revPerm.toEmbedding) = 1 := by
    rw [hA, ← Matrix.transpose_mul, iAB, Matrix.transpose_one]
  have hemb := embedded_eq_of_range (physicalRawMatrix (w + 1)) r' c' V'
    (c.trans Fin.revPerm.toEmbedding) (r.trans Fin.revPerm.toEmbedding) V.transpose hr_rng hc_rng
    iAB' hVA
  refine ⟨hg, hg', embeddedNegativeInverse r c V, ?_, ?_⟩
  · exact hQ
  · rw [hQ', hemb, wturn_embedded]

end SkewRestorationBash
