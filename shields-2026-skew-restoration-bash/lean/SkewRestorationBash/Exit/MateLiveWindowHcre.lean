/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.MateLiveWindowFlags
import SkewRestorationBash.Exit.XYMinorLive

/-!
# The live window of a mark with its creation column

`mate_live_window_creation_flags` with the pushed-forward column of the live inverse at the row
slot `a`, normalized by the pivot at position zero, identified as the creation vector.  This is the
input `hcre` of `xy_minor_minus_live_e0` at the row slot `a`.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction SkewRibbonPeriod
open SkewCofactorIndependence (BetaDiagram)
open SkewCoframeRigidity.Coframe (CohField rowSet colSet)

theorem mate_live_window_hcre_flags {H : Diagram} {N p w j a m : ℕ} (hH : IsConnectedSkew H)
    (hNH : span H = N + 1) {U : BetaDiagram (m + 1)} (hU : U.Connected)
    (hUs : SkewCoframeRigidity.Coframe.span U = w)
    (hj : 0 < j) (hp : 0 < p) (hfit : j * p + (w + 1) ≤ N + 1)
    (hl : HasPhysicalSquareCutBefore H (j * p))
    (hr : HasPhysicalSquareCutBefore H (j * p + (w + 1)))
    (hcap : HasPhysicalSquareCutBefore H (w + 1))
    (hwords : ∀ k : ℕ, k ≤ w →
      Xw H ((j * p + k : ℕ) : ℤ) = Xw (betaRealize U hU) (k : ℤ) ∧
      Yw H ((j * p + k : ℕ) : ℤ) = Yw (betaRealize U hU) (k : ℤ))
    (A : OneTailActualCap H w)
    (hArows : A.rows.map Fin.valEmbedding = (insert w (rowSet U)).erase a)
    (hAcols : A.cols.map Fin.valEmbedding = colSet U)
    (ha : a ∈ insert w (rowSet U)) (ha0 : 1 ≤ a) (haw : a ≤ w)
    (hw0 : 0 + (w + 1) ≤ N + 1) :
    let hTop : (cellProfile H).2.xi 0 = ((N + 1 : ℕ) : ℤ) :=
      (span_eq_xi_zero hH).symm.trans (by exact_mod_cast hNH)
    ∃ (hg : wholeCreationCoefficients (cellProfile H).2 hTop 0 = 1)
      (S : Finset (Fin (cellProfile H).1))
      (r c : ↥S ↪ Fin (w + 1)) (V : Matrix ↥S ↥S CohField) (t bot : ↥S),
      (r t).val = a ∧ (c bot).val = 0 ∧ V bot t ≠ 0 ∧
      (physicalRawMatrix (w + 1)).submatrix r c * V = 1 ∧
      V * (physicalRawMatrix (w + 1)).submatrix r c = 1 ∧
      (emptyRibbonPhysicalQ H hTop).submatrix (strideWindow hfit) (strideWindow hfit) =
        normalizedInverse (toeplitzGaugeUnit (w + 1) hg) (embeddedNegativeInverse r c V) ∧
      normalizedInverse (toeplitzGaugeUnit (w + 1) hg)
          (embeddedNegativeInverse (rowsWithout r t) (colsWithout c bot) (minorInverse V t bot)) -
        (emptyRibbonPhysicalQ H hTop).submatrix (strideWindow hfit) (strideWindow hfit) =
      Matrix.vecMulVec (Pi.single (0 : Fin (w + 1)) (1 : CohField))
        ((1 : CohField) • Matrix.vecMul (fun b => ∑ i, if r i = b then V bot i else 0)
          (Shields.toeplitzLower (fun n => wholeCreationCoefficients (cellProfile H).2 hTop n)
            (w + 1))) ∧
      (emptyRibbonPhysicalQ H hTop).submatrix (strideWindow hw0) (strideWindow hw0) =
        normalizedInverse (toeplitzGaugeUnit (w + 1) hg)
          (embeddedNegativeInverse (rowsWithout r t) (colsWithout c bot) (minorInverse V t bot)) ∧
      (fun b => ∑ j, if c j = b then V j t / V bot t else 0) =
        (fun x : Fin (w + 1) => wholeCreationCoefficients (cellProfile H).2 hTop x.val) ∧
      (∀ x, x ∈ Set.range r ↔ strideWindow hfit x ∈
        Set.range (wholeProperRows (cellProfile H).2 hTop)) ∧
      (∀ x, x ∈ Set.range c ↔ strideWindow hfit x ∈
        Set.range (wholeProperCols (cellProfile H).2 hTop)) := by
  intro hTop
  have hWc := betaRealize_connected U hU
  have hspanW : span (betaRealize U hU) = w := by rw [betaRealize_span, hUs]
  have hspanH : span H = N + 1 := hNH
  have hw0 : 0 + (w + 1) ≤ N + 1 := by omega
  have hflag := one_tail_original_cap_flag_ranges
    (⟨H, hTop⟩ : NoTailRead N) A hcap hw0
  have hUw : (w : ℕ) = SkewCoframeRigidity.Coframe.span U := hUs.symm
  have hmemX : ∀ x : ℕ, x ≤ w → (Xw (betaRealize U hU) (x : ℤ) = 1 ↔
      x ∈ insert w (rowSet U)) := by
    intro x hx
    have := betaRealize_Xw_iff U hU (x := x) (by omega)
    rw [hUs] at this
    exact this
  have hmemY : ∀ x : ℕ, x ≤ w → (Yw (betaRealize U hU) (x : ℤ) = 1 ↔ x = 0 ∨ x ∈ colSet U) := by
    intro x hx
    exact betaRealize_Yw_iff U hU (x := x) (by omega)
  have hR0 : ∀ x : Fin (w + 1), 1 ≤ x.val →
      (strideWindow hw0 x ∈ Set.range (wholeProperRows (cellProfile H).2 hTop) ↔
        (x.val ≠ a ∧ Xw (betaRealize U hU) (x.val : ℤ) = 1)) := by
    intro x hx
    have hxw := x.isLt
    rw [(hflag x).1, ← Finset.mem_map' Fin.valEmbedding, hArows, Finset.mem_erase]
    simp only [Fin.valEmbedding_apply]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨h1, (hmemX _ (by omega)).mpr h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨h1, (hmemX _ (by omega)).mp h2⟩
  have hC0 : ∀ x : Fin (w + 1), 1 ≤ x.val →
      (strideWindow hw0 x ∈ Set.range (wholeProperCols (cellProfile H).2 hTop) ↔
        Yw (betaRealize U hU) (x.val : ℤ) = 1) := by
    intro x hx
    have hxw := x.isLt
    rw [(hflag x).2, ← Finset.mem_map' Fin.valEmbedding, hAcols]
    simp only [Fin.valEmbedding_apply]
    rw [hmemY x.val (by omega)]
    constructor
    · intro h; exact Or.inr h
    · rintro (h | h)
      · omega
      · exact h
  have hbX : ∀ x : ℕ, 1 ≤ x → x ≤ w →
      Xw (betaRealize U hU) (x : ℤ) = 0 ∨ Xw (betaRealize U hU) (x : ℤ) = 1 := by
    intro x hx1 hxw
    have h1' : (1 : ℤ) ≤ x := by exact_mod_cast hx1
    by_cases hxw' : x = w
    · have hx' : (x : ℤ) = (span (betaRealize U hU) : ℤ) := by
        rw [hspanW]; exact_mod_cast hxw'
      rw [hx', Xw_span (by rw [hspanW]; omega)]
      right; rfl
    · have h2' : (x : ℤ) < span (betaRealize U hU) := by
        rw [hspanW]; exact_mod_cast (by omega : x < w)
      have hb := words_bits hWc h1' h2'
      rw [Xw_of_mem h1' h2']
      exact hb.2
  have h1 : 1 ≤ j * p := Nat.mul_pos hj hp
  have haX : Xw (betaRealize U hU) (a : ℤ) = 1 := (hmemX a haw).mpr ha
  obtain ⟨hX0, hY0⟩ := pin0_words_of_flags (D := H) (Wm := betaRealize U hU) hH (n := N) (w := w)
    (t₁ := j * p) (a := a) hTop hspanH h1 hfit hw0 hwords ha0 haw haX hbX hR0 hC0
  obtain ⟨hg, S, r, c, V, t, bot, htv, hbv, hne, iAB, iBA, hR, hC, hQ, hrel⟩ :=
    live_window_creation_of_words_flags (D := H) (Wm := betaRealize U hU) hH hWc (n := N) (w := w)
      (t₁ := j * p) (s' := a) hTop h1 hfit hl hr hspanW hwords haX haw hX0 hY0
  have hcap' : HasPhysicalSquareCutBefore H (0 + (w + 1)) := by simpa using hcap
  exact ⟨hg, S, r, c, V, t, bot, htv, hbv, hne, iAB, iBA, hQ, hrel,
    pin0_band_eq_minor (D := H) (Wm := betaRealize U hU) hH hTop h1 hfit hw0 hcap' hwords r c V
      iAB iBA hR hC t bot htv hbv hne hR0 hC0 hg,
    (window_creation_column H hH hTop (t₁ := j * p) (w := w) h1 hfit r c V iAB hR hC t bot htv
      hbv hne hX0 hY0).symm, hR, hC⟩

theorem mate_live_window_creation_hcre {H : Diagram} {N p w j a m : ℕ} (hH : IsConnectedSkew H)
    (hNH : span H = N + 1) {U : BetaDiagram (m + 1)} (hU : U.Connected)
    (hUs : SkewCoframeRigidity.Coframe.span U = w)
    (hj : 0 < j) (hp : 0 < p) (hfit : j * p + (w + 1) ≤ N + 1)
    (hl : HasPhysicalSquareCutBefore H (j * p))
    (hr : HasPhysicalSquareCutBefore H (j * p + (w + 1)))
    (hcap : HasPhysicalSquareCutBefore H (w + 1))
    (hwords : ∀ k : ℕ, k ≤ w →
      Xw H ((j * p + k : ℕ) : ℤ) = Xw (betaRealize U hU) (k : ℤ) ∧
      Yw H ((j * p + k : ℕ) : ℤ) = Yw (betaRealize U hU) (k : ℤ))
    (A : OneTailActualCap H w)
    (hArows : A.rows.map Fin.valEmbedding = (insert w (rowSet U)).erase a)
    (hAcols : A.cols.map Fin.valEmbedding = colSet U)
    (ha : a ∈ insert w (rowSet U)) (ha0 : 1 ≤ a) (haw : a ≤ w)
    (hw0 : 0 + (w + 1) ≤ N + 1) :
    let hTop : (cellProfile H).2.xi 0 = ((N + 1 : ℕ) : ℤ) :=
      (span_eq_xi_zero hH).symm.trans (by exact_mod_cast hNH)
    ∃ (hg : wholeCreationCoefficients (cellProfile H).2 hTop 0 = 1)
      (S : Finset (Fin (cellProfile H).1))
      (r c : ↥S ↪ Fin (w + 1)) (V : Matrix ↥S ↥S CohField) (t bot : ↥S),
      (r t).val = a ∧ (c bot).val = 0 ∧ V bot t ≠ 0 ∧
      (physicalRawMatrix (w + 1)).submatrix r c * V = 1 ∧
      V * (physicalRawMatrix (w + 1)).submatrix r c = 1 ∧
      (emptyRibbonPhysicalQ H hTop).submatrix (strideWindow hfit) (strideWindow hfit) =
        normalizedInverse (toeplitzGaugeUnit (w + 1) hg) (embeddedNegativeInverse r c V) ∧
      normalizedInverse (toeplitzGaugeUnit (w + 1) hg)
          (embeddedNegativeInverse (rowsWithout r t) (colsWithout c bot) (minorInverse V t bot)) -
        (emptyRibbonPhysicalQ H hTop).submatrix (strideWindow hfit) (strideWindow hfit) =
      Matrix.vecMulVec (Pi.single (0 : Fin (w + 1)) (1 : CohField))
        ((1 : CohField) • Matrix.vecMul (fun b => ∑ i, if r i = b then V bot i else 0)
          (Shields.toeplitzLower (fun n => wholeCreationCoefficients (cellProfile H).2 hTop n)
            (w + 1))) ∧
      (emptyRibbonPhysicalQ H hTop).submatrix (strideWindow hw0) (strideWindow hw0) =
        normalizedInverse (toeplitzGaugeUnit (w + 1) hg)
          (embeddedNegativeInverse (rowsWithout r t) (colsWithout c bot) (minorInverse V t bot)) ∧
      (fun b => ∑ j, if c j = b then V j t / V bot t else 0) =
        fun x : Fin (w + 1) => wholeCreationCoefficients (cellProfile H).2 hTop x.val := by
  intro hTop
  obtain ⟨hg, S, r, c, V, t, bot, h1, h2, h3, h4, h5, h6, h7, h8, h9, -, -⟩ :=
    mate_live_window_hcre_flags hH hNH hU hUs hj hp hfit hl hr hcap hwords A hArows hAcols ha ha0
      haw hw0
  exact ⟨hg, S, r, c, V, t, bot, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩

end SkewRestorationBash
