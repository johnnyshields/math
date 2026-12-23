/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.LiveWindowCreationOfWords
import SkewRestorationBash.Exit.Pin0BandMinor
import SkewRestorationBash.Exit.MateLiveWindow

/-!
# The live window of a diagram carrying the words of a mark, with its flags and the pin-0 band

Primed copies of `live_window_creation_of_words` and `mate_live_window_creation` whose conclusions
also carry the live flags and the equality of the pin-0 band with the minor of the live board.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction SkewRibbonPeriod
open SkewCofactorIndependence (BetaDiagram)
open SkewCoframeRigidity.Coframe (CohField rowSet colSet)

theorem live_window_creation_of_words_flags {D Wm : Diagram} (hD : IsConnectedSkew D)
    (hWm : IsConnectedSkew Wm) {n w t₁ s' : ℕ}
    (hTop : (cellProfile D).2.xi 0 = ((n + 1 : ℕ) : ℤ)) (h1 : 1 ≤ t₁)
    (ht₁ : t₁ + (w + 1) ≤ n + 1) (hl : HasPhysicalSquareCutBefore D t₁)
    (hr : HasPhysicalSquareCutBefore D (t₁ + (w + 1))) (hspan : span Wm = w)
    (hwords : ∀ k : ℕ, k ≤ w → Xw D ((t₁ + k : ℕ) : ℤ) = Xw Wm (k : ℤ) ∧
      Yw D ((t₁ + k : ℕ) : ℤ) = Yw Wm (k : ℤ))
    (hs'X : Xw Wm (s' : ℤ) = 1) (hsw : s' ≤ w)
    (hX0 : ∀ x : ℕ, x < w + 1 → Xw D (x : ℤ) =
      Xw D ((t₁ + x : ℕ) : ℤ) - (if x = s' then 1 else 0))
    (hY0 : ∀ x : ℕ, x < w + 1 → Yw D (x : ℤ) = Yw D ((t₁ + x : ℕ) : ℤ)) :
    ∃ (hg : wholeCreationCoefficients (cellProfile D).2 hTop 0 = 1)
      (S : Finset (Fin (cellProfile D).1))
      (r c : ↥S ↪ Fin (w + 1)) (V : Matrix ↥S ↥S CohField) (t bot : ↥S),
      (r t).val = s' ∧ (c bot).val = 0 ∧ V bot t ≠ 0 ∧
      (physicalRawMatrix (w + 1)).submatrix r c * V = 1 ∧
      V * (physicalRawMatrix (w + 1)).submatrix r c = 1 ∧
      (∀ x, x ∈ Set.range r ↔ strideWindow ht₁ x ∈
        Set.range (wholeProperRows (cellProfile D).2 hTop)) ∧
      (∀ x, x ∈ Set.range c ↔ strideWindow ht₁ x ∈
        Set.range (wholeProperCols (cellProfile D).2 hTop)) ∧
      (emptyRibbonPhysicalQ D hTop).submatrix (strideWindow ht₁) (strideWindow ht₁) =
        normalizedInverse (toeplitzGaugeUnit (w + 1) hg) (embeddedNegativeInverse r c V) ∧
      normalizedInverse (toeplitzGaugeUnit (w + 1) hg)
          (embeddedNegativeInverse (rowsWithout r t) (colsWithout c bot) (minorInverse V t bot)) -
        (emptyRibbonPhysicalQ D hTop).submatrix (strideWindow ht₁) (strideWindow ht₁) =
      Matrix.vecMulVec (Pi.single (0 : Fin (w + 1)) (1 : CohField))
        ((1 : CohField) • Matrix.vecMul (fun b => ∑ i, if r i = b then V bot i else 0)
          (Shields.toeplitzLower (fun m => wholeCreationCoefficients (cellProfile D).2 hTop m)
            (w + 1))) := by
  obtain ⟨hg, S, r, c, V, iAB, iBA, hR, hC, hQ, -, -⟩ :=
    link_window_data' D hTop (t := t₁) (d := w + 1) ht₁ hl hr
  have rowIff : ∀ x : Fin (w + 1), strideWindow ht₁ x ∈
      Set.range (wholeProperRows (cellProfile D).2 hTop) ↔ Xw D ((t₁ + x.val : ℕ) : ℤ) = 1 :=
    fun x => proper_row_mem_iff_Xw D hD hTop (p := t₁ + x.val) (by omega)
      (by have := x.isLt; omega) (by have := x.isLt; omega)
  have colIff : ∀ x : Fin (w + 1), strideWindow ht₁ x ∈
      Set.range (wholeProperCols (cellProfile D).2 hTop) ↔ Yw D ((t₁ + x.val : ℕ) : ℤ) = 1 :=
    fun x => proper_col_mem_iff_Yw D hD hTop (p := t₁ + x.val) (by omega)
      (by have := x.isLt; omega) (by have := x.isLt; omega)
  have hXa : Xw D ((t₁ + s' : ℕ) : ℤ) = 1 := by
    rw [(hwords s' (by omega)).1]; exact hs'X
  have hYb : Yw D ((t₁ + 0 : ℕ) : ℤ) = 1 := by
    rw [(hwords 0 (by omega)).2]; simp [Yw_zero]
  obtain ⟨t, ht⟩ := (hR ⟨s', by omega⟩).mpr ((rowIff ⟨s', by omega⟩).mpr hXa)
  obtain ⟨bot, hbot⟩ := (hC ⟨0, by omega⟩).mpr ((colIff ⟨0, by omega⟩).mpr hYb)
  have htv : (r t).val = s' := by rw [ht]
  have hbv : (c bot).val = 0 := by rw [hbot]
  have hne : V bot t ≠ 0 :=
    live_corner_ne_zero_of_mark hD hWm hTop h1 ht₁ r c V iAB hR hC hwords hspan t bot htv hbv
      hs'X hsw
  have hcreate := window_creation_column D hD hTop (t₁ := t₁) (w := w) h1 ht₁ r c V iAB hR hC
    t bot htv hbv hne hX0 hY0
  have huh : (fun b => ∑ j, if c j = b then V j t / V bot t else 0) =
      fun x : Fin (w + 1) => (1 : CohField) * wholeCreationCoefficients (cellProfile D).2 hTop x.val :=
    hcreate.symm.trans (funext fun x => (one_mul _).symm)
  refine ⟨hg, S, r, c, V, t, bot, htv, hbv, hne, iAB, iBA, hR, hC, hQ, ?_⟩
  rw [hQ]
  exact zero_minus_live_e0 (fun m => wholeCreationCoefficients (cellProfile D).2 hTop m) hg r c V
    bot t hne 1 huh


theorem mate_live_window_creation_flags {H : Diagram} {N p w j a m : ℕ} (hH : IsConnectedSkew H)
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
          (embeddedNegativeInverse (rowsWithout r t) (colsWithout c bot) (minorInverse V t bot)) := by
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
      iAB iBA hR hC t bot htv hbv hne hR0 hC0 hg⟩

end SkewRestorationBash
