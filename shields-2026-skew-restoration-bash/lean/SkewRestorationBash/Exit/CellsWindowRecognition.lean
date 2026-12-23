/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.CellsFreeHeadModel
import SkewRestorationBash.UpperRecognition
import SkewRestorationBash.Exit.CellsRunUpper

/-!
# Upper recognition for two windows of weak boards

Two complete weak boards on the same raw matrix whose normalized inverses, in lower triangular
gauges, agree on and above the diagonal have the same row flags, the same column flags and the same
physical inverse.  This is `upper_recognition` for `OrdinaryGapBoard`.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewCoframeRigidity.Coframe (CohField)

/-- Equal diagonal and upper triangle of the two normalized inverses force equal boards. -/
theorem gapBoard_eq_of_upper {w : ℕ} (W₁ W₂ : OrdinaryGapBoard (physicalRawMatrix (w + 1)))
    (G₁ G₂ : (Matrix (Fin (w + 1)) (Fin (w + 1)) CohField)ˣ)
    (h₁ : (G₁ : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField).IsLowerTriangular)
    (h₂ : (G₂ : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField).IsLowerTriangular)
    (hupper : ∀ i j, i ≤ j → normalizedInverse G₁ W₁.physicalInverse i j =
      normalizedInverse G₂ W₂.physicalInverse i j) :
    W₁.rows = W₂.rows ∧ W₁.cols = W₂.cols ∧ W₁.physicalInverse = W₂.physicalInverse := by
  classical
  have hH : (physicalRawMatrix (w + 1)).IsLowerTriangular := by
    intro p q hpq
    change Shields.toeplitzLower physicalLetters (w + 1) p q = 0
    rw [Shields.toeplitzLower_apply, ite_eq_right (not_le.mpr (show p.val < q.val from hpq))]
  obtain ⟨hr, hc, hp⟩ := upper_recognition (Function.Embedding.subtype _)
    (Function.Embedding.subtype _) (Function.Embedding.subtype _) (Function.Embedding.subtype _)
    (physicalRawMatrix (w + 1)) hH W₁.inverse W₂.inverse W₁.raw_mul_inverse W₁.inverse_mul_raw
    W₂.raw_mul_inverse W₂.inverse_mul_raw G₁ G₂ h₁ h₂ hupper
  refine ⟨?_, ?_, hp⟩
  · ext i
    have := congrArg (fun S : Set (Fin (w + 1)) => i ∈ S) hr
    simpa using this
  · ext i
    have := congrArg (fun S : Set (Fin (w + 1)) => i ∈ S) hc
    simpa using this

open SkewGluing SkewAreaInduction

/-- At a free grid the head window is the normalized inverse of a weak board whose flags are the
words of the read at the grid's positions, in any gauge agreeing with the whole gauge through `w`. -/
theorem free_window_board {D : Diagram} {n p w j : ℕ} (hj : 1 ≤ j) (hp : 0 < p)
    (hD : IsConnectedSkew D) (hT : (cellProfile D).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hw : j * p + 0 + (w + 1) ≤ n + 1) (g : (PowerSeries CohField)ˣ)
    (hGauge : ∀ k ≤ w, (wholePhysicalCoframeCap (cellProfile D).2 hT).coefficients k =
      PowerSeries.coeff k (g : PowerSeries CohField))
    (hf : FreeAt D p w j) :
    ∃ W : OrdinaryGapBoard (physicalRawMatrix (w + 1)),
      (∀ i : Fin (w + 1), (i ∈ W.rows ↔ Xw D ((j * p + 0 + i.val : ℕ) : ℤ) = 1) ∧
        (i ∈ W.cols ↔ Yw D ((j * p + 0 + i.val : ℕ) : ℤ) = 1)) ∧
      headWin hT p w j = normalizedInverse (capSeriesGauge w g) W.physicalInverse := by
  obtain ⟨hf0, h₀, h₁⟩ := hf
  have hqa : j * p + 0 = (j - 1) * p + p := by
    obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
    simp [Nat.succ_mul]
  have hq : 0 < j * p + 0 := by
    have := Nat.mul_pos (show 0 < j by omega) hp
    omega
  have hw' : (j - 1) * p + p + (w + 1) ≤ n + 1 := by rw [← hqa]; exact hw
  obtain ⟨ha, hb, W, U, hrows, hcols, hGauge', hQ⟩ :=
    original_free_head_weak_board (w := w) hT hw' hf0 h₀ h₁
  have hU : U = capSeriesGauge w g := by
    apply Units.ext
    have hgl := h8_original_head_gauge (q := (j - 1) * p + p) hw' (wholePhysicalCoframeCap (cellProfile D).2 hT) g hGauge
    rw [hGauge', hgl]
  rw [hU] at hQ
  have hcutWord := original_head_cut_flags_closed_words hD hT (by omega) hw' ha hb
  refine ⟨W, fun i => ?_, ?_⟩
  · have h := hcutWord i
    rw [hrows, hcols]
    have e : (j * p + 0 + i.val : ℕ) = (j - 1) * p + p + i.val := by rw [hqa]
    rw [e]
    exact h
  · unfold headWin
    rw [cellsWin_pos hT hw]
    have e : (strideWindow hw : Fin (w + 1) → Fin (n + 1)) = strideWindow hw' := by
      funext i; apply Fin.ext; change j * p + 0 + i.val = (j - 1) * p + p + i.val; rw [hqa]
    rw [e]
    exact hQ

/-- **A free run with equal ends is the source.**  Under the hypotheses of `cells_run_upper_zero` and
with the whole gauges of the mate and the source agreeing through `w` with a common gauge `g`,
the head window of the mate at every grid of the run is that of the source, and the words of the
mate at the positions of the grid are those of the source. -/
theorem cells_run_eq {F H : Diagram} {n p w b L : ℕ}
    (hF : IsConnectedSkew F) (hH : IsConnectedSkew H) (hwhole : cellSchur F = cellSchur H)
    (hFT : (cellProfile F).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hFrT : (cellProfile (rotate F)).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hHT : (cellProfile H).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hHrT : (cellProfile (rotate H)).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hp : 0 < p) (hb : 1 ≤ b)
    (hsz : (b + L) * p + 0 + (w + 1) ≤ n + 1)
    (hfree : ∀ g, (g = 1 ∨ (b ≤ g ∧ g ≤ b + L)) →
      FreeAt H p w g ∧ FreeAt (rotate H) p w g ∧ FreeAt F p w g ∧ FreeAt (rotate F) p w g)
    (hF₁ : ∀ i ≤ L, headWin hFT p w (b + i) = headWin hFT p w b)
    (hF₂ : ∀ i ≤ L, headWin hFrT p w (b + i) = headWin hFrT p w b)
    (h₀ : headWin hHT p w b = headWin hFT p w b)
    (h₁ : headWin hHT p w (b + L) = headWin hFT p w (b + L))
    (g : (PowerSeries CohField)ˣ)
    (gH : ∀ k ≤ w, (wholePhysicalCoframeCap (cellProfile H).2 hHT).coefficients k =
      PowerSeries.coeff k (g : PowerSeries CohField))
    (gF : ∀ k ≤ w, (wholePhysicalCoframeCap (cellProfile F).2 hFT).coefficients k =
      PowerSeries.coeff k (g : PowerSeries CohField)) :
    ∀ i ≤ L, headWin hHT p w (b + i) = headWin hFT p w (b + i) ∧
      ∀ x : Fin (w + 1),
        Xw H (((b + i) * p + 0 + x.val : ℕ) : ℤ) = Xw F (((b + i) * p + 0 + x.val : ℕ) : ℤ) ∧
        Yw H (((b + i) * p + 0 + x.val : ℕ) : ℤ) = Yw F (((b + i) * p + 0 + x.val : ℕ) : ℤ) := by
  intro i hi
  have hup := cells_run_upper_zero hF hH hwhole hFT hFrT hHT hHrT hp hb hsz hfree hF₁ hF₂ h₀ h₁
    i hi
  have hg : b + i = 1 ∨ (b ≤ b + i ∧ b + i ≤ b + L) := Or.inr ⟨by omega, by omega⟩
  have hsz' : (b + i) * p + 0 + (w + 1) ≤ n + 1 :=
    le_trans (by have := Nat.mul_le_mul_right p (show b + i ≤ b + L by omega); omega) hsz
  obtain ⟨WH, hWH, hQH⟩ := free_window_board (by omega) hp hH hHT hsz' g gH (hfree _ hg).1
  obtain ⟨WF, hWF, hQF⟩ := free_window_board (by omega) hp hF hFT hsz' g gF (hfree _ hg).2.2.1
  have hlow : ((capSeriesGauge w g : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField)).IsLowerTriangular := by
    intro u v huv
    change Shields.toeplitzLower (fun k => PowerSeries.coeff k (g : PowerSeries CohField)) (w + 1) u v = 0
    rw [Shields.toeplitzLower_apply, ite_eq_right (not_le.mpr (show u.val < v.val from huv))]
  obtain ⟨hr, hc, hP⟩ := gapBoard_eq_of_upper WH WF (capSeriesGauge w g) (capSeriesGauge w g) hlow hlow
    (fun u v huv => by
      have := hup u v (by exact_mod_cast huv)
      rw [Matrix.sub_apply, hQH, hQF] at this
      exact sub_eq_zero.mp this)
  refine ⟨?_, fun x => ?_⟩
  · rw [hQH, hQF, hP]
  · have h1 := hWH x
    have h2 := hWF x
    rw [hr, hc] at h1
    have hspH : (span H : ℤ) = n + 1 := by
      rw [SkewRibbonPeriod.span_eq_xi_zero hH, hHT]; rfl
    have hspF : (span F : ℤ) = n + 1 := by
      rw [SkewRibbonPeriod.span_eq_xi_zero hF, hFT]; rfl
    have hxle : (((b + i) * p + 0 + x.val : ℕ) : ℤ) ≤ n + 1 := by
      have := x.isLt
      have h3 : (b + i) * p + 0 + x.val + 1 ≤ n + 1 := by omega
      exact_mod_cast (by omega : (b + i) * p + 0 + x.val ≤ n + 1)
    have bit (D : Diagram) (hD : IsConnectedSkew D) (hs : (span D : ℤ) = n + 1) (f : Diagram → ℤ → ℤ)
        (hf : ∀ k : ℤ, 0 ≤ k → k ≤ span D → f D k = 0 ∨ f D k = 1) :
        f D (((b + i) * p + 0 + x.val : ℕ) : ℤ) = 0 ∨ f D (((b + i) * p + 0 + x.val : ℕ) : ℤ) = 1 :=
      hf _ (by positivity) (by rw [hs]; exact hxle)
    have bitXH := bit H hH hspH Xw (fun k h1 h2 => Xw_bit hH h1 h2)
    have bitXF := bit F hF hspF Xw (fun k h1 h2 => Xw_bit hF h1 h2)
    have bitYH := bit H hH hspH Yw (fun k h1 h2 => Yw_bit hH h1 h2)
    have bitYF := bit F hF hspF Yw (fun k h1 h2 => Yw_bit hF h1 h2)
    constructor
    · have a1 := h1.1.symm.trans h2.1
      omega
    · have a1 := h1.2.symm.trans h2.2
      omega

end SkewRestorationBash
