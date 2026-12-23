/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.CellsWindowRecognition
import SkewRestorationBash.Exit.CellsRunAssembly

/-!
# From an upper-zero node to the words of the mate

At a grid free in the mate and in the source, the two head windows are the normalized inverses of
weak boards whose flags are the actual words (`free_window_board`).  If the difference of the two
windows has no entry on or above the diagonal, the two boards have the same flags
(`gapBoard_eq_of_upper`), so the mate's words at the positions of the grid are those of the source.
`run_words_of_ingredients` composes this with the run theorem: every node of a run whose
ingredients are given has the source's words.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction
open SkewCoframeRigidity.Coframe (CohField)

/-- **Words of one node.**  A free node of the mate and of the source with no entry of the window
difference on or above the diagonal has the source's window and the source's words. -/
theorem node_words_eq_of_upper {F H : Diagram} {n p w g : ℕ}
    (hF : IsConnectedSkew F) (hH : IsConnectedSkew H)
    (hFT : (cellProfile F).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hHT : (cellProfile H).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hp : 0 < p) (hg1 : 1 ≤ g) (hsz : g * p + 0 + (w + 1) ≤ n + 1)
    (hfH : FreeAt H p w g) (hfF : FreeAt F p w g)
    (gs : (PowerSeries CohField)ˣ)
    (gH : ∀ k ≤ w, (wholePhysicalCoframeCap (cellProfile H).2 hHT).coefficients k =
      PowerSeries.coeff k (gs : PowerSeries CohField))
    (gF : ∀ k ≤ w, (wholePhysicalCoframeCap (cellProfile F).2 hFT).coefficients k =
      PowerSeries.coeff k (gs : PowerSeries CohField))
    (hup : ∀ x y : Fin (w + 1), x.val ≤ y.val →
      (headWin hHT p w g - headWin hFT p w g) x y = 0) :
    headWin hHT p w g = headWin hFT p w g ∧
      ∀ x : Fin (w + 1),
        Xw H ((g * p + 0 + x.val : ℕ) : ℤ) = Xw F ((g * p + 0 + x.val : ℕ) : ℤ) ∧
        Yw H ((g * p + 0 + x.val : ℕ) : ℤ) = Yw F ((g * p + 0 + x.val : ℕ) : ℤ) := by
  obtain ⟨WH, hWH, hQH⟩ := free_window_board hg1 hp hH hHT hsz gs gH hfH
  obtain ⟨WF, hWF, hQF⟩ := free_window_board hg1 hp hF hFT hsz gs gF hfF
  have hlow : ((capSeriesGauge w gs : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField)).IsLowerTriangular := by
    intro u v huv
    change Shields.toeplitzLower (fun k => PowerSeries.coeff k (gs : PowerSeries CohField)) (w + 1) u v = 0
    rw [Shields.toeplitzLower_apply, ite_eq_right (not_le.mpr (show u.val < v.val from huv))]
  obtain ⟨hr, hc, hP⟩ := gapBoard_eq_of_upper WH WF (capSeriesGauge w gs) (capSeriesGauge w gs) hlow hlow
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
    have hxle : ((g * p + 0 + x.val : ℕ) : ℤ) ≤ n + 1 := by
      have := x.isLt
      exact_mod_cast (by omega : g * p + 0 + x.val ≤ n + 1)
    have bit (D : Diagram) (hD : IsConnectedSkew D) (hs : (span D : ℤ) = n + 1) (f : Diagram → ℤ → ℤ)
        (hf : ∀ k : ℤ, 0 ≤ k → k ≤ span D → f D k = 0 ∨ f D k = 1) :
        f D ((g * p + 0 + x.val : ℕ) : ℤ) = 0 ∨ f D ((g * p + 0 + x.val : ℕ) : ℤ) = 1 :=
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

/-- **A run with its ingredients has the source's words at every node.**  `X` is the run, with zero
exterior values; the entering, exit, interior-edge and same-index equations at every shift `d < w`
(the entering and exit ones under the ceiling `d`) and the corner entries give no entry on or above
the diagonal at any node, and every node, free in the mate and the source, has the source's window
and words. -/
theorem run_words_of_ingredients {F H : Diagram} {n p w ℓ r : ℕ}
    (hF : IsConnectedSkew F) (hH : IsConnectedSkew H)
    (hFT : (cellProfile F).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hHT : (cellProfile H).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hp : 0 < p) (hℓ : 1 ≤ ℓ)
    (hsz : ∀ j, 1 ≤ j → j ≤ r → (ℓ + j) * p + 0 + (w + 1) ≤ n + 1)
    (hfH : ∀ j, 1 ≤ j → j ≤ r → FreeAt H p w (ℓ + j))
    (hfF : ∀ j, 1 ≤ j → j ≤ r → FreeAt F p w (ℓ + j))
    (gs : (PowerSeries CohField)ˣ)
    (gH : ∀ k ≤ w, (wholePhysicalCoframeCap (cellProfile H).2 hHT).coefficients k =
      PowerSeries.coeff k (gs : PowerSeries CohField))
    (gF : ∀ k ≤ w, (wholePhysicalCoframeCap (cellProfile F).2 hFT).coefficients k =
      PowerSeries.coeff k (gs : PowerSeries CohField))
    (X : ℕ → Matrix (Fin (w + 1)) (Fin (w + 1)) CohField)
    (hX : ∀ j, 1 ≤ j → j ≤ r → X j = headWin hHT p w (ℓ + j) - headWin hFT p w (ℓ + j))
    (ρ : ℕ → CohField) (Kd K'd : ℕ → Matrix (Fin (w + 1)) (Fin (w + 1)) CohField)
    (h0 : X 0 = 0) (hr : X (r + 1) = 0)
    (hent : ∀ d < w, (∀ j ≤ r + 1, ∀ a b : Fin (w + 1), a.val + (d + 1) ≤ b.val → X j a b = 0) →
      1 ≤ r → X 1 * Kd d = 0)
    (hexit : ∀ d < w, (∀ j ≤ r + 1, ∀ a b : Fin (w + 1), a.val + (d + 1) ≤ b.val → X j a b = 0) →
      1 ≤ r → K'd d * X r = 0)
    (hint : ∀ d < w, ∀ j, 1 ≤ j → j < r → pairedRiccati (Kd d) (K'd d)
      (ordinaryStrideShift CohField (w + 1) d - ρ d • ordinaryStrideShift CohField (w + 1) w)
      (X (j + 1)) (X j) = 0)
    (hsame : ∀ d < w, ∀ j ≤ r, pairedRiccati (Kd d) (K'd d)
      (ordinaryStrideShift CohField (w + 1) d - ρ d • ordinaryStrideShift CohField (w + 1) w)
      (X (j + 1)) (X (j + 1)) = 0)
    (hcorner : ∀ j ≤ r + 1, X j 0 (Fin.last w) = 0) :
    ∀ j, 1 ≤ j → j ≤ r →
      headWin hHT p w (ℓ + j) = headWin hFT p w (ℓ + j) ∧
      ∀ x : Fin (w + 1),
        Xw H (((ℓ + j) * p + 0 + x.val : ℕ) : ℤ) = Xw F (((ℓ + j) * p + 0 + x.val : ℕ) : ℤ) ∧
        Yw H (((ℓ + j) * p + 0 + x.val : ℕ) : ℤ) = Yw F (((ℓ + j) * p + 0 + x.val : ℕ) : ℤ) := by
  intro j hj1 hjr
  have hup := run_upper_zero_of_ingredients X r ρ Kd K'd h0 hr hent hexit hint hsame hcorner
    j (by omega)
  exact node_words_eq_of_upper hF hH hFT hHT hp (by omega) (hsz j hj1 hjr) (hfH j hj1 hjr)
    (hfF j hj1 hjr) gs gH gF (fun x y hxy => by
      rw [← hX j hj1 hjr]; exact hup x y (by exact_mod_cast hxy))

end SkewRestorationBash
