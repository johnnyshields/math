/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.RibbonLiveWindowWordsProfile
import SkewRestorationBash.Exit.RibbonOrdinaryNoTailStationary

/-!
# The half-turn of a window board has the coframe of the half-turn of the mark

If the realization of a connected beta board has the closed words of a connected diagram `W` of the
same span, the half-turn of the board has the physical coframe of the half-turn of `W`.
-/

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction
open SkewCofactorIndependence (BetaDiagram)

theorem physicalCoframe_rotation_eq_of_words {m w : ℕ} (U : BetaDiagram (m + 1))
    (hU : U.Connected) (W : Diagram) (hW : IsConnectedSkew W)
    (hUw : SkewCoframeRigidity.Coframe.span U = w) (hWw : span W = w)
    (hwords : ∀ k : ℕ, k ≤ w →
      Xw (betaRealize U hU) (k : ℤ) = Xw W (k : ℤ) ∧ Yw (betaRealize U hU) (k : ℤ) = Yw W (k : ℤ)) :
    physicalCoframe U.rotation = cellPhysicalCoframe (rotate W) := by
  have hUlab : (w : ℤ) = U.row 0 - U.col (Fin.last m) := by
    have h2 := U.row_nonempty 0
    have h3 := U.col_strictAnti.antitone (Fin.zero_le (Fin.last m))
    have h5 : ((SkewCoframeRigidity.Coframe.span U : ℕ) : ℤ) = U.largestLabel := by
      unfold SkewCoframeRigidity.Coframe.span BetaDiagram.largestLabel
      omega
    rw [← hUw, h5]
    rfl
  have hV := betaRealize_connected U hU
  have hspanV : span (betaRealize U hU) = w := betaRealize_span_eq U hU hUw
  have hV' := betaRealize_connected U.rotation hU.rotation
  have hUw' : SkewCoframeRigidity.Coframe.span U.rotation = w := by
    rw [SkewCoframeRigidity.Coframe.span_rotation]; exact hUw
  have hspanV' : span (betaRealize U.rotation hU.rotation) = w := betaRealize_span_eq _ _ hUw'
  have hRW : IsConnectedSkew (rotate W) := isConnectedSkew_rotate hW
  have hspanRW : span (rotate W) = w := by rw [span_rotate]; exact hWw
  refine physicalCoframe_eq_of_words U.rotation hU.rotation (rotate W) hRW hUw' hspanRW
    (fun k hk => ?_)
  have hk0 : (0 : ℤ) ≤ k := by positivity
  have hkw : (k : ℤ) ≤ w := by exact_mod_cast hk
  have hwk : ((w - k : ℕ) : ℤ) = (w : ℤ) - k := by push_cast [Nat.cast_sub hk]; ring
  have hwk0 : (0 : ℤ) ≤ (w : ℤ) - k := by omega
  have hwk1 : (w : ℤ) - k ≤ w := by omega
  -- the words of the realization of the half-turn
  have hX : Xw (betaRealize U.rotation hU.rotation) (k : ℤ) = Yw (betaRealize U hU) ((w : ℤ) - k) := by
    have a1 := native_beta_words hV' (k := (k : ℤ)) hk0 (by rw [hspanV']; exact hkw)
    have a2 := native_beta_words hV (k := (w : ℤ) - k) hwk0 (by rw [hspanV]; exact hwk1)
    have b1 := Xw_bit hV' hk0 (by rw [hspanV']; exact hkw)
    have b2 := Yw_bit hV hwk0 (by rw [hspanV]; exact hwk1)
    have m1 := betaRealize_mem_betaX U.rotation hU.rotation (k : ℤ)
    have m2 := betaRealize_mem_betaY U hU ((w : ℤ) - k)
    have hiff : Xw (betaRealize U.rotation hU.rotation) (k : ℤ) = 1 ↔
        Yw (betaRealize U hU) ((w : ℤ) - k) = 1 := by
      rw [← a1.1, ← a2.2, m1, m2]
      constructor
      · rintro ⟨i, hi⟩
        refine ⟨i.rev, ?_⟩
        simp only [SkewCofactorIndependence.BetaDiagram.rotation_row,
          SkewCofactorIndependence.BetaDiagram.rotation_col, Fin.rev_last, Fin.rev_zero,
          Fin.rev_rev] at hi
        have : SkewCofactorIndependence.BetaDiagram.largestLabel U = (w : ℤ) := by
          unfold SkewCofactorIndependence.BetaDiagram.largestLabel; omega
        omega
      · rintro ⟨j, hj⟩
        refine ⟨j.rev, ?_⟩
        simp only [SkewCofactorIndependence.BetaDiagram.rotation_row,
          SkewCofactorIndependence.BetaDiagram.rotation_col, Fin.rev_last, Fin.rev_zero,
          Fin.rev_rev]
        have : SkewCofactorIndependence.BetaDiagram.largestLabel U = (w : ℤ) := by
          unfold SkewCofactorIndependence.BetaDiagram.largestLabel; omega
        omega
    rcases b1 with h1 | h1 <;> rcases b2 with h2 | h2
    · rw [h1, h2]
    · exact absurd (hiff.mpr h2) (by rw [h1]; decide)
    · exact absurd (hiff.mp h1) (by rw [h2]; decide)
    · rw [h1, h2]
  have hY : Yw (betaRealize U.rotation hU.rotation) (k : ℤ) = Xw (betaRealize U hU) ((w : ℤ) - k) := by
    have a1 := native_beta_words hV' (k := (k : ℤ)) hk0 (by rw [hspanV']; exact hkw)
    have a2 := native_beta_words hV (k := (w : ℤ) - k) hwk0 (by rw [hspanV]; exact hwk1)
    have b1 := Yw_bit hV' hk0 (by rw [hspanV']; exact hkw)
    have b2 := Xw_bit hV hwk0 (by rw [hspanV]; exact hwk1)
    have m1 := betaRealize_mem_betaY U.rotation hU.rotation (k : ℤ)
    have m2 := betaRealize_mem_betaX U hU ((w : ℤ) - k)
    have hiff : Yw (betaRealize U.rotation hU.rotation) (k : ℤ) = 1 ↔
        Xw (betaRealize U hU) ((w : ℤ) - k) = 1 := by
      rw [← a1.2, ← a2.1, m1, m2]
      constructor
      · rintro ⟨i, hi⟩
        refine ⟨i.rev, ?_⟩
        simp only [SkewCofactorIndependence.BetaDiagram.rotation_row,
          SkewCofactorIndependence.BetaDiagram.rotation_col, Fin.rev_last, Fin.rev_zero,
          Fin.rev_rev] at hi
        have : SkewCofactorIndependence.BetaDiagram.largestLabel U = (w : ℤ) := by
          unfold SkewCofactorIndependence.BetaDiagram.largestLabel; omega
        omega
      · rintro ⟨j, hj⟩
        refine ⟨j.rev, ?_⟩
        simp only [SkewCofactorIndependence.BetaDiagram.rotation_row,
          SkewCofactorIndependence.BetaDiagram.rotation_col, Fin.rev_last, Fin.rev_zero,
          Fin.rev_rev]
        have : SkewCofactorIndependence.BetaDiagram.largestLabel U = (w : ℤ) := by
          unfold SkewCofactorIndependence.BetaDiagram.largestLabel; omega
        omega
    rcases b1 with h1 | h1 <;> rcases b2 with h2 | h2
    · rw [h1, h2]
    · exact absurd (hiff.mpr h2) (by rw [h1]; decide)
    · exact absurd (hiff.mp h1) (by rw [h2]; decide)
    · rw [h1, h2]
  obtain ⟨hw1, hw2⟩ := hwords (w - k) (by omega)
  rw [hwk] at hw1 hw2
  have e1 : Xw (rotate W) (k : ℤ) = Yw W ((w : ℤ) - k) := by
    have := Xw_rotate_eq hW hk0 (by rw [hWw]; exact hkw)
    rwa [hWw] at this
  have e2 : Yw (rotate W) (k : ℤ) = Xw W ((w : ℤ) - k) := by
    have := Yw_rotate_eq hW hk0 (by rw [hWw]; exact hkw)
    rwa [hWw] at this
  exact ⟨by rw [hX, e1, hw2], by rw [hY, e2, hw1]⟩

end SkewRestorationBash
