-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/AdjDiffNeutral.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/AdjDiffNeutral.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/AdjDiffNeutral.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.AdjugateCoeffs
import SkewRibbonRecognition.Children.StationaryPrefixId
import SkewRibbonRecognition.Endpoints.LeftCoframeBridge
import SkewRibbonRecognition.Cofaces.NeutralLetter
import SkewRibbonRecognition.Endpoints.FirstGradeDiagonals

/-!
# The adjugate difference of a profile and its half-turn is `adjDiff` of the two coframes

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:stationary-packet`
(`𝒜_V(j,k) = κ G_k C_{M-j}`, `𝒜_{V^*}(j,k) = κ C_k G_{M-j}`): for a profile `P` and its half-turn
`P.rotate`, at letters with `det = 0` and invertible proper blocks, the difference of the two
absolute adjugates is `adjDiff κ M G G'` with `G`, `G'` the right coframes of `P` and `P.rotate`
(the left coframe of each is the right coframe of the other).

* `absAdjSpec_zero_of_absent`, `absAdjSpec_diff_eq_adjDiff`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewCofactorIndependence SkewCoframeRigidity SkewCoframeRigidity.Coframe
  SkewCoframeRigidity.FixedCap SkewRibbonRecognition.Comparison Endpoints Matrix Polynomial

variable {L : Type*} [Field L] [CharZero L] {n : ℕ}

theorem xi_pos' (P : Profile n) (i : Fin (n + 1)) : 0 < P.xi i := by
  have h1 := P.xi_sub_zeta i
  have h2 := P.r_pos i
  have h3 := zeta_nonneg P i
  omega

theorem absAdjSpec_zero_of_row (h : ℕ → L) (P : Profile n) (j k : ℤ) (hx : ¬ ∃ i, P.xi i = j) :
    absAdjSpec h P j k = 0 := by
  classical
  unfold absAdjSpec; rw [dif_neg hx]

theorem absAdjSpec_zero_of_col (h : ℕ → L) (P : Profile n) (j k : ℤ) (hy : ¬ ∃ l, P.zeta l = k) :
    absAdjSpec h P j k = 0 := by
  classical
  unfold absAdjSpec
  by_cases hx : ∃ i, P.xi i = j
  · rw [dif_pos hx, dif_neg hy]
  · rw [dif_neg hx]

/-- Outside the box `[0, M]²` the absolute adjugate entry is zero. -/
theorem absAdjSpec_zero_outside (h : ℕ → L) (P : Profile n) (M : ℤ) (hM : P.xi 0 = M) (j k : ℤ)
    (hout : j < 0 ∨ M < j ∨ k < 0 ∨ M < k) : absAdjSpec h P j k = 0 := by
  have hxi : ∀ i, 0 < P.xi i ∧ P.xi i ≤ M := fun i =>
    ⟨xi_pos' P i, hM ▸ P.xi_strictAnti.antitone (Fin.zero_le i)⟩
  have hze : ∀ i, 0 ≤ P.zeta i ∧ P.zeta i < M := fun i =>
    ⟨zeta_nonneg P i, by have := P.xi_sub_zeta i; have := P.r_pos i; have := (hxi i).2; omega⟩
  rcases hout with h1 | h1 | h1 | h1
  · exact absAdjSpec_zero_of_row h P j k (by rintro ⟨i, hi⟩; have := (hxi i).1; omega)
  · exact absAdjSpec_zero_of_row h P j k (by rintro ⟨i, hi⟩; have := (hxi i).2; omega)
  · exact absAdjSpec_zero_of_col h P j k (by rintro ⟨i, hi⟩; have := (hze i).1; omega)
  · exact absAdjSpec_zero_of_col h P j k (by rintro ⟨i, hi⟩; have := (hze i).2; omega)

/-- **The difference of the neutral adjugates of a profile and its half-turn.** -/
theorem absAdjSpec_diff_eq_adjDiff (P : Profile n) (h : ℕ → L)
    (hT : IsUnit (properMatrixOf h (betaDiagramOf P)).det)
    (hdet : (fullMatrixOf h (betaDiagramOf P)).det = 0)
    (hdet' : (fullMatrixOf h (betaDiagramOf P.rotate)).det = 0) (M : ℕ) (hM : P.xi 0 = M)
    (j k : ℤ) :
    absAdjSpec h P j k - absAdjSpec h P.rotate j k =
      SkewRibbonRecognition.adjDiff (cornerOf h (betaDiagramOf P)) M
        (fun k => (coframeOf h (betaDiagramOf P)).coeff k)
        (fun k => (coframeOf h (betaDiagramOf P.rotate)).coeff k) j k := by
  have hMr : P.rotate.xi 0 = M := by
    rw [Profile.xi_rotate, Fin.rev_zero, P.zeta_last]; omega
  have hT' : IsUnit (properMatrixOf h (betaDiagramOf P.rotate)).det := by
    rw [properDet_rotate]; exact hT
  by_cases hbox : 0 ≤ j ∧ j ≤ M ∧ 0 ≤ k ∧ k ≤ M
  · obtain ⟨h1, h2, h3, h4⟩ := hbox
    have e1 := absAdjSpec_eq_coframes P h hT hdet j k h1 (by omega) h3
    have e2 := absAdjSpec_eq_coframes P.rotate h hT' hdet' j k h1 (by omega) h3
    have hC1 : leftCoframeOf h (betaDiagramOf P) = coframeOf h (betaDiagramOf P.rotate) :=
      (leftCoframe_eq_leftCoframeOf h P hT).symm
    have hC2 : leftCoframeOf h (betaDiagramOf P.rotate) = coframeOf h (betaDiagramOf P) := by
      have := (leftCoframe_eq_leftCoframeOf h P.rotate hT').symm
      simp only [Comparison.leftCoframe, Profile.rotate_rotate] at this
      exact this
    have hk : (adjugate (fullMatrixOf h (betaDiagramOf P.rotate)) (Fin.last n) 0) =
        cornerOf h (betaDiagramOf P) := by
      rw [adjugate_last_zero_eq_corner]
      unfold cornerOf
      rw [properDet_rotate]
    rw [e1, e2, hC1, hC2, hk, hM, hMr, ← adjugate_last_zero_eq_corner]
    unfold SkewRibbonRecognition.adjDiff
    rw [if_pos ⟨h1, h2, h3, h4⟩]
    have : (P.xi 0 - j) = ((M : ℤ) - j) := by omega
    rw [hM] at e1
    simp only [hM]
    ring_nf
  · rw [SkewRibbonRecognition.adjDiff, if_neg hbox]
    have hout : j < 0 ∨ (M : ℤ) < j ∨ k < 0 ∨ (M : ℤ) < k := by omega
    rw [absAdjSpec_zero_outside h P M hM j k hout,
      absAdjSpec_zero_outside h P.rotate M hMr j k hout, sub_zero]

/-- **The identification with no loose premise.**  If the full determinant of `P` vanishes at the
letters `h`, so does that of its half-turn (they are Schur-equal), and the difference of the
neutral adjugates is `adjDiff`. -/
theorem absAdjSpec_diff_eq_adjDiff_neutral (P : Profile n) (h : ℕ → L)
    (hT : IsUnit (properMatrixOf h (betaDiagramOf P)).det)
    (hdet : (fullMatrixOf h (betaDiagramOf P)).det = 0) (M : ℕ) (hM : P.xi 0 = M)
    (j k : ℤ) :
    absAdjSpec h P j k - absAdjSpec h P.rotate j k =
      SkewRibbonRecognition.adjDiff (cornerOf h (betaDiagramOf P)) M
        (fun k => (coframeOf h (betaDiagramOf P)).coeff k)
        (fun k => (coframeOf h (betaDiagramOf P.rotate)).coeff k) j k := by
  have hs : P.schur = P.rotate.schur := (Profile.schur_rotate P).symm
  have hcoh := cohSchur_eq_of_profile hs
  have hdet' : (fullMatrixOf h (betaDiagramOf P.rotate)).det = 0 := by
    rw [← det_full_eq_of_cohSchur_eq _ _ hcoh h]; exact hdet
  exact absAdjSpec_diff_eq_adjDiff P h hT hdet hdet' M hM j k

end SkewRibbonRecognition
