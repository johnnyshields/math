-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Children/SplCoframeTop.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Children/SplCoframeTop.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Children/SplCoframeTop.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Comparison.SplAdjDiff

/-!
# The coframes do not read the top letter

For a profile `P` with top `M = P.xi 0`, the proper block and the top vector and top row of
`betaDiagramOf P` read only letters of index `< M` (rows `ξ_i < M` for `i ≥ 1`, columns `ζ_j ≥ 0`).
So changing the letter `M` leaves `coframeOf` and `leftCoframeOf` unchanged
(`coframeOf_update_top`, `leftCoframeOf_update_top`).  In particular the coframes at the landing
letters `hMix` equal those at the neutral letters `update hMix M t`.

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open SkewGluing SkewCoframeRigidity SkewCoframeRigidity.Coframe SkewCoframeRigidity.FixedCap
  Matrix Polynomial

variable {L : Type*} [Field L] {n : ℕ}

theorem letterOf_congr_lt {h h' : ℕ → L} {ℓ : ℤ} {M : ℕ} (hℓ : ℓ < M)
    (hh : ∀ m < M, h m = h' m) : letterOf h ℓ = letterOf h' ℓ := by
  unfold letterOf
  split_ifs with h0
  · rfl
  · exact hh _ (by omega)

theorem proper_lt (P : Profile n) (i j : Fin n) :
    (betaDiagramOf P).row i.succ - (betaDiagramOf P).col j.castSucc < P.xi 0 := by
  have h1 : P.xi i.succ < P.xi 0 := P.xi_strictAnti (Fin.succ_pos i)
  have h2 : 0 ≤ P.zeta j.castSucc := by
    have := P.zeta_strictAnti.antitone (Fin.le_last j.castSucc)
    rw [P.zeta_last] at this; exact this
  simp only [betaDiagramOf]
  omega

theorem coframeOf_congr_lt (P : Profile n) {h h' : ℕ → L}
    (hh : ∀ m < (P.xi 0).toNat, h m = h' m) :
    coframeOf h (betaDiagramOf P) = coframeOf h' (betaDiagramOf P) := by
  have hx0 : 0 ≤ P.xi 0 := by
    have := P.xi_sub_zeta 0; have := P.r_pos 0
    have h3 : 0 ≤ P.zeta 0 := by
      have := P.zeta_strictAnti.antitone (Fin.zero_le (Fin.last n)); rw [P.zeta_last] at this
      exact this
    omega
  have hlt : ∀ ℓ : ℤ, ℓ < P.xi 0 → letterOf h ℓ = letterOf h' ℓ := fun ℓ hℓ =>
    letterOf_congr_lt (M := (P.xi 0).toNat) (by omega) hh
  have hp : properMatrixOf h (betaDiagramOf P) = properMatrixOf h' (betaDiagramOf P) := by
    ext i j
    unfold properMatrixOf
    simp only [Matrix.of_apply]
    exact hlt _ (proper_lt P i j)
  have ht : topVecOf h (betaDiagramOf P) = topVecOf h' (betaDiagramOf P) := by
    funext i
    unfold topVecOf
    refine hlt _ ?_
    have h1 : P.xi i.succ < P.xi 0 := P.xi_strictAnti (Fin.succ_pos i)
    simp only [betaDiagramOf, P.zeta_last]
    omega
  unfold coframeOf coframeVecOf
  rw [hp, ht]

theorem coframeOf_update_top (P : Profile n) (h : ℕ → L) (t : L) :
    coframeOf (Function.update h (P.xi 0).toNat t) (betaDiagramOf P) =
      coframeOf h (betaDiagramOf P) :=
  coframeOf_congr_lt P (fun m hm => Function.update_of_ne (by omega) _ _)

theorem leftCoframeOf_congr_lt (P : Profile n) {h h' : ℕ → L}
    (hh : ∀ m < (P.xi 0).toNat, h m = h' m) :
    leftCoframeOf h (betaDiagramOf P) = leftCoframeOf h' (betaDiagramOf P) := by
  have hx0 : 0 ≤ P.xi 0 := by
    have := P.xi_sub_zeta 0; have := P.r_pos 0
    have h3 : 0 ≤ P.zeta 0 := by
      have := P.zeta_strictAnti.antitone (Fin.zero_le (Fin.last n)); rw [P.zeta_last] at this
      exact this
    omega
  have hlt : ∀ ℓ : ℤ, ℓ < P.xi 0 → letterOf h ℓ = letterOf h' ℓ := fun ℓ hℓ =>
    letterOf_congr_lt (M := (P.xi 0).toNat) (by omega) hh
  have hp : properMatrixOf h (betaDiagramOf P) = properMatrixOf h' (betaDiagramOf P) := by
    ext i j
    unfold properMatrixOf
    simp only [Matrix.of_apply]
    exact hlt _ (proper_lt P i j)
  have ht : topRowOf h (betaDiagramOf P) = topRowOf h' (betaDiagramOf P) := by
    funext j
    unfold topRowOf
    refine hlt _ ?_
    have h2 : P.zeta (Fin.last n) < P.zeta j.castSucc :=
      P.zeta_strictAnti (Fin.castSucc_lt_last j)
    simp only [betaDiagramOf]
    rw [P.zeta_last] at h2
    omega
  unfold leftCoframeOf leftVecOf
  rw [hp, ht]

theorem leftCoframeOf_update_top (P : Profile n) (h : ℕ → L) (t : L) :
    leftCoframeOf (Function.update h (P.xi 0).toNat t) (betaDiagramOf P) =
      leftCoframeOf h (betaDiagramOf P) :=
  leftCoframeOf_congr_lt P (fun m hm => Function.update_of_ne (by omega) _ _)

end SkewRibbonRecognition.Comparison
