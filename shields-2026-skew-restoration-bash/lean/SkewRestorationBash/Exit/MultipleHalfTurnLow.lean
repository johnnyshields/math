/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.MultipleHalfTurnReading
import SkewRestorationBash.Exit.MultipleWindowOfCuts
import SkewRestorationBash.Exit.MultiplePrefixZero

/-!
# The prefix condition of the second reading

The first `p` coefficients of the creation column of the half-turned board are the coefficients of
its first-period window, whose lower-field membership is killed by a chart derivative along an index
at least `p` (`chart_deriv_creation_low_zero`).  The window of the half-turned board at start `0` and
length `p` exists when the half-turned board has a square cut at `p`, that is when the original board
has a square cut at `N + 1 - p` (the beginning of its last period): the square cut of the half-turned
flags at `q` is the square cut of the original at `N + 1 - q`.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewCornerDescent.Matrix CornerGluing

/-- A square cut at `L` of the flags is a square cut at `N + 1 - L` of the half-turned flags. -/
theorem hasSquareCutBefore_halfTurn {N m : ℕ} (rows cols rowsRot colsRot : Fin m ↪ Fin (N + 1))
    (hr : ∀ i, (rowsRot i).val = N - (cols i.rev).val)
    (hc : ∀ i, (colsRot i).val = N - (rows i.rev).val) (L : ℕ) (hL : L ≤ N + 1)
    (h : HasSquareCutBefore (fun i => (rows i).val) (fun i => (cols i).val) L) :
    HasSquareCutBefore (fun i => (rowsRot i).val) (fun i => (colsRot i).val) (N + 1 - L) := by
  intro i
  have h1 : (rows i.rev).val < L ↔ (cols i.rev).val < L := h i.rev
  show (rowsRot i).val < N + 1 - L ↔ (colsRot i).val < N + 1 - L
  have a1 := (rows i.rev).isLt
  have a2 := (cols i.rev).isLt
  rw [hr i, hc i]
  constructor <;> intro hlt <;> omega

/-- **The reading of the half-turned board with the prefix condition derived.**  As
`halfTurnReading`, with `hlow` produced from `chart_deriv_creation_low_zero` on the first-period
window of the half-turned board, for a chart derivative along an index `jj ≥ p` and `ell ≤ p`.  The
inputs are the square cut of the original board at `N + 1 - p` (the start of its last period) and the
physical cuts of the reading. -/
noncomputable def halfTurnReadingAt {Y : Diagram} {hY : IsConnectedSkew Y} (c : SelectedCoordinate Y hY)
    {k : ℕ} (P : Profile k) {p a m ell : ℕ} (hp : 0 < p) (hpK : p ≤ (c.top : ℕ))
    (jj : ℕ+) (hjj : p ≤ (jj : ℕ)) (hell : ell ≤ p) (hpN : p ≤ (P.topVar : ℕ) + 1)
    (hb : a + ell + m ≤ (P.topVar : ℕ) + 1)
    (B : Matrix (Fin k) (Fin k) (OtherField c.top))
    (hAB : (residuePhysicalRawMatrix c ((P.topVar : ℕ) + 1)).submatrix (properRowsEmb P)
      (properColsEmb P) * B = 1)
    (hsq : HasSquareCutBefore (fun i => (properRowsEmb P i).val) (fun i => (properColsEmb P i).val)
      ((P.topVar : ℕ) + 1 - p))
    (hcutA : HasPhysicalInverseCut (embeddedNegativeInverse (properRowsEmb P) (properColsEmb P) B) a)
    (hcutB : HasPhysicalInverseCut (embeddedNegativeInverse (properRowsEmb P) (properColsEmb P) B)
      (a + ell + m)) :
    ReadingData ℤ (OtherField c.top) (residueIntDeriv c.top (residueChartDeriv c.top jj))
      (residuePhysicalLetters c) ((P.topVar : ℕ) + 1)
      ((P.topVar : ℕ) + 1 - (a + ell + m)) m ell (by omega) (by omega) :=
  halfTurnReading c P _ hb B hAB hcutA hcutB (fun j hj => by
    have hexp := halfTurn_explicit (residuePhysicalRawMatrix c ((P.topVar : ℕ) + 1))
      (fun x y => residuePhysicalRawMatrix_persymm c (P.topVar : ℕ) x y)
      (properRowsEmb P) (properColsEmb P) (properRowsRot P) (properColsRot P)
      (properRowsRot_val P) (properColsRot_val P) B hAB
    have hsqRot := hasSquareCutBefore_halfTurn (properRowsEmb P) (properColsEmb P)
      (properRowsRot P) (properColsRot P) (properRowsRot_val P) (properColsRot_val P)
      ((P.topVar : ℕ) + 1 - p) (by omega) hsq
    have e : (P.topVar : ℕ) + 1 - ((P.topVar : ℕ) + 1 - p) = p := by omega
    rw [e] at hsqRot
    have h0 : HasSquareCutBefore (fun i => (properRowsRot P i).val)
        (fun i => (properColsRot P i).val) 0 := fun i => by simp
    let W := residueWindowOfCuts c (properRowsRot P) (properColsRot P)
      (B.submatrix Fin.rev Fin.rev).transpose hexp.1 hexp.2.1 (a := 0) (len := p)
      (by omega) h0 (by simpa using hsqRot)
    exact chart_deriv_creation_low_zero c W rfl hp hpK (Nat.succ_pos _) jj hjj j (by omega))

end SkewRestorationBash
