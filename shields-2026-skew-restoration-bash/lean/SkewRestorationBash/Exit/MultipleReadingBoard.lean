/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.MultipleReadings
import SkewRestorationBash.UpperRecognition
import SkewRestorationBash.Exit.OneTailEmbeddedEntry
import SkewRestorationBash.Exit.MultiplePrefixZero

/-!
# The reading of a retained residue board

A retained board of the raw matrix of the residue letters, with the output flag zero absent and two
genuine cuts, is a `ReadingData`: its gauge is the Toeplitz gauge of the coefficients of its own
creation column, its Riccati equation is the derivative of the embedded negative inverse, and the
prefix condition on the connection is the vanishing of the derivation on the first `ell`
coefficients.
-/

open scoped Matrix

namespace SkewRestorationBash

open Shields SkewCornerDescent.Matrix

section Board

-- The matrix identities use the algebra-induced module, independently of the rational residue
-- construction's choice of scalar action.
noncomputable local instance (priority := 1100) boardIntModule
    {K : Type*} [CommRing K] [Algebra ℤ K] : Module ℤ K := Algebra.toModule

variable {X : CornerGluing.Diagram} {hX : CornerGluing.IsConnectedSkew X}
  (c : SelectedCoordinate X hX)

/-- The coefficients of the creation column of a retained residue board. -/
noncomputable def boardSeries {n : ℕ} {I C : Type*} [Fintype I] [Fintype C] [DecidableEq I]
    (rows : I ↪ Fin (n + 1)) (cols : C ↪ Fin (n + 1)) (B : Matrix C I (OtherField c.top)) :
    ℕ → OtherField c.top :=
  columnCoefficients (creationColumn (embeddedNegativeInverse rows cols B)
    (toeplitzLower (residuePhysicalLetters c) (n + 1)) (Pi.single 0 1))

/-- The creation column of a board without the output flag zero starts with `1`. -/
theorem boardSeries_zero {n : ℕ} {I C : Type*} [Fintype I] [Fintype C] [DecidableEq I]
    (rows : I ↪ Fin (n + 1)) (cols : C ↪ Fin (n + 1)) (B : Matrix C I (OtherField c.top))
    (hz : 0 ∉ Set.range cols) : boardSeries c rows cols B 0 = 1 := by
  have hv : ((embeddedNegativeInverse rows cols B) *ᵥ
      (toeplitzLower (residuePhysicalLetters c) (n + 1) *ᵥ Pi.single 0 1)) 0 = 0 := by
    rw [Matrix.mulVec, dotProduct]
    exact Finset.sum_eq_zero fun j _ => by rw [embeddedNegativeInverse_apply_of_notMem_cols rows cols B hz, zero_mul]
  have hz0 : (⟨0, Nat.zero_lt_succ n⟩ : Fin (n + 1)) = 0 := Fin.ext rfl
  unfold boardSeries
  rw [columnCoefficients, dite_eq_left (Nat.zero_lt_succ n), hz0]
  let e : Fin (n + 1) → OtherField c.top := Pi.single 0 1
  change e 0 + ((embeddedNegativeInverse rows cols B) *ᵥ
    (toeplitzLower (residuePhysicalLetters c) (n + 1) *ᵥ e)) 0 = 1
  rw [hv, add_zero]
  simp [e]

/-- **The reading of a retained residue board.** -/
noncomputable def residueReading (δ : Derivation ℤ (OtherField c.top) (OtherField c.top))
    {n a m ell : ℕ} (ha : a + m ≤ n + 1) (hb : a + ell + m ≤ n + 1) {I C : Type*} [Fintype I]
    [Fintype C] [DecidableEq I] [DecidableEq C] (rows : I ↪ Fin (n + 1)) (cols : C ↪ Fin (n + 1))
    (B : Matrix C I (OtherField c.top))
    (hAB : (residuePhysicalRawMatrix c (n + 1)).submatrix rows cols * B = 1)
    (hBA : B * (residuePhysicalRawMatrix c (n + 1)).submatrix rows cols = 1)
    (hz : 0 ∉ Set.range cols)
    (hcutA : HasPhysicalInverseCut (embeddedNegativeInverse rows cols B) a)
    (hcutB : HasPhysicalInverseCut (embeddedNegativeInverse rows cols B) (a + ell + m))
    (hlow : ∀ k < ell, δ (boardSeries c rows cols B k) = 0) :
    ReadingData ℤ (OtherField c.top) δ (residuePhysicalLetters c) (n + 1) a m ell ha hb :=
  ReadingData.ofCuts ha hb (boardSeries c rows cols B) (boardSeries_zero c rows cols B hz)
    (embeddedNegativeInverse rows cols B) (residue_board_riccati c δ rows cols B hAB hBA)
    hcutA hcutB (prefix_zero_of_low _ _ ell hlow)

/-- The reading's normalized inverse is the board's, in the Toeplitz gauge of its own series. -/
theorem residueReading_Q (δ : Derivation ℤ (OtherField c.top) (OtherField c.top))
    {n a m ell : ℕ} (ha : a + m ≤ n + 1) (hb : a + ell + m ≤ n + 1) {I C : Type*} [Fintype I]
    [Fintype C] [DecidableEq I] [DecidableEq C] (rows : I ↪ Fin (n + 1)) (cols : C ↪ Fin (n + 1))
    (B : Matrix C I (OtherField c.top)) hAB hBA hz hcutA hcutB hlow :
    (residueReading c δ ha hb rows cols B hAB hBA hz hcutA hcutB hlow).Q =
      normalizedInverse (toeplitzGaugeUnit (n + 1) (boardSeries_zero c rows cols B hz))
        (embeddedNegativeInverse rows cols B) := rfl

/-- **The reading of the board of a first-period window, for a chart derivative of index at least
the period.**  The window of length `p` at start `0` of the board supplies the lower-field
membership of the first `p` creation coefficients, which the chart derivative along an index
`≥ p` kills, so the prefix condition holds for every `ell ≤ p`. -/
noncomputable def residueReadingAt {p n a m ell : ℕ} (hp : 0 < p) (hpK : p ≤ (c.top : ℕ))
    (jj : ℕ+) (hjj : p ≤ (jj : ℕ)) (hell : ell ≤ p) (ha : a + m ≤ n + 1)
    (hb : a + ell + m ≤ n + 1) {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I]
    [DecidableEq J] {r s : J ↪ Fin p} (W : ResidueChildWindow c (n + 1) p I J r s)
    (h0 : W.start = 0) (hz : 0 ∉ Set.range W.cols)
    (hcutA : HasPhysicalInverseCut (embeddedNegativeInverse W.rows W.cols W.inverse) a)
    (hcutB : HasPhysicalInverseCut (embeddedNegativeInverse W.rows W.cols W.inverse)
      (a + ell + m)) :
    ReadingData ℤ (OtherField c.top) (residueIntDeriv c.top (residueChartDeriv c.top jj))
      (residuePhysicalLetters c) (n + 1) a m ell ha hb :=
  residueReading c _ ha hb W.rows W.cols W.inverse W.raw_mul_inverse W.inverse_mul_raw hz hcutA
    hcutB (fun k hk => chart_deriv_creation_low_zero c W h0 hp hpK (Nat.succ_pos n) jj hjj k
      (by omega))

end Board

end SkewRestorationBash
