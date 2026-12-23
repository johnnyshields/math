/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.MultipleResidueRun
import SkewRestorationBash.Exit.MultiplePrefixZero
import SkewRestorationBash.Exit.MultipleEdgeDerivations
import SkewRestorationBash.MaximalPacketProjection
import SkewRestorationBash.SameChildWholeStencil

/-!
# The readings of a gap window as data of the paired edge equation

A reading is a negative inverse `P` of a retained board of the raw Toeplitz matrix, with its
Riccati equation, in the Toeplitz gauge of its creation column.  The two fields `left` and `right`
of `ReadingData` are the two genuine square cuts of the board, at the start of the first window and
at the end of the second; the creation column is normalized when the first coordinate is not a
retained column.  This module builds the reading from a retained board and those two cuts.
-/

open scoped Matrix

namespace SkewRestorationBash

open Shields
open SkewCornerDescent.Matrix SkewCornerDescent.Matrix.SelectedCoordinate

section Generic

variable {R K : Type*} [CommSemiring R] [CommRing K] [Algebra R K]

/-- A Toeplitz gauge is lower triangular. -/
theorem toeplitzGaugeUnit_lower {g : ℕ → K} {n : ℕ} (g0 : g 0 = 1) :
    ((toeplitzGaugeUnit n g0 : (Matrix (Fin n) (Fin n) K)ˣ) : Matrix (Fin n) (Fin n) K).IsLowerTriangular := by
  intro i j hij
  have hij' : (i : ℕ) < (j : ℕ) := hij
  change toeplitzLower g n i j = 0
  rw [toeplitzLower_apply, if_neg (by omega)]

/-- **A reading from a board with two genuine cuts.**  The two cuts of the negative inverse `P`, at
the start of the first window and at the end of the second, are the `left` and `right` fields. -/
noncomputable def ReadingData.ofCuts {δ : Derivation R K K} {h : ℕ → K} {N a m ell : ℕ}
    (ha : a + m ≤ N) (hb : a + ell + m ≤ N) (g : ℕ → K) (g0 : g 0 = 1)
    (P : Matrix (Fin N) (Fin N) K)
    (riccati : matrixDerivative δ P = P * matrixDerivative δ (toeplitzLower h N) * P)
    (hcutA : HasPhysicalInverseCut P a) (hcutB : HasPhysicalInverseCut P (a + ell + m))
    (hpre : ∀ r < ell, convCoeff (recipCoeff g) (fun k => δ (g k)) r = 0) :
    ReadingData R K δ h N a m ell ha hb where
  g := g
  g0 := g0
  P := P
  riccati := riccati
  left := fun k j hk => by
    have hc := normalized_physical_cut (toeplitzGaugeUnit N g0) (toeplitzGaugeUnit_lower g0) P hcutA
    refine hc k (strideWindow ha j) hk ?_
    change a ≤ a + j.val
    omega
  right := fun i k hk => by
    have hc := normalized_physical_cut (toeplitzGaugeUnit N g0) (toeplitzGaugeUnit_lower g0) P hcutB
    refine hc (strideWindow hb i) k ?_ hk
    change a + ell + i.val < a + ell + m
    have := i.isLt
    omega
  prefix_zero := hpre

end Generic

section Residue

variable {Y : CornerGluing.Diagram} {hY : CornerGluing.IsConnectedSkew Y}
  (c : SelectedCoordinate Y hY)

-- The matrix identities use the algebra-induced module, independently of the rational residue
-- construction's choice of scalar action.
noncomputable local instance (priority := 1100) readingIntModule
    {K : Type*} [CommRing K] [Algebra ℤ K] : Module ℤ K := Algebra.toModule

/-- A rational derivation of the residue field is an integer derivation with the same values. -/
noncomputable def residueIntDeriv (N : ℕ+)
    (δ : Derivation ℚ (OtherField N) (OtherField N)) :
    Derivation ℤ (OtherField N) (OtherField N) := by
  let K := OtherField N
  let f : K →+ K := δ.toLinearMap.toAddMonoidHom
  exact
    { toFun := f
      map_add' := f.map_add
      map_smul' := by
        intro q x
        rw [RingHom.id_apply]
        have hsource := int_smul_eq_zsmul
          ((inferInstance : Algebra ℤ (OtherField N)).toModule) q x
        have htarget := int_smul_eq_zsmul (readingIntModule (K := OtherField N)) q (f x)
        exact (congrArg f hsource).trans ((map_zsmul f q x).trans htarget.symm)
      map_one_eq_zero' := δ.map_one_eq_zero'
      leibniz' := δ.leibniz' }

theorem residueIntDeriv_apply (N : ℕ+) (δ : Derivation ℚ (OtherField N) (OtherField N))
    (x : OtherField N) : residueIntDeriv N δ x = δ x := rfl

/-- **The Riccati equation of a retained residue board.** -/
theorem residue_board_riccati {N : ℕ} {I C : Type*} [Fintype I] [Fintype C] [DecidableEq I]
    [DecidableEq C] (δ : Derivation ℤ (OtherField c.top) (OtherField c.top))
    (rows : I ↪ Fin N) (cols : C ↪ Fin N) (B : Matrix C I (OtherField c.top))
    (hAB : (residuePhysicalRawMatrix c N).submatrix rows cols * B = 1)
    (hBA : B * (residuePhysicalRawMatrix c N).submatrix rows cols = 1) :
    matrixDerivative δ (embeddedNegativeInverse rows cols B) =
      embeddedNegativeInverse rows cols B *
        matrixDerivative δ (Shields.toeplitzLower (residuePhysicalLetters c) N) *
        embeddedNegativeInverse rows cols B :=
  embedded_negative_inverse_derivative δ rows cols (residuePhysicalRawMatrix c N) B hAB hBA

/-- **The contraction of a retained residue board.** -/
theorem residue_board_contract {N : ℕ} {I C : Type*} [Fintype I] [Fintype C] [DecidableEq I]
    [DecidableEq C] (rows : I ↪ Fin N) (cols : C ↪ Fin N) (B : Matrix C I (OtherField c.top))
    (hAB : (residuePhysicalRawMatrix c N).submatrix rows cols * B = 1) :
    embeddedNegativeInverse rows cols B * Shields.toeplitzLower (residuePhysicalLetters c) N *
        embeddedNegativeInverse rows cols B = -embeddedNegativeInverse rows cols B :=
  embedded_negative_inverse_contract rows cols (residuePhysicalRawMatrix c N) B hAB

/-- The matched edge derivation, as an integer derivation. -/
theorem edge_shift_derivation_int (p m q : ℕ) (hp : 0 < p) (hm : m ≤ p)
    (hpt : 2 * p ≤ (c.top : ℕ)) :
    ∃ δ : Derivation ℤ (OtherField c.top) (OtherField c.top),
      (∀ r < p, δ (residuePhysicalLetters c r) = 0) ∧
      Shields.toeplitzLower (fun r => δ (residuePhysicalLetters c (p + r))) m =
        ordinaryStrideShift (OtherField c.top) m q := by
  obtain ⟨δ, h1, h2⟩ := edge_shift_derivation c p m q hp hm hpt
  exact ⟨residueIntDeriv c.top δ, h1, h2⟩

/-- The matched same-index derivation at `q ≥ 1`, as an integer derivation. -/
theorem self_shift_derivation_int (m q : ℕ) (hq : 0 < q) (hm : m ≤ (c.top : ℕ)) :
    ∃ δ : Derivation ℤ (OtherField c.top) (OtherField c.top),
      Shields.toeplitzLower (fun r => δ (residuePhysicalLetters c (0 + r))) m =
        ordinaryStrideShift (OtherField c.top) m q := by
  obtain ⟨δ, h⟩ := self_shift_derivation c m q hq hm
  exact ⟨residueIntDeriv c.top δ, h⟩

/-- The Euler derivation on the low letters, as an integer derivation. -/
theorem euler_low_derivation_int (M : ℕ) (hM : M ≤ (c.top : ℕ)) :
    ∃ δ : Derivation ℤ (OtherField c.top) (OtherField c.top),
      ∀ r : ℕ, 1 ≤ r → r < M → δ (residuePhysicalLetters c r) = residuePhysicalLetters c r := by
  obtain ⟨δ, h⟩ := exists_euler_low_derivation c M hM
  exact ⟨residueIntDeriv c.top δ, h⟩

end Residue

end SkewRestorationBash
