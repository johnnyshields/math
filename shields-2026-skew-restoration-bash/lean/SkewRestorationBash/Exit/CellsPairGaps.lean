/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.CellsEntrance
import SkewRestorationBash.PureCellNativeH8
import SkewRestorationBash.OrdinaryZeroGap

/-!
# The gap laws of the native pair from the physical turn

The two native one-minus-zero differences of a pair of opposite directed reads are rank one on the
first row, and the physical turn carries each to the other.  The turn then forces both to be
multiples of the one common gap row of the paired product.
-/

namespace SkewRestorationBash

open scoped Matrix
open SkewCoframeRigidity.Coframe (CohField)

/-- The gap laws of `H8NativePairLaws` from the first-row rank-one form of the two differences and
the physical turn in each direction. -/
theorem pair_gap_laws_of_turn {w : ℕ} (L R : H8NativeRead w) (g h g' h' : (PowerSeries CohField)ˣ)
    (T : PowerSeries CohField) (hT : (↑(h * g) : PowerSeries CohField) = T)
    (hT' : (↑(h' * g') : PowerSeries CohField) = T)
    (u v : Fin (w + 1) → CohField)
    (hL : L.oneModel - L.zeroModel = Matrix.vecMulVec (Pi.single 0 1) u)
    (hR : R.oneModel - R.zeroModel = Matrix.vecMulVec (Pi.single 0 1) v)
    (hturn : ordinaryCapFrameTurn g h (R.oneModel - R.zeroModel) = L.oneModel - L.zeroModel)
    (hturn' : ordinaryCapFrameTurn g' h' (L.oneModel - L.zeroModel) = R.oneModel - R.zeroModel) :
    (∃ cL : CohField, L.oneModel - L.zeroModel = cL • h8CommonGap w T ∧
      (L.oneModel ≠ L.zeroModel → cL ≠ 0)) ∧
    (∃ cR : CohField, R.oneModel - R.zeroModel = cR • h8CommonGap w T ∧
      (R.oneModel ≠ R.zeroModel → cR ≠ 0)) := by
  obtain ⟨cL, hcL, hcL0⟩ := h8_native_paired_gap (g := g) (h := h) L.zeroModel L.oneModel
    R.zeroModel R.oneModel _ _ hL hR hturn
  obtain ⟨cR, hcR, hcR0⟩ := h8_native_paired_gap (g := g') (h := h') R.zeroModel R.oneModel
    L.zeroModel L.oneModel _ _ hR hL hturn'
  rw [hT] at hcL
  rw [hT'] at hcR
  exact ⟨⟨cL, hcL, hcL0⟩, ⟨cR, hcR, hcR0⟩⟩

/-- The initial law of the left read from the reflected terminal board.  The reflected zero table
of the right read is the turn of the left zero table, the reflected initial block is the turn of
the left initial block, and the terminal rank-one update of the reflected direction transports
to the starting reading. -/
theorem pair_left_initial_of_boards {w : ℕ} (L R : H8NativeRead w)
    (Tb : OrdinaryGapBoard (physicalRawMatrix (w + 1)))
    (hH : ordinaryCapTurn (physicalRawMatrix (w + 1)) = physicalRawMatrix (w + 1))
    (hIT : ordinaryCapTurn Tb.physicalInverse = L.initial)
    (hNN : ordinaryCapTurn R.zero.physicalInverse = L.zero.physicalInverse)
    (hg : (capSeriesGauge w L.gauge : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField) *ᵥ
        Pi.single 0 1 =
      creationColumn (ordinaryCapTurn Tb.physicalInverse) (physicalRawMatrix (w + 1))
        (Pi.single 0 1))
    (hh : (capSeriesGauge w R.gauge : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField) *ᵥ
        Pi.single (Fin.last w) 1 = Pi.single (Fin.last w) 1)
    (hr : R.zero.rows ⊆ insert (Fin.last w) Tb.rows) (hc : Tb.cols ⊆ R.zero.cols) :
    normalizedInverse (capSeriesGauge w L.gauge) L.initial = L.zeroModel -
      Matrix.vecMulVec (Pi.single 0 1)
        (((R.zeroModel *ᵥ Pi.single (Fin.last w) 1) ∘ Fin.rev) ᵥ*
          powerSeriesToeplitz w (↑(R.gauge * L.gauge) : PowerSeries CohField)) := by
  have hterm := h8_terminal_native_model (g := L.gauge) (h := R.gauge) Tb R.zero hH hg hh hr hc
  have hmodel := h8_initial_native_model_of_terminal (g := L.gauge) (h := R.gauge)
    Tb.physicalInverse L.initial R.zero.physicalInverse L.zero.physicalInverse
    (Matrix.col (normalizedInverse (capSeriesGauge w R.gauge) R.zero.physicalInverse)
      (Fin.last w) : Fin (w + 1) → CohField) hIT hNN hterm
  have hb : (R.zeroModel *ᵥ (Pi.single (Fin.last w) 1 : Fin (w + 1) → CohField)) =
      (Matrix.col (normalizedInverse (capSeriesGauge w R.gauge) R.zero.physicalInverse)
        (Fin.last w) : Fin (w + 1) → CohField) := by
    funext j
    simp [H8NativeRead.zeroModel, Matrix.col_apply]
  rw [hb]
  exact hmodel

private theorem last_row_eq_coframeRow {w : ℕ} (p : PowerSeries CohField) :
    (Pi.single (Fin.last w) 1 : Fin (w + 1) → CohField) ᵥ* powerSeriesToeplitz w p =
      coframeRow w p := by
  rw [Matrix.single_one_vecMul]
  funext j
  change Shields.toeplitzLower (fun n => PowerSeries.coeff n p) (w + 1) (Fin.last w) j =
    PowerSeries.coeff j.rev.val p
  have hj : j.val ≤ w := Nat.lt_succ_iff.mp j.isLt
  simp [hj, Fin.val_rev]

private theorem coframeColumn_one_eq {w : ℕ} :
    coframeColumn w (1 : PowerSeries CohField) = (Pi.single 0 1 : Fin (w + 1) → CohField) := by
  funext i
  by_cases hi : i = 0
  · subst i; simp [coframeColumn]
  · have hn : i.val ≠ 0 := fun h => hi (Fin.ext h)
    simp [coframeColumn, PowerSeries.coeff_one, hi, hn]

theorem common_gap_eq_tensor (w : ℕ) (T : PowerSeries CohField) :
    h8CommonGap w T = coframeTensor w 1 T := by
  unfold h8CommonGap coframeTensor
  rw [coframeColumn_one_eq, ← last_row_eq_coframeRow]
  rfl

/-- The gap laws of the native pair from the literal caps of the two directions: the live (one)
and zero boards of each read differ from the cap by one row and one column, and the whole turn
carries the boards of one direction to the other. -/
theorem pair_gap_laws_of_literal_caps {w : ℕ} (L R : H8NativeRead w)
    {capL capR : OrdinaryGapBoard (physicalRawMatrix (w + 1))} {sL tL sR tR : Fin (w + 1)}
    (hdL : capL.IsLiteralOrdinaryCap L.one L.zero sL tL)
    (hdR : capR.IsLiteralOrdinaryCap R.one R.zero sR tR)
    (T : PowerSeries CohField) (χ : CohField) (hχ : χ ≠ 0)
    (hT : (L.gauge : PowerSeries CohField) * (R.gauge : PowerSeries CohField) = T)
    (hg0 : PowerSeries.constantCoeff (L.gauge : PowerSeries CohField) = 1)
    (hh0 : PowerSeries.constantCoeff (R.gauge : PowerSeries CohField) = 1)
    (hg : (capSeriesGauge w L.gauge : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField) *ᵥ
        Pi.single 0 1 = creationColumn capL.physicalInverse (physicalRawMatrix (w + 1))
          (Pi.single 0 1))
    (hh : (capSeriesGauge w R.gauge : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField) *ᵥ
        Pi.single 0 1 = creationColumn capR.physicalInverse (physicalRawMatrix (w + 1))
          (Pi.single 0 1))
    (hturnL : ordinaryCapTurn R.one.physicalInverse = L.one.physicalInverse)
    (hturnZ : ordinaryCapTurn R.zero.physicalInverse = L.zero.physicalInverse)
    (hp : (physicalRawMatrix (w + 1)).IsLowerTriangular)
    (hz : 0 ∉ L.zero.cols ∨ Fin.last w ∉ L.zero.rows ∨ L.zero.HasZeroCut)
    (hzo : 0 ∉ R.zero.cols ∨ Fin.last w ∉ R.zero.rows ∨ R.zero.HasZeroCut)
    (hl : L.one.physicalInverse 0 (Fin.last w) = -χ⁻¹)
    (hlo : R.one.physicalInverse 0 (Fin.last w) = -χ⁻¹) :
    L.oneModel - L.zeroModel = (-χ⁻¹) • h8CommonGap w T ∧
      R.oneModel - R.zeroModel = (-χ⁻¹) • h8CommonGap w T := by
  obtain ⟨h1, h2⟩ := ordinary_literal_paired_zero_gaps hdL hdR L.gauge R.gauge χ hχ hg0 hh0 hg hh
    hturnL hturnZ hp hp hz hzo hl hlo
  have hcl (V Z : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField) (p : PowerSeries CohField)
      (he : χ • Z = χ • V + coframeTensor w 1 p) :
      V - Z = (-χ⁻¹) • h8CommonGap w p := by
    rw [common_gap_eq_tensor]
    have : V - Z = (-χ⁻¹) • coframeTensor w 1 p := by
      have h3 : coframeTensor w 1 p = χ • (Z - V) := by
        rw [smul_sub, he]; abel
      rw [h3, smul_smul, neg_mul, inv_mul_cancel₀ hχ, neg_smul, one_smul, neg_sub]
    exact this
  refine ⟨?_, ?_⟩
  · exact hcl _ _ _ h1 |>.trans (by rw [hT])
  · have := hcl _ _ _ h2
    rw [mul_comm (R.gauge : PowerSeries CohField), hT] at this
    exact this


theorem pair_gap_laws_of_inclusions {w : ℕ} (L R : H8NativeRead w)
    {capL capR : OrdinaryGapBoard (physicalRawMatrix (w + 1))}
    (hc0 : (0 : Fin (w + 1)) ∉ capL.cols) (hco0 : (0 : Fin (w + 1)) ∉ capR.cols)
    (hrL : capL.rows ⊆ L.one.rows) (hrZ : capL.rows ⊆ L.zero.rows)
    (hcL : L.one.cols ⊆ insert 0 capL.cols) (hcZ : L.zero.cols ⊆ insert 0 capL.cols)
    (hroL : capR.rows ⊆ R.one.rows) (hroZ : capR.rows ⊆ R.zero.rows)
    (hcoL : R.one.cols ⊆ insert 0 capR.cols) (hcoZ : R.zero.cols ⊆ insert 0 capR.cols)
    (T : PowerSeries CohField) (χ : CohField) (hχ : χ ≠ 0)
    (hT : (L.gauge : PowerSeries CohField) * (R.gauge : PowerSeries CohField) = T)
    (hg0 : PowerSeries.constantCoeff (L.gauge : PowerSeries CohField) = 1)
    (hh0 : PowerSeries.constantCoeff (R.gauge : PowerSeries CohField) = 1)
    (hg : (capSeriesGauge w L.gauge : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField) *ᵥ
        Pi.single 0 1 = creationColumn capL.physicalInverse (physicalRawMatrix (w + 1))
          (Pi.single 0 1))
    (hh : (capSeriesGauge w R.gauge : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField) *ᵥ
        Pi.single 0 1 = creationColumn capR.physicalInverse (physicalRawMatrix (w + 1))
          (Pi.single 0 1))
    (hturnL : ordinaryCapTurn R.one.physicalInverse = L.one.physicalInverse)
    (hturnZ : ordinaryCapTurn R.zero.physicalInverse = L.zero.physicalInverse)
    (hp : (physicalRawMatrix (w + 1)).IsLowerTriangular)
    (hz : 0 ∉ L.zero.cols ∨ Fin.last w ∉ L.zero.rows ∨ L.zero.HasZeroCut)
    (hzo : 0 ∉ R.zero.cols ∨ Fin.last w ∉ R.zero.rows ∨ R.zero.HasZeroCut)
    (hl : L.one.physicalInverse 0 (Fin.last w) = -χ⁻¹)
    (hlo : R.one.physicalInverse 0 (Fin.last w) = -χ⁻¹) :
    L.oneModel - L.zeroModel = (-χ⁻¹) • h8CommonGap w T ∧
      R.oneModel - R.zeroModel = (-χ⁻¹) • h8CommonGap w T := by
  have ht (P : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField) :
      ordinaryCapTurn (ordinaryCapTurn P) = P := by
    apply Matrix.ext
    intro i j
    change P i.rev.rev j.rev.rev = P i j
    rw [Fin.rev_rev, Fin.rev_rev]
  have hturnLo : ordinaryCapTurn L.one.physicalInverse = R.one.physicalInverse := by
    rw [← hturnL, ht]
  have hturnZo : ordinaryCapTurn L.zero.physicalInverse = R.zero.physicalInverse := by
    rw [← hturnZ, ht]
  obtain ⟨h1, h2⟩ := ordinary_paired_cleared_zero_gaps capL L.one L.zero capR R.one R.zero
    L.gauge R.gauge χ hχ hg0 hh0 hg hh hc0 hco0 hrL hrZ hroL hroZ hcL hcZ hcoL hcoZ hturnL hturnZ
    hturnLo hturnZo hp hp hz hzo hl hlo
  have hcl (V Z : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField) (p : PowerSeries CohField)
      (he : χ • Z = χ • V + coframeTensor w 1 p) :
      V - Z = (-χ⁻¹) • h8CommonGap w p := by
    rw [common_gap_eq_tensor]
    have : V - Z = (-χ⁻¹) • coframeTensor w 1 p := by
      have h3 : coframeTensor w 1 p = χ • (Z - V) := by
        rw [smul_sub, he]; abel
      rw [h3, smul_smul, neg_mul, inv_mul_cancel₀ hχ, neg_smul, one_smul, neg_sub]
    exact this
  refine ⟨?_, ?_⟩
  · exact hcl _ _ _ h1 |>.trans (by rw [hT])
  · have := hcl _ _ _ h2
    rw [mul_comm (R.gauge : PowerSeries CohField), hT] at this
    exact this

end SkewRestorationBash
