/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.OrdinaryBalancedEnergy
import SkewRestorationBash.PureCellFirstHighCalibration

/-!
# Weighted first boundary of the zero-first AU test

The first actual terminal defect annihilates every native terminal-row
kernel tangent. The weighted native skew identity pays the entirely
algebraic first boundary edge, without inventing an earlier original
raw or using the same child's ending head to read the first defect.
-/

open scoped Matrix BigOperators

namespace SkewRestorationBash

open SkewCoframeRigidity.Coframe (CohField)

noncomputable section

variable {w : ℕ}
local notation "Seat" => Fin (w + 1)
local notation "Head" => Matrix Seat Seat CohField
local notation "Vec" => Seat → CohField
local notation "PS" => PowerSeries CohField
local notation "e𝑤" => (Pi.single (Fin.last w) (1 : CohField) : Vec)

/-- The physical combination of the two genuine first-band raw directions.
Its terminal row evaluation is zero. -/
def zeroPairBoundaryTangent (ρ : Vec) (b : Seat) : Vec :=
  Pi.single b 1 - ρ b • e𝑤

private theorem zero_pair_rho_tangent (ρ : Vec) (hρ : ρ (Fin.last w) = 1) (b : Seat) :
    ρ ⬝ᵥ zeroPairBoundaryTangent ρ b = 0 := by
  change ρ ⬝ᵥ ((Pi.single b (1 : CohField) : Vec) - ρ b • e𝑤) = 0
  rw [dotProduct_sub, dotProduct_smul, dotProduct_single, dotProduct_single, hρ]
  simp [smul_eq_mul]

/-- Both actual first connection columns agree with their own native
answers on the original two-raw tangent. The two first defects can be
nonzero and are not assumed to be equal to native heads. -/
theorem zero_pair_first_connection_columns (A A' L R : Head) (ρ u : Vec)
    (hρ : ρ (Fin.last w) = 1)
    (hA : A - L = Matrix.vecMulVec u ρ)
    (hA' : A' - R = -(Matrix.vecMulVec u ρ)) (b : Seat) :
    A *ᵥ zeroPairBoundaryTangent ρ b = L *ᵥ zeroPairBoundaryTangent ρ b ∧
      A' *ᵥ zeroPairBoundaryTangent ρ b = R *ᵥ zeroPairBoundaryTangent ρ b := by
  let t := zeroPairBoundaryTangent ρ b
  have hZero : Matrix.vecMulVec u ρ *ᵥ t = 0 := by
    funext i
    rw [Matrix.mulVec, dotProduct]
    change (∑ j, (u i * ρ j) * t j) = 0
    simp only [mul_assoc, ← Finset.mul_sum]
    change u i * (ρ ⬝ᵥ t) = 0
    rw [zero_pair_rho_tangent ρ hρ b, mul_zero]
  have h := congrArg (fun M : Head => M *ᵥ t) hA
  have h' := congrArg (fun M : Head => M *ᵥ t) hA'
  rw [Matrix.sub_mulVec, hZero] at h
  rw [Matrix.sub_mulVec, Matrix.neg_mulVec, hZero, neg_zero] at h'
  exact ⟨sub_eq_zero.mp h, sub_eq_zero.mp h'⟩

private theorem zero_pair_reverse_action (A : Head) (v : Vec) :
    (A *ᵥ v) ∘ Fin.rev = (v ∘ Fin.rev) ᵥ* ordinaryCapTurn A := by
  funext i
  change (A *ᵥ v) i.rev = ((v ∘ Fin.rev) ᵥ* ordinaryCapTurn A) i
  rw [Matrix.mulVec, Matrix.vecMul, dotProduct, dotProduct]
  refine Fintype.sum_equiv (Fin.revPerm : Equiv.Perm Seat) _ _ fun j => ?_
  simp only [ordinaryCapTurn, Matrix.submatrix_apply, Matrix.transpose_apply,
    Fin.revPerm_apply, Function.comp_apply, Fin.rev_rev]
  exact mul_comm _ _

private theorem zero_pair_multiplier_window (v : Vec) :
    (balancedMarkedMultiplier v : Head) = powerSeriesToeplitz w (windowSeries v) := by
  apply Matrix.ext
  intro i j
  change Shields.toeplitzLower (columnCoefficients v) (w + 1) i j =
    Shields.toeplitzLower (fun k => PowerSeries.coeff k (windowSeries v)) (w + 1) i j
  rw [Shields.toeplitzLower_apply, Shields.toeplitzLower_apply]
  split_ifs
  · have h : i.val - j.val < w + 1 := (Nat.sub_le _ _).trans_lt i.isLt
    simp only [windowSeries, PowerSeries.coeff_mk, columnCoefficients, dite_eq_left h]
  · rfl

private theorem zero_pair_last_row_window (v : Vec) :
    e𝑤 ᵥ* balancedMarkedMultiplier v = v ∘ Fin.rev := by
  rw [Matrix.single_one_vecMul]
  funext j
  change Shields.toeplitzLower (columnCoefficients v) (w + 1) (Fin.last w) j = v j.rev
  have hj : j.val ≤ w := Nat.le_of_lt_succ j.isLt
  have hrev : j.rev.val = w - j.val := by rw [Fin.val_rev]; omega
  rw [Shields.toeplitzLower_apply, Fin.val_last, ite_eq_left hj, ← hrev,
    columnCoefficients, dite_eq_left j.rev.isLt]

/-- If the paired short product is a lower Toeplitz unit, its last row
multiplies an original moving column by the exact reflected rule. -/
theorem zero_pair_weighted_row (s : PS) (v : Vec) :
    let B : Head := powerSeriesToeplitz w s
    (e𝑤 ᵥ* B) ᵥ* balancedMarkedMultiplier v = (v ∘ Fin.rev) ᵥ* B := by
  let B : Head := powerSeriesToeplitz w s
  change (e𝑤 ᵥ* B) ᵥ* balancedMarkedMultiplier v = _
  rw [Matrix.vecMul_vecMul, zero_pair_multiplier_window, show B = powerSeriesToeplitz w s from rfl,
    ← map_mul, mul_comm s (windowSeries v), map_mul, ← Matrix.vecMul_vecMul,
    ← zero_pair_multiplier_window, zero_pair_last_row_window]

set_option maxHeartbeats 800000 in
-- Use the actual normalized turn before contracting the complete moving row.
/-- The full first-edge row annihilator. It uses the antisymmetry of the
native difference under the carried whole turn, with no derivative at
an artificial predecessor. -/
theorem zero_pair_first_weighted_au_row (g h : PSˣ) (D : Head) (v : Vec)
    (hTurn : ordinaryCapFrameTurn g h D = -D) :
    let B : Head := powerSeriesToeplitz w (↑(h * g) : PS)
    let ρ := e𝑤 ᵥ* B
    ρ ᵥ* (balancedMarkedMultiplier v * D + balancedMarkedMultiplier (D *ᵥ v)) = 0 := by
  let s : PS := ↑(h * g)
  let B : Head := powerSeriesToeplitz w s
  let A : Head := powerSeriesToeplitz w (↑((h * g)⁻¹) : PS)
  have hBA : B * A = 1 := by
    change powerSeriesToeplitz w (↑(h * g) : PS) *
      powerSeriesToeplitz w (↑((h * g)⁻¹) : PS) = _
    rw [← map_mul, Units.mul_inv, map_one]
  change A * ordinaryCapTurn D * B = -D at hTurn
  have hSkew : ordinaryCapTurn D * B = -(B * D) := by
    have h := congrArg (fun M : Head => B * M) hTurn
    simpa only [← Matrix.mul_assoc, hBA, Matrix.one_mul, Matrix.mul_neg] using h
  change (e𝑤 ᵥ* B) ᵥ* (balancedMarkedMultiplier v * D +
    balancedMarkedMultiplier (D *ᵥ v)) = 0
  calc
    _ = (((e𝑤 ᵥ* B) ᵥ* balancedMarkedMultiplier v) ᵥ* D) +
        (e𝑤 ᵥ* B) ᵥ* balancedMarkedMultiplier (D *ᵥ v) := by
      rw [Matrix.vecMul_add]
      exact congrArg (fun x : Vec => x + ((e𝑤 ᵥ* B) ᵥ* balancedMarkedMultiplier (D *ᵥ v)))
        (Matrix.vecMul_vecMul (e𝑤 ᵥ* B) (balancedMarkedMultiplier v) D).symm
    _ = ((v ∘ Fin.rev) ᵥ* B) ᵥ* D + ((D *ᵥ v) ∘ Fin.rev) ᵥ* B := by
      rw [zero_pair_weighted_row s v, zero_pair_weighted_row s (D *ᵥ v)]
    _ = 0 := by
      rw [zero_pair_reverse_action, Matrix.vecMul_vecMul, Matrix.vecMul_vecMul,
        hSkew, Matrix.vecMul_neg, add_neg_cancel]

/-- An actual terminal-row first defect pays the full first AU edge, even
when the first head is not yet known native. The independent adjacent
observations must still pay the remaining edges. -/
theorem zero_pair_terminal_defect_first_edge (g h : PSˣ) (D X : Head) (u v : Vec)
    (hTurn : ordinaryCapFrameTurn g h D = -D)
    (hX : X = Matrix.vecMulVec u (e𝑤 ᵥ* powerSeriesToeplitz w (↑(h * g) : PS))) :
    X * (balancedMarkedMultiplier v * D + balancedMarkedMultiplier (D *ᵥ v)) = 0 := by
  rw [hX, Matrix.vecMulVec_mul, zero_pair_first_weighted_au_row g h D v hTurn]
  ext i j
  simp only [Matrix.vecMulVec_apply, Pi.zero_apply, mul_zero, Matrix.zero_apply]

private theorem zero_pair_au_trace_swap (T A B : Head) :
    tracePair T T A B = tracePair T T B A := by
  simpa only [tracePair, Matrix.mul_assoc] using Matrix.trace_mul_comm (T * A) (T * B)

private theorem zero_pair_au_trace_difference (T A B : Head) :
    2 * tracePair T T B (B - A) =
      (tracePair T T B B - tracePair T T A A) + tracePair T T (B - A) (B - A) := by
  have he := zero_pair_au_trace_swap T A B
  simp only [tracePair, Matrix.mul_sub, Matrix.sub_mul, Matrix.trace_sub] at he ⊢
  rw [he]
  ring

/-- With both actual boundary edges paid, the original full AU equations
give exact corrected-shift square energies. Equal endpoints are not a
license to drop the boundary equations. -/
theorem zero_pair_au_squares_of_complete_edges (T U V : Head) (X : ℕ → Head) (L : ℕ)
    (hEnds : X L = X 0)
    (hEdge : ∀ i < L,
      X (i + 1) * U + V * X i + 2 • (X (i + 1) * T * X i) = 0)
    (hSelf : ∀ i < L,
      X (i + 1) * U + V * X (i + 1) + 2 • (X (i + 1) * T * X (i + 1)) = 0) :
    (∑ i ∈ Finset.range L, tracePair T T (X (i + 1) - X i) (X (i + 1) - X i)) = 0 := by
  have hTwo : Function.Injective fun x : CohField => x + x := by
    intro x y h
    linear_combination (1 / 2 : CohField) * h
  have hEnergy := matrix_path_energy T U V X L hTwo hEnds hEdge hSelf
  have hTrace := congrArg (fun M : Head => Matrix.trace (T * M)) hEnergy
  have hTrace' : (∑ i ∈ Finset.range L, tracePair T T (X (i + 1)) (X (i + 1) - X i)) = 0 := by
    simpa only [Finset.mul_sum, Matrix.trace_sum, Matrix.mul_zero, Matrix.trace_zero, tracePair,
      Matrix.mul_assoc] using hTrace
  let f : ℕ → CohField := fun i => tracePair T T (X i) (X i)
  have hTel : (∑ i ∈ Finset.range L, (f (i + 1) - f i)) = f L - f 0 := by
    rw [Finset.sum_range_sub f]
  have hTelZero : (∑ i ∈ Finset.range L,
      (tracePair T T (X (i + 1)) (X (i + 1)) - tracePair T T (X i) (X i))) = 0 := by
    simpa only [f, hEnds, sub_self] using hTel
  have hSum := Finset.sum_congr (s₁ := Finset.range L) rfl fun i _ =>
    zero_pair_au_trace_difference T (X i) (X (i + 1))
  rw [← Finset.mul_sum, hTrace', mul_zero, Finset.sum_add_distrib, hTelZero, zero_add] at hSum
  exact hSum.symm

/-- Once the independent AU observations pay both complete boundaries and
all intervening and same-index equations at each greatest shift, every
upper entry vanishes. The physical terminal-block argument is still needed
when those observations initially provide only the terminal-row kernel. -/
theorem zero_pair_au_upper_of_complete_reads (X : ℕ → Head) (ρ : ℕ → CohField) (L : ℕ)
    (hFirst : X 0 = 0) (hEnds : X L = X 0)
    (hCorner : ∀ k ≤ L, X k 0 (Fin.last w) = 0)
    (hRead : ∀ q < w,
      (∀ j < L, ∀ a b : Seat, a.val + q < b.val → (X (j + 1) - X j) a b = 0) →
      let T := ordinaryStrideShift CohField (w + 1) q -
        ρ q • ordinaryStrideShift CohField (w + 1) w
      ∃ U V : Head,
        (∀ i < L, X (i + 1) * U + V * X i + 2 • (X (i + 1) * T * X i) = 0) ∧
        (∀ i < L, X (i + 1) * U + V * X (i + 1) + 2 • (X (i + 1) * T * X (i + 1)) = 0)) :
    ∀ k ≤ L, ∀ i j : Seat, i ≤ j → X k i j = 0 := by
  apply ordinary_balanced_upper_of_two_cap_squares X ρ hFirst hCorner
  intro q hq hClear
  obtain ⟨U, V, hE, hS⟩ := hRead q hq hClear
  exact zero_pair_au_squares_of_complete_edges _ U V X L hEnds hE hS

end

end SkewRestorationBash
