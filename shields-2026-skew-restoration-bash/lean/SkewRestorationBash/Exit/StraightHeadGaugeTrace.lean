/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.StraightHeadCentralTrace
import SkewRestorationBash.PhysicalRawShift
import SkewRestorationBash.OrdinaryPinchRows
import SkewRestorationBash.OrdinaryStrideProjection

/-!
# Traces of gauge-conjugated board inverses against Toeplitz matrices

The window gauge of a central reading board is `capSeriesGauge d g`, the image of a unit power
series under the ring map `powerSeriesToeplitz d`.  It therefore commutes with the Toeplitz matrix
of every power series, in particular with the physical shifts and with the full raw matrix, and
conjugating by it does not change a trace against such a matrix
(`a27central:identities`, the linear trace step).
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewCoframeRigidity.Coframe (CohField)

/-- The gauge commutes with the Toeplitz matrix of any power series. -/
theorem capSeriesGauge_commute {K : Type*} [Field K] (w : ℕ) (g : (PowerSeries K)ˣ)
    (a : PowerSeries K) :
    Commute (↑(capSeriesGauge w g) : Matrix (Fin (w + 1)) (Fin (w + 1)) K)
      (powerSeriesToeplitz w a) := by
  change Commute (powerSeriesToeplitz w (g : PowerSeries K)) (powerSeriesToeplitz w a)
  exact (Commute.all (g : PowerSeries K) a).map (powerSeriesToeplitz w)

/-- Conjugating by the gauge does not change the trace against a Toeplitz matrix. -/
theorem trace_normalizedInverse_toeplitz {K : Type*} [Field K] (w : ℕ) (g : (PowerSeries K)ˣ)
    (P : Matrix (Fin (w + 1)) (Fin (w + 1)) K) (a : PowerSeries K) :
    Matrix.trace (normalizedInverse (capSeriesGauge w g) P * powerSeriesToeplitz w a) =
      Matrix.trace (P * powerSeriesToeplitz w a) := by
  unfold normalizedInverse
  apply trace_gauge_conj
  · exact Units.mul_inv _
  · exact (capSeriesGauge_commute w g a).eq

/-- The finite shift by `q` is the Toeplitz matrix of `X ^ q`. -/
theorem strideShift_eq_toeplitz {K : Type*} [Field K] (w q : ℕ) :
    ordinaryStrideShift K (w + 1) q = powerSeriesToeplitz w (PowerSeries.X ^ q : PowerSeries K) := by
  ext i j
  change _ = Shields.toeplitzLower (fun n => PowerSeries.coeff n (PowerSeries.X ^ q : PowerSeries K))
    (w + 1) i j
  rw [Shields.toeplitzLower_apply]
  simp only [ordinaryStrideShift, Matrix.of_apply, PowerSeries.coeff_X_pow]
  by_cases h : j.val ≤ i.val
  · rw [ite_eq_left h]
    by_cases hq : i.val = j.val + q
    · simp [hq]
    · have : ¬ (i.val - j.val = q) := by omega
      simp [hq, this]
  · rw [ite_eq_right h]
    have : ¬ (i.val = j.val + q) := by omega
    simp [this]

/-- Conjugating by the gauge does not change the trace against a finite shift. -/
theorem trace_normalizedInverse_strideShift {K : Type*} [Field K] (w : ℕ)
    (g : (PowerSeries K)ˣ) (P : Matrix (Fin (w + 1)) (Fin (w + 1)) K) (q : ℕ) :
    Matrix.trace (normalizedInverse (capSeriesGauge w g) P * ordinaryStrideShift K (w + 1) q) =
      Matrix.trace (P * ordinaryStrideShift K (w + 1) q) := by
  rw [strideShift_eq_toeplitz]
  exact trace_normalizedInverse_toeplitz w g P _

/-- The full physical raw matrix is the Toeplitz matrix of the physical letters. -/
theorem physicalRawMatrix_eq_toeplitz (w : ℕ) :
    physicalRawMatrix (w + 1) =
      powerSeriesToeplitz w (PowerSeries.mk physicalLetters : PowerSeries CohField) := by
  change Shields.toeplitzLower physicalLetters (w + 1) = Shields.toeplitzLower
    (fun n => PowerSeries.coeff n (PowerSeries.mk physicalLetters : PowerSeries CohField)) (w + 1)
  simp [PowerSeries.coeff_mk]

/-- Conjugating by the gauge does not change the trace against the raw matrix. -/
theorem trace_normalizedInverse_raw (w : ℕ) (g : (PowerSeries CohField)ˣ)
    (P : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField) :
    Matrix.trace (normalizedInverse (capSeriesGauge w g) P * physicalRawMatrix (w + 1)) =
      Matrix.trace (P * physicalRawMatrix (w + 1)) := by
  rw [physicalRawMatrix_eq_toeplitz]
  exact trace_normalizedInverse_toeplitz w g P _


/-- The paired inverse identity of two central readings conserves the total rank: the sum of the
retained row counts of the paired boards is the same at both positions (`tr(H · P_B) = -rk B`
against the raw matrix). -/
theorem central_pair_rank_conservation {d : ℕ}
    (A₁ A₂ B₁ B₂ : OrdinaryGapBoard (physicalRawMatrix (d + 1)))
    (g₁ g₂ : (PowerSeries CohField)ˣ)
    (hPair : normalizedInverse (capSeriesGauge d g₁) A₁.physicalInverse +
        normalizedInverse (capSeriesGauge d g₂) A₂.physicalInverse =
      normalizedInverse (capSeriesGauge d g₁) B₁.physicalInverse +
        normalizedInverse (capSeriesGauge d g₂) B₂.physicalInverse) :
    A₁.rows.card + A₂.rows.card = B₁.rows.card + B₂.rows.card := by
  have h := congrArg (fun X => Matrix.trace (X * physicalRawMatrix (d + 1))) hPair
  simp only [Matrix.add_mul, Matrix.trace_add, trace_normalizedInverse_raw] at h
  rw [Matrix.trace_mul_comm A₁.physicalInverse, Matrix.trace_mul_comm A₂.physicalInverse,
    Matrix.trace_mul_comm B₁.physicalInverse, Matrix.trace_mul_comm B₂.physicalInverse,
    trace_raw_mul_physicalInverse, trace_raw_mul_physicalInverse, trace_raw_mul_physicalInverse,
    trace_raw_mul_physicalInverse] at h
  have h2 : ((A₁.rows.card + A₂.rows.card : ℕ) : CohField) =
      ((B₁.rows.card + B₂.rows.card : ℕ) : CohField) := by
    push_cast
    linear_combination -h
  exact_mod_cast h2


/-- The paired inverse identity has the same trace against the Toeplitz matrix of any series at
both positions. -/
theorem central_pair_trace_conservation {d : ℕ}
    (A₁ A₂ B₁ B₂ : OrdinaryGapBoard (physicalRawMatrix (d + 1)))
    (g₁ g₂ : (PowerSeries CohField)ˣ) (a : PowerSeries CohField)
    (hPair : normalizedInverse (capSeriesGauge d g₁) A₁.physicalInverse +
        normalizedInverse (capSeriesGauge d g₂) A₂.physicalInverse =
      normalizedInverse (capSeriesGauge d g₁) B₁.physicalInverse +
        normalizedInverse (capSeriesGauge d g₂) B₂.physicalInverse) :
    Matrix.trace (A₁.physicalInverse * powerSeriesToeplitz d a) +
        Matrix.trace (A₂.physicalInverse * powerSeriesToeplitz d a) =
      Matrix.trace (B₁.physicalInverse * powerSeriesToeplitz d a) +
        Matrix.trace (B₂.physicalInverse * powerSeriesToeplitz d a) := by
  have h := congrArg (fun X => Matrix.trace (X * powerSeriesToeplitz d a)) hPair
  simp only [Matrix.add_mul, Matrix.trace_add, trace_normalizedInverse_toeplitz] at h
  exact h

end SkewRestorationBash

