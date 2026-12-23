-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Comparison/ReturnedChart.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Comparison/ReturnedChart.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Comparison/ReturnedChart.lean (dependency closure of the cell admission)
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import SkewRibbonRecognition.Comparison.Sources

/-!
# The returned-coordinate chart and the first-response records

Formalizes `shields-2026-skew-ribbon-recognition.tex`, section "Finite comparisons on actual
composition charts" (`sec:comparison`, `ph:source-chart` with `ph:ordinary-source-chart`,
`ph:mixed-source-chart`, `ph:empty-chart`, and the response series before `ph:finite-block`),
and `ph:row-value` of `app:first-responses`.

Coordinates live in a commutative ring `K`, the coordinate ring of the rational chart.  The three
charts are the polynomial pairs `(P_full, G_full)` of the paper:

* ordinary: `P_full = P' + z^s (R(z^r) - R_0) + ∑ α_{a,i} z^{(M-a) r + i}` and
  `G_full = G' + ∑ β_{a,j} z^{(M-a) r + j}`;
* mixed: `P_full = P' + ∑ α z^{(M-a) r + i}` and
  `G_full = G' - z^s (R(z^r) - R_0) + ∑ β z^{(M-a) r + j}`;
* empty: `P_full = P + ∑_{j=1}^M R_j z^{j r} + ∑ α z^{(M-a) r + i}` and
  `G_full = G + ∑ β z^{(M-a) r + j}`.

`respSeries` is `ℋ_d(u) = ∑_n h_{n r + d} u^n`, `fixedBlock` the matrix `D(u)`, `leftRecord` the row
`L = ℋ_{s - C₀} D⁻¹` and `thetaSeries` the residual `Θ_d = ℋ_{s-d} - L ℋ_{B₀ - d}`.

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open Polynomial

variable {K : Type*} [CommRing K]

/-- The returned part `z^s (R(z^r) - R_0) = ∑_{j=1}^M R_j z^{s + j r}` of the shift. -/
noncomputable def returnedShift (M r s : ℕ) (R : ℕ → K) : K[X] :=
  ∑ j ∈ Finset.Icc 1 M, C (R j) * X ^ (s + j * r)

/-- The outside waves `∑ c_{a,i} z^{(M-a) r + i}` over the coordinate index set `A`. -/
noncomputable def outsideWaves (M r : ℕ) (A : Finset (ℕ × ℕ)) (c : ℕ × ℕ → K) : K[X] :=
  ∑ p ∈ A, C (c p) * X ^ ((M - p.1) * r + p.2)

/-- The ordinary source chart: numerator `P_full`. -/
noncomputable def ordinaryPFull (M r s : ℕ) (P' : K[X]) (R : ℕ → K) (A : Finset (ℕ × ℕ))
    (α : ℕ × ℕ → K) : K[X] :=
  P' + returnedShift M r s R + outsideWaves M r A α

/-- The ordinary source chart: denominator `G_full`. -/
noncomputable def ordinaryGFull (M r : ℕ) (G' : K[X]) (B : Finset (ℕ × ℕ)) (β : ℕ × ℕ → K) :
    K[X] :=
  G' + outsideWaves M r B β

/-- The mixed source chart: numerator `P_full`. -/
noncomputable def mixedPFull (M r : ℕ) (P' : K[X]) (A : Finset (ℕ × ℕ)) (α : ℕ × ℕ → K) :
    K[X] :=
  P' + outsideWaves M r A α

/-- The mixed source chart: denominator `G_full`. -/
noncomputable def mixedGFull (M r s : ℕ) (G' : K[X]) (R : ℕ → K) (B : Finset (ℕ × ℕ))
    (β : ℕ × ℕ → K) : K[X] :=
  G' - returnedShift M r s R + outsideWaves M r B β

/-- The empty finer chart: numerator `P_full`, the returned coefficients entering at `z^{j r}`. -/
noncomputable def emptyPFull (M r : ℕ) (P : K[X]) (R : ℕ → K) (A : Finset (ℕ × ℕ))
    (α : ℕ × ℕ → K) : K[X] :=
  P + ∑ j ∈ Finset.Icc 1 M, C (R j) * X ^ (j * r) + outsideWaves M r A α

/-- The empty finer chart: denominator `G_full`. -/
noncomputable def emptyGFull (M r : ℕ) (G : K[X]) (B : Finset (ℕ × ℕ)) (β : ℕ × ℕ → K) : K[X] :=
  G + outsideWaves M r B β

/-- The response series `ℋ_d(u) = ∑_{n ≥ 0} h_{n r + d} u^n` of an alphabet `h : ℤ → K`. -/
noncomputable def respSeries (h : ℤ → K) (r : ℕ) (d : ℤ) : PowerSeries K :=
  PowerSeries.mk fun n => h ((n : ℤ) * r + d)

variable {k : ℕ}

/-- The fixed block `D(u) = (ℋ_{b - c}(u))` on the row values `B₀` and the column values `C₀`. -/
noncomputable def fixedBlock (h : ℤ → K) (r : ℕ) (B₀ C₀ : Fin k → ℤ) :
    Matrix (Fin k) (Fin k) (PowerSeries K) :=
  Matrix.of fun b c => respSeries h r (B₀ b - C₀ c)

/-- The left record `L = ℋ_{s - C₀} D⁻¹`, a row indexed by `B₀`. -/
noncomputable def leftRecord (h : ℤ → K) (r : ℕ) (s : ℤ) (B₀ C₀ : Fin k → ℤ) :
    Fin k → PowerSeries K :=
  Matrix.vecMul (fun c => respSeries h r (s - C₀ c)) (fixedBlock h r B₀ C₀)⁻¹

/-- The residual `Θ_d = ℋ_{s - d} - L ℋ_{B₀ - d}`. -/
noncomputable def thetaSeries (h : ℤ → K) (r : ℕ) (s : ℤ) (B₀ C₀ : Fin k → ℤ) (d : ℤ) :
    PowerSeries K :=
  respSeries h r (s - d) - ∑ b, leftRecord h r s B₀ C₀ b * respSeries h r (B₀ b - d)

/-- The row `β` of `ph:row-value`: the component of the left record at the native row with value
`β`, and `0` when `β` is not a row. -/
noncomputable def rowRecordAt (h : ℤ → K) (r : ℕ) (s : ℤ) (B₀ C₀ : Fin k → ℤ) (β : ℤ) :
    PowerSeries K := by
  classical
  exact if hβ : ∃ b, B₀ b = β then leftRecord h r s B₀ C₀ hβ.choose else 0

/-- `ph:row-value`: `T_n = -G'_{(n - τ) r + δ + t}` for `0 ≤ n ≤ M - 1 + τ`, where `T` is the row
record at `β = s - δ + τ r` and `τ = [s < δ]`.  `G'` is given by its coefficient function. -/
def RowValue (h : ℤ → K) (r M : ℕ) (s t δ : ℤ) (B₀ C₀ : Fin k → ℤ) (G' : ℕ → K) : Prop :=
  let τ : ℕ := if s < δ then 1 else 0
  ∀ n : ℕ, n ≤ M - 1 + τ →
    PowerSeries.coeff n (rowRecordAt h r s B₀ C₀ (s - δ + τ * r))
      = -(if 0 ≤ ((n : ℤ) - τ) * r + δ + t then G' (Int.toNat (((n : ℤ) - τ) * r + δ + t)) else 0)

/-- The base values of the extended row record `Λ`: `Λ_s = -1`, `Λ_b = L_b` at a fixed row `b`,
and `0` at an absent row. -/
noncomputable def lambdaBase (h : ℤ → K) (r : ℕ) (s : ℤ) (B₀ C₀ : Fin k → ℤ) (b : ℤ) :
    PowerSeries K :=
  if b = s then -1 else rowRecordAt h r s B₀ C₀ b

/-- The extended row record `Λ_b`, with `Λ_{b + r} = u Λ_b`: for `0 ≤ b` it is
`u^{⌊b / r⌋} Λ_{b mod r}`, and `0` below zero. -/
noncomputable def lambdaSeries (h : ℤ → K) (r : ℕ) (s : ℤ) (B₀ C₀ : Fin k → ℤ) (b : ℤ) :
    PowerSeries K :=
  if b < 0 then 0 else
    PowerSeries.X ^ (b / (r : ℤ)).toNat * lambdaBase h r s B₀ C₀ (b % (r : ℤ))

/-- The ordinary first responses `F_{P_i} = Λ_{i - δ}`. -/
noncomputable def ordinaryFP (h : ℤ → K) (r : ℕ) (s δ : ℤ) (B₀ C₀ : Fin k → ℤ) (i : ℤ) :
    PowerSeries K :=
  lambdaSeries h r s B₀ C₀ (i - δ)

/-- The ordinary first responses `F_{G_j} = Θ_{j - δ}`. -/
noncomputable def ordinaryFG (h : ℤ → K) (r : ℕ) (s δ : ℤ) (B₀ C₀ : Fin k → ℤ) (j : ℤ) :
    PowerSeries K :=
  thetaSeries h r s B₀ C₀ (j - δ)

/-- The mixed row record `ℓ = e_σ^T D_s⁻¹`, `σ` the column of the contact `s`. -/
noncomputable def mixedEll (h : ℤ → K) (r : ℕ) (B₀ C₀ : Fin k → ℤ) (σ : Fin k) :
    Fin k → PowerSeries K :=
  fun b => (fixedBlock h r B₀ C₀)⁻¹ σ b

/-- The mixed residual `Θ_d = ℓ ℋ_{B₀ - d}`. -/
noncomputable def mixedTheta (h : ℤ → K) (r : ℕ) (B₀ C₀ : Fin k → ℤ) (σ : Fin k) (d : ℤ) :
    PowerSeries K :=
  ∑ b, mixedEll h r B₀ C₀ σ b * respSeries h r (B₀ b - d)

end SkewRibbonRecognition.Comparison
