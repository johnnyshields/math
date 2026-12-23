-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Comparison/OrdPinClock.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Comparison/OrdPinClock.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Comparison/OrdPinClock.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Comparison.OrdinarySecondFineG

/-!
# The clock moves the fine alphabet by the inverse denominator

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:gradient`: the clock `R_0 = P'_s` enters
the fine series `H = P/G` only through the numerator coefficient at `z^s`, so it moves `H` by
`z^s G⁻¹` and every letter `h_m` by the letter `[z^{m-s}] G⁻¹`.

* `serDer_clock_fineH`: `∂_{R_0} H = z^s G⁻¹`.
* `partialField_clock_alphabet`: `∂_{R_0} h_m = [z^{m-s}] G⁻¹` for the alphabet of `H`.

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open Polynomial PowerSeries

attribute [local instance] Classical.propDecidable

noncomputable local instance (priority := 2000) oreAlgOPC {ι : Type*} : Algebra ℚ (CoordField ι) :=
  OreLocalization.instAlgebra

variable {L : LandingData} {s : ℕ}

/-- **The clock moves `H` by `z^s G⁻¹`.** -/
theorem serDer_clock_fineH (t : ℕ) (hs : s ∈ lowPPositions L) :
    serDer (partialField (clockCoord L s)) (fineH L t)
      = PowerSeries.X ^ s * (fineBaseG L t : PowerSeries (CoordField (FineCoords L)))⁻¹ :=
  serDer_partialField_fineH_P (t := t) (clockCoord L s) s (partial_P_lowP hs)
    (fun n => partial_G_of_not_mem t _ (eulerSet_disjoint_gSet t (lowPC_mem_eulerSet hs)) n)

/-- **The clock moves the letter `h_m` by `[z^{m-s}] G⁻¹`.** -/
theorem partialField_clock_alphabet (t : ℕ) (hs : s ∈ lowPPositions L) (m : ℤ) :
    partialField (clockCoord L s) (alphabet (fineH L t) m)
      = alphabet (fineBaseG L t : PowerSeries (CoordField (FineCoords L)))⁻¹ (m - s) :=
  der_alphabet_of_serDer _ _ _ _ (serDer_clock_fineH t hs) m

section Shift

variable {K : Type*} [CommRing K] {k : ℕ}

/-- **The first-order response at `r + t` is the order-zero response at `t`.**  For an alphabet
vanishing at negative indices and row values below the period, `[u¹] Θ_{r+t} = [u⁰] Θ_t`: the
correction `L ℋ_{B₀ - r - t}` has no order-zero term because `B₀ - r - t < 0`. -/
theorem coeff_one_thetaSeries_shift (h : ℤ → K) (hneg : ∀ m, m < 0 → h m = 0) (r : ℕ) (s t : ℤ)
    (B₀ C₀ : Fin k → ℤ) (hB : ∀ b, B₀ b < r) (ht : 0 ≤ t) :
    PowerSeries.coeff 1 (thetaSeries h r s B₀ C₀ (r + t)) =
      PowerSeries.coeff 0 (thetaSeries h r s B₀ C₀ t) := by
  have e0 : ∀ d, PowerSeries.coeff 0 (respSeries h r d) = h d := fun d => by
    simp [respSeries]
  have e1 : ∀ d, PowerSeries.coeff 1 (respSeries h r d) = h (r + d) := fun d => by
    simp [respSeries]
  unfold thetaSeries
  have hneg' : ∀ b, h (B₀ b - (r + t)) = 0 := fun b => hneg _ (by have := hB b; omega)
  simp only [map_sub, map_sum, PowerSeries.coeff_mul, Finset.Nat.antidiagonal_succ,
    Finset.Nat.antidiagonal_zero, e1, e0]
  simp only [Finset.sum_cons, Finset.sum_map, Finset.sum_singleton, Function.Embedding.coeFn_mk,
    Function.Embedding.coe_prodMap, Prod.map_apply, Nat.succ_eq_add_one, zero_add, e1, e0, hneg', mul_zero,
    add_zero, Function.Embedding.refl_apply]
  have h1 : (r : ℤ) + (s - (r + t)) = s - t := by ring
  have h2 : ∀ b, (r : ℤ) + (B₀ b - (r + t)) = B₀ b - t := fun b => by ring
  simp only [h1, h2]

end Shift

section Schur

/-- **The Schur-complement identity.**  If `Σ_{y∈Y} G_y h_{x-y} = P_x` at `x = s` and vanishes at the
rows `B_b`, and `G_t = 1`, then for every record `L` the residual `Θ_d = h_{s-d} - Σ_b L_b h_{B_b-d}`
satisfies `Θ_t = P_s - Σ_{y ≠ t} G_y Θ_y`.  (`H G = P` read at the contact row and the native
rows; no property of `L` is used.) -/
theorem theta_schur_identity {K : Type*} [Field K] {ι : Type*} [Fintype ι] (Y : Finset ℤ) (G : ℤ → K)
    (t : ℤ) (ht : t ∈ Y) (hGt : G t = 1) (h : ℤ → K) (s : ℤ) (B : ι → ℤ) (L : ι → K) (Ps : K)
    (hs : ∑ y ∈ Y, G y * h (s - y) = Ps) (hB : ∀ b, ∑ y ∈ Y, G y * h (B b - y) = 0) :
    h (s - t) - ∑ b, L b * h (B b - t) =
      Ps - ∑ y ∈ Y.erase t, G y * (h (s - y) - ∑ b, L b * h (B b - y)) := by
  have hsum : ∑ y ∈ Y, G y * (h (s - y) - ∑ b, L b * h (B b - y)) = Ps := by
    simp only [mul_sub, Finset.sum_sub_distrib, hs]
    have : ∑ y ∈ Y, G y * ∑ b, L b * h (B b - y) = 0 := by
      calc ∑ y ∈ Y, G y * ∑ b, L b * h (B b - y)
          = ∑ b, L b * ∑ y ∈ Y, G y * h (B b - y) := by
            simp only [Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun y _ => by ring
        _ = 0 := Finset.sum_eq_zero fun b _ => by rw [hB b, mul_zero]
    rw [this, sub_zero]
  rw [← Finset.add_sum_erase Y _ ht, hGt, one_mul] at hsum
  linear_combination hsum

end Schur

end SkewRibbonRecognition.Comparison
