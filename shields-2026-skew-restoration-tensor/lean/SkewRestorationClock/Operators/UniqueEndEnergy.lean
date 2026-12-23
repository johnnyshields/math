/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Operators/UniqueEndEnergy.lean (adjoint of the principal block: blk_projOp_antiT_adj for the source-end action)
import SkewRestorationClock.Operators.HeadsLowerEntry
import SkewRestorationClock.Operators.Energy

/-!
# The energy of an edge with no change above displacement `d`

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`sec:heads`, `lem:unique-end`, `eq:energy`, `eq:sign-path`): "On an interior edge take the double
pole coefficient in `eq:energy` at `v = d`".

Let `Δ` be a `(w + 1) × (w + 1)` matrix with no entry above the displacement `d > 0`
(`Δ a b = 0` for `b > a + d`), `T = M_{z^d}` and `Z = M_ζ`.  Then
`tr (T² Δ) = 0`, `tr ((T Δ)²) = ∑_x Δ_{x, x+d}²` and `tr (T Z Δ) = ζ(0) ∑_x Δ_{x, x+d}`
(`energy_diag`): only the `d`-diagonal `dDiag Δ d` of `Δ` enters the energy of the edge.

Sorry-free.
-/

namespace SkewRestorationClock.Operators

open PowerSeries Matrix Finset

variable {K : Type*} [Field K] {w : ℕ}

/-- The `d`-diagonal of `Δ`: the entry `(x, x + d)`, zero when `x + d` leaves the window. -/
def dDiag (Δ : Matrix (Fin (w + 1)) (Fin (w + 1)) K) (d x : ℕ) : K :=
  if h : x + d < w + 1 then Δ ⟨x, by omega⟩ ⟨x + d, h⟩ else 0

/-- A sum over the columns `a ≥ d` of a function of `a - d` is a sum over the starts `x` with
`x + d` in the window. -/
theorem sum_shift_range (d : ℕ) (g : ℕ → K) :
    ∑ a ∈ range (w + 1), (if d ≤ a then g (a - d) else 0) =
      ∑ x ∈ range (w + 1), (if x + d < w + 1 then g x else 0) := by
  rw [← Finset.sum_filter, ← Finset.sum_filter]
  refine Finset.sum_nbij' (fun a => a - d) (fun x => x + d) ?_ ?_ ?_ ?_ ?_
  · intro a ha
    simp only [Finset.mem_filter, Finset.mem_range] at ha ⊢
    omega
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_range] at hx ⊢
    omega
  · intro a ha
    simp only [Finset.mem_filter, Finset.mem_range] at ha
    omega
  · intro x _
    simp
  · intro a _
    rfl

theorem trace_X_pow_mul (k : ℕ) (Y : Matrix (Fin (w + 1)) (Fin (w + 1)) K) :
    Matrix.trace (mulMat w ((PowerSeries.X : K⟦X⟧) ^ k) * Y) =
      ∑ a : Fin (w + 1), if h : k ≤ (a : ℕ) then Y ⟨(a : ℕ) - k, by omega⟩ a else 0 := by
  simp only [Matrix.trace, Matrix.diag_apply, mulMat_X_pow_mul]

section Diag

variable (d : ℕ) (hd : 0 < d) (Δ : Matrix (Fin (w + 1)) (Fin (w + 1)) K)
  (hv : ∀ a b : Fin (w + 1), (a : ℕ) + d < (b : ℕ) → Δ a b = 0)

include hd hv in
theorem trace_shift_two (T : Matrix (Fin (w + 1)) (Fin (w + 1)) K)
    (hT : T = mulMat w ((PowerSeries.X : K⟦X⟧) ^ d)) :
    Matrix.trace (T * T * Δ) = 0 := by
  have : T * T = mulMat w ((PowerSeries.X : K⟦X⟧) ^ (d + d)) := by
    rw [hT, ← mulMat_mul, ← pow_add]
  rw [this, trace_X_pow_mul]
  refine Finset.sum_eq_zero fun a _ => ?_
  split_ifs with h
  · exact hv _ _ (by simp only []; omega)
  · rfl

include hd hv in
theorem trace_shift_mul (ζ : K⟦X⟧) :
    Matrix.trace (mulMat w ((PowerSeries.X : K⟦X⟧) ^ d) * mulMat w ζ * Δ) =
      PowerSeries.constantCoeff ζ * ∑ x ∈ range (w + 1), dDiag Δ d x := by
  rw [← mulMat_mul]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, mulMat_apply]
  have hrow : ∀ a : Fin (w + 1), ∑ x : Fin (w + 1),
      (if (x : ℕ) ≤ a then PowerSeries.coeff ((a : ℕ) - x) ((PowerSeries.X : K⟦X⟧) ^ d * ζ)
        else 0) * Δ x a =
      if d ≤ (a : ℕ) then PowerSeries.constantCoeff ζ * dDiag Δ d ((a : ℕ) - d) else 0 := by
    intro a
    by_cases hda : d ≤ (a : ℕ)
    · rw [if_pos hda, Finset.sum_eq_single (⟨(a : ℕ) - d, by omega⟩ : Fin (w + 1))]
      · have h1 : (a : ℕ) - d ≤ a := by omega
        have h2 : dDiag Δ d ((a : ℕ) - d) = Δ ⟨(a : ℕ) - d, by omega⟩ a := by
          unfold dDiag
          rw [dif_pos (by omega)]
          congr 1
          exact Fin.ext (by simp only []; omega)
        rw [h2, if_pos (show ((⟨(a : ℕ) - d, by omega⟩ : Fin (w + 1)) : ℕ) ≤ a by
          simp only []; omega), PowerSeries.coeff_X_pow_mul', if_pos (by simp only []; omega)]
        have : (a : ℕ) - (((⟨(a : ℕ) - d, by omega⟩ : Fin (w + 1)) : ℕ)) - d = 0 := by
          simp only []; omega
        rw [this, PowerSeries.coeff_zero_eq_constantCoeff_apply]
      · intro x _ hx
        by_cases hxa : (x : ℕ) ≤ a
        · rw [if_pos hxa]
          by_cases hlt : (x : ℕ) + d < a
          · rw [hv x a hlt, mul_zero]
          · have hgt : (a : ℕ) < (x : ℕ) + d := by
              by_contra hh
              exact hx (Fin.ext (by simp only []; omega))
            rw [PowerSeries.coeff_X_pow_mul', if_neg (by omega), zero_mul]
        · rw [if_neg hxa, zero_mul]
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [if_neg hda]
      refine Finset.sum_eq_zero fun x _ => ?_
      by_cases hxa : (x : ℕ) ≤ a
      · rw [if_pos hxa, PowerSeries.coeff_X_pow_mul', if_neg (by omega), zero_mul]
      · rw [if_neg hxa, zero_mul]
  rw [Finset.sum_congr rfl fun a _ => hrow a]
  rw [Fin.sum_univ_eq_sum_range
    (fun a => if d ≤ a then PowerSeries.constantCoeff ζ * dDiag Δ d (a - d) else 0) (w + 1)]
  have hc : ∀ a : ℕ, (if d ≤ a then PowerSeries.constantCoeff ζ * dDiag Δ d (a - d) else 0) =
      PowerSeries.constantCoeff ζ * (if d ≤ a then dDiag Δ d (a - d) else 0) := fun a => by
    split_ifs <;> simp
  simp_rw [hc]
  rw [← Finset.mul_sum, sum_shift_range d (dDiag Δ d)]
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  split_ifs with h
  · rfl
  · unfold dDiag
    simp [h]

include hd hv in
theorem trace_shift_sq (T : Matrix (Fin (w + 1)) (Fin (w + 1)) K)
    (hT : T = mulMat w ((PowerSeries.X : K⟦X⟧) ^ d)) :
    Matrix.trace ((T * Δ) * (T * Δ)) = ∑ x ∈ range (w + 1), dDiag Δ d x ^ 2 := by
  have hP := mulMat_X_pow_mul (w := w) d Δ
  rw [← hT] at hP
  generalize T * Δ = P at hP ⊢
  have hrow : ∀ a : Fin (w + 1), ∑ b : Fin (w + 1), P a b * P b a =
      if d ≤ (a : ℕ) then dDiag Δ d ((a : ℕ) - d) ^ 2 else 0 := by
    intro a
    by_cases hda : d ≤ (a : ℕ)
    · rw [if_pos hda, Finset.sum_eq_single a]
      · rw [hP a a, dif_pos hda]
        have h2 : dDiag Δ d ((a : ℕ) - d) = Δ ⟨(a : ℕ) - d, by omega⟩ a := by
          unfold dDiag
          rw [dif_pos (by omega)]
          congr 1
          exact Fin.ext (by simp only []; omega)
        rw [h2, sq]
      · intro b _ hb
        rw [hP a b, hP b a]
        by_cases hdb : d ≤ (b : ℕ)
        · rw [dif_pos hda, dif_pos hdb]
          rcases lt_or_gt_of_ne (fun h : (b : ℕ) = a => hb (Fin.ext h)) with hlt | hgt
          · rw [hv ⟨(b : ℕ) - d, by omega⟩ a (by simp only []; omega), mul_zero]
          · rw [hv ⟨(a : ℕ) - d, by omega⟩ b (by simp only []; omega), zero_mul]
        · rw [dif_neg hdb, mul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [if_neg hda]
      refine Finset.sum_eq_zero fun b _ => ?_
      rw [hP a b, dif_neg hda, zero_mul]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  rw [Finset.sum_congr rfl fun a _ => hrow a]
  rw [Fin.sum_univ_eq_sum_range (fun a => if d ≤ a then dDiag Δ d (a - d) ^ 2 else 0) (w + 1)]
  rw [sum_shift_range d (fun x => dDiag Δ d x ^ 2)]
  refine Finset.sum_congr rfl fun x _ => ?_
  split_ifs with h
  · rfl
  · unfold dDiag
    simp [h]

include hd hv in
/-- **Only the `d`-diagonal enters the energy.**  `tr (T² Δ) + tr ((T Δ)²) - 2 tr (T Z Δ)`
equals `∑_x (Δ_{x,x+d}² - 2 ζ(0) Δ_{x,x+d})`. -/
theorem energy_diag (ζ : K⟦X⟧) :
    Matrix.trace (mulMat w ((PowerSeries.X : K⟦X⟧) ^ d) * mulMat w ((PowerSeries.X : K⟦X⟧) ^ d) * Δ) +
      Matrix.trace ((mulMat w ((PowerSeries.X : K⟦X⟧) ^ d) * Δ) *
        (mulMat w ((PowerSeries.X : K⟦X⟧) ^ d) * Δ)) -
      2 * Matrix.trace (mulMat w ((PowerSeries.X : K⟦X⟧) ^ d) * mulMat w ζ * Δ) =
    ∑ x ∈ range (w + 1), (dDiag Δ d x ^ 2 - 2 * PowerSeries.constantCoeff ζ * dDiag Δ d x) := by
  rw [trace_shift_two d hd Δ hv _ rfl, trace_shift_sq d hd Δ hv _ rfl, trace_shift_mul d hd Δ hv,
    Finset.sum_sub_distrib, zero_add]
  have : ∑ i ∈ range (w + 1), 2 * PowerSeries.constantCoeff ζ * dDiag Δ d i =
      2 * (PowerSeries.constantCoeff ζ * ∑ x ∈ range (w + 1), dDiag Δ d x) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [this]

end Diag

end SkewRestorationClock.Operators
