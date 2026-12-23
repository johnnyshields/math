/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Ribbon/EmptyOverlap.lean (border matching and window readout)
import SkewRestorationClock.Ribbon.Stationary

/-!
# The empty-overlap case

Formalizes `shields-2026-skew-restoration-clock.tex`, «Ribbon outers and stationary private
intervals» (`sec:ribbon-outer`, «Empty overlap»).

`edge_identity` is the single-edge form of the argument of `lem:stationary`: for the driver
`z^v`, an edge `B → B'` whose two mate changes are opposite, with no entries above displacement
`v` and with vanishing summed energy, satisfies
`Σ_a ((S_v ΔB)_{aa})² = (c^+ - c^-) Σ_a (S_v ΔB)_{aa}` where `c^±` are the constant coefficients
of the multipliers `Z^±`: this is the displayed identity
`‖x_{i+d} - x_i‖² = [v = 0](e_d^+ - e_d^-) Σ_j (x_{i+d} - x_i)_j` of the paper.

`empty_overlap`: for a chain `B_0, …, B_M` of the plus reading whose adjacent edges carry the
constant `c = c^+ - c^-` and whose long edge `B_0 → B_M` carries `-c` (opposite signed
coefficients by reflection), the displacement-`v` diagonals `x_i = diag (S_v B_i)` are all equal
(`Operators.empty_overlap_core`).

Sorry-free.
-/

namespace SkewRestorationClock.Ribbon

open Matrix Finset

variable {K : Type*} [Field K] [IsFormallyReal K] {n : ℕ}

/-- The entry `(S_v B)_{aa}`: the displacement-`v` diagonal of `B`. -/
def sd (v : ℕ) (B : Matrix (Fin n) (Fin n) K) (a : Fin n) : K :=
  (shiftMat (K := K) n v * B) a a

/-- The data of one edge `B → B'` of the two mate readings for the driver `z^v`: multipliers
`Z^±` lower triangular Toeplitz, commuting with `S_v`, with constant coefficients `c^±`,
`c^+ - c^- = c`, opposite changes, and vanishing summed energy (`eq:energy`). -/
structure EdgeData (n v : ℕ) (Bp Bp' Bm Bm' : Matrix (Fin n) (Fin n) K) (c : K) : Prop where
  opp : Bm' - Bm = -(Bp' - Bp)
  exists_Z : ∃ (Zp Zm : Matrix (Fin n) (Fin n) K) (cp cm : K),
    cp - cm = c ∧
    (∀ a b : Fin n, a < b → Zp a b = 0) ∧ (∀ b : Fin n, Zp b b = cp) ∧
    (∀ a b : Fin n, a < b → Zm a b = 0) ∧ (∀ b : Fin n, Zm b b = cm) ∧
    shiftMat n v * Zp = Zp * shiftMat n v ∧ shiftMat n v * Zm = Zm * shiftMat n v ∧
    (2 * Matrix.trace (shiftMat n v * (Bp' * shiftMat n v * (1 - Bp) + Zp * Bp - Bp' * Zp)) -
        Matrix.trace (shiftMat n v * (Bp * shiftMat n v * (1 - Bp))) -
        Matrix.trace (shiftMat n v * (Bp' * shiftMat n v * (1 - Bp')))) +
      (2 * Matrix.trace (shiftMat n v * (Bm' * shiftMat n v * (1 - Bm) + Zm * Bm - Bm' * Zm)) -
        Matrix.trace (shiftMat n v * (Bm * shiftMat n v * (1 - Bm))) -
        Matrix.trace (shiftMat n v * (Bm' * shiftMat n v * (1 - Bm')))) = 0

/-- **The edge identity.** -/
theorem edge_identity {v : ℕ} {Bp Bp' Bm Bm' : Matrix (Fin n) (Fin n) K} {c : K}
    (hE : EdgeData n v Bp Bp' Bm Bm' c)
    (hD : ∀ a b : Fin n, (a : ℕ) + v < b → (Bp' - Bp) a b = 0) :
    ∑ a : Fin n, sd v (Bp' - Bp) a * sd v (Bp' - Bp) a = c * ∑ a : Fin n, sd v (Bp' - Bp) a := by
  obtain ⟨Zp, Zm, cp, cm, hc, h1, h2, h3, h4, h5, h6, hen⟩ := hE.exists_Z
  have h2' : (2 : K) ≠ 0 := by
    intro h
    have h' : (1 : K) * 1 + 1 * 1 = 0 := by rw [← h]; ring
    have := IsFormallyReal.eq_zero_of_add_right (IsSumSq.mul_self (1 : K)) (IsSumSq.mul_self 1) h'
    have h1 : (1 : K) * 1 = 0 := this
    simp at h1
  have e1 := Operators.energy_identity (shiftMat n v) Zp Bp Bp' h5
  have e2 := Operators.energy_identity (shiftMat n v) Zm Bm Bm' h6
  have tp := trace_shift_mul_toeplitz (v := v) (c := cp) h1 h2 hD
  have tm := trace_shift_mul_toeplitz (v := v) (c := cm) h3 h4 (D := -(Bp' - Bp))
    (by intro a b hab; simp [hD a b hab])
  rw [e1, e2, hE.opp] at hen
  simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.trace_neg, neg_neg] at hen tm
  have hq : (2 : K) * (Matrix.trace ((shiftMat n v * (Bp' - Bp)) * (shiftMat n v * (Bp' - Bp))) -
      c * Matrix.trace (shiftMat n v * (Bp' - Bp))) = 0 := by
    rw [← hc]
    linear_combination hen + 2 * tp + 2 * tm
  have hq' := (mul_eq_zero.mp hq).resolve_left h2'
  have hlow : ∀ a b : Fin n, a < b → (shiftMat (K := K) n v * (Bp' - Bp)) a b = 0 :=
    shift_mul_upper hD
  have e3 := Operators.trace_sq_lowerTriangular _ hlow
  have e4 : Matrix.trace (shiftMat (K := K) n v * (Bp' - Bp)) =
      ∑ a : Fin n, sd v (Bp' - Bp) a := rfl
  rw [e3, e4] at hq'
  exact sub_eq_zero.mp hq'

/-- **The empty-overlap summation.**  Let `x_i = diag (S_v B_i)`, `0 ≤ i ≤ M`, be the displacement
`v` diagonals of the plus reading.  If the adjacent edges carry `c = c^+ - c^-` and the long edge
`B_0 → B_M` carries `-c`, all `x_i` agree. -/
theorem empty_overlap (M v : ℕ) (Bp Bm : ℕ → Matrix (Fin n) (Fin n) K) (c : K)
    (hadj : ∀ i < M, EdgeData n v (Bp i) (Bp (i + 1)) (Bm i) (Bm (i + 1)) c)
    (hDadj : ∀ i < M, ∀ a b : Fin n, (a : ℕ) + v < b → (Bp (i + 1) - Bp i) a b = 0)
    (Bm₀ Bm₁ : Matrix (Fin n) (Fin n) K)
    (hlong : EdgeData n v (Bp 0) (Bp M) Bm₀ Bm₁ (-c))
    (hDlong : ∀ a b : Fin n, (a : ℕ) + v < b → (Bp M - Bp 0) a b = 0) :
    ∀ i ≤ M, sd v (Bp i) = sd v (Bp 0) := by
  have hdiff : ∀ i j : ℕ, ∀ a : Fin n, sd v (Bp j - Bp i) a = sd v (Bp j) a - sd v (Bp i) a := by
    intro i j a
    unfold sd
    rw [Matrix.mul_sub]; rfl
  refine Operators.empty_overlap_core (J := Fin n) M (fun i a => sd v (Bp i) a) c
    ?_ ?_
  · intro i hi
    have := edge_identity (hadj i hi) (hDadj i hi)
    simpa only [hdiff] using this
  · have := edge_identity hlong hDlong
    simp only [hdiff] at this
    rw [this]; ring

/-! ## Non-vacuity

The zero chain carries `EdgeData` for every driver. -/

example (v : ℕ) : EdgeData (K := ℚ) 2 v 0 0 0 0 0 := by
  refine ⟨by simp, 0, 0, 0, 0, by simp, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp

end SkewRestorationClock.Ribbon
