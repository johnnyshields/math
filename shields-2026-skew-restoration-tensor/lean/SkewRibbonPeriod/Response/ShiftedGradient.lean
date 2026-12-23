-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Response/ShiftedGradient.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Response/ShiftedGradient.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Response/ShiftedGradient.lean (dependency closure of the cell admission)
import SkewGluing.Irreducibility
import SkewRibbonPeriod.Response.DetDerivation

/-!
# The shifted gradient of a Jacobi--Trudi determinant

Formalizes `shields-2026-skew-ribbon-period.tex`, section "The complete scalar and its second
channel" (`sec:response`, `eq:whole-observers`) and section "Whole-determinant noncancellation"
(`sec:whole-sign`, `lem:shifted-gradient`).

The Hall derivation `δ_q = ∑_{j ≥ q} h_{j-q} ∂_{h_j}`, the weighted derivation
`V_q = ∑_{j ≥ q} (j-q) h_{j-q} ∂_{h_j}` and `𝔇_q(λ) = V_q - λ δ_q` are derivations of the ring of
symmetric functions `ℚ[h₁, h₂, …]` taken at the physical value `h₀ = 1`.  On the Jacobi--Trudi
determinant of two lists they are the sums of the row (equivalently column) replacements of
`lem:shifted-gradient`, and the whole shift `eq:whole-shift` follows by splitting the clock between
the two Hall expansions.

Sorry-free.
-/

namespace SkewRibbonPeriod.Response

open MvPolynomial SkewGluing Matrix

-- Kept beside `SkewRibbonPeriod.hallDer` on `CompleteRing`: sharing it changes the
-- `Algebra ℚ (FractionRing Lambda)` instance and breaks the build.
/-- The Hall derivation `δ_q`, determined by `h_j ↦ h_{j-q}`. -/
noncomputable def hallDer (q : ℕ) : Derivation ℚ Lambda Lambda :=
  mkDerivation ℚ fun j : ℕ+ => hh ((j : ℤ) - q)

/-- The weighted derivation `V_q`, determined by `h_j ↦ (j-q) h_{j-q}`. -/
noncomputable def weightDer (q : ℕ) : Derivation ℚ Lambda Lambda :=
  mkDerivation ℚ fun j : ℕ+ => (((j : ℤ) - q : ℤ) : Lambda) * hh ((j : ℤ) - q)

/-- The clocked derivation `𝔇_q(λ) = V_q - λ δ_q`. -/
noncomputable def clockDer (q : ℕ) (lam : ℚ) : Derivation ℚ Lambda Lambda :=
  weightDer q - lam • hallDer q

private theorem exists_pnat {n : ℤ} (hn : 0 < n) : ∃ k : ℕ+, ((k : ℕ) : ℤ) = n :=
  ⟨⟨n.toNat, by omega⟩, by simp; omega⟩

theorem hallDer_hh {q : ℕ} (hq : 0 < q) (n : ℤ) : hallDer q (hh n) = hh (n - q) := by
  rcases lt_trichotomy n 0 with h | h | h
  · rw [hh_of_neg h, map_zero, hh_of_neg (by omega)]
  · subst h
    rw [hh_zero, Derivation.map_one_eq_zero, hh_of_neg (by omega)]
  · obtain ⟨k, rfl⟩ := exists_pnat h
    rw [hh_pnat, hallDer, mkDerivation_X]

theorem weightDer_hh {q : ℕ} (hq : 0 < q) (n : ℤ) :
    weightDer q (hh n) = ((n - q : ℤ) : Lambda) * hh (n - q) := by
  rcases lt_trichotomy n 0 with h | h | h
  · rw [hh_of_neg h, map_zero, hh_of_neg (by omega), mul_zero]
  · subst h
    rw [hh_zero, Derivation.map_one_eq_zero, hh_of_neg (by omega), mul_zero]
  · obtain ⟨k, rfl⟩ := exists_pnat h
    rw [hh_pnat, weightDer, mkDerivation_X]

section Shifts

variable {k : ℕ} (ξ ζ : Fin k → ℤ) (q : ℕ)

/-- The row replacement `ℛ_x`: the Jacobi--Trudi determinant in the original row order after the
row label `ξ r` is replaced by `ξ r - q`. -/
noncomputable def rowShift (r : Fin k) : Lambda :=
  ((jtMatrix ξ ζ).updateRow r fun c => hh (ξ r - q - ζ c)).det

/-- The column replacement `𝒞_y`: the determinant in the original column order after the column
label `ζ c` is replaced by `ζ c + q`. -/
noncomputable def colShift (c : Fin k) : Lambda :=
  ((jtMatrix ξ ζ).updateCol c fun r => hh (ξ r - (ζ c + q))).det

theorem hallDer_jtMatrix {q : ℕ} (hq : 0 < q) (r c : Fin k) :
    hallDer q (jtMatrix ξ ζ r c) = hh (ξ r - q - ζ c) := by
  rw [jtMatrix, Matrix.of_apply, hallDer_hh hq]
  congr 1
  ring

theorem hallDer_jtMatrix' {q : ℕ} (hq : 0 < q) (r c : Fin k) :
    hallDer q (jtMatrix ξ ζ r c) = hh (ξ r - (ζ c + q)) := by
  rw [hallDer_jtMatrix ξ ζ hq]
  congr 1
  ring

/-- `lem:shifted-gradient`, Hall part: the Hall derivative of the determinant is the sum of the
row replacements. -/
theorem hallDer_det_eq_sum_rowShift (hq : 0 < q) :
    hallDer q (jtMatrix ξ ζ).det = ∑ r, rowShift ξ ζ q r := by
  rw [derivation_det_row]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [rowShift]
  congr 2
  funext c
  exact hallDer_jtMatrix ξ ζ hq r c

/-- `lem:shifted-gradient`, Hall part: the Hall derivative of the determinant is the sum of the
column replacements. -/
theorem hallDer_det_eq_sum_colShift (hq : 0 < q) :
    hallDer q (jtMatrix ξ ζ).det = ∑ c, colShift ξ ζ q c := by
  rw [derivation_det_col]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [colShift]
  congr 2
  funext r
  exact hallDer_jtMatrix' ξ ζ hq r c

theorem sum_rowShift_eq_sum_colShift :
    ∑ r, rowShift ξ ζ q r = ∑ c, colShift ξ ζ q c := by
  unfold rowShift colShift
  rw [sum_updateRow_eq_sum_updateCol (jtMatrix ξ ζ) (fun r c => hh (ξ r - q - ζ c))]
  refine Finset.sum_congr rfl fun c _ => ?_
  congr 2
  funext r
  congr 1
  ring

/-- `lem:shifted-gradient`, weighted part (`eq:shifted-gradient`). -/
theorem weightDer_det (hq : 0 < q) :
    weightDer q (jtMatrix ξ ζ).det
      = ∑ r, ((ξ r - q : ℤ) : Lambda) * rowShift ξ ζ q r
        - ∑ c, ((ζ c : ℤ) : Lambda) * colShift ξ ζ q c := by
  have hent : ∀ r c, weightDer q (jtMatrix ξ ζ r c)
      = ((ξ r - q : ℤ) : Lambda) * hh (ξ r - q - ζ c)
        + (-((ζ c : ℤ) : Lambda)) * hh (ξ r - q - ζ c) := by
    intro r c
    rw [jtMatrix, Matrix.of_apply, weightDer_hh hq]
    have e : ξ r - ζ c - (q : ℤ) = ξ r - q - ζ c := by ring
    have : ((ξ r - q - ζ c : ℤ) : Lambda) = ((ξ r - q : ℤ) : Lambda) + -((ζ c : ℤ) : Lambda) := by
      push_cast; ring
    rw [e, this, add_mul]
  rw [derivation_det_row]
  have hrow : ∀ r, ((jtMatrix ξ ζ).updateRow r fun c => weightDer q (jtMatrix ξ ζ r c)).det
      = ((ξ r - q : ℤ) : Lambda) * rowShift ξ ζ q r
        + ((jtMatrix ξ ζ).updateRow r
            fun c => (-((ζ c : ℤ) : Lambda)) * hh (ξ r - q - ζ c)).det := by
    intro r
    have : (fun c => weightDer q (jtMatrix ξ ζ r c)) =
        ((ξ r - q : ℤ) : Lambda) • (fun c => hh (ξ r - q - ζ c))
          + (fun c => (-((ζ c : ℤ) : Lambda)) * hh (ξ r - q - ζ c)) := by
      funext c
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      exact hent r c
    rw [this, det_updateRow_add, det_updateRow_smul]
    rfl
  simp_rw [hrow]
  rw [Finset.sum_add_distrib, sub_eq_add_neg]
  congr 1
  rw [sum_updateRow_eq_sum_updateCol (jtMatrix ξ ζ)
    (fun r c => (-((ζ c : ℤ) : Lambda)) * hh (ξ r - q - ζ c)), ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  have : (fun r => (-((ζ c : ℤ) : Lambda)) * hh (ξ r - q - ζ c))
      = (-((ζ c : ℤ) : Lambda)) • fun r => hh (ξ r - (ζ c + q)) := by
    funext r
    simp only [Pi.smul_apply, smul_eq_mul]
    congr 2
    ring
  rw [this, det_updateCol_smul, colShift]
  ring

/-- `eq:whole-shift`: the clocked derivative of the determinant, with the clock `λ = r_* - τ`
split between the two Hall expansions (the row expansion carries `-r_*`, the column expansion
`τ`). -/
theorem clockDer_det (hq : 0 < q) (rStar τ : ℤ) :
    clockDer q ((rStar - τ : ℤ) : ℚ) (jtMatrix ξ ζ).det
      = ∑ r, ((ξ r - q - rStar : ℤ) : Lambda) * rowShift ξ ζ q r
        + ∑ c, ((τ - ζ c : ℤ) : Lambda) * colShift ξ ζ q c := by
  have h1 := hallDer_det_eq_sum_rowShift ξ ζ q hq
  have h2 := hallDer_det_eq_sum_colShift ξ ζ q hq
  have h3 := weightDer_det ξ ζ q hq
  simp only [clockDer, Derivation.sub_apply, Derivation.smul_apply]
  have e1 : ((rStar : ℤ) : Lambda) * hallDer q (jtMatrix ξ ζ).det
      = ((rStar : ℤ) : Lambda) * ∑ r, rowShift ξ ζ q r := by rw [h1]
  have e2 : ((τ : ℤ) : Lambda) * hallDer q (jtMatrix ξ ζ).det
      = ((τ : ℤ) : Lambda) * ∑ c, colShift ξ ζ q c := by rw [h2]
  have hlam : (((rStar - τ : ℤ) : ℚ) • hallDer q (jtMatrix ξ ζ).det)
      = ((rStar : ℤ) : Lambda) * ∑ r, rowShift ξ ζ q r
        - ((τ : ℤ) : Lambda) * ∑ c, colShift ξ ζ q c := by
    rw [Algebra.smul_def, map_intCast, Int.cast_sub, sub_mul, e1, e2]
  rw [h3, hlam]
  simp only [Int.cast_sub, sub_mul, Finset.sum_sub_distrib, Finset.mul_sum, Int.cast_natCast]
  ring

end Shifts

end SkewRibbonPeriod.Response
