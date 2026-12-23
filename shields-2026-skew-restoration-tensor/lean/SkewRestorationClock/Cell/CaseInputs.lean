/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Cell/CaseInputs.lean (dependency closure of the cell admission)
import SkewRestorationClock.Cell.AdmissionCases
import SkewRestorationClock.Operators.EnterHyps
import SkewRestorationClock.Cell.FreeEdgeBoard
import SkewRestorationClock.Cell.TwoStartsJet
import SkewRestorationClock.Cell.TwoStarts

/-!
# The paired-sum inputs of the one-start and two-starts cases

Formalizes `shields-2026-skew-restoration-clock.tex`, «Admitting a mark on a single copy»
(`sec:cell`): "The paired sum has the initial positive rows by the source, so the free member has
them too" (one start) and "In the mate the paired sum gives `∑_σ π(A_σ - Q_σ) = 0`" (two starts).

* `inKe_of_rows_zero`: a matrix whose rows `i ≥ 1` vanish maps into `𝕂 e`.
* `hsum_of_hopp`: `OneStartCase`'s `hsum` (the paired sum `B_σ + B_{-σ} - A_σ - A_{-σ}` of the first
  heads has the initial positive rows) from the opposite nonfirst differences of the two readings
  (`Operators.enter_hopp`, the third conclusion, at the first internal window).
* `sum_AQ_of_hopp`: the field `sum_AQ` of `StartVariation` (the paired sum of `A_σ - Q_σ` is a
  constant on all of `R`) from the same statement at the last window of the cell.

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open PowerSeries Matrix SkewRestorationClock.Operators

variable {K : Type*} [Field K] {w : ℕ} {W : K⟦X⟧}

/-- **Rows `i ≥ 1` zero: the image lies in `𝕂 e`.** -/
theorem inKe_of_rows_zero (M : Matrix (Fin (w + 1)) (Fin (w + 1)) K)
    (h : ∀ i : Fin (w + 1), i ≠ 0 → ∀ j, M i j = 0) (x : Fin (w + 1) → K) :
    InKe w (M *ᵥ x) := by
  refine ⟨(M *ᵥ x) 0, ?_⟩
  funext i
  by_cases hi : i = 0
  · subst hi; simp [e0]
  · have : (M *ᵥ x) i = 0 := by
      simp [Matrix.mulVec, dotProduct, h i hi]
    simp [e0, hi, this]

/-- **`hsum` of the one-start case from the opposite nonfirst differences.** -/
theorem hsum_of_hopp (E : EndHeads K w W) (B : ℤˣ → Matrix (Fin (w + 1)) (Fin (w + 1)) K) (σ : ℤˣ)
    (hopp : ∀ i : Fin (w + 1), i ≠ 0 → ∀ j,
      (B σ - E.A σ) i j + (B (-σ) - E.A (-σ)) i j = 0) (x : Fin (w + 1) → K) :
    InKe w ((B σ + B (-σ) - E.A σ - E.A (-σ)) *ᵥ x) := by
  refine inKe_of_rows_zero _ (fun i hi j => ?_) x
  have := hopp i hi j
  simp only [Matrix.sub_apply] at this
  simp only [Matrix.add_apply, Matrix.sub_apply]
  linear_combination this

/-- **`sum_AQ` of `StartVariation` from the opposite nonfirst differences at the last window of the
cell.**  With `Q_σ = T_σ + b_σ ρ` (`CellBlocksEq`), `A_σ - Q_σ` applied to `x` is
`Δ_σ x - ρ(x) b_σ`. -/
theorem sum_AQ_of_hopp (E : EndHeads K w W) (B2 : ℤˣ → Matrix (Fin (w + 1)) (Fin (w + 1)) K)
    (b : ℤˣ → Fin (w + 1) → K)
    (hQ : ∀ σ, B2 σ = E.T σ + Matrix.vecMulVec (b σ) (rhoRow w W))
    (hopp : ∀ i : Fin (w + 1), i ≠ 0 → ∀ j,
      (B2 1 - E.A 1) i j + (B2 (-1) - E.A (-1)) i j = 0) (x : Fin (w + 1) → K) :
    InKe w ((E.Δ 1 *ᵥ x - (rhoRow w W ⬝ᵥ x) • b 1) +
      (E.Δ (-1) *ᵥ x - (rhoRow w W ⬝ᵥ x) • b (-1))) := by
  have key : ∀ σ, E.Δ σ *ᵥ x - (rhoRow w W ⬝ᵥ x) • b σ = -((B2 σ - E.A σ) *ᵥ x) := by
    intro σ
    rw [hQ σ]
    simp only [EndHeads.Δ, Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.vecMulVec_mulVec,
      op_smul_eq_smul]
    abel
  have h := inKe_of_rows_zero ((B2 1 - E.A 1) + (B2 (-1) - E.A (-1)))
    (fun i hi j => by rw [Matrix.add_apply]; exact hopp i hi j) x
  rw [Matrix.add_mulVec] at h
  rw [key 1, key (-1)]
  convert h.neg using 1
  abel

/-- **`projExpr` is the class modulo `𝕂 e` of the edge expression of the cell.**  With
`Q = T + b ρ` and `P = A + e r` (`eq:cell-blocks`), and a driver `u ∈ R_0`, the vector
`edV Q P P u x` of the edge from the first head `P` to the last head `Q` (`Z = M_{P u}`) equals
`projExpr A T ρ b r u x` modulo `𝕂 e`: the expansion `eq:cell-projected`. -/
theorem edV_cell_eq_projExpr (A T : Matrix (Fin (w + 1)) (Fin (w + 1)) K)
    (ρ b r u x : Fin (w + 1) → K) (hu : ρ ⬝ᵥ u = 0) :
    InKe w (edV (T + Matrix.vecMulVec b ρ) (A + Matrix.vecMulVec (e0 w) r)
        (A + Matrix.vecMulVec (e0 w) r) u x - projExpr A T ρ b r u x) := by
  rw [← piQ_eq_zero_iff]
  simp only [edV, projExpr, qApp, Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.mulVec_add,
    Matrix.mulVec_sub, Matrix.mulVec_smul, vecMulVec_mulVec', rm_add_right, rm_sub_right,
    rm_smul_right, rm_add_left, rm_smul_left, rm_e0_right, rm_e0_left, map_add,
    map_sub, map_smul, piQ_e0, smul_zero, add_zero, hu, zero_smul, dotProduct_sub]
  module

theorem inKe_dv {D : Derivation ℤ K K} {v : Fin (w + 1) → K} (h : InKe w v) :
    InKe w (dv D v) := by
  obtain ⟨c, rfl⟩ := h
  refine ⟨D c, ?_⟩
  rw [dv_smul, fixedV_e0.dv_eq, smul_zero, add_zero]

theorem inKe_sub {v v' : Fin (w + 1) → K} (h : InKe w v) (h' : InKe w v') : InKe w (v - v') := by
  rw [sub_eq_add_neg]; exact h.add h'.neg

/-- **`const` of `StartVariation` from the common edge sum.**  Let the first and last heads of the
cell be `P_σ = A_σ + e r_σ`, `Q_σ = T_σ + b_σ ρ` (`CellBlocksEq`).  If the sum over the two readings
of the edge expressions `edV Q_σ P_σ P_σ u x` equals a value `S x` common to mate and source (the
paired edge sum of `Operators.edge_sum_all_at`, at the windows `p`, `2 p`, `p`) and the
derivative of `S x` along the variation is a constant (the source heads have fixed projected
rows), then the derivative of the sum of the projected expressions of `eq:cell-projected` is a
constant. -/
theorem const_of_common (E : EndHeads K w W)
    (Ba Ba1 : ℤˣ → Matrix (Fin (w + 1)) (Fin (w + 1)) K) {ℓ : Fin (w + 1) → K}
    {b : ℤˣ → Fin (w + 1) → K} (hcell : CellBlocksEq E Ba Ba1 ℓ b) (D : Derivation ℤ K K)
    {u : Fin (w + 1) → K} (hu : rhoRow w W ⬝ᵥ u = 0) (S : (Fin (w + 1) → K) → Fin (w + 1) → K)
    (hcommon : ∀ x, edV (Ba1 1) (Ba 1) (Ba 1) u x + edV (Ba1 (-1)) (Ba (-1)) (Ba (-1)) u x = S x)
    (hS : ∀ x, FixedV D x → InKe w (dv D (S x))) :
    ∀ x, FixedV D x → InKe w (dv D
      (projExpr (E.A 1) (E.T 1) (rhoRow w W) (b 1) (readRow (gram w W) ℓ b 1) u x +
        projExpr (E.A (-1)) (E.T (-1)) (rhoRow w W) (b (-1))
          (readRow (gram w W) ℓ b (-1)) u x)) := by
  intro x hx
  have hσ : ∀ σ, InKe w (edV (Ba1 σ) (Ba σ) (Ba σ) u x -
      projExpr (E.A σ) (E.T σ) (rhoRow w W) (b σ) (readRow (gram w W) ℓ b σ) u x) := by
    intro σ
    obtain ⟨h1, h2⟩ := hcell σ
    rw [h1, h2]
    exact edV_cell_eq_projExpr _ _ _ _ _ _ _ hu
  have e : projExpr (E.A 1) (E.T 1) (rhoRow w W) (b 1) (readRow (gram w W) ℓ b 1) u x +
        projExpr (E.A (-1)) (E.T (-1)) (rhoRow w W) (b (-1)) (readRow (gram w W) ℓ b (-1)) u x =
      S x - ((edV (Ba1 1) (Ba 1) (Ba 1) u x -
          projExpr (E.A 1) (E.T 1) (rhoRow w W) (b 1) (readRow (gram w W) ℓ b 1) u x) +
        (edV (Ba1 (-1)) (Ba (-1)) (Ba (-1)) u x -
          projExpr (E.A (-1)) (E.T (-1)) (rhoRow w W) (b (-1))
            (readRow (gram w W) ℓ b (-1)) u x)) := by
    rw [← hcommon x]; abel
  rw [e, dv_sub]
  exact inKe_sub (hS x hx) (inKe_dv ((hσ 1).add (hσ (-1))))

/-- **`StartVariation` from the cell data.**  Of the fields of `StartVariation`, `sum_AQ` and
`const` are derived (`sum_AQ_of_hopp`, `const_of_common`); the remaining named inputs are the
fixedness of the data under the variation and `dot_b` (`eq:cell-dot`, the logarithmic derivative
of the quotient defining `d_σ`). -/
noncomputable def startVariation_of_blocks (E : EndHeads K w W)
    (Ba Ba1 : ℤˣ → Matrix (Fin (w + 1)) (Fin (w + 1)) K) {ℓ : Fin (w + 1) → K}
    {b : ℤˣ → Fin (w + 1) → K} (hcell : CellBlocksEq E Ba Ba1 ℓ b) (D : Derivation ℤ K K) {χ : K}
    {u : Fin (w + 1) → K} (hu : rhoRow w W ⬝ᵥ u = 0) (hχ : χ ≠ 0) (hDχ : D χ = 0)
    (hfu : FixedV D u) (hA : ∀ σ, FixedM D (E.A σ)) (hT : ∀ σ, FixedM D (E.T σ))
    (hρ : FixedV D (rhoRow w W)) (hG : FixedM D (gram w W))
    (hdot : ∀ σ, dv D (b σ) =
      χ⁻¹ • (E.Δ σ *ᵥ u + (readRow (gram w W) ℓ b σ ⬝ᵥ u) • e0 w))
    (hopp : ∀ i : Fin (w + 1), i ≠ 0 → ∀ j,
      (Ba1 1 - E.A 1) i j + (Ba1 (-1) - E.A (-1)) i j = 0)
    (S : (Fin (w + 1) → K) → Fin (w + 1) → K)
    (hcommon : ∀ x, edV (Ba1 1) (Ba 1) (Ba 1) u x + edV (Ba1 (-1)) (Ba (-1)) (Ba (-1)) u x = S x)
    (hS : ∀ x, FixedV D x → InKe w (dv D (S x))) : StartVariation E u where
  D := D
  χ := χ
  ℓ := ℓ
  b := b
  χ_ne := hχ
  fix_χ := hDχ
  fix_u := hfu
  fix_A := hA
  fix_T := hT
  fix_ρ := hρ
  fix_G := hG
  dot_b := hdot
  sum_AQ := sum_AQ_of_hopp E Ba1 b (fun σ => (hcell σ).2) hopp
  const := const_of_common E Ba Ba1 hcell D hu S hcommon hS

end SkewRestorationClock.Cell
