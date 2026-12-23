/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Cell/Statements.lean (nonspanning ribbon head inclusions (ribbonSelInclNonspanning))
import SkewRestorationClock.Cell.TwoStarts
import SkewRestorationClock.Cell.FreeStop

/-!
# The statements of `sec:cell` on the end heads

Formalizes `shields-2026-skew-restoration-clock.tex`, «Admitting a mark on a single copy»
(`sec:cell`): `lem:cell-blocks`, `lem:two-starts`, `lem:free-stop`.

On `R = 𝕂[z]/z^(w+1)` (see `EndHeads`): the blocks of a head starting a cell and the free first
head, and the three conclusions.

* `CellBlocksEq` is `eq:cell-blocks`: `B_a^σ = A_σ + e r_σ` and `B_{a+1}^σ = T_σ + b_σ ρ`, with
  `r_σ = ℓ + b_{-σ}^♭`.  `FreeFirstEq` is `eq:free-first`: `B_1^σ|_{R_0} = T_σ|_{R_0}`.
  `CellBlocksEq.on_R0` is the consequence `B_{a+1}^σ|_{R_0} = T_σ|_{R_0}` (a start has the free
  first-head equality at its last head), and `CellBlocksEq.first_rows` says the positive rows of
  `B_a^σ` are those of `A_σ`.
* `StartVariation` bundles the data of the proof of `lem:two-starts`: a variation fixing the end
  heads and `ρ`, the vectors `b_σ` with `eq:cell-dot`, the paired sum and the constancy of the
  projected expression.  `lem_two_starts`: if such a variation exists for every driver
  `u ∈ R_0`, then `π Δ_+|_{R_0} = 0`.
* `FreeRun` bundles the hypotheses of `lem:free-stop` (`eq:pivot`, `eq:free-edge`, the stop);
  `lem_free_stop`: `[z^c] X_1 e_w = 0`.

The identities of `lem:cell-blocks` themselves (the border expression of the whole cell on the mate)
are not derived here: `CellBlocksEq` and `FreeFirstEq` are the conclusions.

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open PowerSeries Matrix SkewRestorationClock.Operators

variable {K : Type*} [Field K] {w : ℕ}

/-! ### `lem:cell-blocks` -/

/-- **`eq:cell-blocks`.**  The blocks `B_a^σ`, `B_{a+1}^σ` of the mate's head projections at the
first and last head of a cell starting at `a p`, with the vectors `b_σ = d_σ / χ ∈ R` and the
common row `ℓ`: `B_a^σ = A_σ + e r_σ`, `B_{a+1}^σ = T_σ + b_σ ρ`, `r_σ = ℓ + b_{-σ}^♭`. -/
def CellBlocksEq {W : K⟦X⟧} (E : EndHeads K w W)
    (Ba Ba1 : ℤˣ → Matrix (Fin (w + 1)) (Fin (w + 1)) K) (ℓ : Fin (w + 1) → K)
    (b : ℤˣ → Fin (w + 1) → K) : Prop :=
  ∀ σ, Ba σ = E.A σ + Matrix.vecMulVec (e0 w) (readRow (gram w W) ℓ b σ) ∧
    Ba1 σ = E.T σ + Matrix.vecMulVec (b σ) (rhoRow w W)

/-- **`eq:free-first`.**  The first internal head, when free, agrees with the terminal head on
`R_0`. -/
def FreeFirstEq {W : K⟦X⟧} (E : EndHeads K w W) (B1 : ℤˣ → Matrix (Fin (w + 1)) (Fin (w + 1)) K) :
    Prop :=
  ∀ σ x, rhoRow w W ⬝ᵥ x = 0 → B1 σ *ᵥ x = E.T σ *ᵥ x

variable {W : K⟦X⟧} {E : EndHeads K w W}
  {Ba Ba1 : ℤˣ → Matrix (Fin (w + 1)) (Fin (w + 1)) K} {ℓ : Fin (w + 1) → K}
  {b : ℤˣ → Fin (w + 1) → K}

/-- The last head of a cell has the free first-head equality on `R_0`. -/
theorem CellBlocksEq.on_R0 (h : CellBlocksEq E Ba Ba1 ℓ b) : FreeFirstEq E Ba1 := by
  intro σ x hx
  rw [(h σ).2, Matrix.add_mulVec]
  simp [Matrix.vecMulVec_mulVec, hx]

/-- The positive rows of the first head of a cell are those of `A_σ`. -/
theorem CellBlocksEq.first_rows (h : CellBlocksEq E Ba Ba1 ℓ b) (σ : ℤˣ) {i : Fin (w + 1)}
    (hi : i ≠ 0) (j : Fin (w + 1)) : Ba σ i j = E.A σ i j := by
  rw [(h σ).1]
  simp [Matrix.vecMulVec_apply, e0, hi]

/-- The first head of a cell differs from `A_σ` by the rank-one term `e r_σ`, so `Δ`-differences of
the first head are those of the initial head on `R_0` up to constants: `(B_a^σ - A_σ) x ∈ 𝕂 e`. -/
theorem CellBlocksEq.first_inKe (h : CellBlocksEq E Ba Ba1 ℓ b) (σ : ℤˣ) (x : Fin (w + 1) → K) :
    InKe w ((Ba σ - E.A σ) *ᵥ x) := by
  rw [(h σ).1, add_sub_cancel_left]
  exact ⟨readRow (gram w W) ℓ b σ ⬝ᵥ x, by simp [Matrix.vecMulVec_mulVec]⟩

/-! ### `lem:two-starts` -/

/-- **The variation of `lem:two-starts`** for a driver `u ∈ R_0`: a derivation `D` of `𝕂` (the
log derivative with input `z^p u` over the low field) fixing the end heads, `ρ`, the Gram matrix,
`χ` and `u`; the vectors `b_σ` with `\dot b_σ = χ⁻¹(Δ_σ u + r_σ(u) e)` (`eq:cell-dot`); the paired
sum of `A_σ - Q_σ` constant on `R`; and the sum over the two readings of the projected expression
`eq:cell-projected` constant along the variation. -/
structure StartVariation (E : EndHeads K w W) (u : Fin (w + 1) → K) where
  /-- The variation. -/
  D : Derivation ℤ K K
  /-- The monic `χ`. -/
  χ : K
  /-- The common moving row `ℓ`. -/
  ℓ : Fin (w + 1) → K
  /-- The vectors `b_σ`. -/
  b : ℤˣ → Fin (w + 1) → K
  χ_ne : χ ≠ 0
  fix_χ : D χ = 0
  fix_u : FixedV D u
  fix_A : ∀ σ, FixedM D (E.A σ)
  fix_T : ∀ σ, FixedM D (E.T σ)
  fix_ρ : FixedV D (rhoRow w W)
  fix_G : FixedM D (gram w W)
  /-- `eq:cell-dot`. -/
  dot_b : ∀ σ, dv D (b σ) =
    χ⁻¹ • (E.Δ σ *ᵥ u + (readRow (gram w W) ℓ b σ ⬝ᵥ u) • e0 w)
  /-- The paired sum of `A_σ - Q_σ` is a constant on all of `R`. -/
  sum_AQ : ∀ x, InKe w ((E.Δ 1 *ᵥ x - (rhoRow w W ⬝ᵥ x) • b 1) +
    (E.Δ (-1) *ᵥ x - (rhoRow w W ⬝ᵥ x) • b (-1)))
  /-- The sum of the two readings of `eq:cell-projected` is constant along the variation. -/
  const : ∀ x, FixedV D x → InKe w (dv D
    (projExpr (E.A 1) (E.T 1) (rhoRow w W) (b 1) (readRow (gram w W) ℓ b 1) u x +
      projExpr (E.A (-1)) (E.T (-1)) (rhoRow w W) (b (-1))
        (readRow (gram w W) ℓ b (-1)) u x))

variable [CharZero K]

/-- **`lem:two-starts`.**  If a variation as above exists for every driver `u ∈ R_0`
(the situation in which both first heads start cells), then `π Δ_+|_{R_0} = 0`. -/
theorem lem_two_starts (hW : constantCoeff W ≠ 0) (E : EndHeads K w W)
    (hvar : ∀ u, rhoRow w W ⬝ᵥ u = 0 → Nonempty (StartVariation E u)) :
    ∀ x, rhoRow w W ⬝ᵥ x = 0 → InKe w (E.Δ 1 *ᵥ x) := by
  refine lem_two_starts_of_quad hW E fun u hu hq => ?_
  obtain ⟨V⟩ := hvar u hu
  exact two_starts_jet hW E V.D V.χ_ne V.fix_χ V.b hu V.fix_u V.fix_A V.fix_T V.fix_ρ V.fix_G
    V.dot_b V.sum_AQ V.const hq

/-! ### `lem:free-stop` -/

/-- **The hypotheses of `lem:free-stop`** on a run of free heads `X_1, …, X_k` (row-deleted
deviations, `k ≥ 1`) with the stop `X_k`-column zero, for the signature span `d < w`,
`c = w - d`: `eq:pivot` for `D = A_+ - A_-` (`D e_w` of order `c` with `[z^c] D e_w = -r`,
`r = r_1(e_d) ≠ 0`), `D e_d` and `X_1 e_d` of zero constant, the columns `X_j e_w` of order at
least `c`, `r_j(e_w) = 0`, and the identities `eq:free-edge` at `1 ≤ j < k` for the driver `e_d`
and the input `e_w`. -/
structure FreeRun (K : Type*) [Field K] (w d c k : ℕ) where
  /-- `D = A_+ - A_-`. -/
  D : Matrix (Fin (w + 1)) (Fin (w + 1)) K
  /-- The deviations `X_j`. -/
  X : ℕ → Matrix (Fin (w + 1)) (Fin (w + 1)) K
  /-- The value `r = r_1(e_d)`. -/
  r : K
  /-- The values `r_j(e_w)`. -/
  rj : ℕ → K
  hcd : c + d = w
  hc : 1 ≤ c
  hk : 1 ≤ k
  hr : r ≠ 0
  pivot_low : Vz (D *ᵥ mono w w) c
  pivot_val : (D *ᵥ mono w w) ⟨c, by omega⟩ = -r
  zero_Du : (D *ᵥ mono w d) 0 = 0
  zero_Xu : (X 1 *ᵥ mono w d) 0 = 0
  order_X : ∀ j, 1 ≤ j → j ≤ k → Vz (X j *ᵥ mono w w) c
  rj_zero : ∀ j, rj j = 0
  edge : ∀ j, 1 ≤ j → j < k →
    InKe w (freeEdge D (X 1) (X j) (X (j + 1)) (mono w d) (mono w w) r (rj j))
  /-- The stop: `[z^c] X_k e_w = 0`. -/
  stop : (X k *ᵥ mono w w) ⟨c, by omega⟩ = 0

/-- **`lem:free-stop`.**  `[z^c] X_1 e_w = 0`. -/
theorem lem_free_stop {d c k : ℕ} (R : FreeRun K w d c k) :
    (R.X 1 *ᵥ mono w w) ⟨c, by have := R.hcd; omega⟩ = 0 :=
  free_stop_of_edges R.hcd R.hc R.hk R.D R.X R.r R.hr R.rj R.pivot_low R.pivot_val R.zero_Du
    R.zero_Xu R.order_X R.rj_zero R.edge R.stop

end SkewRestorationClock.Cell
