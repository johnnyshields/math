-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Poles/EndFilter/LocalForcing.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Poles/EndFilter/LocalForcing.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Poles/EndFilter/LocalForcing.lean (dependency closure of the cell admission)
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

/-!
# The regular part of the cap forcing on a connected component

Formalizes `shields-2026-skew-ribbon-period.tex`, section "Endpoint poles and outward boundary
defects" (`sec:poles`, `lem:local-forcing`, `eq:local-pole-data`, `eq:cap-pole-regular`, and the
endpoint summands after `eq:end-pole-expansion`).

A connected component has core rows `I` and core columns `C` with invertible
`K = JT(I, C)`, the top row `s` with entries `a₀ = h_{s-C}` on `C`, and the bottom column `0` with
entries `b = h_I`.  The endpoint vector `(1, -a₀ K⁻¹)` on the rows `(s, I)` annihilates the columns
`C`, and its value at a column `z` is `g_z = h_{s-z} - a₀ K⁻¹ M(I, z)`; at the column `0` it is
`F_D = h_s - a₀ K⁻¹ b`.  A fresh vacancy row `σ` with entries `m_σ = M(σ, C)` has the projected
vector `(1, -m_σ K⁻¹)` on the rows `(σ, I)`, with value `f_σ = h_σ - m_σ K⁻¹ b` at `0` and
`k(σ, z) = h_{σ-z} - m_σ K⁻¹ M(I, z)` at `z`.

* `capVec_annihilates`, `capVec_eq_of_annihilates`: with `f_σ ≠ 0` the cap vector normalized by
  `ℓ_s = 1` and annihilating the columns `C ∪ {0}` exists and is unique; it is the endpoint vector
  corrected by `-F_D / f_σ` times the fresh vector.
* `capForcing_vacancy` is `eq:cap-pole-regular` at a vacancy anchor:
  `G_z = g_z - F_D U_z` with `U_z = k(σ, z) / f_σ`.
* `capForcing_bottom` is the bottom-column anchor: `G_z = g_z`, `U_z = 0`.
* `coreColCap_annihilates`, `coreColCap_unique`, `capForcing_coreColumn` are the proper-core-column
  anchor: with `d_σ = e_σᵗ K⁻¹ b ≠ 0` the limiting cap vector annihilating the core columns other than
  `σ` and the bottom column is the endpoint vector corrected by `-F_D / d_σ` times the row `σ` of
  `K⁻¹`, and `G_z = g_z - F_D U_z` with `U_z = e_σᵗ K⁻¹ M(I, z) / d_σ`.
* `top_row_projection`: the full component system solved against the top unit vector projects a
  row `z` to `f_z / F_D`.
* `endpoint_summand`: `-G_z f_z / F_D = -f_z g_z / F_D + U_z f_z`.

**Differs from the paper's route.**  The paper reads the identity off the complete solve of the cap
system; here the cap vector is written down and checked against the cap columns, and uniqueness is
the invertibility of the bordered core.  At the proper-core-column anchor the limiting vector is
characterized directly by its limiting equations (the own coefficient of the shared unit is
`O(ν⁻¹)` and drops out); the passage from the `ν`-dependent cap to that limit is not covered here.

Sorry-free.
-/

namespace SkewRibbonPeriod.LocalForcing

open Matrix

variable {F : Type*} [Field F] {n : Type*} [Fintype n] [DecidableEq n]

section Data

variable (Km : Matrix n n F) (a0 b mσ : n → F) (hs hσ : F)

/-- `F_D = h_s - a₀ K⁻¹ b`. -/
noncomputable def localFD : F := hs - a0 ⬝ᵥ (Km⁻¹ *ᵥ b)

/-- `f_σ = h_σ - m_σ K⁻¹ b`. -/
noncomputable def freshF : F := hσ - mσ ⬝ᵥ (Km⁻¹ *ᵥ b)

/-- The row coefficients of the cap vector on the core rows `I`:
`-a₀ K⁻¹ + (F_D / f_σ) m_σ K⁻¹`. -/
noncomputable def capCore : n → F :=
  -(Km⁻¹ᵀ *ᵥ a0) + (localFD Km a0 b hs / freshF Km b mσ hσ) • (Km⁻¹ᵀ *ᵥ mσ)

/-- The coefficient of the cap vector on the fresh row `σ`: `-F_D / f_σ`. -/
noncomputable def capFresh : F := -(localFD Km a0 b hs / freshF Km b mσ hσ)

/-- The value of the row vector `(1, ℓ_I, ℓ_σ)` on a column with entries `x_s` (row `s`), `x_I` and
`x_σ`. -/
def rowVal (ℓI : n → F) (ℓσ : F) (xs : F) (xI : n → F) (xσ : F) : F :=
  xs + ℓI ⬝ᵥ xI + ℓσ * xσ

end Data

variable {Km : Matrix n n F} {a0 b mσ : n → F} {hs hσ : F}

theorem transpose_inv_mulVec_dot (Km : Matrix n n F) (v w : n → F) :
    (Km⁻¹ᵀ *ᵥ v) ⬝ᵥ w = v ⬝ᵥ (Km⁻¹ *ᵥ w) := by
  rw [mulVec_transpose, dotProduct_mulVec]

/-- The cap vector annihilates every core column `c` (`x_s = a₀ c`, `x_I = K(·, c)`,
`x_σ = m_σ c`) and the bottom column (`x_s = h_s`, `x_I = b`, `x_σ = h_σ`). -/
theorem capVec_annihilates (hK : IsUnit Km.det) (hf : freshF Km b mσ hσ ≠ 0) :
    (∀ c : n, rowVal (capCore Km a0 b mσ hs hσ) (capFresh Km a0 b mσ hs hσ) (a0 c)
        (fun i => Km i c) (mσ c) = 0) ∧
      rowVal (capCore Km a0 b mσ hs hσ) (capFresh Km a0 b mσ hs hσ) hs b hσ = 0 := by
  have hinv : Km⁻¹ * Km = 1 := nonsing_inv_mul Km hK
  constructor
  · intro c
    have key : ∀ v : n → F, (Km⁻¹ᵀ *ᵥ v) ⬝ᵥ (fun i => Km i c) = v c := fun v => by
      rw [transpose_inv_mulVec_dot]
      have : Km⁻¹ *ᵥ (fun i => Km i c) = Pi.single c 1 := by
        ext j
        have := congrFun (congrFun hinv j) c
        simpa [mulVec, dotProduct, Matrix.mul_apply, Matrix.one_apply, Pi.single_apply,
          eq_comm] using this
      rw [this, dotProduct_single, mul_one]
    unfold rowVal capCore capFresh
    rw [add_dotProduct, neg_dotProduct, smul_dotProduct, key, key, smul_eq_mul]
    ring
  · unfold rowVal capCore capFresh
    rw [add_dotProduct, neg_dotProduct, smul_dotProduct, transpose_inv_mulVec_dot,
      transpose_inv_mulVec_dot, smul_eq_mul]
    have e1 : hs - a0 ⬝ᵥ (Km⁻¹ *ᵥ b) = localFD Km a0 b hs := rfl
    have e2 : hσ - mσ ⬝ᵥ (Km⁻¹ *ᵥ b) = freshF Km b mσ hσ := rfl
    have hd : localFD Km a0 b hs / freshF Km b mσ hσ * freshF Km b mσ hσ = localFD Km a0 b hs :=
      div_mul_cancel₀ _ hf
    linear_combination e1 - (localFD Km a0 b hs / freshF Km b mσ hσ) * e2 - hd

/-- **Uniqueness.**  A row vector `(1, ℓ_I, ℓ_σ)` annihilating the core columns and the bottom
column is the cap vector. -/
theorem capVec_eq_of_annihilates (hK : IsUnit Km.det) (hf : freshF Km b mσ hσ ≠ 0)
    {ℓI : n → F} {ℓσ : F}
    (hc : ∀ c : n, rowVal ℓI ℓσ (a0 c) (fun i => Km i c) (mσ c) = 0)
    (h0 : rowVal ℓI ℓσ hs b hσ = 0) :
    ℓI = capCore Km a0 b mσ hs hσ ∧ ℓσ = capFresh Km a0 b mσ hs hσ := by
  -- the core equations give `ℓ_I = -(a₀ + ℓ_σ m_σ) K⁻¹`
  have hI : ℓI = -(Km⁻¹ᵀ *ᵥ a0) - ℓσ • (Km⁻¹ᵀ *ᵥ mσ) := by
    have hrow : Kmᵀ *ᵥ ℓI = -(a0 + ℓσ • mσ) := by
      ext c
      have := hc c
      unfold rowVal at this
      simp only [mulVec, dotProduct, transpose_apply, Pi.neg_apply, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul] at this ⊢
      have e : ∑ x, Km x c * ℓI x = ∑ x, ℓI x * Km x c := by
        refine Finset.sum_congr rfl fun x _ => ?_; ring
      rw [e]; linear_combination this
    have hKt : IsUnit Kmᵀ.det := by rwa [det_transpose]
    have := congrArg (fun v => Km⁻¹ᵀ *ᵥ v) hrow
    simp only [mulVec_mulVec, ← transpose_mul, mul_nonsing_inv Km hK, transpose_one,
      one_mulVec] at this
    rw [this, mulVec_neg, mulVec_add, mulVec_smul]
    abel
  -- the bottom equation fixes `ℓ_σ`
  have hσv : ℓσ = capFresh Km a0 b mσ hs hσ := by
    unfold rowVal at h0
    rw [hI, sub_dotProduct, neg_dotProduct, smul_dotProduct, transpose_inv_mulVec_dot,
      transpose_inv_mulVec_dot, smul_eq_mul] at h0
    unfold capFresh
    have e1 : hs - a0 ⬝ᵥ (Km⁻¹ *ᵥ b) = localFD Km a0 b hs := rfl
    have e2 : hσ - mσ ⬝ᵥ (Km⁻¹ *ᵥ b) = freshF Km b mσ hσ := rfl
    have hE : localFD Km a0 b hs = -(ℓσ * freshF Km b mσ hσ) := by
      linear_combination h0 - e1 - ℓσ * e2
    rw [hE, neg_div, neg_neg, mul_div_cancel_right₀ _ hf]
  refine ⟨?_, hσv⟩
  rw [hI, hσv]
  unfold capCore capFresh
  rw [neg_smul, sub_neg_eq_add]

/-- `g_z = h_{s-z} - a₀ K⁻¹ M(I, z)`. -/
noncomputable def localG (Km : Matrix n n F) (a0 : n → F) (hsz : F) (Mz : n → F) : F :=
  hsz - a0 ⬝ᵥ (Km⁻¹ *ᵥ Mz)

/-- `k(σ, z) = h_{σ-z} - m_σ K⁻¹ M(I, z)`. -/
noncomputable def crossK (Km : Matrix n n F) (mσ : n → F) (hσz : F) (Mz : n → F) : F :=
  hσz - mσ ⬝ᵥ (Km⁻¹ *ᵥ Mz)

/-- **`eq:cap-pole-regular`, vacancy anchor.**  The cap forcing at the column `z` (entries
`h_{s-z}`, `M(I, z)`, `h_{σ-z}`) is `G_z = g_z - F_D U_z` with `U_z = k(σ, z) / f_σ`. -/
theorem capForcing_vacancy (hsz hσz : F) (Mz : n → F) :
    rowVal (capCore Km a0 b mσ hs hσ) (capFresh Km a0 b mσ hs hσ) hsz Mz hσz =
      localG Km a0 hsz Mz - localFD Km a0 b hs * (crossK Km mσ hσz Mz / freshF Km b mσ hσ) := by
  unfold rowVal capCore capFresh localG crossK
  rw [add_dotProduct, neg_dotProduct, smul_dotProduct, transpose_inv_mulVec_dot,
    transpose_inv_mulVec_dot, smul_eq_mul]
  ring

/-- **`eq:cap-pole-regular`, bottom-column anchor.**  The endpoint vector `(1, -a₀ K⁻¹)` has
forcing `G_z = g_z`, i.e. `U_z = 0`. -/
theorem capForcing_bottom (hsz : F) (Mz : n → F) :
    hsz + (-(Km⁻¹ᵀ *ᵥ a0)) ⬝ᵥ Mz = localG Km a0 hsz Mz := by
  rw [neg_dotProduct, transpose_inv_mulVec_dot]
  unfold localG
  ring

section CoreColumn

/-! ### The proper-core-column anchor

At a shared core-column unit `σ` the own coefficient of the cap vector is `O(ν⁻¹)`; the limiting
cap vector `(1, ℓ_I)` on the rows `(s, I)` annihilates the core columns other than `σ` and the
bottom column.  It is the endpoint vector corrected by `-F_D / d_σ` times the row `σ` of `K⁻¹`,
where `d_σ = e_σᵗ K⁻¹ b`. -/

variable (Km : Matrix n n F) (a0 b : n → F) (hs : F) (σ : n)

/-- `d_σ = e_σᵗ K⁻¹ b`, the Cramer coefficient of the bottom column at the anchor `σ`. -/
noncomputable def coreD : F := (Km⁻¹ *ᵥ b) σ

/-- The limiting cap vector on the core rows at a core-column anchor:
`-a₀ K⁻¹ - (F_D / d_σ) e_σᵗ K⁻¹`. -/
noncomputable def coreColCap : n → F :=
  -(Km⁻¹ᵀ *ᵥ a0) - (localFD Km a0 b hs / coreD Km b σ) • (Km⁻¹ᵀ *ᵥ Pi.single σ 1)

/-- `U_z = e_σᵗ K⁻¹ M(I, z) / e_σᵗ K⁻¹ b`. -/
noncomputable def coreU (Mz : n → F) : F := (Km⁻¹ *ᵥ Mz) σ / coreD Km b σ

end CoreColumn

theorem single_transpose_inv_dot (Km : Matrix n n F) (σ : n) (w : n → F) :
    (Km⁻¹ᵀ *ᵥ Pi.single σ 1) ⬝ᵥ w = (Km⁻¹ *ᵥ w) σ := by
  rw [transpose_inv_mulVec_dot, single_one_dotProduct]

/-- **Core-column anchor, existence.**  With `d_σ ≠ 0`, the vector `(1, coreColCap)` annihilates
every core column `c ≠ σ` and the bottom column. -/
theorem coreColCap_annihilates (hK : IsUnit Km.det) {σ : n} (hd : coreD Km b σ ≠ 0) :
    (∀ c : n, c ≠ σ → a0 c + coreColCap Km a0 b hs σ ⬝ᵥ (fun i => Km i c) = 0) ∧
      hs + coreColCap Km a0 b hs σ ⬝ᵥ b = 0 := by
  have hinv : Km⁻¹ * Km = 1 := nonsing_inv_mul Km hK
  have hcol : ∀ c : n, Km⁻¹ *ᵥ (fun i => Km i c) = Pi.single c 1 := fun c => by
    ext j
    have := congrFun (congrFun hinv j) c
    simpa [mulVec, dotProduct, Matrix.mul_apply, Matrix.one_apply, Pi.single_apply,
      eq_comm] using this
  constructor
  · intro c hc
    unfold coreColCap
    rw [sub_dotProduct, neg_dotProduct, smul_dotProduct, transpose_inv_mulVec_dot,
      single_transpose_inv_dot, hcol, dotProduct_single, mul_one, Pi.single_apply, if_neg hc.symm,
      smul_zero, sub_zero]
    ring
  · unfold coreColCap
    rw [sub_dotProduct, neg_dotProduct, smul_dotProduct, transpose_inv_mulVec_dot,
      single_transpose_inv_dot, smul_eq_mul]
    have e1 : hs - a0 ⬝ᵥ (Km⁻¹ *ᵥ b) = localFD Km a0 b hs := rfl
    have e2 : (Km⁻¹ *ᵥ b) σ = coreD Km b σ := rfl
    rw [e2, div_mul_cancel₀ _ hd]
    linear_combination e1

/-- **Core-column anchor, uniqueness.**  A vector `(1, ℓ_I)` annihilating every core column other
than `σ` and the bottom column is `coreColCap`. -/
theorem coreColCap_unique (hK : IsUnit Km.det) {σ : n} (hd : coreD Km b σ ≠ 0) {ℓI : n → F}
    (hc : ∀ c : n, c ≠ σ → a0 c + ℓI ⬝ᵥ (fun i => Km i c) = 0) (h0 : hs + ℓI ⬝ᵥ b = 0) :
    ℓI = coreColCap Km a0 b hs σ := by
  -- `ℓ_I K = -a₀ + μ e_σ` with `μ = a₀_σ + ℓ_I K(·, σ)`
  set μ := a0 σ + ℓI ⬝ᵥ (fun i => Km i σ) with hμ
  have hrow : Kmᵀ *ᵥ ℓI = -a0 + μ • Pi.single σ 1 := by
    ext c
    have key : (Kmᵀ *ᵥ ℓI) c = ℓI ⬝ᵥ (fun i => Km i c) := by
      simp only [mulVec, dotProduct, transpose_apply]
      exact Finset.sum_congr rfl fun x _ => mul_comm _ _
    rw [key]
    by_cases hcσ : c = σ
    · subst hcσ
      simp only [Pi.add_apply, Pi.neg_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul,
        mul_one]
      rw [hμ]; ring
    · simp only [Pi.add_apply, Pi.neg_apply, Pi.smul_apply, Pi.single_apply, if_neg hcσ,
        smul_zero, add_zero]
      linear_combination hc c hcσ
  have hI : ℓI = -(Km⁻¹ᵀ *ᵥ a0) + μ • (Km⁻¹ᵀ *ᵥ Pi.single σ 1) := by
    have := congrArg (fun v => Km⁻¹ᵀ *ᵥ v) hrow
    simp only [mulVec_mulVec, ← transpose_mul, mul_nonsing_inv Km hK, transpose_one,
      one_mulVec] at this
    rw [this, mulVec_add, mulVec_neg, mulVec_smul]
  -- the bottom equation fixes `μ = -F_D / d_σ`
  have hμv : μ = -(localFD Km a0 b hs / coreD Km b σ) := by
    rw [hI, add_dotProduct, neg_dotProduct, smul_dotProduct, transpose_inv_mulVec_dot,
      single_transpose_inv_dot, smul_eq_mul] at h0
    have e1 : hs - a0 ⬝ᵥ (Km⁻¹ *ᵥ b) = localFD Km a0 b hs := rfl
    have e2 : (Km⁻¹ *ᵥ b) σ = coreD Km b σ := rfl
    rw [e2] at h0
    field_simp
    linear_combination h0 - e1
  rw [hI, hμv]
  unfold coreColCap
  rw [neg_smul, ← sub_eq_add_neg]

/-- **`eq:cap-pole-regular`, proper-core-column anchor.**  The forcing of `(1, coreColCap)` at the
column `z` is `G_z = g_z - F_D U_z` with `U_z = e_σᵗ K⁻¹ M(I, z) / e_σᵗ K⁻¹ b`. -/
theorem capForcing_coreColumn (σ : n) (hsz : F) (Mz : n → F) :
    hsz + coreColCap Km a0 b hs σ ⬝ᵥ Mz =
      localG Km a0 hsz Mz - localFD Km a0 b hs * coreU Km b σ Mz := by
  unfold coreColCap coreU localG
  rw [sub_dotProduct, neg_dotProduct, smul_dotProduct, transpose_inv_mulVec_dot,
    single_transpose_inv_dot, smul_eq_mul]
  ring

/-! ### The lower side

The lower cap is the column dual: its vector `(1, r_C)` on the columns `(0, C)` annihilates the
core rows and the top row, which is the upper statement for `Kᵀ` with the roles of `a₀` and `b`
exchanged.  The endpoint factor is the same `F_D`. -/

/-- `F_D` is unchanged by the column dual: `h_s - b K⁻ᵀ a₀ = h_s - a₀ K⁻¹ b`. -/
theorem localFD_transpose (Km : Matrix n n F) (a0 b : n → F) (hs : F) :
    localFD Kmᵀ b a0 hs = localFD Km a0 b hs := by
  unfold localFD
  rw [← transpose_nonsing_inv, dotProduct_comm, transpose_inv_mulVec_dot]

/-- **Lower side of `eq:cap-pole-regular`, proper-core-row anchor.**  The lower limiting vector at a
core-row anchor `τ` has forcing `F_z = f_z - F_D V_z`, with `f_z = h_z - M(z, C) K⁻¹ b` and
`V_z = M(z, C) K⁻¹ e_τ / a₀ K⁻¹ e_τ`, read through the column dual. -/
theorem lowerForcing_coreRow (Km : Matrix n n F) (a0 b : n → F) (hs : F) (τ : n) (hz : F)
    (Mz : n → F) :
    hz + coreColCap Kmᵀ b a0 hs τ ⬝ᵥ Mz =
      localG Kmᵀ b hz Mz - localFD Km a0 b hs * coreU Kmᵀ a0 τ Mz := by
  rw [capForcing_coreColumn, localFD_transpose]

/-- **The exact top-row projection** (`eq:local-pole-data`).  Let `(x_C, x_0)` solve the full
component system against the top unit vector: `a₀ ⬝ x_C + h_s x_0 = 1` on the top row and
`K x_C + b x_0 = 0` on the core rows.  Then for any row `z` with entries `M(z, C)` and `h_z`,
`M(z, C) ⬝ x_C + h_z x_0 = f_z / F_D`, with `f_z = h_z - M(z, C) K⁻¹ b`. -/
theorem top_row_projection (hK : IsUnit Km.det) (hFD : localFD Km a0 b hs ≠ 0) {xC : n → F}
    {x0 : F} (htop : a0 ⬝ᵥ xC + hs * x0 = 1) (hcore : Km *ᵥ xC + x0 • b = 0) (Mz : n → F)
    (hz : F) :
    Mz ⬝ᵥ xC + hz * x0 = freshF Km b Mz hz / localFD Km a0 b hs := by
  have hxC : xC = -(x0 • (Km⁻¹ *ᵥ b)) := by
    have := congrArg (fun v => Km⁻¹ *ᵥ v) hcore
    simp only [mulVec_add, mulVec_mulVec, nonsing_inv_mul Km hK, one_mulVec, mulVec_smul,
      mulVec_zero] at this
    exact eq_neg_of_add_eq_zero_left this
  have hx0 : x0 * localFD Km a0 b hs = 1 := by
    rw [hxC, dotProduct_neg, dotProduct_smul, smul_eq_mul] at htop
    unfold localFD
    linear_combination htop
  rw [eq_div_iff hFD, hxC, dotProduct_neg, dotProduct_smul, smul_eq_mul]
  unfold freshF
  linear_combination (hz - Mz ⬝ᵥ (Km⁻¹ *ᵥ b)) * hx0

/-- The endpoint summand after `eq:end-pole-expansion`: with `G = g - F_D U`,
`-G f / F_D = -f g / F_D + U f`. -/
theorem endpoint_summand {G g f FD U : F} (hFD : FD ≠ 0) (hG : G = g - FD * U) :
    -(G * f / FD) = -(f * g / FD) + U * f := by
  rw [hG]
  field_simp
  ring

end SkewRibbonPeriod.LocalForcing
