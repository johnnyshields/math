/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Operators/HeadAlgebra.lean (private-count and pole-threshold route for the ribbon private words)
import SkewRestorationClock.Operators.Adjoint
import SkewRestorationClock.Operators.Edge
import SkewRestorationClock.Operators.Heads
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# The objects of the end inclusions

Formalizes `shields-2026-skew-restoration-clock.tex`, «Ribbon outers and stationary private
intervals» and «The end inclusions for ribbon outers» (`sec:ribbon-outer`, `sec:heads`,
`eq:form`, `eq:head-split`, `eq:UV`): the objects shared by the lemmas of both sections.

On `R = K[z]/z^(w+1)`, identified with vectors `Fin (w+1) → K`, for a series `W` with `W(0) ≠ 0`:

* `e0` is the unit `e = 1`, `rhoRow w W` the functional `ρ(x) = [z^w] (W x)` as a row
  (`rhoLin`), `R0 w W = ker ρ`, `piQ` the projection `π : R → R / K e`,
  `E0 w W = e ρ` (`E0`), `corner X = X_{0, w}` the extreme upper entry (so `corner E0 = W(0)`),
  and `flat` the functional `a^♭ = (a, ·)`.
* `HeadSplit` is `eq:head-split`: the plus heads `B_i^+ = A + λ_i^+ E_0 + X_i`, the minus heads
  `B_i^- = B + λ_i^- E_0 - X_i`, with the zero-corner deviations `X_i`, the references `B = A^*`,
  `D = A - B`, `δ_i = λ_i^+ - λ_i^-`.  `HeadSplit` records the equations; `X_i` is then determined by
  `X i = B_i^+ - A - λ_i^+ E_0` (`splitX`).

The head blocks `B_i^σ = P^σ[J_i, J_i]` of a projection `P^σ` are `blk P^σ (i p) (i p) (w + 1)`
(`Operators.Edge`).

Sorry-free.
-/

namespace SkewRestorationClock.Operators

open PowerSeries Matrix

variable {K : Type*} [Field K] {w : ℕ}

/-- The unit `e = 1` of `R`. -/
def e0 (w : ℕ) : Fin (w + 1) → K := Pi.single 0 1

/-- The functional `ρ(x) = [z^w](W x)` as a row: `ρ(z^j) = [z^{w-j}] W`. -/
noncomputable def rhoRow (w : ℕ) (W : K⟦X⟧) : Fin (w + 1) → K := fun j => coeff (w - (j : ℕ)) W

/-- `ρ` as a linear functional. -/
noncomputable def rhoLin (w : ℕ) (W : K⟦X⟧) : (Fin (w + 1) → K) →ₗ[K] K where
  toFun x := rhoRow w W ⬝ᵥ x
  map_add' x y := dotProduct_add _ _ _
  map_smul' c x := by simp [dotProduct_smul]

theorem rhoLin_apply (W : K⟦X⟧) (x : Fin (w + 1) → K) : rhoLin w W x = rhoRow w W ⬝ᵥ x := rfl

/-- `R_0 = ker ρ`. -/
noncomputable def R0 (w : ℕ) (W : K⟦X⟧) : Submodule K (Fin (w + 1) → K) := LinearMap.ker (rhoLin w W)

/-- `π : R → R / K e`. -/
noncomputable def piQ (K : Type*) [Field K] (w : ℕ) : (Fin (w + 1) → K) →ₗ[K] (Fin (w + 1) → K) ⧸ Submodule.span K {(e0 w : Fin (w + 1) → K)} :=
  Submodule.mkQ _

/-- `E_0 = e ρ`. -/
noncomputable def E0 (w : ℕ) (W : K⟦X⟧) : Matrix (Fin (w + 1)) (Fin (w + 1)) K :=
  Matrix.vecMulVec (e0 w) (rhoRow w W)

/-- The extreme upper entry `X_{0,w}` of a matrix on `R`. -/
def corner (X : Matrix (Fin (w + 1)) (Fin (w + 1)) K) : K := X 0 (Fin.last w)

/-- The functional `a^♭ = (a, ·) = ρ(a ·)` as a row. -/
noncomputable def flat (W : K⟦X⟧) (a : Fin (w + 1) → K) : Fin (w + 1) → K := (gram w W) *ᵥ a

theorem rhoRow_eq_gram (W : K⟦X⟧) : rhoRow w W = fun j => gram w W 0 j := by
  ext j
  have hj : (j : ℕ) ≤ w := Nat.lt_succ_iff.mp j.2
  simp [rhoRow, gram, hj]

theorem E0_mulVec (W : K⟦X⟧) (x : Fin (w + 1) → K) : E0 w W *ᵥ x = rhoLin w W x • e0 w := by
  rw [E0, Matrix.vecMulVec_mulVec]
  simp [rhoLin_apply]

theorem corner_E0 (W : K⟦X⟧) : corner (E0 w W) = constantCoeff W := by
  simp [corner, E0, e0, Matrix.vecMulVec, rhoRow]

theorem rhoLin_ne_zero {W : K⟦X⟧} (hW : constantCoeff W ≠ 0) : rhoLin w W ≠ 0 := by
  intro h
  have := LinearMap.congr_fun h (Pi.single (Fin.last w) 1)
  simp [rhoLin_apply, rhoRow, dotProduct_single] at this
  exact hW this

/-- **`R_0` has codimension one**: `dim R_0 + 1 = dim R`. -/
theorem finrank_R0_add_one {W : K⟦X⟧} (hW : constantCoeff W ≠ 0) :
    Module.finrank K (R0 w W) + 1 = w + 1 := by
  have h1 : Module.finrank K (LinearMap.range (rhoLin w W)) ≤ 1 := by
    simpa using Submodule.finrank_le (LinearMap.range (rhoLin w W))
  have h2 : Module.finrank K (LinearMap.range (rhoLin w W)) ≠ 0 := by
    intro h
    rw [Submodule.finrank_eq_zero] at h
    exact rhoLin_ne_zero hW (LinearMap.range_eq_bot.mp h)
  have h3 := LinearMap.finrank_range_add_finrank_ker (rhoLin w W)
  simp only [Module.finrank_fin_fun] at h3
  have h4 := le_antisymm h1 (Nat.pos_of_ne_zero h2)
  rw [h4, add_comm] at h3
  exact h3

/-- The data of `eq:head-split`. -/
structure HeadSplit (w : ℕ) (W : K⟦X⟧) (M : ℕ) where
  /-- The reference `A = C - χ⁻¹ E_0`. -/
  A : Matrix (Fin (w + 1)) (Fin (w + 1)) K
  /-- The plus heads `B_i^+`. -/
  Bp : ℕ → Matrix (Fin (w + 1)) (Fin (w + 1)) K
  /-- The minus heads `B_i^-`. -/
  Bm : ℕ → Matrix (Fin (w + 1)) (Fin (w + 1)) K
  /-- The actual corners `λ_i^+`. -/
  lamP : ℕ → K
  /-- The actual corners `λ_i^-`. -/
  lamM : ℕ → K
  /-- The deviations. -/
  X : ℕ → Matrix (Fin (w + 1)) (Fin (w + 1)) K
  /-- Zero corner. -/
  corner_X : ∀ i, corner (X i) = 0
  /-- `B_i^+ = A + λ_i^+ E_0 + X_i`. -/
  plus : ∀ i, Bp i = A + lamP i • E0 w W + X i
  /-- `B_i^- = B + λ_i^- E_0 - X_i`, `B = A^*`. -/
  minus : ∀ i, Bm i = adj (gram w W) A + lamM i • E0 w W - X i

namespace HeadSplit

variable {W : K⟦X⟧} {M : ℕ} (S : HeadSplit w W M)

/-- The reference `B = A^*`. -/
noncomputable def B : Matrix (Fin (w + 1)) (Fin (w + 1)) K := adj (gram w W) S.A

/-- `D = A - B`. -/
noncomputable def D : Matrix (Fin (w + 1)) (Fin (w + 1)) K := S.A - S.B

/-- `δ_i = λ_i^+ - λ_i^-`. -/
def delta (i : ℕ) : K := S.lamP i - S.lamM i

/-- `U_u = M_u D + M_{Du}`. -/
noncomputable def U (u : K⟦X⟧) : Matrix (Fin (w + 1)) (Fin (w + 1)) K :=
  mulMat w u * S.D + mulMat w (act S.D u)

/-- `V_u = D M_u - M_{Du}`. -/
noncomputable def V (u : K⟦X⟧) : Matrix (Fin (w + 1)) (Fin (w + 1)) K :=
  S.D * mulMat w u - mulMat w (act S.D u)

/-- `D^* = -D` for a symmetric invertible Gram matrix, in particular when `W(0) ≠ 0`. -/
theorem adj_D (hW : constantCoeff W ≠ 0) : adj (gram w W) S.D = -S.D :=
  SkewRestorationClock.Operators.adj_D (isUnit_det_gram hW) (gram_symm W) S.A

/-- `U_u^* = -V_u`. -/
theorem adj_U (hW : constantCoeff W ≠ 0) (u : K⟦X⟧) : adj (gram w W) (S.U u) = -S.V u := by
  have h := SkewRestorationClock.Operators.adj_U (isUnit_det_gram hW) S.D (mulMat w u)
    (mulMat w (act S.D u)) (adj_D S hW) (adj_mulMat (isUnit_det_gram hW) u)
    (adj_mulMat (isUnit_det_gram hW) _)
  simpa [U, V] using h

/-- The difference of the two heads: `B_i^+ - B_i^- = D + δ_i E_0 + 2 X_i`. -/
theorem Bp_sub_Bm (i : ℕ) : S.Bp i - S.Bm i = S.D + S.delta i • E0 w W + (2 : K) • S.X i := by
  rw [S.plus, S.minus]
  simp only [D, B, delta, sub_smul]
  module

/-- The sum of the two heads: `B_i^+ + B_i^- = A + B + (λ_i^+ + λ_i^-) E_0`. -/
theorem Bp_add_Bm (i : ℕ) :
    S.Bp i + S.Bm i = S.A + S.B + (S.lamP i + S.lamM i) • E0 w W := by
  rw [S.plus, S.minus]
  simp only [B, add_smul]
  abel

end HeadSplit

end SkewRestorationClock.Operators
