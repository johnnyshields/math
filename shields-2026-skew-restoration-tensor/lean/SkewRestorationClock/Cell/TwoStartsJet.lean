/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Cell/TwoStartsJet.lean (nonspanning ribbon head inclusions (ribbonSelInclNonspanning))
import SkewRestorationClock.Cell.EndHeads
import SkewRestorationClock.Cell.FreeStop

/-!
# The second derivative in `lem:two-starts`

Formalizes `shields-2026-skew-restoration-clock.tex`, «Admitting a mark on a single copy»
(`sec:cell`, `lem:two-starts`, proof): "In the quotient defining `d_σ` the two log derivatives on
the first shifted head are the negatives of the intrinsic terminal and parent start actions [...]
Thus `\dot b_σ = (Δ_σ u + e r_σ(u))/χ`. [...] Expanding and projecting gives
`π{Q_σ M_u(1 - A_σ) + M_{A_σ u} A_σ - Q_σ M_{A_σ u} + Δ_σ u r_σ + r_σ(u)(A_σ - Q_σ)}`. [...] In
`(eq:cell-projected)` the first three terms have zero projected second derivative.  The fourth
summed term contributes `-z' \dot r(u) ρ/χ`, the fifth `-2 z' \dot r(u) ρ/χ`.  Thus
`z' ρ(u Δ_+ u) = 0`."

The variation is a derivation `D` of `𝕂`, applied coordinatewise (`dv`).  It fixes the end heads
`A_σ`, `T_σ`, the functional `ρ`, the Gram matrix, `χ`, and the driver `u ∈ R_0`.  The data are
`b_σ ∈ R` with `\dot b_σ = χ⁻¹(Δ_σ u + r_σ(u) e)` (`eq:cell-dot`), the rows
`r_σ = ℓ + b_{-σ}^♭` of `eq:cell-blocks` (`rowOf`), and the operator `Q_σ = T_σ + b_σ ρ`
(`qApp`).  `projExpr` is the operator of `eq:cell-projected` applied to a fixed vector `x`.

`two_starts_jet` is: if the paired sum of `A_σ - Q_σ` is a constant on all of `R`, and the sum over
the two readings of `projExpr` is constant along the variation, then `ρ(u Δ_+ u) ≠ 0` forces
`π Δ_+ u = 0`.  With `lem_two_starts_of_quad` this gives `π Δ_+|_{R_0} = 0`.

The identity that the derivative of the mate's projection on the two first heads is the expression
`projExpr`, and that the sum of the two readings is constant along the variation (the source
value), are inputs.

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open PowerSeries Matrix SkewRestorationClock.Operators

variable {K : Type*} [Field K]

section Derivation

variable (D : Derivation ℤ K K) {ι : Type*}

/-- The coordinatewise derivative of a vector. -/
def dv (v : ι → K) : ι → K := fun i => D (v i)

/-- Every coordinate of the vector is killed by the derivation. -/
def FixedV (v : ι → K) : Prop := ∀ i, D (v i) = 0

/-- Every entry of the matrix is killed by the derivation. -/
def FixedM {m n : Type*} (M : Matrix m n K) : Prop := ∀ i j, D (M i j) = 0

variable {D}

theorem FixedV.dv_eq {v : ι → K} (h : FixedV D v) : dv D v = 0 := funext h

theorem dv_add (v v' : ι → K) : dv D (v + v') = dv D v + dv D v' := by
  funext i; simp [dv]

theorem dv_sub (v v' : ι → K) : dv D (v - v') = dv D v - dv D v' := by
  funext i; simp [dv]

theorem dv_smul (c : K) (v : ι → K) : dv D (c • v) = D c • v + c • dv D v := by
  funext i
  simp only [dv, Pi.smul_apply, Pi.add_apply, smul_eq_mul, Derivation.leibniz]
  ring

theorem dv_zero : dv D (0 : ι → K) = 0 := by
  funext i; simp [dv]

theorem FixedV.add {v v' : ι → K} (h : FixedV D v) (h' : FixedV D v') : FixedV D (v + v') := by
  intro i; simp [h i, h' i]

theorem FixedV.sub {v v' : ι → K} (h : FixedV D v) (h' : FixedV D v') : FixedV D (v - v') := by
  intro i; simp [h i, h' i]

theorem fixedV_e0 {w : ℕ} : FixedV D (e0 w : Fin (w + 1) → K) := by
  intro i; simp only [e0, Pi.single_apply]; split_ifs <;> simp

theorem FixedV.dot [Fintype ι] {a b : ι → K} (ha : FixedV D a) (hb : FixedV D b) :
    D (a ⬝ᵥ b) = 0 := by
  simp only [dotProduct, map_sum, Derivation.leibniz, smul_eq_mul, ha _, hb _]
  simp

theorem dv_dot [Fintype ι] (a b : ι → K) :
    D (a ⬝ᵥ b) = dv D a ⬝ᵥ b + a ⬝ᵥ dv D b := by
  simp only [dotProduct, map_sum, Derivation.leibniz, smul_eq_mul, dv, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun c _ => by ring

theorem dv_mulVec {m n : Type*} [Fintype n] {M : Matrix m n K} (hM : FixedM D M) (v : n → K) :
    dv D (M *ᵥ v) = M *ᵥ dv D v := by
  funext i
  simp only [dv, Matrix.mulVec, dotProduct, map_sum, Derivation.leibniz, smul_eq_mul, hM i _]
  simp

theorem FixedV.mulVec {m n : Type*} [Fintype n] {M : Matrix m n K} {v : n → K}
    (hM : FixedM D M) (hv : FixedV D v) : FixedV D (M *ᵥ v) := by
  intro i
  have := congrFun (dv_mulVec hM v) i
  rw [hv.dv_eq] at this
  simpa [dv] using this

theorem fixedM_sub {m n : Type*} {M N : Matrix m n K} (hM : FixedM D M) (hN : FixedM D N) :
    FixedM D (M - N) := by
  intro i j; simp [hM i j, hN i j]

theorem fixedM_mulMat {w : ℕ} {a : Fin (w + 1) → K} (ha : FixedV D a) :
    FixedM D (mulMat w (ofVec w a)) := by
  intro i j
  simp only [mulMat_apply]
  split_ifs with h
  · rw [coeff_ofVec_of_lt a (by omega)]; exact ha _
  · simp

theorem FixedV.rm {w : ℕ} {a b : Fin (w + 1) → K} (ha : FixedV D a) (hb : FixedV D b) :
    FixedV D (rm a b) := FixedV.mulVec (fixedM_mulMat ha) hb

end Derivation

section Expr

variable {w : ℕ}

/-- The operator `Q = T + b ρ` applied to `y`. -/
def qApp (T : Matrix (Fin (w + 1)) (Fin (w + 1)) K) (ρ b y : Fin (w + 1) → K) :
    Fin (w + 1) → K :=
  T *ᵥ y + (ρ ⬝ᵥ y) • b

/-- The row `r_σ = ℓ + b_{-σ}^♭` of `eq:cell-blocks`, for `b_{-σ}` the vector `b'`. -/
noncomputable def rowOf (G : Matrix (Fin (w + 1)) (Fin (w + 1)) K) (ℓ b' : Fin (w + 1) → K) :
    Fin (w + 1) → K := ℓ + G *ᵥ b'

/-- The operator of `eq:cell-projected` for one reading, applied to `x`:
`Q M_u (1 - A) x + M_{A u} A x - Q M_{A u} x + (r · x) Δ u + (r · u)(A - Q) x`. -/
noncomputable def projExpr (A T : Matrix (Fin (w + 1)) (Fin (w + 1)) K)
    (ρ b r u x : Fin (w + 1) → K) : Fin (w + 1) → K :=
  qApp T ρ b (rm u (x - A *ᵥ x)) + rm (A *ᵥ u) (A *ᵥ x) - qApp T ρ b (rm (A *ᵥ u) x)
    + (r ⬝ᵥ x) • ((A - T) *ᵥ u) + (r ⬝ᵥ u) • (A *ᵥ x - qApp T ρ b x)

/-- The part of `projExpr` independent of the variation. -/
noncomputable def projConst (A T : Matrix (Fin (w + 1)) (Fin (w + 1)) K) (u x : Fin (w + 1) → K) :
    Fin (w + 1) → K :=
  T *ᵥ rm u (x - A *ᵥ x) + rm (A *ᵥ u) (A *ᵥ x) - T *ᵥ rm (A *ᵥ u) x

/-- The scalar of `projExpr` multiplying `b`, apart from `-(r · u)(ρ · x)`. -/
noncomputable def projKappa (A : Matrix (Fin (w + 1)) (Fin (w + 1)) K) (ρ u x : Fin (w + 1) → K) :
    K := ρ ⬝ᵥ rm u (x - A *ᵥ x) - ρ ⬝ᵥ rm (A *ᵥ u) x

theorem projExpr_decomp (A T : Matrix (Fin (w + 1)) (Fin (w + 1)) K) (ρ b r u x : Fin (w + 1) → K) :
    projExpr A T ρ b r u x = projConst A T u x + (r ⬝ᵥ u) • ((A - T) *ᵥ x)
      + (projKappa A ρ u x - (r ⬝ᵥ u) * (ρ ⬝ᵥ x)) • b + (r ⬝ᵥ x) • ((A - T) *ᵥ u) := by
  simp only [projExpr, projConst, projKappa, qApp, Matrix.sub_mulVec]
  module

/-- The second derivative of an expression `c + t g + (κ - t ω) b + s h` with `c, g, h, κ, ω`
fixed. -/
theorem dd_expr {D : Derivation ℤ K K} {ι : Type*} (c g h b : ι → K) (κ ω t s : K)
    (hc : FixedV D c) (hg : FixedV D g) (hh : FixedV D h) (hκ : D κ = 0) (hω : D ω = 0) :
    dv D (dv D (c + t • g + (κ - t * ω) • b + s • h)) =
      D (D t) • (g - ω • b) - (2 * ω * D t) • dv D b + (κ - t * ω) • dv D (dv D b)
        + D (D s) • h := by
  funext i
  simp only [dv, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, map_add, map_sub,
    Derivation.leibniz, hc i, hg i, hh i, hκ, hω, map_zero]
  ring

end Expr

end SkewRestorationClock.Cell
