import EdreiClass.Base
import EdreiClass.Duality
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Analysis.Normed.Field.Basic
import Shields.LinearAlgebra.Matrix.Determinant.PrincipalMinors

/-!
# The Möbius involution, exterior-inverse duality, and the Möbius rigidity stratum

Formalizes `shields-2026-edrei-spectral-classification.tex`, §4 «Exact exterior Edrei
duality» (`subsec:dual-inverse`, `eq:T-involution`, `thm:X-duality`) and §3 «Hook-Schur
positivity and survival of exterior rank» (`subsec:hook-equality`,
`thm:mobius-rigidity`).

Two independent pieces of finite algebra.

**§4.**  The Möbius map `T(w) = -w/(1-w)` of `eq:T-involution` is an involution of
`{w ≠ 1}` (`mobiusT_involutive`, packaged as `mobiusTEquiv`), it fixes the origin, it
is strictly decreasing below `1`, and it exchanges `(0,1)` with the negative axis.
With `h = 1 - f` and the dual symbol `f^vee(t) = 1/f(-t)`, the identity
`h^vee(t) = T(h(-t))` is pure field algebra (`defect_dual_eq`), and from it `t ↦ -t`
is a bijection from the solutions of `h^vee(t) = w` to the solutions of `h(t) = T(w)`
(`bijOn_neg_solutions`), norm-preserving over a normed field (`norm_neg`).  The
`(-1)^k` of `eq:X-duality` is then the elementary `Finset.prod_neg`
(`∏_{t ∈ S} (-t) = (-1)^{|S|} ∏_{t ∈ S} t`), and `X_duality` states `eq:X-duality`
with the branch matching supplied as an explicit hypothesis rather than hidden: the
analytic input is that the modulus ordering of the two branch families corresponds
under negation, and that hypothesis is exactly
`hbranch : ∀ ν < k, χ' ν w = -(χ ν (T w))`.

**§3.**  For `D(z) = (1+αz)/(1-βz)` the coefficients are `d_0 = 1` and
`d_n = β^{n-1}(α+β)`, proved as the power-series identity `(1-βz)·D(z) = 1+αz`
(`mobiusSeries_mul_eq`).  Hence `d_2^2 - d_1 d_3 = 0`, which is
`thm:mobius-rigidity`(1) (`mobius_hook_eq_zero`).  On that family the first two
columns of `p T_{n,2} + (1-p) S_n^2` and of `T_{n,2} + q S_n^2` are proportional, so
both determinants vanish identically: `thm:mobius-rigidity`(4) ⟹ (3)
(`det_mixedStaircase_mobius`) and (4) ⟹ (2) (`staircaseMinor_two_mobius`, routed
through `staircaseMinor_eq_det_pencilWindow`, which is `eq:pencil-general` combined
with `eq:dual-JT`).  The generalized Laplace expansion is `det_add_expand`, a
column-subset expansion of `det(A + B)` over any commutative ring; specialized to
`T_{n,2} + q S_n^2` it gives `natDegree_mixedStaircasePoly_le`, the bound
`deg_q ≤ n - 2` that fixes the summation range of the paper's expansion, together
with the explicit coefficients at `n = 2, 3, 4`.

Matrices in §3 follow the transposed convention of `EdreiClass.symbolWindow` and
`EdreiClass.shiftPow`, which is the convention the pencil results are already stated
in; determinants are unaffected, and row proportionality reads as column
proportionality.

Sorry-free.
-/

namespace EdreiClass

export Shields (det_eq_zero_of_col_eq_smul det_eq_zero_of_row_eq_smul)

open Finset

/-! ### The Möbius involution `T(w) = -w/(1-w)` -/

section Mobius

variable {K : Type*} [Field K]

/-- The Möbius map of `eq:T-involution`, `T(w) = -w/(1-w)`. -/
noncomputable def mobiusT (w : K) : K := -w / (1 - w)

variable {w : K}

@[simp]
theorem mobiusT_zero : mobiusT (0 : K) = 0 := by simp [mobiusT]

/-- `1 - T(w) = (1-w)⁻¹`.  Every other identity about `T` below is a rewriting of
this one. -/
theorem one_sub_mobiusT (hw : w ≠ (1 : K)) : 1 - mobiusT w = (1 - w)⁻¹ := by
  have h : (1 : K) - w ≠ 0 := sub_ne_zero.mpr (Ne.symm hw)
  rw [inv_eq_one_div, eq_div_iff h, mobiusT, sub_mul, div_mul_cancel₀ _ h]
  ring

/-- `T` never takes the value `1`: that would force `-w = 1 - w`. -/
theorem mobiusT_ne_one (hw : w ≠ (1 : K)) : mobiusT w ≠ 1 := by
  have h : (1 : K) - w ≠ 0 := sub_ne_zero.mpr (Ne.symm hw)
  intro hT
  have hone := one_sub_mobiusT hw
  rw [hT, sub_self] at hone
  exact inv_ne_zero h hone.symm

/-- `T` is an involution of `{w ≠ 1}`: `eq:T-involution`. -/
theorem mobiusT_involutive (hw : w ≠ (1 : K)) : mobiusT (mobiusT w) = w := by
  have h : (1 : K) - w ≠ 0 := sub_ne_zero.mpr (Ne.symm hw)
  rw [mobiusT, one_sub_mobiusT hw, mobiusT]
  field_simp

/-- `T` as a self-inverse equivalence of the subtype `{w ≠ 1}`. -/
noncomputable def mobiusTEquiv : {w : K // w ≠ 1} ≃ {w : K // w ≠ 1} where
  toFun w := ⟨mobiusT w.1, mobiusT_ne_one w.2⟩
  invFun w := ⟨mobiusT w.1, mobiusT_ne_one w.2⟩
  left_inv w := Subtype.ext (mobiusT_involutive w.2)
  right_inv w := Subtype.ext (mobiusT_involutive w.2)

theorem mobiusTEquiv_involutive :
    Function.Involutive (mobiusTEquiv : {w : K // w ≠ 1} → {w : K // w ≠ 1}) :=
  fun w => Subtype.ext (mobiusT_involutive w.2)

/-- The difference formula that carries the monotonicity of `T`. -/
theorem mobiusT_sub_mobiusT {x y : K} (hx : x ≠ 1) (hy : y ≠ 1) :
    mobiusT x - mobiusT y = (y - x) / ((1 - x) * (1 - y)) := by
  have hx' : (1 : K) - x ≠ 0 := sub_ne_zero.mpr (Ne.symm hx)
  have hy' : (1 : K) - y ≠ 0 := sub_ne_zero.mpr (Ne.symm hy)
  rw [mobiusT, mobiusT, div_sub_div _ _ hx' hy']
  congr 1
  ring

end Mobius

section MobiusReal

/-- `T` is strictly decreasing on `(-∞, 1)`. -/
theorem strictAntiOn_mobiusT : StrictAntiOn (mobiusT : ℝ → ℝ) (Set.Iio 1) := by
  intro x hx y hy hxy
  have hx1 : x < 1 := hx
  have hy1 : y < 1 := hy
  have hd := mobiusT_sub_mobiusT (K := ℝ) (ne_of_lt hx1) (ne_of_lt hy1)
  have hpos : 0 < (y - x) / ((1 - x) * (1 - y)) :=
    div_pos (by linarith) (by nlinarith)
  linarith

/-- `T` carries `(0,1)` into the negative axis. -/
theorem mobiusT_neg_of_mem_Ioo {w : ℝ} (h : w ∈ Set.Ioo (0 : ℝ) 1) : mobiusT w < 0 := by
  obtain ⟨h0, h1⟩ := h
  rw [mobiusT]
  exact div_neg_of_neg_of_pos (by linarith) (by linarith)

/-- `T` carries the negative axis into `(0,1)`. -/
theorem mobiusT_mem_Ioo_of_neg {w : ℝ} (h : w < 0) : mobiusT w ∈ Set.Ioo (0 : ℝ) 1 := by
  have hden : (0 : ℝ) < 1 - w := by linarith
  rw [mobiusT]
  refine ⟨div_pos (by linarith) hden, ?_⟩
  rw [div_lt_one hden]
  linarith

end MobiusReal

/-! ### The dual symbol and the exterior inverse -/

section Duality

variable {K : Type*} [Field K]

/-- `h = 1 - f`. -/
def defect (f : K → K) : K → K := fun t => 1 - f t

/-- The dual symbol `f^vee(t) = 1/f(-t)`. -/
noncomputable def dualSymbol (f : K → K) : K → K := fun t => (f (-t))⁻¹

theorem one_sub_defect (f : K → K) (t : K) : 1 - defect f t = f t := by
  simp only [defect]; ring

/-- `h^vee(t) = T(h(-t))`, from `f^vee(t) = 1/f(-t)` alone.  The side condition is the
one the computation needs: `f` does not vanish at `-t`. -/
theorem defect_dual_eq {f : K → K} {t : K} (hf : f (-t) ≠ 0) :
    defect (dualSymbol f) t = mobiusT (defect f (-t)) := by
  have h1 : (1 : K) - defect f (-t) = f (-t) := one_sub_defect f _
  rw [defect, dualSymbol, mobiusT, h1, defect]
  field_simp
  ring

/-- A solution of `h(s) = T(w)` negates to a solution of `h^vee(-s) = w`.  No
hypothesis beyond `w ≠ 1` is needed: the equation itself forces `f(s) = (1-w)⁻¹`. -/
theorem defect_dual_neg_of_defect {f : K → K} {w s : K} (hw : w ≠ 1)
    (hs : defect f s = mobiusT w) : defect (dualSymbol f) (-s) = w := by
  have hfs : f s = (1 - w)⁻¹ := by
    have h : f s = 1 - defect f s := (one_sub_defect f s).symm
    rw [h, hs, one_sub_mobiusT hw]
  simp only [defect, dualSymbol, neg_neg, hfs, inv_inv]
  ring

/-- A solution of `h^vee(t) = w` with `w ≠ 1` cannot sit over a zero of `f`.

In Lean `(0 : K)⁻¹ = 0`, so a zero of `f` at `-t` gives `h^vee(t) = 1`; analytically
`f^vee` has a pole there and `h^vee(t) = ∞`.  Either reading excludes such a `t` from
the solution set of `h^vee = w` when `w ≠ 1`, which is all that is used. -/
theorem ne_zero_of_defect_dual {f : K → K} {w t : K} (hw : w ≠ 1)
    (ht : defect (dualSymbol f) t = w) : f (-t) ≠ 0 := by
  intro h0
  apply hw
  rw [← ht, defect, dualSymbol, h0, inv_zero, sub_zero]

/-- On the solution set of `h^vee = w` with `w ≠ 1` the defect of `f` at `-t` avoids
the excluded value `1`, so `T` may be inverted there. -/
theorem defect_ne_one_of_defect_dual {f : K → K} {w t : K} (hw : w ≠ 1)
    (ht : defect (dualSymbol f) t = w) : defect f (-t) ≠ 1 := by
  intro h1
  refine ne_zero_of_defect_dual hw ht ?_
  have h := one_sub_defect f (-t)
  rw [h1, sub_self] at h
  exact h.symm

/-- The counting core of `eq:X-duality`: `t ↦ -t` bijects the solutions of
`h^vee(t) = w` with the solutions of `h(t) = T(w)`. -/
theorem bijOn_neg_solutions (f : K → K) {w : K} (hw : w ≠ 1) :
    Set.BijOn (fun t => -t) {t | defect (dualSymbol f) t = w}
      {s | defect f s = mobiusT w} := by
  refine ⟨?_, ?_, ?_⟩
  · intro t ht
    have hf := ne_zero_of_defect_dual hw ht
    have hdef : mobiusT (defect f (-t)) = w := by rw [← defect_dual_eq hf]; exact ht
    have hne := defect_ne_one_of_defect_dual hw ht
    have hb := congrArg mobiusT hdef
    rwa [mobiusT_involutive hne] at hb
  · exact fun x _ y _ h => by simpa using h
  · exact fun s hs => ⟨-s, defect_dual_neg_of_defect hw hs, by simp⟩

end Duality

/-! ### Exterior multiplication and `eq:X-duality` -/

section Xduality

variable {K : Type*} [Field K]

/-- `𝔛_k(w) = ∏_{ν=1}^{k} χ_ν(w)`, the product of the first `k` branches of the family
`χ`.  The branches are indexed `0, …, k-1` here.

`χ` is an arbitrary family: neither the inverse-branch property `h (χ ν w) = w` nor the
paper's ordering by increasing modulus is imposed by this type, and no result below
derives either.  A caller wanting the paper's `𝔛_k` supplies both — `X_duality` isolates
exactly what it needs as the hypothesis `hbranch`. -/
noncomputable def exteriorProd (χ : ℕ → K → K) (k : ℕ) (w : K) : K :=
  ∏ ν ∈ Finset.range k, χ ν w

/-- `eq:X-duality`: `𝔛_k^{f^vee}(w) = (-1)^k 𝔛_k^f(T(w))`.

The analytic input is isolated as the hypothesis `hbranch`, and it is the only one:
`bijOn_neg_solutions` supplies the bijection `t ↦ -t` between the two branch families
and `norm_neg` supplies the equality of moduli, so the two modulus orderings agree
and the `ν`-th dual branch is the negative of the `ν`-th branch at `T(w)`.  Given that
matching, the identity is unconditional.

The hypothesis is neither vacuous nor automatic: on the switching locus, where two
competing branch subsets are equimodular, the modulus ordering does not single out a
branch and only `|𝔛_k|` is well defined. -/
theorem X_duality {χ χ' : ℕ → K → K} {k : ℕ} {w : K}
    (hbranch : ∀ ν < k, χ' ν w = -(χ ν (mobiusT w))) :
    exteriorProd χ' k w = (-1) ^ k * exteriorProd χ k (mobiusT w) := by
  unfold exteriorProd
  rw [Finset.prod_congr rfl (fun ν hν => hbranch ν (Finset.mem_range.mp hν))]
  have hconst : ((-1 : K)) ^ k = ∏ _ν ∈ Finset.range k, (-1 : K) := by
    rw [Finset.prod_const, Finset.card_range]
  rw [hconst, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun ν _ => by ring

/-- The dual branches obtained from the branches by the bijection `t ↦ -t` of
`bijOn_neg_solutions` do satisfy the defining equation the hypothesis of `X_duality`
refers to: if `χ ν` solves `h(·) = T(w)` then `-(χ ν (T w))` solves `h^vee(·) = w`. -/
theorem defect_dual_neg_branch {f : K → K} {χ : ℕ → K → K} {w : K} (hw : w ≠ 1)
    (hχ : ∀ ν, defect f (χ ν (mobiusT w)) = mobiusT w) (ν : ℕ) :
    defect (dualSymbol f) (-(χ ν (mobiusT w))) = w :=
  defect_dual_neg_of_defect hw (hχ ν)

end Xduality

/-! ### The Möbius coefficient sequence -/

section MobiusCoeff

variable {R : Type*} [CommRing R]

/-- The coefficients of `D(z) = (1+αz)/(1-βz)`: `d_0 = 1`, `d_n = β^{n-1}(α+β)`. -/
def mobiusCoeff (α β : R) : ℕ → R
  | 0 => 1
  | (n + 1) => β ^ n * (α + β)

@[simp] theorem mobiusCoeff_zero (α β : R) : mobiusCoeff α β 0 = 1 := rfl

@[simp] theorem mobiusCoeff_succ (α β : R) (n : ℕ) :
    mobiusCoeff α β (n + 1) = β ^ n * (α + β) := rfl

theorem mobiusCoeff_succ_succ (α β : R) (n : ℕ) :
    mobiusCoeff α β (n + 2) = β * mobiusCoeff α β (n + 1) := by
  rw [mobiusCoeff_succ, mobiusCoeff_succ]; ring

/-- `(1 - βz) · Σ_n d_n z^n = 1 + αz`: the sequence `mobiusCoeff α β` really is the
coefficient sequence of `D(z) = (1+αz)/(1-βz)`, `thm:mobius-rigidity`(4). -/
theorem mobiusSeries_mul_eq (α β : R) :
    (1 - PowerSeries.C β * PowerSeries.X) * PowerSeries.mk (mobiusCoeff α β)
      = 1 + PowerSeries.C α * PowerSeries.X := by
  have hmul : (1 - PowerSeries.C β * PowerSeries.X) * PowerSeries.mk (mobiusCoeff α β)
      = PowerSeries.mk (mobiusCoeff α β)
        - PowerSeries.C β * (PowerSeries.X * PowerSeries.mk (mobiusCoeff α β)) := by
    ring
  refine PowerSeries.ext fun n => ?_
  rw [hmul]
  match n with
  | 0 => simp
  | 1 => simp [PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul]
  | (n + 2) =>
      simp [PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul, pow_succ]
      ring

/-- `d_{n+2}^2 = d_{n+1} d_{n+3}` on the Möbius family: every `2×2` Hankel of the
coefficient sequence past the origin degenerates. -/
theorem mobiusCoeff_hook (α β : R) (n : ℕ) :
    mobiusCoeff α β (n + 2) ^ 2
      = mobiusCoeff α β (n + 1) * mobiusCoeff α β (n + 3) := by
  simp only [mobiusCoeff_succ]
  ring

/-- `thm:mobius-rigidity`(4) ⟹ (1): `d_2^2 - d_1 d_3 = 0`. -/
theorem mobius_hook_eq_zero (α β : R) :
    mobiusCoeff α β 2 ^ 2 - mobiusCoeff α β 1 * mobiusCoeff α β 3 = 0 := by
  have h1 : mobiusCoeff α β 1 = β ^ 0 * (α + β) := mobiusCoeff_succ α β 0
  have h2 : mobiusCoeff α β 2 = β ^ 1 * (α + β) := mobiusCoeff_succ α β 1
  have h3 : mobiusCoeff α β 3 = β ^ 2 * (α + β) := mobiusCoeff_succ α β 2
  rw [h1, h2, h3]
  ring

end MobiusCoeff

/-! ### The staircase window and the nilpotent shift -/

section Staircase

variable {R : Type*} [CommRing R]

/-- `symbolWindow` is the transpose of the two-sided staircase Toeplitz matrix
`EdreiClass.toeplitz`, under extension of the coefficient sequence by zero. -/
theorem symbolWindow_eq_toeplitz_transpose (d : ℕ → R) (k n : ℕ) :
    symbolWindow d k n
      = Matrix.transpose (toeplitz (fun m : ℤ => if 0 ≤ m then d m.toNat else 0) k n) := by
  ext i j
  simp only [symbolWindow, toeplitz, Matrix.transpose_apply, Matrix.of_apply]
  by_cases h : k + (i : ℕ) < (j : ℕ)
  · rw [ite_eq_left h, ite_eq_right (by omega)]
  · rw [ite_eq_right h, ite_eq_left (by omega)]
    congr 1
    omega

/-- The `(S_n^k)^{\mathsf T}` entry is nonzero only on the `j = i + k` diagonal. -/
theorem shiftPow_eq_zero_of_ne {k n : ℕ} {i j : Fin n} (h : (j : ℕ) ≠ (i : ℕ) + k) :
    (shiftPow k n : Matrix (Fin n) (Fin n) R) i j = 0 := by
  simp [shiftPow, h]

/-- Column `j` of `(S_n^k)^{\mathsf T}` vanishes for `j < k`. -/
theorem shiftPow_col_eq_zero {k n : ℕ} {j : Fin n} (hj : (j : ℕ) < k) (i : Fin n) :
    (shiftPow k n : Matrix (Fin n) (Fin n) R) i j = 0 :=
  shiftPow_eq_zero_of_ne (by omega)

/-- The staircase window off its zero corner. -/
theorem symbolWindow_apply_of_le (d : ℕ → R) {k n : ℕ} (i j : Fin n)
    (hj : (j : ℕ) ≤ k + (i : ℕ)) :
    symbolWindow d k n i j = d (k + (i : ℕ) - (j : ℕ)) := by
  simp only [symbolWindow, Matrix.of_apply]
  rw [ite_eq_right (by omega)]

/-- `T_{n,2} + q S_n^2` of `thm:mobius-rigidity`(3), in the transposed convention of
`symbolWindow` and `shiftPow`.  Transposition does not change the determinant. -/
def mixedStaircase (d : ℕ → R) (q : R) (n : ℕ) : Matrix (Fin n) (Fin n) R :=
  symbolWindow d 2 n + q • shiftPow 2 n

theorem mixedStaircase_eq_smul_add (d : ℕ → R) (q : R) (n : ℕ) :
    mixedStaircase d q n = (1 : R) • symbolWindow d 2 n + q • shiftPow 2 n := by
  rw [mixedStaircase, one_smul]

/-- `eq:pencil-general` rescaled: for `p q = 1 - p` the pencil `p T_{n,2} + (1-p)S_n^2`
is `p` times the mixed staircase, so the two determinants differ by `p^n`. -/
theorem pencilWindow_eq_smul (p q : R) (d : ℕ → R) (n : ℕ) (h : p * q = 1 - p) :
    pencilWindow p d 2 n = p • mixedStaircase d q n := by
  ext i j
  simp only [pencilWindow, mixedStaircase, Matrix.add_apply, Matrix.smul_apply,
    smul_eq_mul]
  rw [← h]
  ring

theorem det_pencilWindow_eq_smul (p q : R) (d : ℕ → R) (n : ℕ) (h : p * q = 1 - p) :
    (pencilWindow p d 2 n).det = p ^ n * (mixedStaircase d q n).det := by
  rw [pencilWindow_eq_smul p q d n h, Matrix.det_smul, Fintype.card_fin]

end Staircase

/-! ### Möbius rigidity: (4) ⟹ (3) and (4) ⟹ (2) -/

section Rigidity

variable {R : Type*} [CommRing R]

theorem mobius_col_eq_smul (α β a c : R) {n : ℕ} {j j' : Fin n} (hj : (j : ℕ) = 0)
    (hj' : (j' : ℕ) = 1) (i : Fin n) :
    (a • symbolWindow (mobiusCoeff α β) 2 n + c • shiftPow 2 n
        : Matrix (Fin n) (Fin n) R) i j
      = β * (a • symbolWindow (mobiusCoeff α β) 2 n + c • shiftPow 2 n
        : Matrix (Fin n) (Fin n) R) i j' := by
  have hs0 : (shiftPow 2 n : Matrix (Fin n) (Fin n) R) i j = 0 :=
    shiftPow_eq_zero_of_ne (by omega)
  have hs1 : (shiftPow 2 n : Matrix (Fin n) (Fin n) R) i j' = 0 :=
    shiftPow_eq_zero_of_ne (by omega)
  have hw0 : symbolWindow (mobiusCoeff α β) 2 n i j
      = mobiusCoeff α β (2 + (i : ℕ) - (j : ℕ)) :=
    symbolWindow_apply_of_le _ i j (by omega)
  have hw1 : symbolWindow (mobiusCoeff α β) 2 n i j'
      = mobiusCoeff α β (2 + (i : ℕ) - (j' : ℕ)) :=
    symbolWindow_apply_of_le _ i j' (by omega)
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, hs0, hs1, hw0, hw1,
    mul_zero, add_zero]
  rw [hj, hj']
  have e0 : 2 + (i : ℕ) - 0 = ((i : ℕ) + 1) + 1 := by omega
  have e1 : 2 + (i : ℕ) - 1 = (i : ℕ) + 1 := by omega
  rw [e0, e1, mobiusCoeff_succ, mobiusCoeff_succ]
  ring

/-- `thm:mobius-rigidity`(4) ⟹ (3): on the Möbius family the mixed second staircase
determinant vanishes identically, for every `n ≥ 2` and every `q`. -/
theorem det_mixedStaircase_mobius (α β q : R) {n : ℕ} (hn : 2 ≤ n) :
    (mixedStaircase (mobiusCoeff α β) q n).det = 0 := by
  have h0 : 0 < n := by omega
  have h1 : 1 < n := by omega
  rw [mixedStaircase_eq_smul_add]
  refine det_eq_zero_of_col_eq_smul _ (j := ⟨0, h0⟩) (j' := ⟨1, h1⟩) ?_ β ?_
  · exact fun h => by simpa using congrArg Fin.val h
  · exact fun i => mobius_col_eq_smul α β 1 q rfl rfl i

/-- `thm:mobius-rigidity`(4) ⟹ (2): on the Möbius family the staircase minor
`D_{n,2}(p)` vanishes identically, for every `n ≥ 2` and every `p`.  The route is
`staircaseMinor_eq_det_pencilWindow`, which is `eq:pencil-general` combined with
`eq:dual-JT`. -/
theorem staircaseMinor_two_mobius (α β p : R) {n : ℕ} (hn : 2 ≤ n) :
    staircaseMinor p (mobiusCoeff α β) 2 n = 0 := by
  have h0 : 0 < n := by omega
  have h1 : 1 < n := by omega
  rw [staircaseMinor_eq_det_pencilWindow p _ (mobiusCoeff_zero α β), pencilWindow]
  refine det_eq_zero_of_col_eq_smul _ (j := ⟨0, h0⟩) (j' := ⟨1, h1⟩) ?_ β ?_
  · exact fun h => by simpa using congrArg Fin.val h
  · exact fun i => mobius_col_eq_smul α β p (1 - p) rfl rfl i

/-- The `q = 0` specialization: on the Möbius family the staircase window itself is
singular for every `n ≥ 2`. -/
theorem det_symbolWindow_two_mobius (α β : R) {n : ℕ} (hn : 2 ≤ n) :
    (symbolWindow (mobiusCoeff α β) 2 n).det = 0 := by
  have h := det_mixedStaircase_mobius α β (0 : R) hn
  simpa [mixedStaircase] using h

end Rigidity

/-! ### The generalized Laplace expansion -/

section Laplace

variable {R : Type*} [CommRing R]

/-- Generalized Laplace (column-multilinear) expansion of a sum of matrices:
`det(A + B)` is the sum, over subsets `S` of the columns, of the determinant of the
matrix whose `S`-columns come from `B` and whose remaining columns come from `A`.

This is the expansion behind `thm:mobius-rigidity`; the `q`-grading of the paper's
`Σ_r a_{n,r} q^r` is the grading of this sum by `|S|`. -/
theorem det_add_expand {ι : Type*} [DecidableEq ι] [Fintype ι] (A B : Matrix ι ι R) :
    (A + B).det
      = ∑ S ∈ (Finset.univ : Finset ι).powerset,
          (Matrix.of fun i j => if j ∈ S then B i j else A i j : Matrix ι ι R).det := by
  classical
  have key : ∀ σ : Equiv.Perm ι,
      ∏ i, (A + B) (σ i) i
        = ∑ S ∈ (Finset.univ : Finset ι).powerset,
            ∏ i, (if i ∈ S then B (σ i) i else A (σ i) i) := by
    intro σ
    have hcomm : ∀ i, (A + B) (σ i) i = B (σ i) i + A (σ i) i := fun i => by
      rw [Matrix.add_apply]; ring
    simp_rw [hcomm]
    rw [Finset.prod_add]
    refine Finset.sum_congr rfl fun S _ => ?_
    have hsub : S ⊆ (Finset.univ : Finset ι) := Finset.subset_univ S
    have hprod : ∏ i, (if i ∈ S then B (σ i) i else A (σ i) i)
        = (∏ i ∈ S, B (σ i) i) * ∏ i ∈ Finset.univ \ S, A (σ i) i := by
      rw [← Finset.prod_sdiff hsub, mul_comm]
      congr 1
      · exact Finset.prod_congr rfl fun i hi => ite_eq_left hi
      · exact Finset.prod_congr rfl fun i hi => ite_eq_right (Finset.mem_sdiff.mp hi).2
    rw [hprod]
  simp only [Matrix.det_apply', Matrix.of_apply]
  simp_rw [key, Finset.mul_sum]
  rw [Finset.sum_comm]

/-- A term of `det_add_expand` whose column set meets a zero column of `B` vanishes.
Applied to `B = q S_n^2`, whose columns `0` and `1` are zero, this is what confines
the expansion of `det(T_{n,2} + q S_n^2)` to `|S| ≤ n - 2`. -/
theorem det_addTerm_eq_zero {ι : Type*} [DecidableEq ι] [Fintype ι]
    (A B : Matrix ι ι R) (S : Finset ι) {j : ι} (hjS : j ∈ S) (hj : ∀ i, B i j = 0) :
    (Matrix.of fun i j' => if j' ∈ S then B i j' else A i j' : Matrix ι ι R).det = 0 := by
  refine Matrix.det_eq_zero_of_column_eq_zero j fun i => ?_
  simp only [Matrix.of_apply, ite_eq_left hjS, hj i]

end Laplace

/-! ### The `q`-degree of the mixed second staircase determinant -/

section Degree

variable {R : Type*} [CommRing R]

/-- `det(T_{n,2} + q S_n^2)` as a polynomial in `q`, over the generic coefficient
sequence `d`. -/
noncomputable def mixedStaircasePoly (d : ℕ → R) (n : ℕ) : Polynomial R :=
  (mixedStaircase (fun m => Polynomial.C (d m)) Polynomial.X n).det

theorem mixedStaircasePoly_eval (d : ℕ → R) (n : ℕ) (q : R) :
    (mixedStaircasePoly d n).eval q = (mixedStaircase d q n).det := by
  classical
  have hmap := (Polynomial.evalRingHom q).map_det
      (mixedStaircase (fun m => Polynomial.C (d m)) Polynomial.X n)
  rw [mixedStaircasePoly, show Polynomial.eval q
      ((mixedStaircase (fun m => Polynomial.C (d m)) Polynomial.X n).det)
      = (Polynomial.evalRingHom q)
        ((mixedStaircase (fun m => Polynomial.C (d m)) Polynomial.X n).det) from rfl,
    hmap]
  congr 1
  ext i j
  simp [mixedStaircase, symbolWindow, shiftPow, Matrix.map_apply,
    apply_ite (Polynomial.eval q)]

/-- The entries of the mixed staircase over `R[X]` have `q`-degree at most `1`, and
degree `0` in the first two columns, where `S_n^2` vanishes. -/
theorem natDegree_mixedStaircase_entry_le (d : ℕ → R) {n : ℕ} (i j : Fin n) :
    ((mixedStaircase (fun m => Polynomial.C (d m)) Polynomial.X n) i j).natDegree
      ≤ if 2 ≤ (j : ℕ) then 1 else 0 := by
  classical
  simp only [mixedStaircase, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  by_cases hj : 2 ≤ (j : ℕ)
  · rw [ite_eq_left hj]
    refine le_trans (Polynomial.natDegree_add_le _ _) ?_
    rw [max_le_iff]
    refine ⟨?_, ?_⟩
    · simp only [symbolWindow, Matrix.of_apply]
      split
      · simp
      · simp
    · simp only [shiftPow, Matrix.of_apply]
      split
      · simpa using Polynomial.natDegree_X_le
      · simp
  · rw [ite_eq_right hj]
    have hz : (shiftPow 2 n : Matrix (Fin n) (Fin n) (Polynomial R)) i j = 0 :=
      shiftPow_col_eq_zero (by omega) i
    rw [hz, mul_zero, add_zero]
    simp only [symbolWindow, Matrix.of_apply]
    split
    · simp
    · simp

/-- `deg_q det(T_{n,2} + q S_n^2) ≤ n - 2`: the summation range of the paper's
expansion `Σ_{r=0}^{n-2} a_{n,r} q^r`.  The bound counts the columns carrying an
`S_n^2` entry, of which there are `n - 2`. -/
theorem natDegree_mixedStaircasePoly_le (d : ℕ → R) (n : ℕ) :
    (mixedStaircasePoly d n).natDegree ≤ n - 2 := by
  classical
  set M := mixedStaircase (fun m => Polynomial.C (d m)) Polynomial.X n with hM
  rw [mixedStaircasePoly, ← hM, Matrix.det_apply']
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun σ _ => ?_
  refine le_trans Polynomial.natDegree_mul_le ?_
  rw [Polynomial.natDegree_intCast, zero_add]
  refine le_trans (Polynomial.natDegree_prod_le _ _) ?_
  have hbound : ∀ i : Fin n, (M (σ i) i).natDegree ≤ if 2 ≤ (i : ℕ) then 1 else 0 :=
    fun i => natDegree_mixedStaircase_entry_le d (σ i) i
  set S : Finset (Fin n) := Finset.univ.filter (fun i : Fin n => 2 ≤ (i : ℕ)) with hSdef
  have hmemS : ∀ i : Fin n, i ∈ S ↔ 2 ≤ (i : ℕ) := by
    intro i
    rw [hSdef, Finset.mem_filter]
    exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ i, h⟩⟩
  have hzero : ∀ i ∈ (Finset.univ : Finset (Fin n)), i ∉ S →
      (M (σ i) i).natDegree = 0 := by
    intro i _ hi
    have hi' : ¬(2 ≤ (i : ℕ)) := fun hc => hi ((hmemS i).mpr hc)
    have hb := hbound i
    rw [ite_eq_right hi'] at hb
    omega
  rw [← Finset.sum_subset (Finset.filter_subset _ _) hzero]
  have hle : ∑ i ∈ S, (M (σ i) i).natDegree ≤ ∑ _i ∈ S, 1 := by
    refine Finset.sum_le_sum fun i hi => ?_
    have hi' : 2 ≤ (i : ℕ) := (hmemS i).mp hi
    have hb := hbound i
    rw [ite_eq_left hi'] at hb
    exact hb
  refine le_trans hle ?_
  rw [Finset.sum_const, smul_eq_mul, mul_one]
  have hcard : S.card ≤ (Finset.range (n - 2)).card := by
    refine Finset.card_le_card_of_injOn (fun i : Fin n => (i : ℕ) - 2) ?_ ?_
    · intro i hi
      have h2 : 2 ≤ (i : ℕ) := (hmemS i).mp hi
      have hlt := i.isLt
      simp only [Finset.coe_range, Set.mem_Iio]
      omega
    · intro x hx y hy hxy
      have hx2 : 2 ≤ (x : ℕ) := (hmemS x).mp hx
      have hy2 : 2 ≤ (y : ℕ) := (hmemS y).mp hy
      have hxy' : (x : ℕ) - 2 = (y : ℕ) - 2 := hxy
      exact Fin.ext (by omega)
  simpa using hcard

end Degree

/-! ### The expansion coefficients at small `n` -/

section SmallCases

variable {R : Type*} [CommRing R]

theorem symbolWindow_two_eq (d : ℕ → R) :
    symbolWindow d 2 2 = !![d 2, d 1; d 3, d 2] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [symbolWindow]

theorem symbolWindow_three_eq (d : ℕ → R) :
    symbolWindow d 2 3 = !![d 2, d 1, d 0; d 3, d 2, d 1; d 4, d 3, d 2] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [symbolWindow]

theorem symbolWindow_four_eq (d : ℕ → R) :
    symbolWindow d 2 4
      = !![d 2, d 1, d 0, 0; d 3, d 2, d 1, d 0; d 4, d 3, d 2, d 1;
           d 5, d 4, d 3, d 2] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [symbolWindow]

theorem mixedStaircase_two_eq (d : ℕ → R) (q : R) :
    mixedStaircase d q 2 = !![d 2, d 1; d 3, d 2] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [mixedStaircase, symbolWindow, shiftPow]

theorem mixedStaircase_three_eq (d : ℕ → R) (q : R) :
    mixedStaircase d q 3 = !![d 2, d 1, d 0 + q; d 3, d 2, d 1; d 4, d 3, d 2] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [mixedStaircase, symbolWindow, shiftPow]

theorem mixedStaircase_four_eq (d : ℕ → R) (q : R) :
    mixedStaircase d q 4
      = !![d 2, d 1, d 0 + q, 0; d 3, d 2, d 1, d 0 + q; d 4, d 3, d 2, d 1;
           d 5, d 4, d 3, d 2] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [mixedStaircase, symbolWindow, shiftPow]

/-- `n = 2`: `S_2^2 = 0`, so `det(T_{2,2} + q S_2^2) = d_2^2 - d_1 d_3` is constant in
`q`.  This is the `a_{n,n-2} = d_n^2 - d_{n-1} d_{n+1}` end of the expansion at its
lowest `n`, and it is the `2×2` hook determinant of `thm:mobius-rigidity`(1). -/
theorem det_mixedStaircase_two (d : ℕ → R) (q : R) :
    (mixedStaircase d q 2).det = d 2 * d 2 - d 1 * d 3 := by
  rw [mixedStaircase_two_eq, Matrix.det_fin_two_of]

/-- `n = 3`: `det(T_{3,2} + q S_3^2) = det T_{3,2} + q (d_3^2 - d_2 d_4)`.  The
`q`-degree is `n - 2 = 1` and the leading coefficient is `d_n^2 - d_{n-1} d_{n+1}`. -/
theorem det_mixedStaircase_three (d : ℕ → R) (q : R) :
    (mixedStaircase d q 3).det
      = (symbolWindow d 2 3).det + q * (d 3 * d 3 - d 2 * d 4) := by
  rw [mixedStaircase_three_eq, symbolWindow_three_eq]
  simp [Matrix.det_fin_three]
  ring

/-- `n = 4`: `det(T_{4,2} + q S_4^2) = a_{4,0} + q a_{4,1} + q^2 a_{4,2}` with
`a_{4,0} = det T_{4,2}`, `a_{4,2} = d_4^2 - d_3 d_5`, and `a_{4,1}` the sum of the two
complementary `3×3` minors obtained by deleting one `S_4^2` column of `T_{4,2}` and
the row it meets. -/
theorem det_mixedStaircase_four (d : ℕ → R) (q : R) :
    (mixedStaircase d q 4).det
      = (symbolWindow d 2 4).det
        + q * (Matrix.det !![d 3, d 2, d 0; d 4, d 3, d 1; d 5, d 4, d 2]
             + Matrix.det !![d 2, d 1, d 0; d 4, d 3, d 2; d 5, d 4, d 3])
        + q ^ 2 * (d 4 * d 4 - d 3 * d 5) := by
  rw [mixedStaircase_four_eq, symbolWindow_four_eq]
  simp +decide [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]
  ring

end SmallCases

end EdreiClass
