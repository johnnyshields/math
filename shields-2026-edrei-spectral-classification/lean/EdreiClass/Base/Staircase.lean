/-
# The staircase Toeplitz minor as a definition

Formalizes `../shields-2026-exterior-sinc-hierarchies.tex`, §1 `eq:staircase-intro`:
\[
  D_{n,k}(p)=\det\bigl[B_{n-i+j}(p)\bigr]_{i,j=1}^{k},
\]
built on the pencil coefficients of `PencilRecurrence` rather than posited.

The paper's convention `B_m = 0` for `m < 0` is carried explicitly by
`staircaseEntry`: the index `n - i + j` is genuinely negative for `n < k`, and
`ℕ` truncated subtraction would silently read `B_0` there instead.  That case is
not vacuous — the dual Jacobi–Trudi identity of `lem:jt-toda` is asserted for all
`n, k ≥ 1`, and at `n = 1, k = 3` the `B`-side acquires `B_{-1}`.

Having `D` as a definition rather than a bundled function is what makes
`cor:staircase-critical-positive` a statement one could hope to *prove* rather
than assume; `degenerateSymbol` exhibits the smallest case where the endpoint
positivity is provable outright.  Sorry-free and axiom-clean.
-/
import EdreiClass.Base.PencilRecurrence
import EdreiClass.Base.Andreief

open scoped BigOperators
open PowerSeries

namespace EdreiClass

variable {R : Type*} [CommRing R]

/-- Paper §1 `eq:staircase-intro` — the entry `B_{n-i+j}(p)` of the staircase
matrix, with the paper's convention `B_m = 0` for `m < 0` made explicit.  `i` and
`j` are zero-based here, which leaves `n - i + j` unchanged: the paper's
`i, j = 1..k` shifts both by one. -/
noncomputable def staircaseEntry (p : R) (d : ℕ → R) (n i j : ℕ) : R :=
  if n + j < i then 0 else coeff (n + j - i) (pencilInv p d)

/-- Paper §1 `eq:staircase-intro` — the `k × k` staircase Toeplitz minor
`D_{n,k}(p) = det[B_{n-i+j}(p)]`. -/
noncomputable def staircaseMinor (p : R) (d : ℕ → R) (k n : ℕ) : R :=
  (Matrix.of fun i j : Fin k => staircaseEntry p d n i j).det

/-- At `k = 1` the staircase minor is the scalar coefficient itself,
`D_{n,1}(p) = B_n(p)` — the rank-one case of §10 `sec:scalar`. -/
theorem staircaseMinor_one (p : R) (d : ℕ → R) (n : ℕ) :
    staircaseMinor p d 1 n = coeff n (pencilInv p d) := by
  rw [staircaseMinor, Matrix.det_unique]
  simp [staircaseEntry]

/-
[COPIED] from exterior-sinc-hierarchies/lean/ExtSinc/Staircase.lean, apart from
the namespace and import renaming.  Building block reused here; not new mathematics
of this paper.

Not identical to the source: every declaration and every proof agrees, but the docstrings
differ, the source relating this symbol to the one-root symbol of `PencilSpectrum`.
-/

/-! ### A symbol whose endpoint positivity is provable

`Dpr_pos` in `Bridge` asks for `0 < D_{n,k}(p_r)` at every `n ≥ k`.  For a
Laguerre–Pólya symbol that rests on total positivity, and `PencilSpectrum` reduces
it to the edge location alone.  The degenerate symbol `h(t) = t` — one
coefficient, `d_1 = 1` — makes it elementary outright, which is what keeps the
consistency witness of `SincInputs` constructible once `D` is a definition rather
than a field.  Note that this symbol has `d_0 = 0`, so it sits outside the
normalization `f(0) = 1` the pencil identities of `DualJT` assume. -/

/-- The symbol with `h(t) = t`, i.e. `d_1 = 1` and every other `d_j = 0`. -/
def degenerateSymbol : ℕ → R := fun j => if j = 1 then 1 else 0

@[simp] theorem hSeries_degenerateSymbol :
    hSeries (degenerateSymbol : ℕ → R) = (X : PowerSeries R) := by
  ext j
  rw [coeff_hSeries]
  rcases eq_or_ne j 0 with rfl | hj0
  · simp
  · rcases eq_or_ne j 1 with rfl | hj1
    · simp [degenerateSymbol]
    · simp [degenerateSymbol, hj0, hj1, PowerSeries.coeff_X]

/-- For `h(t) = t` the pencil is the geometric series: `B_n(p) = p^n`. -/
theorem pencilInv_degenerateSymbol (p : R) (n : ℕ) :
    coeff n (pencilInv p (degenerateSymbol : ℕ → R)) = p ^ n := by
  have hmul : pencilDenom p (degenerateSymbol : ℕ → R)
      * (PowerSeries.mk fun m => p ^ m) = 1 := by
    ext m
    rw [pencilDenom, hSeries_degenerateSymbol, sub_mul, one_mul, mul_assoc, map_sub,
      PowerSeries.coeff_one]
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp
    · obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
      rw [coeff_C_mul, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk,
        PowerSeries.coeff_mk, ite_eq_right (by omega : ¬ m' + 1 = 0)]
      ring
  -- Inverses are unique: `b = b(ac) = (ba)c = c`.
  have this : pencilInv p (degenerateSymbol : ℕ → R) = PowerSeries.mk fun m => p ^ m :=
    calc pencilInv p (degenerateSymbol : ℕ → R)
        = pencilInv p (degenerateSymbol : ℕ → R)
            * (pencilDenom p (degenerateSymbol : ℕ → R)
              * PowerSeries.mk fun m => p ^ m) := by rw [hmul, mul_one]
      _ = (pencilDenom p (degenerateSymbol : ℕ → R)
            * pencilInv p (degenerateSymbol : ℕ → R))
            * PowerSeries.mk fun m => p ^ m := by ring
      _ = PowerSeries.mk fun m => p ^ m := by
            rw [pencilDenom_mul_pencilInv, one_mul]
  rw [this, PowerSeries.coeff_mk]

/-! ### What total positivity would supply

`lem:strict-pf` proves the staircase minor positive by factoring the staircase
matrix and applying Cauchy–Binet: the determinant becomes a sum of products of
minors, and total nonnegativity makes every term nonnegative.  The Cauchy–Binet
half is available (`Andreief.det_mul_eq_sum_increasing`); the nonnegativity of the
factors' minors is the Aissen–Schoenberg–Whitney–Edrei input recorded in
`MathlibGaps`.  Stating the implication makes the division of labor exact. -/

/-- **Paper §3 `lem:strict-pf`, the Cauchy–Binet step.**  If the staircase matrix
factors as `A * B` and every `k × k` minor of `A` and of `B` is nonnegative, the
staircase minor is nonnegative.  This is the whole of what Cauchy–Binet gives;
the hypothesis on the factors' minors is what total positivity would supply. -/
theorem det_mul_nonneg_of_minors_nonneg {k n : ℕ}
    (A : Matrix (Fin k) (Fin n) ℝ) (B : Matrix (Fin n) (Fin k) ℝ)
    (hA : ∀ f ∈ increasingSelections k n, 0 ≤ (A.submatrix id f).det)
    (hB : ∀ f ∈ increasingSelections k n, 0 ≤ (B.submatrix f id).det) :
    0 ≤ (A * B).det := by
  rw [det_mul_eq_sum_increasing]
  exact Finset.sum_nonneg fun f hf => mul_nonneg (hA f hf) (hB f hf)

end EdreiClass
