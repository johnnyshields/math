import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.Common

/-!
# Staircase determinants and the exactness of the division by `p^k`

Formalizes `shields-2026-edrei-spectral-classification.tex`, §2
«Schoenberg–Edrei symbols, pencils, and principal results» (`sec:setup-main`),
specifically the exactness clause of `eq:Pnk`:

> The division is exact on every stratum: every entry of `eq:dualJT-main` has index at
> least `n - k + 1 ≥ 1`, and `B_m` is divisible by `p` for `m ≥ 1` because `f(0) = 1`
> makes `F_p = 1/(1 - p(1 - f))` a power series in `p(1 - f)` with `1 - f` vanishing at
> the origin.

The paper's argument has two halves.  The *combinatorial* half — that a `k × k`
determinant all of whose entries are divisible by `p` is divisible by `p^k` — is
proved here unconditionally, over an arbitrary commutative ring, in
`det_dvd_pow_of_forall_dvd`.  Note in particular that no positivity hypothesis and no
nonvanishing hypothesis enters: neither `𝒟_{n,k} ≢ 0` nor `Δ_{n,k}, Δ_{k,n} > 0` is
needed for this half.

The *analytic* half — that the pencil coefficients `B_m` really are divisible by `p`
for `m ≥ 1` — is a statement about the power series `F_p`, and is supplied here as the
hypothesis `PDivisible` rather than derived; see `pencilDual_det_dvd`.

Sorry-free.
-/

namespace EdreiClass

open Finset

variable {R : Type*} [CommRing R]

/-- A `k × k` determinant all of whose entries are divisible by `p` is divisible by
`p ^ k`.  Each Leibniz term is a product of exactly `k` entries, one from each column.

This is the combinatorial half of the exactness clause of `eq:Pnk`, and it holds over
any commutative ring with no positivity or nonvanishing hypothesis. -/
theorem det_dvd_pow_of_forall_dvd {k : ℕ} (p : R)
    (M : Matrix (Fin k) (Fin k) R) (h : ∀ i j, p ∣ M i j) :
    p ^ k ∣ M.det := by
  rw [Matrix.det_apply']
  refine Finset.dvd_sum fun σ _ => ?_
  refine Dvd.dvd.mul_left ?_ _
  calc p ^ k = ∏ _i : Fin k, p := by simp
  _ ∣ ∏ i : Fin k, M (σ i) i := Finset.prod_dvd_prod_of_dvd _ _ (fun i _ => h _ _)

/-- The pencil coefficient sequence `B : ℕ → R` of `eq:intro-pencil` is
*`p`-divisible in positive degrees*: `p ∣ B m` for every `m ≥ 1`.

In the paper this is not an assumption but a consequence of `f(0) = 1`, which makes
`F_p = 1/(1 - p(1-f))` a power series in `p(1-f)` whose argument vanishes at the
origin.  That derivation is a statement about formal power series and is not
formalized here; it is isolated as this predicate so that everything downstream of it
is unconditional. -/
def PDivisible (p : R) (B : ℕ → R) : Prop := ∀ m, 1 ≤ m → p ∣ B m

/-- The row reversal of the dual staircase matrix of `eq:dualJT-main`: the `k × k`
matrix whose `(i, j)` entry is `B (n - k + 1 + i + j)`.  Every index is at least
`n - k + 1`.

The index is Hankel (`i + j`) where `eq:dualJT-main` is Toeplitz (`n - i + j`), so the
two determinants differ by `(-1)^(k*(k-1)/2)`, which is already `-1` at `k = 2`.
`StaircaseLink.pencilDual_eq_submatrix_rev` and `StaircaseLink.det_pencilDual_eq` carry
the reversal and that sign.  The divisibility argument below is insensitive to it. -/
def pencilDual (B : ℕ → R) (n k : ℕ) : Matrix (Fin k) (Fin k) R :=
  Matrix.of fun i j => B (n - k + 1 + i.val + j.val)

/-- Every entry of `pencilDual` carries an index `≥ n - k + 1 ≥ 1`, so `PDivisible`
applies entrywise and `det_dvd_pow_of_forall_dvd` gives `p ^ k ∣ det`.

This is the exactness clause of `eq:Pnk`: `P_{n,k} = 𝒟_{n,k} / p^k` is defined on every
stratum, including the identically vanishing ones, with no positivity hypothesis. -/
theorem pencilDual_det_dvd {p : R} {B : ℕ → R} (hB : PDivisible p B) (n k : ℕ)
    (_hnk : k ≤ n) :
    p ^ k ∣ (pencilDual B n k).det := by
  refine det_dvd_pow_of_forall_dvd p _ fun i j => hB _ ?_
  omega

/-- The index floor made explicit: on `k ≤ n` every entry index is `≥ n - k + 1 ≥ 1`,
which is the sentence the paper's exactness clause turns on. -/
theorem pencilDual_index_ge {n k : ℕ} (_hnk : k ≤ n) (i j : Fin k) :
    1 ≤ n - k + 1 + i.val + j.val := by omega

end EdreiClass
