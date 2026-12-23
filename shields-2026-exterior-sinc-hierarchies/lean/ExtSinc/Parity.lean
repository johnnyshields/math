/-
# The linear pencil, the Toda identity, and the degree–parity dichotomy

Formalizes `../shields-2026-exterior-sinc-hierarchies.tex`, §3 «Staircase Toeplitz
pencils and Sturm arrays» (`sec:toeplitz`, `lem:jt-toda`, `eq:Toda`,
`eq:pencil-general`, `eq:pencil-det-general`, `prop:degree-parity`,
`eq:Pk-endpoints`, `eq:D-even-positive`).

What is proved:

* `eq:pencil-general` — the staircase matrix of the pencil is the linear matrix pencil
  `p T_{n,k} + (1-p) S_n^k`, entrywise and as a determinant identity
  (`staircaseMinor_eq_det_linear_pencil`, `pencilWindow_apply`), and in the paper's own
  `eq:dual-JT` index order (`candMinor_eq_det_linear_pencil`).
* `eq:Toda` — the Toda identity at every rank `k ≥ 1` and every offset `n ≥ 1`,
  over an arbitrary commutative ring (`toda`, and `toda_cand` in the `eq:dual-JT` form).
  It rests on a form of Desnanot–Jacobi condensation stated through corner minors
  (`desnanot_jacobi_submatrix`), which `Condensation.desnanot_jacobi_adjugate` supplies with no
  nonvanishing hypothesis and over any commutative ring.
* `eq:pencil-det-general` — the determinant of the pencil in the Möbius variable
  `q = (1-p)/p` (`staircaseMinor_eq_pencil_factor`).
* `prop:degree-parity`, the exactness clause — `D_{n,k}` is divisible by `X^k`
  and not by `X^{k+1}` exactly when `det T_{k,n} ≠ 0`, with the endpoint value
  `P_{n,k}(0) = (-1)^{k(n-k)} det T_{k,n}` of `eq:Pk-endpoints`
  (`staircaseReduced_eval_zero`, `staircasePoly_order_exactly`).
* `prop:degree-parity`, the parity dichotomy: for odd `k` the degree is exactly
  `n - k` with every zero in the open interval `(0,1)` (`degree_parity_new_odd`), and
  for even `k` the minor is strictly positive throughout `(0,1)`
  (`degree_parity_new_even`), which is `eq:D-even-positive`.  The accompanying bound
  `deg P_{n,k} ≤ n - k` is `StaircaseLink.natDegree_staircaseReduced_le` and is used as
  imported.

Together these are the three sign facts `thm:odd-staircase` runs on; `StaircaseSturm`
collects them into a `SturmArray.IsStaircaseArray`.

Everything is stated in the transposed convention of `DualJT`:
`symbolWindow d k n` is `T_{n,k}^{\mathsf T}` and `shiftPow k n` is `(S_n^k)^{\mathsf T}`.
Determinants, total nonnegativity and characteristic polynomials are all
transpose-invariant, so the paper's statements transfer verbatim.  In that convention
`det T_{k,n} = det[d_{n+j-i}]_{i,j=0}^{k-1}` is `(symbolWindow d n k).det`, with the
roles of `k` and `n` exchanged; `det_symbolWindow_dual` records the identification.

Sorry-free and axiom-clean.
-/
import ExtSinc.Condensation
import ExtSinc.StaircaseLink

namespace ExtSinc

open scoped BigOperators
open PowerSeries Matrix

/-
[COPIED] Parity.lean — this module is
`edrei-spectral-classification/lean/EdreiClass/Parity.lean`, carried over verbatim apart
from the namespace, the label names of the two papers, and the Desnanot–Jacobi section
noted below.  That development took its algebraic base from this tree, so `staircaseMinor`,
`staircaseReduced`, `symbolWindow`, `shiftPow` and `pencilMap` are the same definitions on
both sides and nothing is restated to make them fit.  Declaration names are the source's,
so `degree_parity_new_odd` and `degree_parity_new_even` keep the `_new` of the label that
paper gives `prop:degree-parity`.

The one adaptation: that file proves Desnanot–Jacobi in corner-minor form by base change
through the generic matrix, because the `Condensation.desnanot_jacobi_adjugate` it was written
against needed a domain and `det A ≠ 0`.  Ours needs neither, so
`desnanot_jacobi_submatrix` below is the conversion of statement forms alone.
-/

/-! ### `eq:pencil-general`: the staircase matrix is a linear matrix pencil -/

section PencilMatrix

variable {R : Type*} [CommRing R]

/-- **`eq:pencil-general`, entrywise.**  The `(i,j)` entry of the pencil window is the
pencil coefficient `c_{k+i-j}(p)`, where `c_0 = 1` and `c_m = p d_m` for `m ≥ 1`
(indices transposed, as throughout).  The constant `1` on the `k`-th subdiagonal is
where `f(0) = 1` enters: there `p·d_0 + (1-p)·1 = 1` independently of `p`. -/
theorem pencilWindow_apply (p : R) (d : ℕ → R) {k n : ℕ} (hd0 : d 0 = 1) (i j : Fin n) :
    pencilWindow p d k n i j
      = if k + (i : ℕ) < (j : ℕ) then 0
        else if k + (i : ℕ) - (j : ℕ) = 0 then 1
        else p * d (k + (i : ℕ) - (j : ℕ)) := by
  simp only [pencilWindow, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, symbolWindow,
    shiftPow, Matrix.of_apply]
  by_cases hlt : k + (i : ℕ) < (j : ℕ)
  · rw [ite_eq_left hlt, ite_eq_left hlt, ite_eq_right (by omega : ¬ (j : ℕ) = (i : ℕ) + k)]
    ring
  · rw [ite_eq_right hlt, ite_eq_right hlt]
    by_cases heq : k + (i : ℕ) - (j : ℕ) = 0
    · rw [ite_eq_left heq, ite_eq_left (by omega : (j : ℕ) = (i : ℕ) + k), heq, hd0]
      ring
    · rw [ite_eq_right heq, ite_eq_right (by omega : ¬ (j : ℕ) = (i : ℕ) + k)]
      ring

/-- **`eq:pencil-general`.**  The staircase minor of the pencil is the determinant of
the linear matrix pencil `p T_{n,k} + (1-p) S_n^k`.  Only `f(0) = 1` is used. -/
theorem staircaseMinor_eq_det_linear_pencil (p : R) (d : ℕ → R) {k n : ℕ} (hd0 : d 0 = 1) :
    staircaseMinor p d k n
      = (p • symbolWindow d k n + (1 - p) • shiftPow k n).det :=
  staircaseMinor_eq_det_pencilWindow p d hd0

/-- **`eq:pencil-general` in the paper's own orientation.**  `eq:dual-JT` writes the pencil
matrix as `[c_{k+j-i}(p)]_{i,j=0}^{n-1}`, which is `candMatrix`, not its transpose.  The
determinant identity is the same one, since `det` is transpose-invariant; this states it
with the indices in the order the paper prints them. -/
theorem candMinor_eq_det_linear_pencil (p : R) (d : ℕ → R) {k n : ℕ} (hd0 : d 0 = 1) :
    candMinor p d k n
      = (p • symbolWindow d k n + (1 - p) • shiftPow k n).det := by
  rw [candMinor_eq_staircaseMinor p d hd0, staircaseMinor_eq_det_linear_pencil p d hd0]

end PencilMatrix

/-! ### Desnanot–Jacobi in corner-minor form

The Toda identity is applied to a staircase window whose determinant is the very quantity
being studied, so neither a nonvanishing hypothesis nor a domain is available.
`Condensation.desnanot_jacobi_adjugate` already asks for neither — it cancels the extra `det A` by
base change through the generic matrix of indeterminates — so all that is left here is to
convert its adjugate-and-`cornerCleared` statement into the classical corner minors. -/

section Condensation

variable {R : Type*} [CommRing R]

/-- The `m` interior indices of `Fin (m+2)` are `1, …, m`: the composite of the two
`succAbove` maps that condensation deletes with. -/
private theorem interior_idx_val {m : ℕ} (j : Fin m) :
    (((0 : Fin (m + 2)).succAbove ((Fin.last m).succAbove j) : Fin (m + 2)) : ℕ)
      = (j : ℕ) + 1 := by
  simp [Fin.succAbove_of_castSucc_lt]

/-- **Desnanot–Jacobi condensation in classical corner-minor form.**  Over an arbitrary
commutative ring and with no hypothesis on `det A`:
`det A^0_0 · det A^{last}_{last} - det A^{last}_0 · det A^0_{last} =
det A · det A^{0,last}_{0,last}`,
the superscripts deleting rows and the subscripts columns.

`Condensation.desnanot_jacobi_adjugate` states the same identity through the adjugate and through
`cornerCleared`.  Converting it is a change of presentation only: the four corner
entries of the adjugate are the four corner minors, `cornerCleared` leaves the
interior alone, and the index maps `Fin.succ` and `Fin.castSucc` are the two
`succAbove` deletions written here. -/
theorem desnanot_jacobi_submatrix {m : ℕ} (A : Matrix (Fin (m + 2)) (Fin (m + 2)) R) :
    (A.submatrix (0 : Fin (m + 2)).succAbove (0 : Fin (m + 2)).succAbove).det
          * (A.submatrix (Fin.last (m + 1)).succAbove (Fin.last (m + 1)).succAbove).det
        - (A.submatrix (Fin.last (m + 1)).succAbove (0 : Fin (m + 2)).succAbove).det
          * (A.submatrix (0 : Fin (m + 2)).succAbove (Fin.last (m + 1)).succAbove).det
      = A.det
        * (A.submatrix (fun j : Fin m => (0 : Fin (m + 2)).succAbove ((Fin.last m).succAbove j))
            fun j : Fin m => (0 : Fin (m + 2)).succAbove ((Fin.last m).succAbove j)).det := by
  have h := desnanot_jacobi_adjugate A
  rw [cornerCleared_interior, adjugate_corner_zero_zero, adjugate_corner_last_last,
    adjugate_corner_offdiag_mul] at h
  simp only [Fin.succAbove_zero, Fin.succAbove_last]
  linear_combination h

end Condensation

/-! ### `eq:Toda`: the Toda identity at every rank -/

section Toda

variable {R : Type*} [CommRing R]

private theorem staircaseEntry_succ_succ (p : R) (d : ℕ → R) (n i j : ℕ) :
    staircaseEntry p d n (i + 1) (j + 1) = staircaseEntry p d n i j := by
  unfold staircaseEntry
  refine if_congr ?_ rfl ?_
  · constructor <;> intro <;> omega
  · rw [show n + (j + 1) - (i + 1) = n + j - i from by omega]

private theorem staircaseEntry_succ_col (p : R) (d : ℕ → R) (n i j : ℕ) :
    staircaseEntry p d n i (j + 1) = staircaseEntry p d (n + 1) i j := by
  unfold staircaseEntry
  refine if_congr ?_ rfl ?_
  · constructor <;> intro <;> omega
  · rw [show n + (j + 1) - i = n + 1 + j - i from by omega]

private theorem staircaseEntry_succ_row (p : R) (d : ℕ → R) {n : ℕ} (hn : 1 ≤ n) (i j : ℕ) :
    staircaseEntry p d n (i + 1) j = staircaseEntry p d (n - 1) i j := by
  unfold staircaseEntry
  refine if_congr ?_ rfl ?_
  · constructor <;> intro <;> omega
  · rw [show n + j - (i + 1) = n - 1 + j - i from by omega]

/-- **`eq:Toda`.**  The Toda identity for the staircase minors of the pencil,
\[
  𝒟_{n,k}^2 = 𝒟_{n+1,k}𝒟_{n-1,k} + 𝒟_{n,k-1}𝒟_{n,k+1},
\]
at every rank `k ≥ 1` and every offset `n ≥ 1`, over an arbitrary commutative ring and
for an arbitrary coefficient sequence — no positivity, no nonvanishing, and no property
of the pencil is used.

The matrix condensation is applied to is the `(k+1) × (k+1)` staircase window at offset
`n`.  Its determinant is `𝒟_{n,k+1}`; deleting the first or the last row and column
leaves `𝒟_{n,k}` on either diagonal corner; deleting the last row and the first column
leaves `𝒟_{n+1,k}` and deleting the first row and the last column leaves `𝒟_{n-1,k}`;
deleting both rows and both columns leaves `𝒟_{n,k-1}`. -/
theorem toda (p : R) (d : ℕ → R) {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) :
    staircaseMinor p d k n ^ 2
      = staircaseMinor p d k (n + 1) * staircaseMinor p d k (n - 1)
        + staircaseMinor p d (k - 1) n * staircaseMinor p d (k + 1) n := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  set A : Matrix (Fin (m + 2)) (Fin (m + 2)) R :=
    Matrix.of fun i j : Fin (m + 2) => staircaseEntry p d n i j with hA
  have hdetA : A.det = staircaseMinor p d (m + 2) n := rfl
  have h00 : A.submatrix (0 : Fin (m + 2)).succAbove (0 : Fin (m + 2)).succAbove
      = Matrix.of fun i j : Fin (m + 1) => staircaseEntry p d n i j := by
    ext i j
    simp only [hA, Matrix.submatrix_apply, Matrix.of_apply, Fin.succAbove_zero, Fin.val_succ]
    exact staircaseEntry_succ_succ p d n i j
  have hll : A.submatrix (Fin.last (m + 1)).succAbove (Fin.last (m + 1)).succAbove
      = Matrix.of fun i j : Fin (m + 1) => staircaseEntry p d n i j := by
    ext i j
    simp only [hA, Matrix.submatrix_apply, Matrix.of_apply, Fin.succAbove_last,
      Fin.val_castSucc]
  have hl0 : A.submatrix (Fin.last (m + 1)).succAbove (0 : Fin (m + 2)).succAbove
      = Matrix.of fun i j : Fin (m + 1) => staircaseEntry p d (n + 1) i j := by
    ext i j
    simp only [hA, Matrix.submatrix_apply, Matrix.of_apply, Fin.succAbove_last,
      Fin.val_castSucc, Fin.succAbove_zero, Fin.val_succ]
    exact staircaseEntry_succ_col p d n i j
  have h0l : A.submatrix (0 : Fin (m + 2)).succAbove (Fin.last (m + 1)).succAbove
      = Matrix.of fun i j : Fin (m + 1) => staircaseEntry p d (n - 1) i j := by
    ext i j
    simp only [hA, Matrix.submatrix_apply, Matrix.of_apply, Fin.succAbove_last,
      Fin.val_castSucc, Fin.succAbove_zero, Fin.val_succ]
    exact staircaseEntry_succ_row p d hn i j
  have hint : (A.submatrix
        (fun j : Fin m => (0 : Fin (m + 2)).succAbove ((Fin.last m).succAbove j))
        fun j : Fin m => (0 : Fin (m + 2)).succAbove ((Fin.last m).succAbove j))
      = Matrix.of fun i j : Fin m => staircaseEntry p d n i j := by
    ext i j
    simp only [hA, Matrix.submatrix_apply, Matrix.of_apply, interior_idx_val]
    exact staircaseEntry_succ_succ p d n i j
  have h := desnanot_jacobi_submatrix A
  rw [h00, hll, hl0, h0l, hint, hdetA] at h
  have hm1 : m + 1 - 1 = m := rfl
  rw [hm1]
  have e1 : (Matrix.of fun i j : Fin (m + 1) => staircaseEntry p d n i j).det
      = staircaseMinor p d (m + 1) n := rfl
  have e2 : (Matrix.of fun i j : Fin (m + 1) => staircaseEntry p d (n + 1) i j).det
      = staircaseMinor p d (m + 1) (n + 1) := rfl
  have e3 : (Matrix.of fun i j : Fin (m + 1) => staircaseEntry p d (n - 1) i j).det
      = staircaseMinor p d (m + 1) (n - 1) := rfl
  have e4 : (Matrix.of fun i j : Fin m => staircaseEntry p d n i j).det
      = staircaseMinor p d m n := rfl
  rw [e1, e2, e3, e4] at h
  linear_combination h

/-- **`eq:Toda` in the paper's `eq:dual-JT` form.**  The identity is proved above on the
`k × k` form `eq:staircase-intro`, which is what `staircaseMinor` is by definition; the bridge
`candMinor_eq_staircaseMinor` carries it to the `n × n` form `[c_{k+j-i}(p)]` in which the
paper states it.  The boundary conventions match on the nose: `candMinor` at `k = 0` and
at `n = 0` is an empty determinant, hence `1`. -/
theorem toda_cand (p : R) (d : ℕ → R) {k n : ℕ} (hd0 : d 0 = 1) (hk : 1 ≤ k) (hn : 1 ≤ n) :
    candMinor p d k n ^ 2
      = candMinor p d k (n + 1) * candMinor p d k (n - 1)
        + candMinor p d (k - 1) n * candMinor p d (k + 1) n := by
  simp only [candMinor_eq_staircaseMinor p d hd0]
  exact toda p d hk hn

end Toda

/-! ### `eq:pencil-det-general`: the pencil determinant in the Möbius variable -/

section PencilFactor

variable {d : ℕ → ℝ} {k n : ℕ}

/-- **`eq:pencil-det-general`.**  For `p ≠ 0` and an invertible symbol window,
\[
  𝒟_{n,k}(p) = p^n \det T_{n,k}\,\det\bigl(\mathrm{Id} - q A_{n,k}\bigr),
  \qquad q = \frac{1-p}{p},
\]
with `A_{n,k} = -T_{n,k}^{-1}S_n^k` the generalized eigenvalue map (`pencilMap`). -/
theorem staircaseMinor_eq_pencil_factor (hd0 : d 0 = 1)
    (hdet : (symbolWindow d k n).det ≠ 0) {p : ℝ} (hp : p ≠ 0) :
    staircaseMinor p d k n
      = p ^ n * (symbolWindow d k n).det
        * ((1 : Matrix (Fin n) (Fin n) ℝ) - ((1 - p) / p) • pencilMap d k n).det := by
  have hTinv : symbolWindow d k n * (symbolWindow d k n)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet)
  have hpp : p * ((1 - p) / p) = 1 - p := by field_simp
  have hfactor : pencilWindow p d k n
      = symbolWindow d k n
        * (p • ((1 : Matrix (Fin n) (Fin n) ℝ) - ((1 - p) / p) • pencilMap d k n)) := by
    rw [smul_sub, smul_smul, hpp, pencilMap, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one,
      Matrix.mul_smul, Matrix.mul_neg, ← Matrix.mul_assoc, hTinv, Matrix.one_mul, pencilWindow]
    simp
  rw [staircaseMinor_eq_det_pencilWindow p d hd0, hfactor, Matrix.det_mul, Matrix.det_smul,
    Fintype.card_fin]
  ring

end PencilFactor

/-! ### `prop:degree-parity`, exactness: the order of `𝒟_{n,k}` at `p = 0` -/

section OrderAtZero

variable {R : Type*} [CommRing R]

/-- The pencil quotient at `p = 0` is the single `ℓ = 1` term of its geometric
expansion, so it is a coefficient of `h = 1 - f` alone. -/
theorem pencilQuot_zero (d : ℕ → R) {m : ℕ} (hm : 1 ≤ m) :
    pencilQuot (0 : R) d m = (-1) ^ (m + 1) * d m := by
  rw [pencilQuot, Finset.sum_eq_single 1]
  · rw [pow_zero, one_mul, pow_one, coeff_hSeries, ite_eq_right (by omega : ¬ m = 0)]
  · intro ℓ hℓ hne
    have h1 : 1 ≤ ℓ := (Finset.mem_Icc.mp hℓ).1
    rw [zero_pow (by omega : ℓ - 1 ≠ 0), zero_mul]
  · intro h
    exact absurd (Finset.mem_Icc.mpr ⟨le_rfl, hm⟩) h

/-- `T_{k,n} = [d_{n+j-i}]_{i,j=0}^{k-1}`, the *dual* window of `eq:strict-rect`, is the
transpose of `symbolWindow d n k`: the paper's `Δ_{k,n}` is `(symbolWindow d n k).det`.
Note the exchange of the two indices relative to `Δ_{n,k} = (symbolWindow d k n).det`. -/
theorem symbolWindow_transpose_dual (d : ℕ → R) {k n : ℕ} (hkn : k ≤ n) :
    (symbolWindow d n k)ᵀ = Matrix.of fun i j : Fin k => d (n + (j : ℕ) - (i : ℕ)) := by
  ext i j
  have := i.isLt
  simp only [Matrix.transpose_apply, symbolWindow, Matrix.of_apply]
  rw [ite_eq_right (by omega)]

/-- `Δ_{k,n}` in the paper's own indexing. -/
theorem det_symbolWindow_dual (d : ℕ → R) {k n : ℕ} (hkn : k ≤ n) :
    (symbolWindow d n k).det = (Matrix.of fun i j : Fin k => d (n + (j : ℕ) - (i : ℕ))).det := by
  rw [← Matrix.det_transpose (symbolWindow d n k), symbolWindow_transpose_dual d hkn]

/-- **The value of `P_{n,k}` at `p = 0`, before any positivity.**  Setting `p = 0`
kills every term of the geometric expansion but the first, leaving the checkerboard
rescaling of the dual window:
`P_{n,k}(0) = (-1)^{(n+1)k}Δ_{k,n}`.  The two diagonal sign matrices cancel, and the
remaining `(-1)^{(n+1)k}` is the endpoint sign `(-1)^{k(n-k)}` quoted in the proof of
`thm:odd-staircase` (see `neg_one_pow_order_sign`). -/
theorem staircaseQuot_zero (d : ℕ → R) {k n : ℕ} (hkn : k ≤ n) :
    staircaseQuot (0 : R) d k n = (-1) ^ ((n + 1) * k) * (symbolWindow d n k).det := by
  have hmat : (Matrix.of fun i j : Fin k => pencilQuot (0 : R) d (n + (j : ℕ) - (i : ℕ)))
      = ((-1 : R) ^ (n + 1)) •
        ((Matrix.diagonal fun i : Fin k => (-1 : R) ^ (i : ℕ))
          * (symbolWindow d n k)ᵀ
          * (Matrix.diagonal fun i : Fin k => (-1 : R) ^ (i : ℕ))) := by
    ext i j
    have hi : (i : ℕ) < k := i.isLt
    have hj : (j : ℕ) < k := j.isLt
    rw [Matrix.of_apply, pencilQuot_zero d (by omega : 1 ≤ n + (j : ℕ) - (i : ℕ)),
      Matrix.smul_apply, smul_eq_mul, Matrix.mul_diagonal, Matrix.diagonal_mul,
      Matrix.transpose_apply]
    simp only [symbolWindow, Matrix.of_apply]
    rw [ite_eq_right (by omega : ¬ n + (j : ℕ) < (i : ℕ))]
    have hpow : ((-1 : R)) ^ (n + (j : ℕ) - (i : ℕ) + 1)
        = (-1 : R) ^ (n + 1) * ((-1 : R) ^ (i : ℕ) * (-1 : R) ^ (j : ℕ)) := by
      have hsq : ((-1 : R)) ^ ((i : ℕ) + (i : ℕ)) = 1 := by
        rw [← two_mul, pow_mul]
        norm_num
      calc ((-1 : R)) ^ (n + (j : ℕ) - (i : ℕ) + 1)
          = ((-1 : R)) ^ (n + (j : ℕ) - (i : ℕ) + 1) * ((-1 : R)) ^ ((i : ℕ) + (i : ℕ)) := by
            rw [hsq, mul_one]
        _ = ((-1 : R)) ^ (n + (j : ℕ) - (i : ℕ) + 1 + ((i : ℕ) + (i : ℕ))) := (pow_add _ _ _).symm
        _ = ((-1 : R)) ^ (n + 1 + ((i : ℕ) + (j : ℕ))) := by
            congr 1
            omega
        _ = (-1 : R) ^ (n + 1) * ((-1 : R) ^ (i : ℕ) * (-1 : R) ^ (j : ℕ)) := by
            rw [pow_add (-1 : R) (n + 1) ((i : ℕ) + (j : ℕ)),
              pow_add (-1 : R) ((i : ℕ)) ((j : ℕ))]
    rw [hpow]
    ring
  have hσ : (Matrix.diagonal fun i : Fin k => (-1 : R) ^ (i : ℕ)).det
      * (Matrix.diagonal fun i : Fin k => (-1 : R) ^ (i : ℕ)).det = 1 := by
    rw [Matrix.det_diagonal, ← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one fun i _ => ?_
    rw [← pow_add, ← two_mul, pow_mul]
    norm_num
  rw [staircaseQuot, hmat, Matrix.det_smul, Fintype.card_fin, Matrix.det_mul, Matrix.det_mul,
    Matrix.det_transpose, ← pow_mul]
  linear_combination ((-1 : R) ^ ((n + 1) * k) * (symbolWindow d n k).det) * hσ

/-- The endpoint sign of `staircaseQuot_zero` is the `(-1)^{k(n-k)}` quoted in the proof
of `thm:odd-staircase`: the two exponents differ by `k(k+1)`, which is even. -/
theorem neg_one_pow_order_sign (k n : ℕ) (hkn : k ≤ n) :
    ((-1 : R)) ^ ((n + 1) * k) = (-1 : R) ^ (k * (n - k)) := by
  obtain ⟨c, rfl⟩ : ∃ c, n = k + c := ⟨n - k, by omega⟩
  rw [show k + c - k = c from by omega, show (k + c + 1) * k = k * c + k * (k + 1) from by ring,
    pow_add, (Nat.even_mul_succ_self k).neg_one_pow, mul_one]

end OrderAtZero

/-! ### `prop:degree-parity`, exactness: the order of `𝒟_{n,k}` as a polynomial -/

section OrderPoly

variable {R : Type*} [CommRing R]

/-- The reduced pencil coefficient commutes with base change: `Q_m` is a polynomial in
`p` and the `d_j`, so a ring map applied to its arguments applies to its value. -/
theorem pencilQuot_map {R' : Type*} [CommRing R'] (φ : R →+* R') (p : R) (d : ℕ → R) (m : ℕ) :
    φ (pencilQuot p d m) = pencilQuot (φ p) (fun j => φ (d j)) m := by
  rw [pencilQuot, pencilQuot, map_sum]
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  rw [map_mul, map_pow]
  congr 1
  rw [← PowerSeries.coeff_map, map_pow, map_hSeries]

/-- The reduced staircase minor commutes with base change. -/
theorem staircaseQuot_map {R' : Type*} [CommRing R'] (φ : R →+* R') (p : R) (d : ℕ → R)
    (k n : ℕ) :
    φ (staircaseQuot p d k n) = staircaseQuot (φ p) (fun j => φ (d j)) k n := by
  rw [staircaseQuot, staircaseQuot, RingHom.map_det]
  congr 1
  ext i j
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply]
  exact pencilQuot_map φ p d _

/-- **`prop:degree-parity`, the endpoint value.**  `P_{n,k}(0) = (-1)^{(n+1)k}Δ_{k,n}`,
with `Δ_{k,n} = (symbolWindow d n k).det` the dual window of `det_symbolWindow_dual`.
The sign is the `(-1)^{k(n-k)}` of `thm:odd-staircase` by `neg_one_pow_order_sign`. -/
theorem staircaseReduced_eval_zero (d : ℕ → R) {k n : ℕ} (hkn : k ≤ n) :
    (staircaseReduced d k n).eval 0 = (-1) ^ ((n + 1) * k) * (symbolWindow d n k).det := by
  have h := staircaseQuot_map (Polynomial.evalRingHom (0 : R)) (Polynomial.X : Polynomial R)
    (fun j => Polynomial.C (d j)) k n
  simp only [Polynomial.coe_evalRingHom, Polynomial.eval_X, Polynomial.eval_C] at h
  rw [staircaseReduced, h]
  exact staircaseQuot_zero d hkn

/-- **`prop:degree-parity`, exactness.**  `X^k` always divides `𝒟_{n,k}` for `n ≥ k`
(`StaircaseFactor.staircasePoly_eq`); the next power divides it exactly when the
dual window is singular.  So over a domain the order of `𝒟_{n,k}` at `p = 0` is exactly
`k` precisely when `Δ_{k,n} ≠ 0`. -/
theorem staircasePoly_order_exactly {R : Type*} [CommRing R] [IsDomain R] (d : ℕ → R)
    {k n : ℕ} (hkn : k ≤ n) :
    (Polynomial.X ^ (k + 1) ∣ staircasePoly d k n) ↔ (symbolWindow d n k).det = 0 := by
  rw [staircasePoly_eq d k n hkn, pow_succ,
    mul_dvd_mul_iff_left (pow_ne_zero k (Polynomial.X_ne_zero (R := R))),
    Polynomial.X_dvd_iff, Polynomial.coeff_zero_eq_eval_zero, staircaseReduced_eval_zero d hkn,
    mul_eq_zero, or_iff_right (pow_ne_zero _ (by norm_num : (-1 : R) ≠ 0))]

end OrderPoly

/-! ### `prop:degree-parity`, the degree bound -/

/-! ### `prop:degree-parity`, the parity dichotomy

The degree bound `\deg P_{n,k} \le n-k` is `StaircaseLink.natDegree_staircaseReduced_le`,
read off the linearity of the `eq:dual-JT` matrix in `p`; nothing is reproved here. -/

section Parity

variable {d : ℕ → ℝ} {k n : ℕ}

/-- `P_{n,k}` is not the zero polynomial: at `p = 1` it takes the value
`Δ_{n,k} > 0`. -/
theorem staircaseReduced_ne_zero (hd0 : d 0 = 1) (hkn : k ≤ n)
    (hdet : 0 < (symbolWindow d k n).det) : staircaseReduced d k n ≠ 0 := by
  intro hzero
  have hval : staircaseMinor 1 d k n = 1 ^ k * (staircaseReduced d k n).eval 1 :=
    staircaseMinor_eq_eval d k n hkn 1
  rw [hzero, Polynomial.eval_zero, mul_zero, ← det_symbolWindow_eq hd0] at hval
  exact absurd hval (ne_of_gt hdet)

/-- **`prop:degree-parity`, odd `k`: the exact degree of `𝒟_{n,k}`.**  Each of the
`n` spectral factors of `eq:pencil-det-general` is genuinely linear, because every eigenvalue
`μ` of `A_{n,k}` is nonnegative and hence `1 + μ ≠ 0`. -/
theorem natDegree_staircasePoly_odd (hd0 : d 0 = 1) (hodd : Odd k)
    (hTN : ∀ r, MinorsNonneg r (symbolWindow d k n))
    (hdet : 0 < (symbolWindow d k n).det) :
    (staircasePoly d k n).natDegree = n := by
  have hlin : ∀ r ∈ (pencilMap d k n).charpoly.roots,
      (Polynomial.C (1 + r) * Polynomial.X - Polynomial.C r : Polynomial ℝ).natDegree = 1 := by
    intro r hr
    have hr0 : 0 ≤ r := roots_charpoly_pencilMap_nonneg hodd hTN hdet hr
    have h1 : (1 : ℝ) + r ≠ 0 := by linarith
    simp only [sub_eq_add_neg, ← Polynomial.C_neg]
    exact Polynomial.natDegree_linear h1
  have hne : (0 : Polynomial ℝ) ∉ (pencilMap d k n).charpoly.roots.map
      fun r => Polynomial.C (1 + r) * Polynomial.X - Polynomial.C r := by
    intro h0
    obtain ⟨r, hr, hrr⟩ := Multiset.mem_map.mp h0
    have hd := hlin r hr
    rw [hrr] at hd
    simp at hd
  have hmapdeg : ((pencilMap d k n).charpoly.roots.map
        fun r => Polynomial.C (1 + r) * Polynomial.X - Polynomial.C r).map Polynomial.natDegree
      = (pencilMap d k n).charpoly.roots.map fun _ => 1 := by
    rw [Multiset.map_map]
    exact Multiset.map_congr rfl fun r hr => hlin r hr
  have hcard : Multiset.card (pencilMap d k n).charpoly.roots = n := by
    rw [Polynomial.splits_iff_card_roots.mp (splits_charpoly_pencilMap hodd hTN hdet),
      Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  rw [staircasePoly_eq_prod hd0 hodd hTN hdet, Polynomial.natDegree_C_mul (ne_of_gt hdet),
    Polynomial.natDegree_multiset_prod _ hne, hmapdeg, Multiset.map_const',
    Multiset.sum_replicate, hcard]
  simp

/-- **`prop:degree-parity`, odd `k`: `\deg P_{n,k} = n-k`.** -/
theorem natDegree_staircaseReduced_odd (hd0 : d 0 = 1) (hkn : k ≤ n) (hodd : Odd k)
    (hTN : ∀ r, MinorsNonneg r (symbolWindow d k n))
    (hdet : 0 < (symbolWindow d k n).det) :
    (staircaseReduced d k n).natDegree = n - k := by
  have h0 := staircaseReduced_ne_zero hd0 hkn hdet
  have hlc : (Polynomial.X ^ k : Polynomial ℝ).leadingCoeff
      * (staircaseReduced d k n).leadingCoeff ≠ 0 := by
    rw [Polynomial.leadingCoeff_X_pow, one_mul]
    exact Polynomial.leadingCoeff_ne_zero.mpr h0
  have hdeg := Polynomial.natDegree_mul' hlc
  rw [← staircasePoly_eq d k n hkn, Polynomial.natDegree_X_pow,
    natDegree_staircasePoly_odd hd0 hodd hTN hdet] at hdeg
  omega

/-- **`prop:degree-parity`, odd `k`: the zeros lie in the *open* interval.**  The
spectral bound confines them to `[0,1)`; the endpoint value
`P_{n,k}(0) = (-1)^{k(n-k)}Δ_{k,n}` excludes the left endpoint, and it is exactly here
that the second hypothesis `Δ_{k,n} ≠ 0` is used. -/
theorem roots_staircaseReduced_mem_Ioo (hd0 : d 0 = 1) (hkn : k ≤ n) (hodd : Odd k)
    (hTN : ∀ r, MinorsNonneg r (symbolWindow d k n))
    (hdet : 0 < (symbolWindow d k n).det) (hdual : (symbolWindow d n k).det ≠ 0)
    {x : ℝ} (hx : x ∈ (staircaseReduced d k n).roots) : 0 < x ∧ x < 1 := by
  obtain ⟨hx0, hx1⟩ := roots_staircaseReduced_mem_Ico hd0 hkn hodd hTN hdet hx
  refine ⟨lt_of_le_of_ne hx0 fun hzero => ?_, hx1⟩
  have hroot : (staircaseReduced d k n).eval x = 0 :=
    Polynomial.IsRoot.eq_zero (Polynomial.isRoot_of_mem_roots hx)
  rw [← hzero, staircaseReduced_eval_zero d hkn] at hroot
  rcases mul_eq_zero.mp hroot with h | h
  · exact absurd h (pow_ne_zero _ (by norm_num : (-1 : ℝ) ≠ 0))
  · exact hdual h

/-- **`prop:degree-parity`, odd `k`, in full.**  Under the two positivity hypotheses
`Δ_{n,k} > 0` and `Δ_{k,n} > 0` of the proposition, and for odd `k`, the reduced minor
`P_{n,k}` has degree exactly `n - k`, has `n - k` real zeros counted with multiplicity,
and every one of them lies in `(0,1)`. -/
theorem degree_parity_new_odd (hd0 : d 0 = 1) (hkn : k ≤ n) (hodd : Odd k)
    (hTN : ∀ r, MinorsNonneg r (symbolWindow d k n))
    (hdet : 0 < (symbolWindow d k n).det) (hdual : 0 < (symbolWindow d n k).det) :
    (staircaseReduced d k n).natDegree = n - k ∧
      Multiset.card (staircaseReduced d k n).roots = n - k ∧
      ∀ x ∈ (staircaseReduced d k n).roots, 0 < x ∧ x < 1 := by
  have hdeg := natDegree_staircaseReduced_odd hd0 hkn hodd hTN hdet
  refine ⟨hdeg, ?_, fun x hx =>
    roots_staircaseReduced_mem_Ioo hd0 hkn hodd hTN hdet (ne_of_gt hdual) hx⟩
  rw [card_roots_staircaseReduced hd0 hkn hodd hTN hdet, hdeg]

/-! #### Even rank

For even `k` the checkerboard conjugation fixes `S_n^k`, so it is `T_{n,k}^{-1}S_n^k` —
not its negative `A_{n,k}` — whose conjugate is totally nonnegative.  Its spectrum is
therefore real and nonnegative, `A_{n,k}` has nonpositive spectrum as `prop:degree-parity`
records, and every factor of `eq:pencil-det-general` reads `p + (1-p)ρ` with `ρ ≥ 0`, which is
positive throughout `(0,1)`. -/

/-- `T_{n,k}^{-1}S_n^k`, the generalized eigenvalue map with the sign of `pencilMap`
reversed. -/
noncomputable def pencilMapPos (d : ℕ → ℝ) (k n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  (symbolWindow d k n)⁻¹ * shiftPow k n

theorem pencilMap_eq_neg_pencilMapPos (d : ℕ → ℝ) (k n : ℕ) :
    pencilMap d k n = -pencilMapPos d k n := rfl

/-- For even `k` the checkerboard conjugate of `T_{n,k}^{-1}S_n^k` is `K_{n,k}S_n^k`,
with no sign. -/
theorem sigmaConj_pencilMapPos (heven : Even k) :
    sigmaConj (pencilMapPos d k n)
      = sigmaConj ((symbolWindow d k n)⁻¹) * shiftPow k n := by
  rw [pencilMapPos, sigmaConj_mul, sigmaConj_shiftPow, heven.neg_one_pow, one_smul]

-- [COPIED] Parity.lean, which itself adapted this from `ExtSinc.PencilSpectrum`:
-- the odd-rank `splits_charpoly_pencilMap` with the negation the odd parity needs dropped.
/-- **`prop:degree-parity`, even `k`: the reality input.**  For even `k`,
`Σ T_{n,k}^{-1}S_n^k Σ = K_{n,k}S_n^k` is totally nonnegative, so the characteristic
polynomial of `T_{n,k}^{-1}S_n^k` splits over `ℝ`. -/
theorem splits_charpoly_pencilMapPos (heven : Even k)
    (hTN : ∀ r, MinorsNonneg r (symbolWindow d k n))
    (hdet : 0 < (symbolWindow d k n).det) :
    (pencilMapPos d k n).charpoly.Splits := by
  have hconj := sigmaConj_pencilMapPos (d := d) (k := k) (n := n) heven
  have hKS : ∀ r, MinorsNonneg r (sigmaConj ((symbolWindow d k n)⁻¹) * shiftPow k n) :=
    fun r => (minorsNonneg_sigmaConj_inv hTN hdet r).mul (minorsNonneg_shiftPow k n r)
  rw [Polynomial.splits_iff_card_roots, ← charpoly_sigmaConj, hconj,
    charpoly_roots_card_of_minorsNonneg _ hKS, ← hconj, charpoly_sigmaConj,
    Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]

-- [COPIED] Parity.lean, which itself adapted this from `ExtSinc.PencilSpectrum`'s
-- odd-rank `roots_charpoly_pencilMap_nonneg`.
/-- **`prop:degree-parity`, even `k`: the spectrum is nonnegative.**  Equivalently
`A_{n,k}` has nonpositive spectrum, which is the form the proposition states. -/
theorem roots_charpoly_pencilMapPos_nonneg (heven : Even k)
    (hTN : ∀ r, MinorsNonneg r (symbolWindow d k n))
    (hdet : 0 < (symbolWindow d k n).det)
    {μ : ℝ} (hμ : μ ∈ (pencilMapPos d k n).charpoly.roots) : 0 ≤ μ := by
  have hconj := sigmaConj_pencilMapPos (d := d) (k := k) (n := n) heven
  refine charpoly_roots_nonneg (A := sigmaConj ((symbolWindow d k n)⁻¹) * shiftPow k n)
    (fun r => (minorsNonneg_sigmaConj_inv hTN hdet r).mul (minorsNonneg_shiftPow k n r)) ?_
  rwa [← hconj, charpoly_sigmaConj]

/-- **`eq:pencil-det-general` at even rank, with the Möbius denominator cleared.**
`𝒟_{n,k}(p) = Δ_{n,k}∏_ρ(p + (1-p)ρ)`, the product running over the spectrum of
`T_{n,k}^{-1}S_n^k`.  Valid at every `p`, `p = 0` included. -/
theorem staircaseMinor_eq_prod_even (hd0 : d 0 = 1) (heven : Even k)
    (hTN : ∀ r, MinorsNonneg r (symbolWindow d k n))
    (hdet : 0 < (symbolWindow d k n).det) (p : ℝ) :
    staircaseMinor p d k n
      = (symbolWindow d k n).det
        * ((pencilMapPos d k n).charpoly.roots.map fun r => p + (1 - p) * r).prod := by
  have hsplit := splits_charpoly_pencilMapPos heven hTN hdet
  have hTinv : symbolWindow d k n * (symbolWindow d k n)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (ne_of_gt hdet))
  have hfactor : pencilWindow p d k n
      = symbolWindow d k n
        * (p • (1 : Matrix (Fin n) (Fin n) ℝ) - (-(1 - p)) • pencilMapPos d k n) := by
    rw [pencilMapPos, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, Matrix.mul_smul,
      ← Matrix.mul_assoc, hTinv, Matrix.one_mul, pencilWindow, neg_smul, sub_neg_eq_add]
  rw [staircaseMinor_eq_det_pencilWindow p d hd0, hfactor, Matrix.det_mul,
    det_smul_one_sub_smul _ hsplit]
  congr 1
  exact congrArg Multiset.prod (Multiset.map_congr rfl fun r _ => by ring)

/-- **`prop:degree-parity`, even `k`.**  For even `k`, `𝒟_{n,k}(p) > 0` throughout
`(0,1)`: every spectral factor `p + (1-p)ρ` is at least `p`.  This is the positivity
that `thm:odd-staircase` feeds back into `eq:Toda` at ranks `k-1` and `k+1`. -/
theorem degree_parity_new_even (hd0 : d 0 = 1) (heven : Even k)
    (hTN : ∀ r, MinorsNonneg r (symbolWindow d k n))
    (hdet : 0 < (symbolWindow d k n).det) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    0 < staircaseMinor p d k n := by
  rw [staircaseMinor_eq_prod_even hd0 heven hTN hdet p]
  refine mul_pos hdet (Multiset.prod_pos fun y hy => ?_)
  obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.mp hy
  have hr0 : 0 ≤ r := roots_charpoly_pencilMapPos_nonneg heven hTN hdet hr
  nlinarith

/-- **`prop:degree-parity`, even `k`: `P_{n,k}` has no zero in `(0,1)`.** -/
theorem no_root_staircaseReduced_of_even (hd0 : d 0 = 1) (hkn : k ≤ n) (heven : Even k)
    (hTN : ∀ r, MinorsNonneg r (symbolWindow d k n))
    (hdet : 0 < (symbolWindow d k n).det) {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    (staircaseReduced d k n).eval x ≠ 0 := by
  intro hzero
  have hval : staircaseMinor x d k n = x ^ k * (staircaseReduced d k n).eval x :=
    staircaseMinor_eq_eval d k n hkn x
  rw [hzero, mul_zero] at hval
  exact absurd hval (ne_of_gt (degree_parity_new_even hd0 heven hTN hdet hx0 hx1))

end Parity

end ExtSinc
