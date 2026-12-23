/-
# Hook-Schur positivity and survival of exterior rank

Formalizes `shields-2026-edrei-spectral-classification.tex`, §3 «Hook-Schur
positivity and survival of exterior rank» (`sec:hook`, `thm:hook`,
`cor:hierarchy-retention`, `cor:joint-minors`).

The paper proves `eq:hook-criterion` through the supersymmetric hook of the
Schoenberg--Edrei specialization.  Mathlib carries no Schur polynomials and no
Jacobi--Trudi, so nothing here goes through `eq:hook-schur`.  What is proved is
the part of `thm:hook` and the whole of the two corollaries that elementary
determinant algebra reaches:

* **The vanishing half of `eq:hook-criterion`.**  `det_hookMatrix_eq_zero_of_recurrence`
  is the general statement: a linear recurrence of order `b` valid from index
  `a+1` onward, with leading coefficient `1`, makes the first `b+1` rows of the
  rectangular window linearly dependent as soon as `k > a`, so
  `Δ_{n,k} = 0` for `n > b`.  `det_hookMatrix_eq_zero_of_rational` instantiates
  it at a rational symbol `∏(1+α_i z)/∏(1-β_j z)`, where the recurrence is the
  identity `D(z)·∏(1-β_j z) = ∏(1+α_i z)` read off coefficientwise.  This is the
  second sentence of `thm:hook`.  `det_hookMatrix_geometric_eq_zero` discharges
  that hypothesis on `1/(1-yz)`, so the instantiation is not vacuous.
* **The Plancherel branch of the positivity half.**  `det_hookMatrix_expCoeff_pos`
  proves `Δ_{n,k} > 0` for every `n, k` at the pure exponential symbol `e^{γz}`
  with `γ > 0`, in closed form: `Δ_{n,k} = γ^{nk} ∏_{i<j<n}(j-i) / ∏_{j<n}(k+j)!`.
  No restriction on `n` relative to `k` — the truncated entries are handled by
  the descending factorial, which vanishes exactly where the coefficient does.
* **Two further rows of the criterion, both halves.**  `det_hookMatrix_zero`
  gives `Δ_{n,0} = 1` for every normalized symbol, and
  `det_hookMatrix_rootProd_one_pos_iff` gives `Δ_{1,k} > 0 ↔ k ≤ a` for a
  polynomial symbol with strictly positive parameters, which is
  `eq:hook-criterion` verbatim at `γ = 0`, `b = 0`, `n = 1`.
* **Nonnegativity for a finite Pólya-frequency symbol**, `det_hookMatrix_rootProd_nonneg`.
* **`cor:joint-minors` and `cor:hierarchy-retention`** in full, from
  `eq:hook-criterion` as a hypothesis.  Both are order logic over `ℕ∞` once the
  criterion is granted, and `hook_and_iff` isolates the Boolean core: it holds in
  every linear order.

What is **not** proved is the positivity half at a general symbol: the branches
`k ≤ a` and `n ≤ b`, and the `γ > 0` branch once the Plancherel factor is
multiplied by a nontrivial rational part.  Each is stated as a precise missing
sub-statement in the closing section rather than left as a `sorry`.

Sorry-free.
-/
import EdreiClass.Base

open Finset
open scoped Matrix

namespace EdreiClass

/-! ## The rectangular window `Δ_{n,k}`

`eq:hook-criterion` reads the minor with the shift on the *columns*,
`[d_{k+j-i}]`, while `DualJT.symbolWindow` carries it on the rows.  The two are
transposes, so the determinants agree and every fact proved about one transfers.
-/

variable {R : Type*} [CommRing R]

/-- A coefficient sequence extended by zero to negative indices.  This is the
convention under which `Δ_{n,k}` is a determinant rather than a partial
expression: the entry `d_{k+j-i}` is read as `0` when `i > k+j`. -/
def coeffExt (d : ℕ → R) : ℤ → R := fun m => if 0 ≤ m then d m.toNat else 0

@[simp] theorem coeffExt_natCast (d : ℕ → R) (m : ℕ) : coeffExt d (m : ℤ) = d m := by
  simp [coeffExt]

theorem coeffExt_of_neg (d : ℕ → R) {m : ℤ} (hm : m < 0) : coeffExt d m = 0 := by
  rw [coeffExt, ite_eq_right (not_le.mpr hm)]

/-- **`eq:hook-criterion`'s matrix.**  `Δ_{n,k} = det[d_{k+j-i}]_{i,j=0}^{n-1}`. -/
def hookMatrix (d : ℕ → R) (n k : ℕ) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j => coeffExt d ((k : ℤ) + (j : ℕ) - (i : ℕ))

theorem hookMatrix_apply_of_le (d : ℕ → R) {n k : ℕ} {i j : Fin n}
    (h : (i : ℕ) ≤ k + (j : ℕ)) :
    hookMatrix d n k i j = d (k + (j : ℕ) - (i : ℕ)) := by
  have h0 : (0 : ℤ) ≤ (k : ℤ) + (j : ℕ) - (i : ℕ) := by omega
  have h1 : ((k : ℤ) + (j : ℕ) - (i : ℕ)).toNat = k + (j : ℕ) - (i : ℕ) := by omega
  rw [hookMatrix, Matrix.of_apply, coeffExt, ite_eq_left h0, h1]

theorem hookMatrix_apply_of_lt (d : ℕ → R) {n k : ℕ} {i j : Fin n}
    (h : k + (j : ℕ) < (i : ℕ)) : hookMatrix d n k i j = 0 := by
  refine coeffExt_of_neg d ?_
  omega

/-- The two rectangular windows are transposes of one another. -/
theorem hookMatrix_eq_transpose_symbolWindow (d : ℕ → R) (n k : ℕ) :
    hookMatrix d n k = (symbolWindow d k n)ᵀ := by
  ext i j
  rw [Matrix.transpose_apply, symbolWindow, Matrix.of_apply]
  by_cases h : k + (j : ℕ) < (i : ℕ)
  · rw [hookMatrix_apply_of_lt d h, ite_eq_left h]
  · rw [hookMatrix_apply_of_le d (by omega), ite_eq_right h]

/-- `Δ_{n,k}` is the determinant `DualJT.symbolWindow` computes. -/
theorem det_hookMatrix_eq_det_symbolWindow (d : ℕ → R) (n k : ℕ) :
    (hookMatrix d n k).det = (symbolWindow d k n).det := by
  rw [hookMatrix_eq_transpose_symbolWindow, Matrix.det_transpose]

/-- `Δ_{n,k} = D_{n,k}(1)`, the staircase minor at the Toeplitz endpoint of
`eq:Pk-endpoints`, for a symbol normalized by `d_0 = 1`. -/
theorem det_hookMatrix_eq_staircaseMinor {d : ℕ → ℝ} (hd0 : d 0 = 1) (n k : ℕ) :
    (hookMatrix d n k).det = staircaseMinor 1 d k n := by
  rw [det_hookMatrix_eq_det_symbolWindow, det_symbolWindow_eq hd0]

/-! ## The vanishing half of `eq:hook-criterion`

The mechanism is a single row operation, and it needs nothing about positivity.
If `D(z)·C(z) = A(z)` with `C` of degree `b` and constant term `1` and `A` of
degree `a`, then coefficientwise

  `∑_{r=0}^{b} c_r d_{m-r} = 0` for every `m > a`,

and the combination `∑_{r=0}^{b} c_r · (row r)` of the window `[d_{k+j-i}]` has
entry `∑_r c_r d_{k+j-r} = 0` in every column, since `k + j ≥ k > a`.  Rows
`0, …, b` exist because `b ≤ n-1`, and `c_0 = 1`, so the combining matrix is
unitriangular and the determinant is unchanged.
-/

/-- The row operation that replaces row `0` by `∑_{r ≤ b} c_r · (row r)`.  It is
upper triangular with unit diagonal exactly when `c_0 = 1`. -/
def combRow (c : ℕ → R) (b n : ℕ) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j =>
    if (i : ℕ) = 0 then (if (j : ℕ) ≤ b then c (j : ℕ) else 0)
    else if i = j then 1 else 0

theorem det_combRow {c : ℕ → R} (hc : c 0 = 1) (b n : ℕ) : (combRow c b n).det = 1 := by
  have hUT : (combRow c b n).BlockTriangular id := by
    intro i j hij
    have hij' : (j : ℕ) < (i : ℕ) := hij
    have h0 : ¬ (i : ℕ) = 0 := by omega
    have hne : ¬ i = j := fun hc' => by rw [hc'] at hij'; exact lt_irrefl _ hij'
    rw [combRow, Matrix.of_apply, ite_eq_right h0, ite_eq_right hne]
  rw [Matrix.det_of_isUpperTriangular hUT]
  refine Finset.prod_eq_one fun i _ => ?_
  by_cases h : (i : ℕ) = 0
  · rw [combRow, Matrix.of_apply, ite_eq_left h, ite_eq_left (by omega : (i : ℕ) ≤ b), h, hc]
  · rw [combRow, Matrix.of_apply, ite_eq_right h, ite_eq_left rfl]

/-- Row `0` of the transformed window is the linear combination the recurrence
annihilates. -/
theorem combRow_mul_apply_zero (c d : ℕ → R) {b n : ℕ} (k : ℕ) (hb : b < n) (j : Fin n)
    (h0n : 0 < n) :
    (combRow c b n * hookMatrix d n k) ⟨0, h0n⟩ j
      = ∑ r ∈ Finset.range (b + 1), c r * coeffExt d ((k : ℤ) + (j : ℕ) - r) := by
  classical
  rw [Matrix.mul_apply]
  have hstep : ∀ l : Fin n,
      combRow c b n ⟨0, h0n⟩ l * hookMatrix d n k l j
        = (fun l : ℕ => (if l ≤ b then c l else 0)
            * coeffExt d ((k : ℤ) + (j : ℕ) - l)) (l : ℕ) := by
    intro l
    rw [combRow, Matrix.of_apply, ite_eq_left rfl, hookMatrix, Matrix.of_apply]
  have hsub : Finset.range (b + 1) ⊆ Finset.range n := by
    intro x hx
    simp only [Finset.mem_range] at hx ⊢
    omega
  have hout : ∀ x ∈ Finset.range n, x ∉ Finset.range (b + 1) →
      (if x ≤ b then c x else 0) * coeffExt d ((k : ℤ) + (j : ℕ) - x) = 0 := by
    intro x _ hx
    simp only [Finset.mem_range, Nat.lt_succ_iff, not_le] at hx
    rw [ite_eq_right (not_le.mpr hx), zero_mul]
  calc ∑ l : Fin n, combRow c b n ⟨0, h0n⟩ l * hookMatrix d n k l j
      = ∑ l : Fin n, (fun l : ℕ => (if l ≤ b then c l else 0)
            * coeffExt d ((k : ℤ) + (j : ℕ) - l)) (l : ℕ) :=
        Finset.sum_congr rfl fun l _ => hstep l
    _ = ∑ l ∈ Finset.range n, (if l ≤ b then c l else 0)
            * coeffExt d ((k : ℤ) + (j : ℕ) - l) :=
        Fin.sum_univ_eq_sum_range
          (fun l : ℕ => (if l ≤ b then c l else 0) * coeffExt d ((k : ℤ) + (j : ℕ) - l)) n
    _ = ∑ r ∈ Finset.range (b + 1), c r * coeffExt d ((k : ℤ) + (j : ℕ) - r) := by
        rw [← Finset.sum_subset hsub hout]
        refine Finset.sum_congr rfl fun r hr => ?_
        simp only [Finset.mem_range, Nat.lt_succ_iff] at hr
        rw [ite_eq_left hr]

/-- **The vanishing half of `eq:hook-criterion`, in general form.**  If the
sequence `d` satisfies a linear recurrence of order `b` with leading coefficient
`1` from index `a+1` onward, then `Δ_{n,k} = 0` whenever `k > a` and `n > b`.

Nothing about positivity, ordering, or the field enters: this is a row operation
over an arbitrary commutative ring. -/
theorem det_hookMatrix_eq_zero_of_recurrence {d c : ℕ → R} {a b n k : ℕ}
    (hc0 : c 0 = 1)
    (hrec : ∀ m : ℤ, (a : ℤ) < m →
      ∑ r ∈ Finset.range (b + 1), c r * coeffExt d (m - r) = 0)
    (hk : a < k) (hn : b < n) :
    (hookMatrix d n k).det = 0 := by
  have h0n : 0 < n := lt_of_le_of_lt (Nat.zero_le b) hn
  have hrow : ∀ j : Fin n, (combRow c b n * hookMatrix d n k) ⟨0, h0n⟩ j = 0 := by
    intro j
    rw [combRow_mul_apply_zero c d k hn j h0n]
    exact hrec ((k : ℤ) + (j : ℕ)) (by omega)
  have hz := Matrix.det_eq_zero_of_row_eq_zero (⟨0, h0n⟩ : Fin n) hrow
  rwa [Matrix.det_mul, det_combRow hc0, one_mul] at hz

/-! ### The recurrence a rational Schoenberg--Edrei symbol satisfies

`C(z) = ∏_{j=1}^{b}(1 - β_j z)` is `rootProdCoeff` of the negated roots, and
`A(z) = ∏_{i=1}^{a}(1 + α_i z)` is `rootProdCoeff` of the roots.  Both are
polynomials, whose coefficients vanish past their degree; that degree bound is
what turns `D·C = A` into the recurrence. -/

theorem rootProdCoeff_nil (m : ℕ) :
    rootProdCoeff ([] : List R) m = if m = 0 then 1 else 0 := rfl

theorem rootProdCoeff_cons_zero (y : R) (ys : List R) : rootProdCoeff (y :: ys) 0 = 1 :=
  rootProdCoeff_zero _

/-- Adjoining a root convolves with `1 + y z`: `e_{m+1}(y, ys) = e_{m+1}(ys) + y·e_m(ys)`. -/
theorem rootProdCoeff_cons_succ (y : R) (ys : List R) (m : ℕ) :
    rootProdCoeff (y :: ys) (m + 1) = rootProdCoeff ys (m + 1) + y * rootProdCoeff ys m := by
  change convCoeff (fun t => if t = 0 then (1 : R) else if t = 1 then y else 0)
    (rootProdCoeff ys) (m + 1) = _
  rw [convCoeff, Finset.sum_range_succ, Finset.sum_range_succ]
  have hz : ∑ s ∈ Finset.range m,
      (if m + 1 - s = 0 then (1 : R) else if m + 1 - s = 1 then y else 0)
        * rootProdCoeff ys s = 0 := by
    refine Finset.sum_eq_zero fun s hs => ?_
    simp only [Finset.mem_range] at hs
    rw [ite_eq_right (by omega : ¬ m + 1 - s = 0), ite_eq_right (by omega : ¬ m + 1 - s = 1),
        zero_mul]
  rw [hz, ite_eq_right (by omega : ¬ m + 1 - m = 0), ite_eq_left (by omega : m + 1 - m = 1),
    ite_eq_left (by omega : m + 1 - (m + 1) = 0)]
  ring

theorem rootProdCoeff_singleton (y : R) (m : ℕ) :
    rootProdCoeff [y] m = if m = 0 then 1 else if m = 1 then y else 0 := by
  cases m with
  | zero => simp [rootProdCoeff_cons_zero]
  | succ M =>
      rw [rootProdCoeff_cons_succ, rootProdCoeff_nil, rootProdCoeff_nil]
      cases M with
      | zero => simp
      | succ M' => simp

/-- A finite root product is a polynomial: its coefficients vanish past the
number of roots. -/
theorem rootProdCoeff_eq_zero_of_length_lt {ys : List R} {m : ℕ} (h : ys.length < m) :
    rootProdCoeff ys m = 0 := by
  induction ys generalizing m with
  | nil =>
      have hm : m ≠ 0 := by simp only [List.length_nil] at h; omega
      simp [rootProdCoeff, hm]
  | cons y ys ih =>
      have hlen : ys.length + 1 < m := by simpa using h
      change convCoeff (fun t => if t = 0 then (1 : R) else if t = 1 then y else 0)
        (rootProdCoeff ys) m = 0
      rw [convCoeff]
      refine Finset.sum_eq_zero fun s hs => ?_
      simp only [Finset.mem_range, Nat.lt_succ_iff] at hs
      by_cases hgap : m - s ≤ 1
      · rw [ih (by omega : ys.length < s), mul_zero]
      · rw [ite_eq_right (by omega : ¬ m - s = 0), ite_eq_right (by omega : ¬ m - s = 1), zero_mul]

/-- The coefficientwise reading of `D(z)·C(z) = A(z)` when `C` has degree at
most `b`: the convolution collapses onto the window `0 ≤ r ≤ b`, with the
negative-index convention absorbing the terms `r > m`. -/
theorem convCoeff_eq_sum_range_of_support {c d : ℕ → R} {b : ℕ}
    (hc : ∀ r, b < r → c r = 0) (m : ℕ) :
    convCoeff c d m = ∑ r ∈ Finset.range (b + 1), c r * coeffExt d ((m : ℤ) - r) := by
  classical
  set g : ℕ → R := fun r => c r * coeffExt d ((m : ℤ) - r) with hg
  have hrefl : ∑ s ∈ Finset.range (m + 1), g (m - s) = ∑ s ∈ Finset.range (m + 1), g s := by
    simpa using Finset.sum_range_reflect g (m + 1)
  have hconv : convCoeff c d m = ∑ s ∈ Finset.range (m + 1), g (m - s) := by
    rw [convCoeff]
    refine Finset.sum_congr rfl fun s hs => ?_
    simp only [Finset.mem_range, Nat.lt_succ_iff] at hs
    have hcast : (m : ℤ) - ((m - s : ℕ) : ℤ) = (s : ℕ) := by omega
    rw [hg]
    simp only []
    rw [hcast, coeffExt_natCast]
  -- both windows agree with the window of length `max b m + 1`
  set N := max b m with hN
  have hbN : Finset.range (b + 1) ⊆ Finset.range (N + 1) := by
    intro x hx; simp only [Finset.mem_range, Nat.lt_succ_iff, hN] at hx ⊢; omega
  have hmN : Finset.range (m + 1) ⊆ Finset.range (N + 1) := by
    intro x hx; simp only [Finset.mem_range, Nat.lt_succ_iff, hN] at hx ⊢; omega
  have hb0 : ∀ x ∈ Finset.range (N + 1), x ∉ Finset.range (b + 1) → g x = 0 := by
    intro x _ hx
    simp only [Finset.mem_range, Nat.lt_succ_iff, not_le] at hx
    rw [hg]
    simp only []
    rw [hc x hx, zero_mul]
  have hm0 : ∀ x ∈ Finset.range (N + 1), x ∉ Finset.range (m + 1) → g x = 0 := by
    intro x _ hx
    simp only [Finset.mem_range, Nat.lt_succ_iff, not_le] at hx
    rw [hg]
    simp only []
    rw [coeffExt_of_neg d (by omega : (m : ℤ) - (x : ℕ) < 0), mul_zero]
  rw [hconv, hrefl, Finset.sum_subset hmN hm0, ← Finset.sum_subset hbN hb0]

/-- **`thm:hook`, second sentence.**  For a rational Schoenberg--Edrei symbol
`D(z) = ∏_{i=1}^{a}(1+α_i z)/∏_{j=1}^{b}(1-β_j z)` — that is, `γ = 0` and both
parameter counts finite — the rectangular minor vanishes on the complementary
quadrant: `Δ_{n,k} = 0` whenever `n > b` and `k > a`.

The hypothesis is the identity `D(z)·∏(1-β_j z) = ∏(1+α_i z)` read
coefficientwise; no positivity of the parameters is used. -/
theorem det_hookMatrix_eq_zero_of_rational {α β : List R} {d : ℕ → R}
    (hprod : ∀ m : ℕ, convCoeff (rootProdCoeff (β.map fun x => -x)) d m = rootProdCoeff α m)
    {n k : ℕ} (hk : α.length < k) (hn : β.length < n) :
    (hookMatrix d n k).det = 0 := by
  set c : ℕ → R := rootProdCoeff (β.map fun x => -x) with hc
  have hlen : (β.map fun x => -x).length = β.length := List.length_map ..
  have hc0 : c 0 = 1 := rootProdCoeff_zero _
  have hcsupp : ∀ r, β.length < r → c r = 0 := fun r hr =>
    rootProdCoeff_eq_zero_of_length_lt (by rw [hlen]; exact hr)
  refine det_hookMatrix_eq_zero_of_recurrence (a := α.length) (b := β.length) hc0 ?_ hk hn
  intro m hm
  obtain ⟨M, rfl⟩ : ∃ M : ℕ, m = (M : ℤ) := ⟨m.toNat, by omega⟩
  rw [← convCoeff_eq_sum_range_of_support hcsupp M, hprod M]
  exact rootProdCoeff_eq_zero_of_length_lt (by exact_mod_cast hm)

/-! ### The smallest symbol the hypothesis holds at

`a = 0`, `b = 1`: `D(z) = 1/(1 - yz)`, coefficients `d_m = y^m`.  The product
identity `D(z)·(1 - yz) = 1` is the telescoping of the geometric series, and the
vanishing quadrant is `n ≥ 2`, `k ≥ 1` — the smallest instance of `thm:hook`'s
second sentence.  It also exhibits the hypothesis of
`det_hookMatrix_eq_zero_of_rational` as satisfiable. -/

theorem convCoeff_geometric (y : R) (m : ℕ) :
    convCoeff (rootProdCoeff [-y]) (fun t => y ^ t) m = rootProdCoeff ([] : List R) m := by
  cases m with
  | zero => simp [convCoeff, rootProdCoeff_singleton, rootProdCoeff_nil]
  | succ M =>
      rw [convCoeff, Finset.sum_range_succ, Finset.sum_range_succ, rootProdCoeff_nil,
        ite_eq_right (by omega : ¬ M + 1 = 0)]
      have hz : ∑ s ∈ Finset.range M, rootProdCoeff [-y] (M + 1 - s) * y ^ s = 0 := by
        refine Finset.sum_eq_zero fun s hs => ?_
        simp only [Finset.mem_range] at hs
        rw [rootProdCoeff_singleton, ite_eq_right (by omega : ¬ M + 1 - s = 0),
          ite_eq_right (by omega : ¬ M + 1 - s = 1), zero_mul]
      rw [hz, rootProdCoeff_singleton, rootProdCoeff_singleton,
        ite_eq_right (by omega : ¬ M + 1 - M = 0), ite_eq_left (by omega : M + 1 - M = 1),
        ite_eq_left (by omega : M + 1 - (M + 1) = 0)]
      ring

/-- `Δ_{n,k} = 0` for `n ≥ 2`, `k ≥ 1` at the geometric symbol `1/(1-yz)`.
Already at `n = 2`, `k = 1` the window is `[[y, y²], [1, y]]`. -/
theorem det_hookMatrix_geometric_eq_zero (y : R) {n k : ℕ} (hk : 1 ≤ k) (hn : 2 ≤ n) :
    (hookMatrix (fun t => y ^ t) n k).det = 0 := by
  refine det_hookMatrix_eq_zero_of_rational (α := ([] : List R)) (β := [y])
    (fun m => convCoeff_geometric y m) ?_ ?_
  · simp only [List.length_nil]; omega
  · simp only [List.length_cons, List.length_nil]; omega

/-! ### The `b = 2` witness of `rem:Karlin-hook`

`a = 0`, `b = 2`: `D(z) = 1/((1-y₁z)(1-y₂z))`, with coefficients the complete
homogeneous symmetric function `d_m = h_m(y₁,y₂)`.  The product identity
`D(z)·(1-y₁z)(1-y₂z) = 1` is the three-term recurrence
`d_{m+2} = (y₁+y₂)d_{m+1} - y₁y₂ d_m`, and `det_hookMatrix_eq_zero_of_rational`
turns it into `Δ_{n,k} = 0` for `n ≥ 3` and `k ≥ 1`.

This is the range in which the two forms of Karlin's criterion part.  On the
rectangular minor the printed left inequality reduces to `k < a+b`, which at
`a = 0`, `b = 2`, `k = 1` holds and would force `Δ_{n,1} > 0`; the corrected
condition `k ≤ a` fails, and `Δ_{n,1} = e_n(y₁,y₂) = 0` for `n ≥ 3`, while
`Δ_{2,1} = y₁y₂ > 0` shows the minor does not vanish identically.  For `b ≤ 1`
the two forms agree — `b = 0` carries the proviso allowing equality, and
`k < a+1 ↔ k ≤ a` is `Nat.lt_succ_iff` — so `det_hookMatrix_geometric_eq_zero`,
whose symbol has `b = 1`, cannot witness the discrepancy and `b ≥ 2` is needed. -/

/-- The coefficient sequence of `1/((1-y₁z)(1-y₂z))`: the complete homogeneous
symmetric function `h_m(y₁,y₂) = ∑_{i≤m} y₁^{m-i} y₂^i`. -/
def twoPoleCoeff (y₁ y₂ : R) : ℕ → R := convCoeff (fun t => y₁ ^ t) (fun t => y₂ ^ t)

@[simp] theorem twoPoleCoeff_zero (y₁ y₂ : R) : twoPoleCoeff y₁ y₂ 0 = 1 := by
  simp [twoPoleCoeff, convCoeff]

/-- `h_{m+1} = y₁ h_m + y₂^{m+1}`: peel the top term off the convolution. -/
theorem twoPoleCoeff_succ (y₁ y₂ : R) (m : ℕ) :
    twoPoleCoeff y₁ y₂ (m + 1) = y₁ * twoPoleCoeff y₁ y₂ m + y₂ ^ (m + 1) := by
  simp only [twoPoleCoeff, convCoeff]
  rw [Finset.sum_range_succ, Finset.mul_sum]
  simp only [Nat.sub_self, pow_zero, one_mul]
  congr 1
  refine Finset.sum_congr rfl fun i hi => ?_
  simp only [Finset.mem_range, Nat.lt_succ_iff] at hi
  rw [← mul_assoc, ← pow_succ', show m + 1 - i = m - i + 1 from by omega]

/-- The recurrence `(1-y₁z)(1-y₂z)` imposes on its reciprocal's coefficients. -/
theorem twoPoleCoeff_recurrence (y₁ y₂ : R) (m : ℕ) :
    twoPoleCoeff y₁ y₂ (m + 1 + 1)
      = (y₁ + y₂) * twoPoleCoeff y₁ y₂ (m + 1) - y₁ * y₂ * twoPoleCoeff y₁ y₂ m := by
  rw [twoPoleCoeff_succ y₁ y₂ (m + 1), twoPoleCoeff_succ y₁ y₂ m]
  ring

/-- The symbol is a genuine Pólya-frequency symbol: every coefficient is strictly
positive when both poles are. -/
theorem twoPoleCoeff_pos {y₁ y₂ : ℝ} (h₁ : 0 < y₁) (h₂ : 0 < y₂) (m : ℕ) :
    0 < twoPoleCoeff y₁ y₂ m := by
  induction m with
  | zero => rw [twoPoleCoeff_zero]; norm_num
  | succ M ih =>
      rw [twoPoleCoeff_succ]
      exact add_pos (mul_pos h₁ ih) (pow_pos h₂ (M + 1))

/-- `(1 + uz)(1 + vz)` coefficientwise. -/
theorem rootProdCoeff_pair (u v : R) (m : ℕ) :
    rootProdCoeff [u, v] m =
      if m = 0 then 1 else if m = 1 then u + v else if m = 2 then u * v else 0 := by
  cases m with
  | zero => simp [rootProdCoeff_cons_zero]
  | succ M =>
      rw [rootProdCoeff_cons_succ, rootProdCoeff_singleton, rootProdCoeff_singleton]
      match M with
      | 0 => simp [add_comm]
      | 1 => simp
      | (M' + 2) => simp

/-- **The product identity `D(z)·(1-y₁z)(1-y₂z) = 1`**, which is the hypothesis of
`det_hookMatrix_eq_zero_of_rational` at `α = []`, `β = [y₁, y₂]`. -/
theorem convCoeff_twoPole (y₁ y₂ : R) (m : ℕ) :
    convCoeff (rootProdCoeff [-y₁, -y₂]) (twoPoleCoeff y₁ y₂) m
      = rootProdCoeff ([] : List R) m := by
  match m with
  | 0 => simp [convCoeff, rootProdCoeff_pair, rootProdCoeff_nil]
  | 1 =>
      rw [convCoeff, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero,
        rootProdCoeff_nil, ite_eq_right (by omega : ¬ (1 : ℕ) = 0)]
      rw [rootProdCoeff_pair, rootProdCoeff_pair, twoPoleCoeff_zero, twoPoleCoeff_succ,
        twoPoleCoeff_zero]
      norm_num
      ring
  | (N + 1 + 1) =>
      rw [convCoeff, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
        rootProdCoeff_nil, ite_eq_right (by omega : ¬ N + 1 + 1 = 0)]
      have htail : ∑ i ∈ Finset.range N,
          rootProdCoeff [-y₁, -y₂] (N + 1 + 1 - i) * twoPoleCoeff y₁ y₂ i = 0 := by
        refine Finset.sum_eq_zero fun i hi => ?_
        simp only [Finset.mem_range] at hi
        rw [rootProdCoeff_pair, ite_eq_right (by omega : ¬ N + 1 + 1 - i = 0),
          ite_eq_right (by omega : ¬ N + 1 + 1 - i = 1), ite_eq_right (by omega : ¬ N + 1 + 1 - i = 2),
          zero_mul]
      rw [htail, show N + 1 + 1 - N = 2 from by omega,
        show N + 1 + 1 - (N + 1) = 1 from by omega,
        show N + 1 + 1 - (N + 1 + 1) = 0 from by omega,
        rootProdCoeff_pair, rootProdCoeff_pair, rootProdCoeff_pair,
        twoPoleCoeff_recurrence y₁ y₂ N]
      norm_num
      ring

/-- **The `b ≥ 2` witness of `rem:Karlin-hook`.**  For the symbol
`D(z) = 1/((1-y₁z)(1-y₂z))` — `γ = 0`, `a = 0`, `b = 2` — every rectangular minor
with `n ≥ 3` and `k ≥ 1` vanishes.

At `k = 1` the printed form of Karlin's criterion asks only `k < a+b`, here
`1 < 2`, and so would assert `Δ_{n,1} > 0` for every `n`; the corrected criterion
of `rem:Karlin-hook` asks `k ≤ a` or `n ≤ b`, and both fail from `n = 3` on.  The
introduction's claim that the two forms differ for every `b ≥ 2` rests on this
minor, and `det_hookMatrix_twoPole_two_one` shows it is not vacuous. -/
theorem det_hookMatrix_twoPole_eq_zero (y₁ y₂ : R) {n k : ℕ} (hk : 1 ≤ k) (hn : 3 ≤ n) :
    (hookMatrix (twoPoleCoeff y₁ y₂) n k).det = 0 := by
  refine det_hookMatrix_eq_zero_of_rational (α := ([] : List R)) (β := [y₁, y₂])
    (fun m => ?_) ?_ ?_
  · simpa using convCoeff_twoPole y₁ y₂ m
  · simp only [List.length_nil]; omega
  · simp only [List.length_cons, List.length_nil]; omega

/-- `Δ_{2,1} = y₁y₂` at the same symbol: the minor that vanishes from `n = 3` on is
strictly positive at `n = 2 = b`, so the vanishing is the criterion's `n ≤ b`
boundary and not a degenerate symbol. -/
theorem det_hookMatrix_twoPole_two_one (y₁ y₂ : R) :
    (hookMatrix (twoPoleCoeff y₁ y₂) 2 1).det = y₁ * y₂ := by
  rw [Matrix.det_fin_two,
    hookMatrix_apply_of_le _ (by norm_num : ((0 : Fin 2) : ℕ) ≤ 1 + ((0 : Fin 2) : ℕ)),
    hookMatrix_apply_of_le _ (by norm_num : ((1 : Fin 2) : ℕ) ≤ 1 + ((1 : Fin 2) : ℕ)),
    hookMatrix_apply_of_le _ (by norm_num : ((0 : Fin 2) : ℕ) ≤ 1 + ((1 : Fin 2) : ℕ)),
    hookMatrix_apply_of_le _ (by norm_num : ((1 : Fin 2) : ℕ) ≤ 1 + ((0 : Fin 2) : ℕ))]
  norm_num
  rw [twoPoleCoeff_succ y₁ y₂ 1, twoPoleCoeff_succ y₁ y₂ 0, twoPoleCoeff_zero]
  ring

/-- **`rem:Karlin-hook`: the printed criterion is false as printed.**  There is no
implication from `k < a+b` to strict positivity of `Δ_{n,k}`, even for a symbol
whose parameters are all strictly positive, whose coefficients are all strictly
positive, and with `b ≥ 1` so that the printed form is in its strict branch.

The refutation is `α = []`, `β = [1,1]` — `a = 0`, `b = 2` — at `n = 3`, `k = 1`,
where `k < a+b` reads `1 < 2` and `Δ_{3,1} = 0`.  Replacing `k < a+b` by `k ≤ a`
removes the counterexample, which is the correction `rem:Karlin-hook` makes. -/
theorem not_forall_det_hookMatrix_pos_of_lt_add :
    ¬ ∀ (α β : List ℝ) (d : ℕ → ℝ), (∀ y ∈ α, 0 < y) → (∀ y ∈ β, 0 < y) →
        (∀ m, 0 < d m) →
        (∀ m, convCoeff (rootProdCoeff (β.map fun x => -x)) d m = rootProdCoeff α m) →
        ∀ n k : ℕ, 1 ≤ n → 1 ≤ k → 1 ≤ β.length → k < α.length + β.length →
          0 < (hookMatrix d n k).det := by
  intro h
  have hpos := h [] [1, 1] (twoPoleCoeff 1 1) (by simp) (by norm_num)
    (fun m => twoPoleCoeff_pos one_pos one_pos m)
    (fun m => by simpa using convCoeff_twoPole (1 : ℝ) 1 m)
    3 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [det_hookMatrix_twoPole_eq_zero (1 : ℝ) 1 le_rfl le_rfl] at hpos
  exact lt_irrefl 0 hpos

/-! ## The Plancherel branch of the positivity half

`Δ_{n,k}` at the symbol `e^{γz}` is computed outright.  The entry
`γ^{k+j-i}/(k+j-i)!` factors as a row factor `γ^i`, a column factor
`γ^{k+j}/(k+j)!`, and `Nat.descFactorial (k+j) i`, the value at the node `k+j`
of a monic degree-`i` polynomial.  The descending factorial **vanishes exactly
where the coefficient is truncated**, `i > k+j`, so no hypothesis relating `n`
to `k` is needed; that is what lifts `Base.ExpVandermonde.expVandermonde`'s
restriction `n ≤ k+1`.
-/

/-- The matrix of descending factorials at the consecutive nodes `k, …, k+n-1`. -/
noncomputable def descMatrix (k n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => (((k + (j : ℕ)).descFactorial (i : ℕ) : ℕ) : ℝ)

/-- At `γ = 1` the window is a column rescaling of the descending-factorial
matrix, with the truncated entries matching on both sides. -/
theorem hookMatrix_expCoeff_one (n k : ℕ) :
    hookMatrix (expCoeff 1) n k
      = Matrix.of fun i j : Fin n =>
          (1 / ((k + (j : ℕ)).factorial : ℝ)) * descMatrix k n i j := by
  ext i j
  rw [descMatrix, Matrix.of_apply, Matrix.of_apply]
  have hfj : ((k + (j : ℕ)).factorial : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  by_cases h : (i : ℕ) ≤ k + (j : ℕ)
  · rw [hookMatrix_apply_of_le _ h, expCoeff, one_pow]
    have hcl : ((k + (j : ℕ) - (i : ℕ)).factorial : ℝ)
        * (((k + (j : ℕ)).descFactorial (i : ℕ) : ℕ) : ℝ)
        = ((k + (j : ℕ)).factorial : ℝ) := by
      exact_mod_cast congrArg (Nat.cast : ℕ → ℝ) (Nat.factorial_mul_descFactorial h)
    have hfi : ((k + (j : ℕ) - (i : ℕ)).factorial : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    field_simp
    linarith [hcl]
  · rw [hookMatrix_apply_of_lt _ (by omega),
      Nat.descFactorial_eq_zero_iff_lt.mpr (by omega : k + (j : ℕ) < (i : ℕ))]
    simp

/-- **`eq:hook-criterion` at `γ = 1`, in closed form.**
`Δ_{n,k} = ∏_{i<j<n}(j-i) / ∏_{j<n}(k+j)!`, the numerator being the
superfactorial `∏_{j<n} j!` by `ExpVandermonde.prod_gaps_eq_prod_factorial`. -/
theorem det_hookMatrix_expCoeff_one (n k : ℕ) :
    (hookMatrix (expCoeff 1) n k).det
      = (∏ j : Fin n, 1 / ((k + (j : ℕ)).factorial : ℝ))
        * ∏ i : Fin n, ∏ j ∈ Ioi i, (((j : ℕ) : ℝ) - ((i : ℕ) : ℝ)) := by
  rw [hookMatrix_expCoeff_one, Matrix.det_mul_row, descMatrix, det_descFactorial_matrix]

/-- The closed form is strictly positive: every gap `j - i` over `i < j` is, and
so is every reciprocal factorial. -/
theorem det_hookMatrix_expCoeff_one_pos (n k : ℕ) :
    0 < (hookMatrix (expCoeff 1) n k).det := by
  rw [det_hookMatrix_expCoeff_one]
  refine mul_pos (Finset.prod_pos fun j _ => ?_) (Finset.prod_pos fun i _ => ?_)
  · have : (0 : ℝ) < ((k + (j : ℕ)).factorial : ℝ) :=
      Nat.cast_pos.mpr (Nat.factorial_pos _)
    positivity
  · refine Finset.prod_pos fun j hj => ?_
    have hij : i < j := Finset.mem_Ioi.mp hj
    have hij' : (i : ℕ) < (j : ℕ) := hij
    have hcast : (((i : ℕ) : ℝ)) < (((j : ℕ) : ℝ)) := by exact_mod_cast hij'
    linarith

/-- Rescaling rows by `γ^i` turns the `γ`-window into `γ^{k+j}` times the
`γ = 1` window.  Both sides agree on the truncated entries, where each is `0`. -/
theorem row_scaled_hookMatrix_expCoeff (γ : ℝ) (n k : ℕ) :
    (Matrix.of fun i j : Fin n => γ ^ (i : ℕ) * hookMatrix (expCoeff γ) n k i j)
      = Matrix.of fun i j : Fin n =>
          γ ^ (k + (j : ℕ)) * hookMatrix (expCoeff 1) n k i j := by
  ext i j
  rw [Matrix.of_apply, Matrix.of_apply]
  by_cases h : (i : ℕ) ≤ k + (j : ℕ)
  · rw [hookMatrix_apply_of_le _ h, hookMatrix_apply_of_le _ h, expCoeff, expCoeff, one_pow,
      ← mul_div_assoc, mul_one_div, ← pow_add,
      show (i : ℕ) + (k + (j : ℕ) - (i : ℕ)) = k + (j : ℕ) from by omega]
  · rw [hookMatrix_apply_of_lt _ (by omega), hookMatrix_apply_of_lt _ (by omega)]
    ring

/-- The Plancherel parameter enters `Δ_{n,k}` as the single factor `γ^{nk}`.
With `det_hookMatrix_expCoeff_one` this is the closed form
`Δ_{n,k}(e^{γz}) = γ^{nk} ∏_{i<j<n}(j-i) / ∏_{j<n}(k+j)!`, valid for every `n`
and `k` with no restriction of `n` against `k`. -/
theorem det_hookMatrix_expCoeff {γ : ℝ} (hγ : 0 < γ) (n k : ℕ) :
    (hookMatrix (expCoeff γ) n k).det = γ ^ (n * k) * (hookMatrix (expCoeff 1) n k).det := by
  have hscale := congrArg Matrix.det (row_scaled_hookMatrix_expCoeff γ n k)
  rw [Matrix.det_mul_column, Matrix.det_mul_row] at hscale
  have hL : (∏ i : Fin n, γ ^ (i : ℕ)) = γ ^ (∑ i : Fin n, (i : ℕ)) :=
    Finset.prod_pow_eq_pow_sum _ _ _
  have hR : (∏ j : Fin n, γ ^ (k + (j : ℕ))) = γ ^ (∑ j : Fin n, (k + (j : ℕ))) :=
    Finset.prod_pow_eq_pow_sum _ _ _
  have hsum : (∑ j : Fin n, (k + (j : ℕ))) = n * k + ∑ i : Fin n, (i : ℕ) := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul]
  rw [hL, hR, hsum, pow_add] at hscale
  have hne : γ ^ (∑ i : Fin n, (i : ℕ)) ≠ 0 := ne_of_gt (pow_pos hγ _)
  refine mul_left_cancel₀ hne ?_
  rw [hscale]
  ring

/-- **`eq:hook-criterion`, the branch `γ > 0`.**  Every rectangular minor of the
pure Plancherel symbol is strictly positive. -/
theorem det_hookMatrix_expCoeff_pos {γ : ℝ} (hγ : 0 < γ) (n k : ℕ) :
    0 < (hookMatrix (expCoeff γ) n k).det := by
  rw [det_hookMatrix_expCoeff hγ]
  exact mul_pos (pow_pos hγ _) (det_hookMatrix_expCoeff_one_pos n k)

/-! ## Nonnegativity for a finite Pólya-frequency symbol -/

/-- **The nonnegativity half of `eq:hook-criterion` for a finite Pólya-frequency
symbol.**  Every rectangular minor of `∏_{y ∈ ys}(1 + y z)`, `y ≥ 0`, is
nonnegative.  This is `Base.minorsNonneg_symbolWindow_rootProd` read on the
diagonal selection. -/
theorem det_hookMatrix_rootProd_nonneg {ys : List ℝ} (hy : ∀ y ∈ ys, 0 ≤ y) (n k : ℕ) :
    0 ≤ (hookMatrix (rootProdCoeff ys) n k).det := by
  have h := minorsNonneg_symbolWindow_rootProd hy k n n id id
    (mem_increasingSelections.mpr strictMono_id) (mem_increasingSelections.mpr strictMono_id)
  rw [Matrix.submatrix_id_id] at h
  rwa [det_hookMatrix_eq_det_symbolWindow]

/-! ### Two rows of `eq:hook-criterion` closed outright

The criterion's boundary at `k = 0` holds for every normalized symbol, and its
whole `n = 1` row holds for every finite Pólya-frequency symbol.  The latter is
both halves: `Δ_{1,k} = e_k(α)`, which is positive for `k ≤ a` and zero for
`k > a`, matching `eq:hook-criterion` at `γ = 0`, `b = 0`, `n = 1`. -/

/-- `Δ_{n,0} = 1` for a symbol normalized by `d_0 = 1`.  The `k = 0` window is
triangular with `d_0` down the diagonal, so this needs no positivity. -/
theorem det_hookMatrix_zero {d : ℕ → R} (hd0 : d 0 = 1) (n : ℕ) :
    (hookMatrix d n 0).det = 1 := by
  have hBT : (hookMatrix d n 0).BlockTriangular id := by
    intro i j hij
    have h : (j : ℕ) < (i : ℕ) := hij
    exact hookMatrix_apply_of_lt d (by omega)
  rw [Matrix.det_of_isUpperTriangular hBT]
  refine Finset.prod_eq_one fun i _ => ?_
  rw [hookMatrix_apply_of_le d (by omega), Nat.zero_add, Nat.sub_self, hd0]

/-- `Δ_{1,k} = d_k`. -/
theorem det_hookMatrix_one (d : ℕ → R) (k : ℕ) : (hookMatrix d 1 k).det = d k := by
  rw [Matrix.det_fin_one, hookMatrix_apply_of_le d (by omega)]
  simp

theorem rootProdCoeff_nonneg (ys : List ℝ) (hy : ∀ y ∈ ys, 0 ≤ y) :
    ∀ m : ℕ, 0 ≤ rootProdCoeff ys m := by
  induction ys with
  | nil => intro m; rw [rootProdCoeff_nil]; split <;> norm_num
  | cons y ys ih =>
      have hys : ∀ z ∈ ys, (0 : ℝ) ≤ z := fun z hz => hy z (List.mem_cons_of_mem y hz)
      have hy0 : (0 : ℝ) ≤ y := hy y (List.mem_cons_self ..)
      intro m
      cases m with
      | zero => rw [rootProdCoeff_cons_zero]; norm_num
      | succ M =>
          rw [rootProdCoeff_cons_succ]
          have h1 := ih hys (M + 1)
          have h2 := ih hys M
          nlinarith

/-- Every elementary symmetric function of strictly positive roots, up to the
number of roots, is strictly positive. -/
theorem rootProdCoeff_pos (ys : List ℝ) (hy : ∀ y ∈ ys, 0 < y) :
    ∀ m : ℕ, m ≤ ys.length → 0 < rootProdCoeff ys m := by
  induction ys with
  | nil =>
      intro m hm
      have hm0 : m = 0 := Nat.le_zero.mp (by simpa using hm)
      subst hm0
      rw [rootProdCoeff_nil]
      norm_num
  | cons y ys ih =>
      have hys : ∀ z ∈ ys, (0 : ℝ) < z := fun z hz => hy z (List.mem_cons_of_mem y hz)
      have hy0 : (0 : ℝ) < y := hy y (List.mem_cons_self ..)
      intro m hm
      cases m with
      | zero => rw [rootProdCoeff_cons_zero]; norm_num
      | succ M =>
          rw [rootProdCoeff_cons_succ]
          have hM : M ≤ ys.length := by simp only [List.length_cons] at hm; omega
          have h1 : 0 ≤ rootProdCoeff ys (M + 1) :=
            rootProdCoeff_nonneg ys (fun z hz => le_of_lt (hys z hz)) (M + 1)
          have h2 : 0 < rootProdCoeff ys M := ih hys M hM
          nlinarith

/-- **`eq:hook-criterion` at `n = 1`, both halves.**  For the polynomial symbol
`D(z) = ∏_{y ∈ ys}(1 + y z)` with every `y > 0` — so `γ = 0`, `a = ys.length`,
`b = 0` — the single-row minor is positive exactly on `k ≤ a`, which is the
criterion's `γ > 0 ∨ k ≤ a ∨ n ≤ b` at `n = 1`. -/
theorem det_hookMatrix_rootProd_one_pos_iff (ys : List ℝ) (hy : ∀ y ∈ ys, 0 < y) (k : ℕ) :
    0 < (hookMatrix (rootProdCoeff ys) 1 k).det ↔ k ≤ ys.length := by
  rw [det_hookMatrix_one]
  constructor
  · intro h
    by_contra hk
    rw [rootProdCoeff_eq_zero_of_length_lt (by omega)] at h
    exact lt_irrefl 0 h
  · exact rootProdCoeff_pos ys hy k

/-! ## `cor:joint-minors`

Once `eq:hook-criterion` is granted, the corollary is a statement about the four
propositions `k ≤ a`, `n ≤ b`, `n ≤ a`, `k ≤ b` and nothing else.  It holds in
every linear order.
-/

/-- **The Boolean core of `cor:joint-minors`.**
`(k ≤ a ∨ n ≤ b) ∧ (n ≤ a ∨ k ≤ b) ↔ max n k ≤ max a b ∨ min n k ≤ min a b`.

The paper expands the conjunction into the four cases `max(n,k) ≤ a`,
`k ≤ min(a,b)`, `n ≤ min(a,b)`, `max(n,k) ≤ b`; the converse splits on which of
`a, b` and which of `n, k` is the larger. -/
theorem hook_and_iff {α : Type*} [LinearOrder α] (a b n k : α) :
    ((k ≤ a ∨ n ≤ b) ∧ (n ≤ a ∨ k ≤ b))
      ↔ (max n k ≤ max a b ∨ min n k ≤ min a b) := by
  constructor
  · rintro ⟨h1, h2⟩
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
    · exact Or.inl (le_trans (max_le h2 h1) (le_max_left a b))
    · exact Or.inr (le_trans (min_le_right n k) (le_min h1 h2))
    · exact Or.inr (le_trans (min_le_left n k) (le_min h2 h1))
    · exact Or.inl (le_trans (max_le h1 h2) (le_max_right a b))
  · rintro (h | h)
    · rcases le_total a b with hab | hab
      · rw [max_eq_right hab] at h
        exact ⟨Or.inr (le_trans (le_max_left n k) h), Or.inr (le_trans (le_max_right n k) h)⟩
      · rw [max_eq_left hab] at h
        exact ⟨Or.inl (le_trans (le_max_right n k) h), Or.inl (le_trans (le_max_left n k) h)⟩
    · rcases le_total n k with hnk | hnk
      · rw [min_eq_left hnk] at h
        exact ⟨Or.inr (le_trans h (min_le_right a b)), Or.inl (le_trans h (min_le_left a b))⟩
      · rw [min_eq_right hnk] at h
        exact ⟨Or.inl (le_trans h (min_le_left a b)), Or.inr (le_trans h (min_le_right a b))⟩

/-- **`cor:joint-minors`.**  Given `eq:hook-criterion` as a hypothesis on the
strict-positivity predicate, the pair `(Δ_{n,k}, Δ_{k,n})` is jointly positive
exactly on `γ > 0 ∨ max(n,k) ≤ max(a,b) ∨ min(n,k) ≤ min(a,b)`.

The indices are natural numbers, as in the paper: only `a` and `b` may be
infinite, so the hypothesis is `eq:hook-criterion` itself and not a strengthening
of it to `ℕ∞`. -/
theorem hook_joint_iff {γ : ℝ} {a b : ℕ∞} {Δpos : ℕ → ℕ → Prop}
    (hook : ∀ n k : ℕ, Δpos n k ↔ (0 < γ ∨ (k : ℕ∞) ≤ a ∨ (n : ℕ∞) ≤ b)) (n k : ℕ) :
    (Δpos n k ∧ Δpos k n)
      ↔ (0 < γ ∨ max (n : ℕ∞) (k : ℕ∞) ≤ max a b
          ∨ min (n : ℕ∞) (k : ℕ∞) ≤ min a b) := by
  rw [hook n k, hook k n]
  by_cases hγ : 0 < γ
  · simp [hγ]
  · simp only [hγ, false_or]
    exact hook_and_iff a b (n : ℕ∞) (k : ℕ∞)

/-! ## `cor:hierarchy-retention`

A Schoenberg--Edrei symbol is rational exactly when `γ = 0` and both parameter
counts are finite, so nonrationality is `γ > 0 ∨ a = ⊤ ∨ b = ⊤`.  The
equivalence of the corollary's first two assertions is then order logic over
`ℕ∞`: the criterion holds at every `n, k ≥ 1` exactly when one of the three
disjuncts is unconditional.
-/

/-- A Schoenberg--Edrei symbol is rational exactly when the Plancherel parameter
vanishes and both parameter counts are finite. -/
def IsRationalSymbol (γ : ℝ) (a b : ℕ∞) : Prop := γ = 0 ∧ a ≠ ⊤ ∧ b ≠ ⊤

theorem not_isRationalSymbol_iff {γ : ℝ} (hγ : 0 ≤ γ) (a b : ℕ∞) :
    ¬ IsRationalSymbol γ a b ↔ (0 < γ ∨ a = ⊤ ∨ b = ⊤) := by
  simp only [IsRationalSymbol, not_and_or, not_ne_iff]
  constructor
  · rintro (h | h | h)
    · exact Or.inl (lt_of_le_of_ne hγ (Ne.symm h))
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  · rintro (h | h | h)
    · exact Or.inl (ne_of_gt h)
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)

/-- **`cor:hierarchy-retention`, (1) ⟺ (2).**  Granting `eq:hook-criterion`, the
rectangular minor is positive at every `n, k ≥ 1` exactly when the symbol is
nonrational. -/
theorem hook_all_iff_not_rational {γ : ℝ} (hγ : 0 ≤ γ) {a b : ℕ∞}
    {Δpos : ℕ → ℕ → Prop}
    (hook : ∀ n k : ℕ, Δpos n k ↔ (0 < γ ∨ (k : ℕ∞) ≤ a ∨ (n : ℕ∞) ≤ b)) :
    (∀ n k : ℕ, 1 ≤ n → 1 ≤ k → Δpos n k) ↔ ¬ IsRationalSymbol γ a b := by
  rw [not_isRationalSymbol_iff hγ]
  constructor
  · intro hall
    by_contra hc
    rw [not_or, not_or] at hc
    obtain ⟨hγ0', ha, hb⟩ := hc
    have hγ0 : γ ≤ 0 := not_lt.mp hγ0'
    obtain ⟨A, rfl⟩ := ENat.ne_top_iff_exists.mp ha
    obtain ⟨B, rfl⟩ := ENat.ne_top_iff_exists.mp hb
    have h := (hook (B + 1) (A + 1)).mp (hall (B + 1) (A + 1) (by omega) (by omega))
    rcases h with h | h | h
    · exact absurd h (not_lt.mpr hγ0)
    · exact absurd (ENat.natCast_le_natCast.mp h) (by omega)
    · exact absurd (ENat.natCast_le_natCast.mp h) (by omega)
  · intro h n k _ _
    refine (hook n k).mpr ?_
    rcases h with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl (h ▸ le_top))
    · exact Or.inr (Or.inr (h ▸ le_top))

/-- **`cor:joint-minors`, closing sentence.**  Both minors are positive at every
`n, k ≥ 1` exactly when the symbol is nonrational.  The rational side is
witnessed at `n = k = max(a,b) + 1`, as in the paper's proof. -/
theorem hook_joint_all_iff_not_rational {γ : ℝ} (hγ : 0 ≤ γ) {a b : ℕ∞} :
    (∀ n k : ℕ, 1 ≤ n → 1 ≤ k →
        (0 < γ ∨ max (n : ℕ∞) (k : ℕ∞) ≤ max a b ∨ min (n : ℕ∞) (k : ℕ∞) ≤ min a b))
      ↔ ¬ IsRationalSymbol γ a b := by
  rw [not_isRationalSymbol_iff hγ]
  constructor
  · intro hall
    by_contra hc
    rw [not_or, not_or] at hc
    obtain ⟨hγ0', ha, hb⟩ := hc
    have hγ0 : γ ≤ 0 := not_lt.mp hγ0'
    obtain ⟨A, rfl⟩ := ENat.ne_top_iff_exists.mp ha
    obtain ⟨B, rfl⟩ := ENat.ne_top_iff_exists.mp hb
    set Rmax := max A B with hRmax
    have hmaxab : max (A : ℕ∞) (B : ℕ∞) = (Rmax : ℕ∞) := by
      rcases le_total A B with h | h
      · rw [max_eq_right (ENat.natCast_le_natCast.mpr h), hRmax, max_eq_right h]
      · rw [max_eq_left (ENat.natCast_le_natCast.mpr h), hRmax, max_eq_left h]
    have hminab : min (A : ℕ∞) (B : ℕ∞) ≤ (Rmax : ℕ∞) :=
      le_trans (min_le_max) (le_of_eq hmaxab)
    have h := hall (Rmax + 1) (Rmax + 1) (by omega) (by omega)
    rw [max_self, min_self] at h
    rcases h with h | h | h
    · exact absurd h (not_lt.mpr hγ0)
    · rw [hmaxab] at h
      exact absurd (ENat.natCast_le_natCast.mp h) (by omega)
    · exact absurd (ENat.natCast_le_natCast.mp (le_trans h hminab)) (by omega)
  · intro h n k _ _
    rcases h with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl (by rw [h, max_top_left]; exact le_top))
    · exact Or.inr (Or.inl (by rw [h, max_top_right]; exact le_top))

/-! ## What the positivity half still needs

Three sub-statements are missing, each with its exact hypotheses.  They are
recorded here rather than stubbed: a `sorry` would read as a debt payable
against Mathlib, and two of the three are gated on mathematics that has to be
built here, not imported.

**(i) Total nonnegativity of the Toeplitz matrix of `e^{γz}`.**  Missing:
`∀ γ > 0, ∀ r n, MinorsNonneg r (toeplitzLower (expCoeff γ) n)`, in the sense of
`Base.Bidiagonal.MinorsNonneg`.  This is what `det_hookMatrix_expCoeff_pos`
needs in order to extend from the pure symbol `e^{γz}` to
`e^{γz}·∏(1+α_i z)/∏(1-β_j z)`: Cauchy–Binet across
`T(e^{γz})·T(rational part)` consumes arbitrary minors of the exponential
factor, in either ordering of the product.  Two shortcuts do not work.  Writing
`1/(1-z) = ∏_{t}(1 + z^{2^t})` and reusing `minorsNonneg_rootFactor` fails
because `I + S²` is not totally nonnegative — its minor on rows `{1,2}` and
columns `{0,1}` is `-1`.  Factoring through the coefficient matrices of
`descPochhammer` fails because individual coefficients are negative, e.g.
`descPochhammer 2 = X² - X`.  The route that remains is the limit
`(1 + γz/N)^N → e^{γz}`, where each truncation is a finite Pólya-frequency
symbol covered by `minorsNonneg_rootProd` and `C(N,j)/N^j → 1/j!`; it needs
continuity of a determinant along that limit.

**(ii) The branch `n ≤ b`.**  Missing: for `β_1, …, β_b > 0`, `d` the
coefficients of `∏_{j≤b} 1/(1-β_j z)`, and `1 ≤ n ≤ b`, that
`0 < (hookMatrix d n k).det` for every `k`.  The chain is elementary and its
shape is known: `toeplitzLower_mul` factors `T(∏ 1/(1-β_j z))` into the `b`
single-pole factors, iterated Cauchy–Binet expands the minor over intermediate
selections, and the minor of one factor `1/(1-βz)` on rows `r` and columns `c`
is `β^{∑r - ∑c}` times the determinant of the 0-1 matrix `[r_i ≥ c_j]`.  The
missing lemma is the evaluation of that 0-1 determinant: it is `1` when
`#{j : c_j ≤ r_i} = i+1` for every `i`, and `0` otherwise.  The count of steps
is where the hypothesis enters — the chain from `{k, …, k+n-1}` to
`{0, …, n-1}` drops one coordinate per factor, so it terminates exactly when
`b ≥ n`.

**(iii) The branch `k ≤ a`.**  Missing *here*: for `α_1, …, α_a > 0`, `d` the
coefficients of `∏_{i≤a}(1+α_i z)`, and `1 ≤ k ≤ a`, that
`0 < (hookMatrix d n k).det` for every `n ≥ 1`.  Proved here only at `n = 1`,
by `det_hookMatrix_rootProd_one_pos_iff`.  For a symbol presented as
`superHom b a j β α` it is a theorem: `EvenRank.det_hookMatrix_pos_of_le_num`,
at every `k ≤ a` and `n ≥ k`, either parity, via the `C = ∅` amplitude of
`eq:app-Laplace`.  What is still open here is the `rootProdCoeff` presentation
and the range `n < k`.  The paper reads the minor as a Schur
function of rectangular shape through `eq:hook-schur`, which Mathlib cannot
state: it has `MvPolynomial.esymm`, `hsymm`, `psum` and `msymm`, and no Schur
polynomial and no Jacobi–Trudi.  `det_hookMatrix_rootProd_nonneg` already gives
`≥ 0` for every `n, k`; strictness is the gap, and it does not follow from the
Cauchy–Binet expansion term by term, since no single term dominates. -/

end EdreiClass
