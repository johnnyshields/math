/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
-/
import EdreiClass.SchoenbergGrowth
import EdreiClass.Base

/-!
# What total positivity gives about the symbol

`SchoenbergGrowth` localizes the zeros and bounds the growth of a symbol *presented* as a locally
uniform limit of polynomials with nonpositive real roots.  This module works from the other end:
from total positivity of the Toeplitz matrix itself, with no presentation assumed.

`IsPF d` is the Aissen--Schoenberg--Whitney hypothesis verbatim --- every minor of every
lower-triangular Toeplitz window is nonnegative --- and what follows from it here is *regularity*:
the `1×1` minors give `d ≥ 0`, one `2×2` minor gives log-concavity and another kills internal zeros,
so `d_{n+1} ≤ d_1 d_n` and `d_n ≤ d_1^n`.  The symbol is therefore analytic on the disc of radius
`1/d_1`, with the radius **explicit**, and entire as soon as the ratios drop below every positive
bound.  This is the first clause of their Theorem 1 --- "regular in a neighborhood of the origin"
--- and it is where the *entirety* half of the growth estimate comes from.

Two minors, not one, are needed for the ratio bound, and the second is not adjacent: log-concavity
in the form `d_m d_{m+2} ≤ d_{m+1}²` does **not** exclude internal zeros, `(1,0,0,1)` satisfying
every instance of it.  What excludes them is the minor on rows `{m, m+j}` and columns `{0, m}`,
whose value is `-d_{m+j}` once `d_m = 0`.

* `IsPF.nonneg`, `IsPF.log_concave`, `IsPF.eq_zero_of_pos_of_eq_zero` --- the minors.
* `IsPF.succ_le`, `IsPF.le_pow` --- the ratio bound and the geometric domination.
* `IsPF.summable_norm` --- analyticity on `‖z‖ d_1 < 1`.
* `IsPF.summable_norm_of_ratio` --- entirety from a ratio that eventually beats `1/‖z‖`.
* `convCoeff_invCoeff_of_ne_zero`, `det_toeplitzLower_pow`, `toeplitzLower_mul_invCoeff` ---
  the same three facts about the triangular window at `d_0 ≠ 0`, which is all they need; the
  normalized `d_0 = 1` forms are corollaries.

Sorry-free.
-/

open Filter Set Topology

namespace EdreiClass

variable {d : ℕ → ℝ}

/-- **A Pólya-frequency (totally positive) coefficient sequence**: every minor of every
lower-triangular Toeplitz window is nonnegative.

Quantifying over all windows is the same as asking it of the two-way infinite Toeplitz matrix: one
minor selects finitely many rows and columns, so it lives in some window. -/
def IsPF (d : ℕ → ℝ) : Prop :=
  ∀ r n : ℕ, Shields.MinorsNonneg r (Shields.toeplitzLower d n)

/-! ### Selections

Two- and one-element increasing selections, written once so that the minor computations below read
as determinants rather than as index manipulation.
-/

/-- The two-element selection `0 ↦ a`, `1 ↦ b`. -/
def sel₂ {n : ℕ} (a b : Fin n) : Fin 2 → Fin n := fun i => if i = 0 then a else b

@[simp] theorem sel₂_zero {n : ℕ} (a b : Fin n) : sel₂ a b 0 = a := by simp [sel₂]

@[simp] theorem sel₂_one {n : ℕ} (a b : Fin n) : sel₂ a b 1 = b := by simp [sel₂]

theorem strictMono_sel₂ {n : ℕ} {a b : Fin n} (hab : a < b) : StrictMono (sel₂ a b) := by
  intro i j hij
  have hi := i.isLt
  have hj := j.isLt
  have hij' : (i : ℕ) < (j : ℕ) := hij
  have hi0 : i = 0 := Fin.ext (by simp only [Fin.val_zero]; omega)
  have hj1 : j = 1 := Fin.ext (by simp only [Fin.val_one]; omega)
  rw [hi0, hj1, sel₂_zero, sel₂_one]
  exact hab

theorem strictMono_sel₁ {n : ℕ} (a : Fin n) : StrictMono (fun _ : Fin 1 => a) := fun i j hij =>
  absurd (Subsingleton.elim i j) (ne_of_lt hij)

/-! ### Regularity -/

/-- **The coefficients are nonnegative**, from the `1×1` minors. -/
theorem IsPF.nonneg (h : IsPF d) (m : ℕ) : 0 ≤ d m := by
  have hf : (fun _ : Fin 1 => (⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1)))
      ∈ Shields.increasingSelections 1 (m + 1) :=
    Shields.mem_increasingSelections.mpr (strictMono_sel₁ _)
  have hg : (fun _ : Fin 1 => (⟨0, Nat.succ_pos m⟩ : Fin (m + 1)))
      ∈ Shields.increasingSelections 1 (m + 1) :=
    Shields.mem_increasingSelections.mpr (strictMono_sel₁ _)
  have hdet := h 1 (m + 1) _ _ hf hg
  rwa [Matrix.det_fin_one, Matrix.submatrix_apply, Shields.toeplitzLower_apply,
    ite_eq_left (Nat.zero_le m), Nat.sub_zero] at hdet

/-- The value of a `2×2` Toeplitz minor, in terms of the four index differences. -/
theorem det_sel₂_toeplitzLower {n : ℕ} (d : ℕ → ℝ) (a b c e : Fin n) :
    ((Shields.toeplitzLower d n).submatrix (sel₂ a b) (sel₂ c e)).det
      = (if (c : ℕ) ≤ a then d ((a : ℕ) - c) else 0) * (if (e : ℕ) ≤ b then d ((b : ℕ) - e) else 0)
        - (if (e : ℕ) ≤ a then d ((a : ℕ) - e) else 0)
          * (if (c : ℕ) ≤ b then d ((b : ℕ) - c) else 0) := by
  rw [Matrix.det_fin_two]
  simp [Shields.toeplitzLower_apply]

/-- **Log-concavity**, from the `2×2` minor on rows `{m+1, m+2}` and columns `{0,1}`. -/
theorem IsPF.log_concave (h : IsPF d) (m : ℕ) : d m * d (m + 2) ≤ d (m + 1) ^ 2 := by
  have hab : (⟨m + 1, by omega⟩ : Fin (m + 3)) < ⟨m + 2, by omega⟩ := by
    rw [Fin.mk_lt_mk]; omega
  have hce : (⟨0, by omega⟩ : Fin (m + 3)) < ⟨1, by omega⟩ := by
    rw [Fin.mk_lt_mk]; omega
  have hdet := h 2 (m + 3) _ _
    (Shields.mem_increasingSelections.mpr (strictMono_sel₂ hab))
    (Shields.mem_increasingSelections.mpr (strictMono_sel₂ hce))
  rw [det_sel₂_toeplitzLower] at hdet
  simp only [ite_eq_left (Nat.zero_le _)] at hdet
  rw [ite_eq_left (by omega : (1 : ℕ) ≤ m + 1), ite_eq_left (by omega : (1 : ℕ) ≤ m + 2)] at hdet
  norm_num at hdet
  nlinarith [hdet]

/-- **No internal zeros.**  Past a vanishing coefficient the sequence is identically zero.

The minor is on rows `{m, m+j}` and columns `{0, m}`: its `(1,1)` entry is `d_m = 0` and its `(1,2)`
entry is `d_0 = 1`, so its value is `-d_{m+j}`. -/
theorem IsPF.eq_zero_of_pos_of_eq_zero (h : IsPF d) (hd0 : d 0 = 1) {m : ℕ} (hm : d m = 0)
    (j : ℕ) : d (m + j) = 0 := by
  -- `m = 0` is excluded by `d 0 = 1`
  have hm1 : 1 ≤ m := by
    rcases Nat.eq_zero_or_pos m with rfl | hpos
    · rw [hd0] at hm; norm_num at hm
    · exact hpos
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simpa using hm
  have hab : (⟨m, by omega⟩ : Fin (m + j + 1)) < ⟨m + j, by omega⟩ := by
    rw [Fin.mk_lt_mk]; omega
  have hce : (⟨0, by omega⟩ : Fin (m + j + 1)) < ⟨m, by omega⟩ := by
    rw [Fin.mk_lt_mk]; omega
  have hdet := h 2 (m + j + 1) _ _
    (Shields.mem_increasingSelections.mpr (strictMono_sel₂ hab))
    (Shields.mem_increasingSelections.mpr (strictMono_sel₂ hce))
  rw [det_sel₂_toeplitzLower] at hdet
  simp only [ite_eq_left (Nat.zero_le _)] at hdet
  rw [ite_eq_left (le_refl m), ite_eq_left (by omega : m ≤ m + j)] at hdet
  simp only [Nat.sub_zero, Nat.sub_self, hd0, hm] at hdet
  have hle : d (m + j) ≤ 0 := by nlinarith [hdet]
  exact le_antisymm hle (h.nonneg _)

/-- **The ratios do not increase**, in the cross-multiplied form: `d_{n+1} ≤ d_1 d_n`. -/
theorem IsPF.succ_le (h : IsPF d) (hd0 : d 0 = 1) (n : ℕ) : d (n + 1) ≤ d 1 * d n := by
  induction n with
  | zero => rw [hd0]; simp
  | succ m ih =>
      rcases eq_or_lt_of_le (h.nonneg m) with hm | hm
      · have hm0 : d m = 0 := hm.symm
        have h1 : d (m + 1) = 0 := h.eq_zero_of_pos_of_eq_zero hd0 hm0 1
        have h2 : d (m + 2) = 0 := h.eq_zero_of_pos_of_eq_zero hd0 hm0 2
        rw [show m + 1 + 1 = m + 2 from rfl, h1, h2]
        simp
      · have hlc := h.log_concave m
        have hstep : d (m + 1) * d (m + 1) ≤ d (m + 1) * (d 1 * d m) :=
          mul_le_mul_of_nonneg_left ih (h.nonneg (m + 1))
        have hgoal : d m * d (m + 2) ≤ d m * (d 1 * d (m + 1)) := by nlinarith [hlc, hstep]
        have := le_of_mul_le_mul_left
          (by linarith [hgoal] : d m * d (m + 2) ≤ d m * (d 1 * d (m + 1))) hm
        simpa [show m + 1 + 1 = m + 2 from rfl] using this

/-- **The coefficients are dominated by a geometric sequence**: `d_n ≤ d_1^n`. -/
theorem IsPF.le_pow (h : IsPF d) (hd0 : d 0 = 1) (n : ℕ) : d n ≤ d 1 ^ n := by
  induction n with
  | zero => rw [hd0]; simp
  | succ m ih =>
      refine (h.succ_le hd0 m).trans ?_
      rw [pow_succ, mul_comm (d 1 ^ m) (d 1)]
      exact mul_le_mul_of_nonneg_left ih (h.nonneg 1)

/-- **The symbol is analytic on the disc of radius `1/d_1`**, the radius explicit: the series
converges absolutely wherever `‖z‖ d_1 < 1`. -/
theorem IsPF.summable_norm (h : IsPF d) (hd0 : d 0 = 1) {z : ℂ} (hz : ‖z‖ * d 1 < 1) :
    Summable fun n => ‖(d n : ℂ) * z ^ n‖ := by
  have hd1 : 0 ≤ d 1 := h.nonneg 1
  refine Summable.of_nonneg_of_le (fun n => norm_nonneg _) (fun n => ?_)
    (summable_geometric_of_lt_one (mul_nonneg (norm_nonneg z) hd1) hz)
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (h.nonneg n), mul_pow,
    mul_comm (‖z‖ ^ n) (d 1 ^ n)]
  exact mul_le_mul_of_nonneg_right (h.le_pow hd0 n) (pow_nonneg (norm_nonneg z) n)

/-- **The symbol is entire when the ratios beat every bound.**  Past the index where the ratio drops
below `q`, the tail is geometric with ratio `q`, so a `q` below `1/‖z‖` gives convergence at `z`. -/
theorem IsPF.summable_norm_of_ratio (h : IsPF d) {z : ℂ} {N : ℕ} {q : ℝ}
    (hq : 0 ≤ q) (hqz : ‖z‖ * q < 1) (hratio : ∀ n, N ≤ n → d (n + 1) ≤ q * d n) :
    Summable fun n => ‖(d n : ℂ) * z ^ n‖ := by
  have htail : ∀ k, d (N + k) ≤ d N * q ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ j ih =>
        calc d (N + (j + 1)) = d (N + j + 1) := by rw [Nat.add_succ]
          _ ≤ q * d (N + j) := hratio (N + j) (Nat.le_add_right N j)
          _ ≤ q * (d N * q ^ j) := mul_le_mul_of_nonneg_left ih hq
          _ = d N * q ^ (j + 1) := by ring
  rw [← summable_nat_add_iff N]
  refine Summable.of_nonneg_of_le (fun k => norm_nonneg _) (fun k => ?_)
    ((summable_geometric_of_lt_one (by positivity) hqz).mul_left (d N * ‖z‖ ^ N))
  have hd : d (k + N) ≤ d N * q ^ k := by
    have := htail k
    rwa [show N + k = k + N from Nat.add_comm N k] at this
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (h.nonneg _),
    pow_add]
  calc d (k + N) * (‖z‖ ^ k * ‖z‖ ^ N) ≤ (d N * q ^ k) * (‖z‖ ^ k * ‖z‖ ^ N) :=
        mul_le_mul_of_nonneg_right hd (by positivity)
    _ = d N * ‖z‖ ^ N * (‖z‖ * q) ^ k := by rw [mul_pow]; ring


/-! ### The reciprocal: Aissen--Schoenberg--Whitney's Lemma 1

Their Lemma 2 is `Shields.minorsNonneg_sigmaConj_inv`: for a nonsingular totally nonnegative `A`,
the checkerboard conjugate `Σ A⁻¹ Σ` is totally nonnegative.  A triangular Toeplitz matrix with `d 0
= 1` has determinant `1` and a Toeplitz inverse, and the checkerboard conjugate of a Toeplitz matrix
is again Toeplitz --- with the signs `(-1)^m` on the coefficients, because `i + j` and `i - j` have
the same parity.  Lemma 1 falls out.
-/

/-- The coefficients of the reciprocal series `1/D`. -/
noncomputable def invCoeff (d : ℕ → ℝ) (n : ℕ) : ℝ :=
  PowerSeries.coeff n (PowerSeries.mk d)⁻¹

/-- `invCoeff` is the convolution inverse: `d ⋆ invCoeff d = δ₀`.  A nonzero constant term is all
this needs; the normalization `d 0 = 1` enters only downstream, where a determinant is wanted equal
to `1` rather than to `d_0^n`. -/
theorem convCoeff_invCoeff_of_ne_zero (hd0 : d 0 ≠ 0) (n : ℕ) :
    Shields.convCoeff d (invCoeff d) n = if n = 0 then 1 else 0 := by
  have hconst : PowerSeries.constantCoeff (PowerSeries.mk d) ≠ 0 := by
    rw [PowerSeries.constantCoeff_mk]
    exact hd0
  have h := congrArg (PowerSeries.coeff n)
    (PowerSeries.mul_inv_cancel (PowerSeries.mk d) hconst)
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    PowerSeries.coeff_one] at h
  simp only [PowerSeries.coeff_mk] at h
  -- reflect the summation index
  have hrefl := Finset.sum_range_reflect (fun k => d k * invCoeff d (n - k)) (n + 1)
  rw [Shields.convCoeff]
  refine Eq.trans ?_ h
  refine Eq.trans ?_ hrefl
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [Finset.mem_range] at hm
  congr 2
  omega

theorem convCoeff_invCoeff (hd0 : d 0 = 1) (n : ℕ) :
    Shields.convCoeff d (invCoeff d) n = if n = 0 then 1 else 0 :=
  convCoeff_invCoeff_of_ne_zero (by rw [hd0]; norm_num) n

/-- A triangular Toeplitz window is triangular, so its determinant is `d_0^n`. -/
theorem det_toeplitzLower_pow (d : ℕ → ℝ) (n : ℕ) :
    (Shields.toeplitzLower d n).det = d 0 ^ n := by
  rw [Matrix.det_of_isLowerTriangular]
  · have hdiag : ∀ i : Fin n, Shields.toeplitzLower d n i i = d 0 := fun i => by
      rw [Shields.toeplitzLower_apply, ite_eq_left (le_refl (i : ℕ)), Nat.sub_self]
    rw [Finset.prod_congr rfl fun i _ => hdiag i, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
  · intro i j hij
    rw [Shields.toeplitzLower_apply, ite_eq_right]
    exact not_le.mpr (by exact_mod_cast hij)

/-- A triangular Toeplitz window with `d 0 = 1` is unimodular. -/
theorem det_toeplitzLower (hd0 : d 0 = 1) (n : ℕ) : (Shields.toeplitzLower d n).det = 1 := by
  rw [det_toeplitzLower_pow, hd0, one_pow]

/-- The Toeplitz window of the reciprocal coefficients is a right inverse of the window, for any
nonzero constant term. -/
theorem toeplitzLower_mul_invCoeff (hd0 : d 0 ≠ 0) (n : ℕ) :
    Shields.toeplitzLower d n * Shields.toeplitzLower (invCoeff d) n = 1 := by
  rw [Shields.toeplitzLower_mul]
  refine Eq.trans ?_ (Shields.toeplitzLower_one n)
  congr 1
  funext m
  exact convCoeff_invCoeff_of_ne_zero hd0 m

/-- The inverse of a triangular Toeplitz window is the Toeplitz window of the reciprocal
coefficients. -/
theorem inv_toeplitzLower (hd0 : d 0 = 1) (n : ℕ) :
    (Shields.toeplitzLower d n)⁻¹ = Shields.toeplitzLower (invCoeff d) n :=
  Matrix.inv_eq_right_inv (toeplitzLower_mul_invCoeff (by rw [hd0]; norm_num) n)

/-- **The checkerboard conjugate of a Toeplitz matrix is Toeplitz**, with the coefficients signed:
`i + j` and `i - j` differ by `2j`. -/
theorem sigmaConj_toeplitzLower (e : ℕ → ℝ) (n : ℕ) :
    Shields.sigmaConj (Shields.toeplitzLower e n)
      = Shields.toeplitzLower (fun m => (-1) ^ m * e m) n := by
  ext i j
  rw [Shields.sigmaConj_apply, Shields.toeplitzLower_apply, Shields.toeplitzLower_apply]
  by_cases hji : (j : ℕ) ≤ (i : ℕ)
  · rw [ite_eq_left hji, ite_eq_left hji]
    have hpar : ((i : ℕ) + (j : ℕ)) = ((i : ℕ) - (j : ℕ)) + 2 * (j : ℕ) := by omega
    rw [hpar, pow_add, pow_mul]
    norm_num
  · rw [ite_eq_right hji, ite_eq_right hji, mul_zero]

/-- **Aissen--Schoenberg--Whitney's Lemma 1.**  If `d` is a Pólya-frequency sequence with `d 0 = 1`,
then so is the coefficient sequence of `1/D(-z)`, namely `(-1)^n` times the coefficients of
`1/D`. -/
theorem IsPF.reciprocal (h : IsPF d) (hd0 : d 0 = 1) :
    IsPF (fun m => (-1) ^ m * invCoeff d m) := by
  intro r n
  have hdet : 0 < (Shields.toeplitzLower d n).det := by
    rw [det_toeplitzLower hd0]; norm_num
  have hmn := Shields.minorsNonneg_sigmaConj_inv (fun r => h r n) hdet r
  rwa [inv_toeplitzLower hd0, sigmaConj_toeplitzLower] at hmn

/-- **The reciprocal's coefficients are nonnegative**: every minor `det[d_{1+j-i}]` of the Toeplitz
matrix is a complete homogeneous symmetric function of the reciprocal roots, and this is the
statement that all of them are `≥ 0`. -/
theorem IsPF.invCoeff_sign (h : IsPF d) (hd0 : d 0 = 1) (m : ℕ) :
    0 ≤ (-1) ^ m * invCoeff d m :=
  (h.reciprocal hd0).nonneg m

/-- The reciprocal series is the reciprocal *of the reflected symbol*: with
`c_n = (-1)^n (1/D)_n`, one has `D(-z) · C(z) = 1`. -/
theorem convCoeff_neg_invCoeff (hd0 : d 0 = 1) (n : ℕ) :
    Shields.convCoeff (fun m => (-1) ^ m * d m) (fun m => (-1) ^ m * invCoeff d m) n
      = if n = 0 then 1 else 0 := by
  have hsum : Shields.convCoeff (fun m => (-1) ^ m * d m) (fun m => (-1) ^ m * invCoeff d m) n
      = (-1) ^ n * Shields.convCoeff d (invCoeff d) n := by
    rw [Shields.convCoeff, Shields.convCoeff, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [Finset.mem_range] at hm
    have hpar : ((n - m) + m : ℕ) = n := by omega
    calc (-1 : ℝ) ^ (n - m) * d (n - m) * ((-1) ^ m * invCoeff d m)
        = (-1) ^ ((n - m) + m) * (d (n - m) * invCoeff d m) := by rw [pow_add]; ring
      _ = (-1) ^ n * (d (n - m) * invCoeff d m) := by rw [hpar]
  rw [hsum, convCoeff_invCoeff hd0 n]
  by_cases hn : n = 0
  · rw [hn]; norm_num
  · rw [ite_eq_right hn, mul_zero]


/-! ### Reversal

A finite Pólya-frequency sequence read backwards, normalized at its top coefficient, is again one.
This is the complementation identity `s_{(k^{N-1})}(α) = (∏α)^k h_k(1/α)` made elementary: the
Toeplitz window of the reversed sequence is, up to the scalar `(d N)⁻¹` and a transpose, a *shifted*
window of the original, so its minors are minors of the original and nothing has to be identified.
-/

/-- The reversal of a sequence supported in `[0, N]`, normalized at its top coefficient. -/
noncomputable def revSeq (d : ℕ → ℝ) (N : ℕ) (k : ℕ) : ℝ :=
  if k ≤ N then d (N - k) / d N else 0

@[simp] theorem revSeq_zero {d : ℕ → ℝ} {N : ℕ} (hN : d N ≠ 0) : revSeq d N 0 = 1 := by
  rw [revSeq, ite_eq_left (Nat.zero_le N), Nat.sub_zero, div_self hN]

theorem revSeq_of_le {d : ℕ → ℝ} {N k : ℕ} (hk : k ≤ N) :
    revSeq d N k = d (N - k) / d N := by
  rw [revSeq, ite_eq_left hk]

/-- The entry identity behind the reversal: the `(i,j)` entry of the reversed window is `(d N)⁻¹`
times the `(j + N, i)` entry of the original, at every pair of indices --- including the two ranges
where both sides vanish, above the diagonal and past the support. -/
theorem toeplitzLower_revSeq_apply {d : ℕ → ℝ} {N : ℕ} (hvan : ∀ n, N < n → d n = 0)
    {n : ℕ} (i j : Fin n) {m : ℕ} (i' j' : Fin m) (hi : (i' : ℕ) = (j : ℕ) + N)
    (hj : (j' : ℕ) = (i : ℕ)) :
    Shields.toeplitzLower (revSeq d N) n i j
      = (d N)⁻¹ * Shields.toeplitzLower d m i' j' := by
  rw [Shields.toeplitzLower_apply, Shields.toeplitzLower_apply, hi, hj]
  by_cases hji : (j : ℕ) ≤ (i : ℕ)
  · rw [ite_eq_left hji]
    by_cases hsupp : (i : ℕ) - (j : ℕ) ≤ N
    · rw [revSeq_of_le hsupp, ite_eq_left (by omega), div_eq_inv_mul]
      congr 2
      omega
    · rw [revSeq, ite_eq_right hsupp, ite_eq_right (by omega), mul_zero]
  · rw [ite_eq_right hji, ite_eq_left (by omega), hvan ((j : ℕ) + N - (i : ℕ)) (by omega), mul_zero]

/-- **Reversal preserves total positivity.** -/
theorem IsPF.reverse {d : ℕ → ℝ} (h : IsPF d) {N : ℕ} (hN : 0 < d N)
    (hvan : ∀ n, N < n → d n = 0) : IsPF (revSeq d N) := by
  intro r n f g hf hg
  rw [Shields.mem_increasingSelections] at hf hg
  -- the two shifted selections
  have hGlt : ∀ j : Fin r, (g j : ℕ) + N < n + N := fun j => by omega
  have hFlt : ∀ i : Fin r, (f i : ℕ) < n + N := fun i => by omega
  set G : Fin r → Fin (n + N) := fun j => ⟨(g j : ℕ) + N, hGlt j⟩ with hGdef
  set F : Fin r → Fin (n + N) := fun i => ⟨(f i : ℕ), hFlt i⟩ with hFdef
  have hGmono : StrictMono G := by
    intro a b hab
    rw [hGdef, Fin.mk_lt_mk]
    have := hg hab
    omega
  have hFmono : StrictMono F := by
    intro a b hab
    rw [hFdef, Fin.mk_lt_mk]
    have := hf hab
    omega
  have hmat : ((Shields.toeplitzLower (revSeq d N) n).submatrix f g)
      = (d N)⁻¹ • (Matrix.transpose ((Shields.toeplitzLower d (n + N)).submatrix G F)) := by
    ext a b
    rw [Matrix.submatrix_apply, Matrix.smul_apply, Matrix.transpose_apply,
      Matrix.submatrix_apply, smul_eq_mul]
    exact toeplitzLower_revSeq_apply hvan (f a) (g b) (G b) (F a) rfl rfl
  rw [hmat, Matrix.det_smul, Matrix.det_transpose]
  refine mul_nonneg (by positivity) ?_
  exact h r (n + N) G F (Shields.mem_increasingSelections.mpr hGmono)
    (Shields.mem_increasingSelections.mpr hFmono)

/-! ### Non-vacuity

A finite product of root factors is a Pólya-frequency sequence, which is the direction
Aissen--Schoenberg--Whitney's Eq. (7) asserts and `Shields.minorsNonneg_rootProd` proves.
-/

/-- **A finite Pólya-frequency symbol satisfies `IsPF`.** -/
theorem isPF_rootProdCoeff {ys : List ℝ} (hy : ∀ y ∈ ys, 0 ≤ y) :
    IsPF (Shields.rootProdCoeff ys) := fun r n => minorsNonneg_rootProd ys hy r n

/-! ### Axiom footprint -/

/-- info: 'EdreiClass.IsPF.log_concave' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms IsPF.log_concave

/-- info: 'EdreiClass.IsPF.eq_zero_of_pos_of_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms IsPF.eq_zero_of_pos_of_eq_zero

/-- info: 'EdreiClass.IsPF.le_pow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms IsPF.le_pow

/-- info: 'EdreiClass.IsPF.summable_norm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms IsPF.summable_norm

/-- info: 'EdreiClass.IsPF.reciprocal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms IsPF.reciprocal

/-- info: 'EdreiClass.isPF_rootProdCoeff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms isPF_rootProdCoeff

/-- info: 'EdreiClass.IsPF.reverse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms IsPF.reverse

end EdreiClass
