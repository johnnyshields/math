/-
[COPIED] from edrei-spectral-classification/lean/EdreiClass/Terminal.lean

# The terminal rank and the balanced collapse

Formalizes `shields-2026-zero-reconstruction-edrei.tex`, §2.3
(`subsec:setup-quoted`, `eq:terminal-resultant`, `eq:balanced-collapse`), §5.6
(`prop:terminal-Xi`) and §5.7 (`prop:no-Markov`).

The paper quotes `eq:balanced-collapse` from the companion classification; it is proved
here instead, from the parameter multisets of `eq:SE-symbol`.

At the terminal rank `R = max(a,b)` the staircase determinant `eq:candD` is an `R × R`
window of the coefficient sequence of `F_p = C/H_p`, and that sequence obeys the
order-`R` linear recurrence carried by the coefficients of `H_p` exactly beyond the
degree of `C`.  The route is elementary: a Casoratian of a linear recurrence scales by a
fixed ring element at each step.  `DualJacobiTrudi` supplies the passage between the two
forms of `eq:candD`, so nothing here reproves it.

* `toeplitzMinor_succ`: over any commutative ring, if `∑_{u=0}^{r} h_u B_{m-u} = 0` for
  every `m > N` with `h_0 = 1`, then the windows `W_n = det[B_{n-i+j}]_{i,j=1}^{r}`
  satisfy `W_{n+1} = (-1)^r h_r W_n` for `n ≥ N`.  One row replacement and one row cycle;
  the sign is that of an `r`-cycle.  `toeplitzMinor_add_nat` iterates it.
* `terminal_factorization`, `terminal_staircaseMinor_of_spec`: the rational instance, with
  `H_p = (1-p)C + pA`, `h_r = ℓ(p) = (1-p)C_R + pA_R` and any anchor `b ≥ deg C`.  The
  initial value `𝒟_{b,R}(p) = K_{A,C} p^b` is a hypothesis here and is discharged in
  `TerminalAnchor`, whose `*_of_spec` forms restate every result below without it.
* `ell_case_numer`, `ell_case_denom`, `ell_case_balanced` and the matching
  `terminal_staircaseMinor_*`: the three branches of the terminal rank `R = max(a,b)`.
* `balanced_odd_collapse`, `pStar_mem_Ioo`: `eq:balanced-collapse` and
  `p_* = B_*/(A_*+B_*) ∈ (0,1)` for odd `R`.  `balanced_even_pos`,
  `balanced_even_root_gt_one` and `balanced_even_root_neg` are the even-`R` clause of
  `cor:atomic-compactification`.
* `prodAlpha`, `prodBeta`, `collapsePoint`, `terminalResultant`: `A_*`, `B_*`, `p_*` and
  `K_{A,C}` of `eq:terminal-resultant`, with `terminalResultant_eq_eval` identifying the
  double product `∏_{i,j}(α_i+β_j)` with the paper's `∏_j β_j^R A(-β_j^{-1})`.
  `balanced_collapse_candCoeffZ` is `eq:balanced-collapse` on the `n × n` form of
  `eq:candD`, which is the form the recognition statements are phrased in.
* `cayleyParams`, `shiftedPoleParams`: the two witnesses of `prop:no-Markov`,
  `D₁(z) = ((1+z)/(1-z))^k` and `D₂(z) = (1+z)^k/((1-2z)(1-z)^{k-1})`, with
  `K_{A,C} = 2^{k²}` and `3^k 2^{k(k-1)}` and terminal points `1/2` and `2/3`.
  `cayley_three_collapse` and `shiftedPole_three_collapse` are the collapse at `k = 3`.
* `theta0`, `theta1`: the endpoint weights of `cor:atomic-compactification`, in the
  piecewise form `eq:atomic-measure` states them.  `tendsto_theta_zero` and
  `tendsto_theta_one` identify them as the limits of `δ_0(n,k)/(n-k)` and
  `δ_1(n,k)/(n-k)`; `omega_pos` is `ω_k > 0`, which is where the corollary's hypothesis
  `k < R` is load-bearing, and `omega_eq_one_of_balanced` is the `a = b` case
  `prop:no-Markov` uses.  `tendsto_delta0_density` and `tendsto_delta1_density`
  restate the two limits on `Packing.delta0`/`Packing.delta1`, the closed forms
  `eq:delta0`/`eq:delta1` themselves, and `tendsto_normPoly_rootMultiplicity_density`
  restates the `θ_0` limit on the multiplicity of `p = 0` as a zero of `P_{n,k}`,
  which `EndpointMultiplicity` proves that closed form computes.  One clause of the
  corollary is **not** proved here and is named as such at each statement: the
  absolute continuity of the residual, which the paper attributes to Delvaux–Duits.

Sorry-free.
-/
import EdreiRecon.DualJacobiTrudi
import EdreiRecon.EndpointMultiplicity
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Algebra.BigOperators.Field

open scoped BigOperators
open PowerSeries

namespace EdreiRecon

/-! ## The Casorati window of a linear recurrence

Nothing here knows about pencils.  A sequence indexed by `ℤ` — so the convention
`d_m = 0` for `m < 0` of `eq:SE-symbol` is carried by the sequence rather than by the
determinant — obeying one linear recurrence past a threshold has windows that scale by a
single ring element.  The window is `Core`'s `toeplitzMinor`: the `det[B_{n-i+j}]` of
`eq:candD` and the `det[d_{k+j-i}]` of `eq:app-Rrk` are the same determinant read at
different arguments. -/

section Casoratian

variable {S : Type*} [CommRing S]

/-- The length-`r` window `(B_s, B_{s+1}, …, B_{s+r-1})` starting at `s`, i.e. one row of
`toeplitzMinor`. -/
def casoRow (B : ℤ → S) (r : ℕ) (s : ℤ) : Fin r → S := fun j => B (s + (j : ℕ))

theorem toeplitzMinor_eq_det_casoRow (B : ℤ → S) (r : ℕ) (n : ℤ) :
    toeplitzMinor B r n = (Matrix.of fun i : Fin r => casoRow B r (n - (i : ℕ))).det := by
  unfold toeplitzMinor
  congr 1
  ext i j
  simp only [Matrix.of_apply, casoRow]
  congr 1
  ring

/-- The recurrence read on whole windows: each component is the scalar recurrence one
index further along. -/
theorem casoRow_recurrence {B : ℤ → S} {h : ℕ → S} {r : ℕ} {N : ℤ}
    (hrec : ∀ m : ℤ, N < m → ∑ u ∈ Finset.range (r + 1), h u * B (m - u) = 0)
    {m : ℤ} (hm : N < m) :
    ∑ u ∈ Finset.range (r + 1), h u • casoRow B r (m - u) = 0 := by
  funext j
  rw [Finset.sum_apply, Pi.zero_apply]
  have hj : (0 : ℤ) ≤ ((j : ℕ) : ℤ) := Int.natCast_nonneg _
  have key := hrec (m + ((j : ℕ) : ℤ)) (by omega)
  rw [← key]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Pi.smul_apply, smul_eq_mul, casoRow,
    show m - (u : ℤ) + ((j : ℕ) : ℤ) = m + ((j : ℕ) : ℤ) - (u : ℤ) by ring]

/-- Multilinearity of `det` in one row over an arbitrary index set: replacing a row by a
finite linear combination of arbitrary vectors expands the determinant. -/
private theorem det_updateRow_finsetSum {r : ℕ} (M : Matrix (Fin r) (Fin r) S) (j : Fin r)
    {ι : Type*} (s : Finset ι) (c : ι → S) (v : ι → (Fin r → S)) :
    (M.updateRow j (∑ u ∈ s, c u • v u)).det = ∑ u ∈ s, c u * (M.updateRow j (v u)).det := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      rw [Finset.sum_empty, Finset.sum_empty]
      exact Matrix.det_eq_zero_of_row_eq_zero j (by simp)
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Matrix.det_updateRow_add, Matrix.det_updateRow_smul, ih,
        Finset.sum_insert ha]

/-- **The Casorati scaling law.**  For a sequence obeying `∑_{u=0}^{r} h_u B_{m-u} = 0` at
every `m > N`, with `h_0 = 1`, the windows `W_n = det[B_{n-i+j}]_{i,j=1}^{r}` satisfy
`W_{n+1} = (-1)^r h_r W_n` for every `n ≥ N`.

Replacing the new top row by the combination the recurrence supplies leaves every term but
one with a repeated row; the survivor is the previous window with its bottom row cycled to
the top, whence the sign of an `r`-cycle. -/
theorem toeplitzMinor_succ {B : ℤ → S} {h : ℕ → S} {r : ℕ} (hr : 0 < r) {N : ℤ}
    (h0 : h 0 = 1)
    (hrec : ∀ m : ℤ, N < m → ∑ u ∈ Finset.range (r + 1), h u * B (m - u) = 0)
    {n : ℤ} (hn : N ≤ n) :
    toeplitzMinor B r (n + 1) = (-1) ^ r * h r * toeplitzMinor B r n := by
  classical
  obtain ⟨m, rfl⟩ : ∃ m, r = m + 1 := ⟨r - 1, by omega⟩
  obtain ⟨M, hM⟩ : ∃ M : Matrix (Fin (m + 1)) (Fin (m + 1)) S,
      M = Matrix.of fun i : Fin (m + 1) => casoRow B (m + 1) (n + 1 - ((i : ℕ) : ℤ)) := ⟨_, rfl⟩
  have hMapp : ∀ i : Fin (m + 1), M i = casoRow B (m + 1) (n + 1 - ((i : ℕ) : ℤ)) := by
    intro i; rw [hM]; rfl
  have hMdet : toeplitzMinor B (m + 1) (n + 1) = M.det := by
    rw [toeplitzMinor_eq_det_casoRow, hM]
  have hM0 : M 0 = casoRow B (m + 1) (n + 1) := by
    rw [hMapp]; norm_num
  -- The recurrence writes the new top row through the rows of the previous window.
  have hcomb : casoRow B (m + 1) (n + 1)
      = ∑ i ∈ Finset.range (m + 1), (-(h (i + 1))) • casoRow B (m + 1) (n - (i : ℤ)) := by
    have key := casoRow_recurrence (B := B) (h := h) (r := m + 1) (N := N) hrec
      (m := n + 1) (by omega)
    rw [Finset.sum_range_succ'] at key
    have e0 : h 0 • casoRow B (m + 1) (n + 1 - ((0 : ℕ) : ℤ)) = casoRow B (m + 1) (n + 1) := by
      rw [h0, one_smul, Nat.cast_zero, sub_zero]
    have e1 : ∀ i ∈ Finset.range (m + 1),
        h (i + 1) • casoRow B (m + 1) (n + 1 - ((i + 1 : ℕ) : ℤ))
          = h (i + 1) • casoRow B (m + 1) (n - (i : ℤ)) := by
      intro i _
      rw [show ((i + 1 : ℕ) : ℤ) = (i : ℤ) + 1 by push_cast; ring,
        show n + 1 - ((i : ℤ) + 1) = n - (i : ℤ) by ring]
    rw [Finset.sum_congr rfl e1, e0] at key
    have hcancel :
        (∑ i ∈ Finset.range (m + 1), (-(h (i + 1))) • casoRow B (m + 1) (n - (i : ℤ)))
          + (∑ i ∈ Finset.range (m + 1), h (i + 1) • casoRow B (m + 1) (n - (i : ℤ))) = 0 := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_eq_zero fun i _ => by rw [neg_smul, neg_add_cancel]
    have hchain := hcancel.trans key.symm
    rw [add_comm (∑ i ∈ Finset.range (m + 1),
      (-(h (i + 1))) • casoRow B (m + 1) (n - (i : ℤ)))] at hchain
    exact (add_left_cancel hchain).symm
  -- Expand along the replaced top row.
  have hdet : M.det = ∑ i ∈ Finset.range (m + 1),
      (-(h (i + 1))) * (M.updateRow 0 (casoRow B (m + 1) (n - (i : ℤ)))).det := by
    calc M.det
        = (M.updateRow 0 (∑ i ∈ Finset.range (m + 1),
            (-(h (i + 1))) • casoRow B (m + 1) (n - (i : ℤ)))).det := by
          rw [← hcomb, ← hM0, Matrix.updateRow_eq_self]
      _ = _ := det_updateRow_finsetSum M 0 _ _ _
  -- All but the last term repeat a row of `M`.
  have hzero : ∀ i ∈ Finset.range (m + 1), i ≠ m →
      (-(h (i + 1))) * (M.updateRow 0 (casoRow B (m + 1) (n - (i : ℤ)))).det = 0 := by
    intro i hi hne
    have hi' : i < m := by have := Finset.mem_range.mp hi; omega
    have hlt : i + 1 < m + 1 := by omega
    have hval : n + 1 - (((⟨i + 1, hlt⟩ : Fin (m + 1)) : ℕ) : ℤ) = n - (i : ℤ) := by
      push_cast
      ring
    have hrow : casoRow B (m + 1) (n - (i : ℤ)) = M ⟨i + 1, hlt⟩ := by
      rw [hMapp, hval]
    have hne0 : (⟨i + 1, hlt⟩ : Fin (m + 1)) ≠ 0 := by
      simp [Fin.ext_iff]
    rw [hrow, Matrix.det_updateRow_eq_zero hne0, mul_zero]
  rw [Finset.sum_eq_single m hzero
    (fun hc => absurd (Finset.self_mem_range_succ m) hc)] at hdet
  -- The survivor is the previous window with its bottom row cycled to the top.
  have hperm : (Matrix.of fun i : Fin (m + 1) => casoRow B (m + 1) (n - ((i : ℕ) : ℤ)))
      = (M.updateRow 0 (casoRow B (m + 1) (n - (m : ℤ)))).submatrix (finRotate (m + 1)) id := by
    ext i j
    rcases eq_or_ne i (Fin.last m) with rfl | hi
    · rw [Matrix.submatrix_apply, id_eq, finRotate_last, Matrix.updateRow_self]
      simp [Fin.val_last]
    · have hlast : (i : ℕ) ≠ m := fun hc => hi (Fin.ext hc)
      have hlt : (i : ℕ) < m := by have := i.isLt; omega
      have hrot : finRotate (m + 1) i = ⟨(i : ℕ) + 1, by omega⟩ := finRotate_of_lt hlt
      have hidx : n + 1 - (((⟨(i : ℕ) + 1, by omega⟩ : Fin (m + 1)) : ℕ) : ℤ)
          = n - ((i : ℕ) : ℤ) := by
        push_cast
        ring
      have hne0 : (⟨(i : ℕ) + 1, by omega⟩ : Fin (m + 1)) ≠ 0 := by
        intro hc
        have hv := congrArg Fin.val hc
        simp at hv
      rw [Matrix.submatrix_apply, id_eq, hrot, Matrix.updateRow_ne hne0, hMapp, hidx]
      rfl
  have hsign : toeplitzMinor B (m + 1) n
      = (-1 : S) ^ m * (M.updateRow 0 (casoRow B (m + 1) (n - (m : ℤ)))).det := by
    rw [toeplitzMinor_eq_det_casoRow, hperm, Matrix.det_permute, sign_finRotate]
    simp
  have hsq : ((-1 : S)) ^ m * (-1 : S) ^ m = 1 := by
    rw [← pow_add]; exact Even.neg_one_pow ⟨m, rfl⟩
  have hA' : (M.updateRow 0 (casoRow B (m + 1) (n - (m : ℤ)))).det
      = (-1 : S) ^ m * toeplitzMinor B (m + 1) n := by
    rw [hsign, ← mul_assoc, hsq, one_mul]
  rw [hMdet, hdet, hA']
  ring

/-- The geometric consequence: `W_{n+j} = ((-1)^r h_r)^j W_n`. -/
theorem toeplitzMinor_add_nat {B : ℤ → S} {h : ℕ → S} {r : ℕ} (hr : 0 < r) {N : ℤ}
    (h0 : h 0 = 1)
    (hrec : ∀ m : ℤ, N < m → ∑ u ∈ Finset.range (r + 1), h u * B (m - u) = 0)
    {n : ℤ} (hn : N ≤ n) (j : ℕ) :
    toeplitzMinor B r (n + j) = ((-1) ^ r * h r) ^ j * toeplitzMinor B r n := by
  induction j with
  | zero => simp
  | succ j ih =>
      rw [show n + ((j + 1 : ℕ) : ℤ) = (n + (j : ℕ)) + 1 by push_cast; ring,
        toeplitzMinor_succ hr h0 hrec (by omega : N ≤ n + (j : ℕ)), ih]
      ring

end Casoratian

/-! ## The rational instance

`F_p = C/H_p` with `H_p = (1-p)C + pA` polynomial of degree at most `R = max(a,b)` and `C`
of degree `b`.  Then `H_p F_p = C` gives the exact order-`R` recurrence
`∑_{u=0}^{R} (H_p)_u B_{m-u} = C_m`, vanishing for `m > b`. -/

section Rational

variable {S : Type*} [CommRing S]

/-- Paper `eq:Hp` — the pencil denominator `H_p = (1-p)C + pA` as a polynomial. -/
noncomputable def pencilPolyDenom (A C : Polynomial S) (p : S) : Polynomial S :=
  Polynomial.C (1 - p) * C + Polynomial.C p * A

@[simp] theorem pencilPolyDenom_coeff (A C : Polynomial S) (p : S) (u : ℕ) :
    (pencilPolyDenom A C p).coeff u = (1 - p) * C.coeff u + p * A.coeff u := by
  rw [pencilPolyDenom, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul]

/-- The leading coefficient `ℓ(p) = [t^R] H_p = (1-p)C_R + pA_R` of the terminal
recurrence. -/
noncomputable def ellCoeff (A C : Polynomial S) (p : S) (r : ℕ) : S :=
  (1 - p) * C.coeff r + p * A.coeff r

theorem ellCoeff_eq_coeff (A C : Polynomial S) (p : S) (r : ℕ) :
    ellCoeff A C p r = (pencilPolyDenom A C p).coeff r := by
  rw [ellCoeff, pencilPolyDenom_coeff]

/-- `H_p(0) = 1`, from `A(0) = C(0) = 1`. -/
theorem pencilPolyDenom_coeff_zero {A C : Polynomial S} {p : S}
    (hA : A.coeff 0 = 1) (hC : C.coeff 0 = 1) : (pencilPolyDenom A C p).coeff 0 = 1 := by
  rw [pencilPolyDenom_coeff, hA, hC]
  ring

theorem pencilPolyDenom_coeff_eq_zero {A C : Polynomial S} {p : S} {r : ℕ}
    (hA : A.natDegree ≤ r) (hC : C.natDegree ≤ r) {u : ℕ} (hu : r < u) :
    (pencilPolyDenom A C p).coeff u = 0 := by
  rw [pencilPolyDenom_coeff,
    Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hC hu),
    Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hA hu)]
  ring

/-- The reciprocal kernel `F_p = C/H_p` of `eq:Hp` exists as a power series whenever
`A(0) = C(0) = 1`, so the hypothesis `H_p F = C` carried by the terminal theorems below is
inhabited rather than vacuous. -/
theorem exists_pencil_kernel (A C : Polynomial S) (p : S)
    (hA0 : A.coeff 0 = 1) (hC0 : C.coeff 0 = 1) :
    ∃ F : PowerSeries S, (pencilPolyDenom A C p : PowerSeries S) * F = (C : PowerSeries S) := by
  have hconst : PowerSeries.constantCoeff ((pencilPolyDenom A C p : Polynomial S) : PowerSeries S)
      = ((1 : Sˣ) : S) := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, Polynomial.coeff_coe, Units.val_one]
    exact pencilPolyDenom_coeff_zero hA0 hC0
  refine ⟨PowerSeries.invOfUnit ((pencilPolyDenom A C p : Polynomial S) : PowerSeries S) 1
    * (C : PowerSeries S), ?_⟩
  rw [← mul_assoc, PowerSeries.mul_invOfUnit _ 1 hconst, one_mul]

/-- The coefficient sequence of a power series, extended by zero to negative indices — the
convention `d_m = 0` for `m < 0` of `eq:SE-symbol`. -/
noncomputable def psCoeff (F : PowerSeries S) : ℤ → S := extendZ fun m => PowerSeries.coeff m F

@[simp] theorem psCoeff_natCast (F : PowerSeries S) (m : ℕ) :
    psCoeff F (m : ℤ) = PowerSeries.coeff m F := extendZ_natCast _ m

theorem psCoeff_of_neg (F : PowerSeries S) {m : ℤ} (hm : m < 0) : psCoeff F m = 0 :=
  extendZ_of_neg _ hm

/-- The pencil coefficients `B_m(p)` of `eq:intro-pencil` are the coefficient sequence of
the reciprocal pencil, so the Casorati machinery applies to `DualJacobiTrudi`'s objects. -/
theorem pencilCoeffZ_eq_psCoeff (p : S) (d : ℕ → S) :
    pencilCoeffZ p d = psCoeff (reciprocalPencil (hSeries d) p) := rfl

/-- The exact linear recurrence carried by a power-series product `H F = G` when `H` is
supported in degrees `≤ r`: `∑_{u=0}^{R} (H_p)_u B_{m-u} = C_m`. -/
theorem psCoeff_mul_recurrence {H F G : PowerSeries S} (hHF : H * F = G) {r : ℕ}
    (hH : ∀ u, r < u → PowerSeries.coeff u H = 0) (m : ℤ) :
    ∑ u ∈ Finset.range (r + 1), PowerSeries.coeff u H * psCoeff F (m - u) = psCoeff G m := by
  rcases lt_or_ge m 0 with hm | hm
  · rw [psCoeff_of_neg _ hm]
    refine Finset.sum_eq_zero fun u _ => ?_
    rw [psCoeff_of_neg _ (by omega : m - (u : ℤ) < 0), mul_zero]
  · obtain ⟨M, rfl⟩ : ∃ M : ℕ, m = (M : ℤ) := ⟨m.toNat, by omega⟩
    have h1 : PowerSeries.coeff M G
        = ∑ u ∈ Finset.range (M + 1), PowerSeries.coeff u H * PowerSeries.coeff (M - u) F := by
      rw [← hHF, PowerSeries.coeff_mul,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ
          (fun x y => PowerSeries.coeff x H * PowerSeries.coeff y F) M]
    have h2 : ∀ u ∈ Finset.range (M + 1),
        PowerSeries.coeff u H * PowerSeries.coeff (M - u) F
          = PowerSeries.coeff u H * psCoeff F ((M : ℤ) - (u : ℤ)) := by
      intro u hu
      have hu' : u ≤ M := by have := Finset.mem_range.mp hu; omega
      rw [show (M : ℤ) - (u : ℤ) = ((M - u : ℕ) : ℤ) by omega, psCoeff_natCast]
    have h3 : ∑ u ∈ Finset.range (M + 1),
          PowerSeries.coeff u H * psCoeff F ((M : ℤ) - (u : ℤ))
        = ∑ u ∈ Finset.range (r + M + 1),
          PowerSeries.coeff u H * psCoeff F ((M : ℤ) - (u : ℤ)) := by
      have hsub : Finset.range (M + 1) ⊆ Finset.range (r + M + 1) :=
        Finset.range_subset_range.mpr (by omega)
      refine Finset.sum_subset hsub ?_
      intro u _ hu2
      have hu3 : M < u := by
        by_contra hc
        exact hu2 (Finset.mem_range.mpr (by omega))
      rw [psCoeff_of_neg _ (by omega : (M : ℤ) - (u : ℤ) < 0), mul_zero]
    have h4 : ∑ u ∈ Finset.range (r + 1),
          PowerSeries.coeff u H * psCoeff F ((M : ℤ) - (u : ℤ))
        = ∑ u ∈ Finset.range (r + M + 1),
          PowerSeries.coeff u H * psCoeff F ((M : ℤ) - (u : ℤ)) := by
      have hsub : Finset.range (r + 1) ⊆ Finset.range (r + M + 1) :=
        Finset.range_subset_range.mpr (by omega)
      refine Finset.sum_subset hsub ?_
      intro u _ hu2
      have hu3 : r < u := by
        by_contra hc
        exact hu2 (Finset.mem_range.mpr (by omega))
      rw [hH u hu3, zero_mul]
    rw [psCoeff_natCast]
    calc ∑ u ∈ Finset.range (r + 1), PowerSeries.coeff u H * psCoeff F ((M : ℤ) - (u : ℤ))
        = ∑ u ∈ Finset.range (r + M + 1),
            PowerSeries.coeff u H * psCoeff F ((M : ℤ) - (u : ℤ)) := h4
      _ = ∑ u ∈ Finset.range (M + 1),
            PowerSeries.coeff u H * psCoeff F ((M : ℤ) - (u : ℤ)) := h3.symm
      _ = ∑ u ∈ Finset.range (M + 1),
            PowerSeries.coeff u H * PowerSeries.coeff (M - u) F :=
          Finset.sum_congr rfl fun u hu => (h2 u hu).symm
      _ = PowerSeries.coeff M G := h1.symm

/-- **The scaling step for a rational symbol.**  With `H_p = (1-p)C + pA` and `F` the
reciprocal kernel `F_p = C/H_p`, the terminal windows scale by `(-1)^r ℓ(p)` from
`n = deg C` onward. -/
theorem terminal_toeplitzMinor_succ {A C : Polynomial S} {p : S} {F : PowerSeries S} {r : ℕ}
    (hA0 : A.coeff 0 = 1) (hC0 : C.coeff 0 = 1)
    (hF : (pencilPolyDenom A C p : PowerSeries S) * F = (C : PowerSeries S))
    (hAr : A.natDegree ≤ r) (hCr : C.natDegree ≤ r) (hr : 0 < r)
    {n : ℤ} (hn : (C.natDegree : ℤ) ≤ n) :
    toeplitzMinor (psCoeff F) r (n + 1)
      = (-1) ^ r * ellCoeff A C p r * toeplitzMinor (psCoeff F) r n := by
  rw [ellCoeff_eq_coeff]
  refine toeplitzMinor_succ (h := fun u => (pencilPolyDenom A C p).coeff u) hr
    (pencilPolyDenom_coeff_zero hA0 hC0) ?_ hn
  intro m hm
  have hrec := psCoeff_mul_recurrence (H := (pencilPolyDenom A C p : PowerSeries S))
    (F := F) (G := (C : PowerSeries S)) hF (r := r)
    (fun u hu => by
      rw [Polynomial.coeff_coe]
      exact pencilPolyDenom_coeff_eq_zero hAr hCr hu) m
  simp only [Polynomial.coeff_coe] at hrec
  rw [hrec]
  obtain ⟨M, rfl⟩ : ∃ M : ℕ, m = (M : ℤ) := ⟨m.toNat, by omega⟩
  rw [psCoeff_natCast, Polynomial.coeff_coe]
  exact Polynomial.coeff_eq_zero_of_natDegree_lt (by exact_mod_cast hm)

/-- `𝒟_{n₀+j,R}(p) = ((-1)^R ℓ(p))^j 𝒟_{n₀,R}(p)`, unconditional, from any anchor `n₀` at or
beyond `deg C`.  The paper anchors at `n₀ = b`, which is `deg C` when no `β_j` vanishes and
strictly beyond it otherwise. -/
theorem terminal_toeplitzMinor_pow {A C : Polynomial S} {p : S} {F : PowerSeries S} {r : ℕ}
    (hA0 : A.coeff 0 = 1) (hC0 : C.coeff 0 = 1)
    (hF : (pencilPolyDenom A C p : PowerSeries S) * F = (C : PowerSeries S))
    (hAr : A.natDegree ≤ r) (hCr : C.natDegree ≤ r) (hr : 0 < r)
    {n₀ : ℤ} (hn₀ : (C.natDegree : ℤ) ≤ n₀) (j : ℕ) :
    toeplitzMinor (psCoeff F) r (n₀ + j)
      = ((-1) ^ r * ellCoeff A C p r) ^ j * toeplitzMinor (psCoeff F) r n₀ := by
  rw [ellCoeff_eq_coeff]
  refine toeplitzMinor_add_nat (h := fun u => (pencilPolyDenom A C p).coeff u) hr
    (pencilPolyDenom_coeff_zero hA0 hC0) ?_ hn₀ j
  intro m hm
  have hrec := psCoeff_mul_recurrence (H := (pencilPolyDenom A C p : PowerSeries S))
    (F := F) (G := (C : PowerSeries S)) hF (r := r)
    (fun u hu => by
      rw [Polynomial.coeff_coe]
      exact pencilPolyDenom_coeff_eq_zero hAr hCr hu) m
  simp only [Polynomial.coeff_coe] at hrec
  rw [hrec]
  obtain ⟨M, rfl⟩ : ∃ M : ℕ, m = (M : ℤ) := ⟨m.toNat, by omega⟩
  rw [psCoeff_natCast, Polynomial.coeff_coe]
  exact Polynomial.coeff_eq_zero_of_natDegree_lt (by exact_mod_cast hm)

/-- Given the initial value `𝒟_{b,R}(p) = K_{A,C} p^b` of `eq:terminal-resultant`, the
terminal staircase determinant factors as `K_{A,C} p^b ((-1)^R ℓ(p))^{n-b}`.

The initial value is a hypothesis: it is the resultant evaluation
`K_{A,C} = ∏_j β_j^R A(-β_j^{-1})`, which this development does not prove. -/
theorem terminal_factorization {A C : Polynomial S} {p K : S} {F : PowerSeries S} {r b : ℕ}
    (hA0 : A.coeff 0 = 1) (hC0 : C.coeff 0 = 1)
    (hF : (pencilPolyDenom A C p : PowerSeries S) * F = (C : PowerSeries S))
    (hAr : A.natDegree ≤ r) (hCr : C.natDegree ≤ r) (hr : 0 < r) (hCb : C.natDegree ≤ b)
    (hinit : toeplitzMinor (psCoeff F) r (b : ℤ) = K * p ^ b) (j : ℕ) :
    toeplitzMinor (psCoeff F) r ((b : ℤ) + j)
      = K * p ^ b * ((-1) ^ r * ellCoeff A C p r) ^ j := by
  rw [terminal_toeplitzMinor_pow hA0 hC0 hF hAr hCr hr (by exact_mod_cast hCb) j, hinit]
  ring

/-! ### Leading coefficients of the factored numerator and denominator -/

/-- Paper `eq:fAC` — `A(t) = ∏_{i=1}^{a}(1 - α_i t)`. -/
noncomputable def numerPoly {a : ℕ} (α : Fin a → S) : Polynomial S :=
  ∏ i, (1 - Polynomial.C (α i) * Polynomial.X)

/-- Paper `eq:fAC` — `C(t) = ∏_{j=1}^{b}(1 + β_j t)`. -/
noncomputable def denomPoly {b : ℕ} (β : Fin b → S) : Polynomial S :=
  ∏ j, (1 + Polynomial.C (β j) * Polynomial.X)

private theorem natDegree_one_sub_CX_le (c : S) :
    (1 - Polynomial.C c * Polynomial.X).natDegree ≤ 1 := by
  refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le (by simp) ?_)
  exact le_trans (Polynomial.natDegree_C_mul_le _ _) Polynomial.natDegree_X_le

private theorem natDegree_one_add_CX_le (c : S) :
    (1 + Polynomial.C c * Polynomial.X).natDegree ≤ 1 := by
  refine le_trans (Polynomial.natDegree_add_le _ _) (max_le (by simp) ?_)
  exact le_trans (Polynomial.natDegree_C_mul_le _ _) Polynomial.natDegree_X_le

theorem numerPoly_coeff_zero {a : ℕ} (α : Fin a → S) : (numerPoly α).coeff 0 = 1 := by
  rw [numerPoly, Polynomial.coeff_zero_prod]
  simp

theorem denomPoly_coeff_zero {b : ℕ} (β : Fin b → S) : (denomPoly β).coeff 0 = 1 := by
  rw [denomPoly, Polynomial.coeff_zero_prod]
  simp

theorem numerPoly_natDegree_le {a : ℕ} (α : Fin a → S) : (numerPoly α).natDegree ≤ a := by
  refine le_trans (Polynomial.natDegree_prod_le _ _) ?_
  have h : ∑ i : Fin a, (1 - Polynomial.C (α i) * Polynomial.X).natDegree
      ≤ ∑ _i : Fin a, 1 := Finset.sum_le_sum fun i _ => natDegree_one_sub_CX_le (α i)
  simpa using h

theorem denomPoly_natDegree_le {b : ℕ} (β : Fin b → S) : (denomPoly β).natDegree ≤ b := by
  refine le_trans (Polynomial.natDegree_prod_le _ _) ?_
  have h : ∑ j : Fin b, (1 + Polynomial.C (β j) * Polynomial.X).natDegree
      ≤ ∑ _j : Fin b, 1 := Finset.sum_le_sum fun j _ => natDegree_one_add_CX_le (β j)
  simpa using h

/-- Paper `eq:terminal-resultant` — `[t^a]A = (-1)^a A_*`. -/
theorem numerPoly_coeff_top {a : ℕ} (α : Fin a → S) :
    (numerPoly α).coeff a = (-1) ^ a * ∏ i, α i := by
  have key := Polynomial.coeff_prod_of_natDegree_le
    (s := (Finset.univ : Finset (Fin a)))
    (f := fun i : Fin a => 1 - Polynomial.C (α i) * Polynomial.X) 1
    (fun i _ => natDegree_one_sub_CX_le (α i))
  rw [Finset.card_univ, Fintype.card_fin, mul_one] at key
  rw [numerPoly, key]
  calc ∏ i : Fin a, (1 - Polynomial.C (α i) * Polynomial.X).coeff 1
      = ∏ i : Fin a, ((-1 : S) * α i) :=
        Finset.prod_congr rfl fun i _ => by simp [Polynomial.coeff_one]
    _ = (∏ _i : Fin a, (-1 : S)) * ∏ i, α i := Finset.prod_mul_distrib
    _ = (-1) ^ a * ∏ i, α i := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- Paper `eq:terminal-resultant` — `[t^b]C = B_*`. -/
theorem denomPoly_coeff_top {b : ℕ} (β : Fin b → S) :
    (denomPoly β).coeff b = ∏ j, β j := by
  have key := Polynomial.coeff_prod_of_natDegree_le
    (s := (Finset.univ : Finset (Fin b)))
    (f := fun j : Fin b => 1 + Polynomial.C (β j) * Polynomial.X) 1
    (fun j _ => natDegree_one_add_CX_le (β j))
  rw [Finset.card_univ, Fintype.card_fin, mul_one] at key
  rw [denomPoly, key]
  exact Finset.prod_congr rfl fun j _ => by simp [Polynomial.coeff_one]

private theorem neg_one_sq_pow (r : ℕ) : ((-1 : S)) ^ r * (-1 : S) ^ r = 1 := by
  rw [← pow_add]; exact Even.neg_one_pow ⟨r, rfl⟩

/-! ### The symbol of `eq:SE-symbol`, and its pencil kernel

The symbol enters through the sequence `d`, with `f(t) = D(-t) = ∑_n (-1)^n d_n t^n`.  On
`eq:fAC` the pencil denominator `1 - p h` of `DualJacobiTrudi` is `H_p/C`, so its inverse
`F_p` satisfies `H_p F_p = C` — exactly the hypothesis `terminal_factorization` runs on.
Everything in this block identifies the two parametrizations; no new analysis. -/

theorem coe_pencilPolyDenom (A C : Polynomial S) (p : S) :
    ((pencilPolyDenom A C p : Polynomial S) : PowerSeries S)
      = (1 - PowerSeries.C p) * (C : PowerSeries S)
        + PowerSeries.C p * (A : PowerSeries S) := by
  rw [pencilPolyDenom, Polynomial.coe_add, Polynomial.coe_mul, Polynomial.coe_mul,
    Polynomial.coe_C, Polynomial.coe_C, map_sub, map_one]

/-- Paper `eq:fAC` — for a symbol whose generating function is `A/C`, the pencil
denominator `1 - p h` is `H_p/C`, in the cleared form. -/
theorem coe_denom_mul_pencilDenom {A C : Polynomial S} {d : ℕ → S} (p : S)
    (hf : (C : PowerSeries S) * (1 - hSeries d) = (A : PowerSeries S)) :
    (C : PowerSeries S) * pencilDenom p d = (pencilPolyDenom A C p : PowerSeries S) := by
  have hCh : (C : PowerSeries S) * hSeries d = (C : PowerSeries S) - (A : PowerSeries S) := by
    rw [← hf]; ring
  rw [pencilDenom, coe_pencilPolyDenom]
  linear_combination (-PowerSeries.C p) * hCh

/-- **The hypothesis of `terminal_factorization`, discharged for a rational symbol.**  The
reciprocal pencil is `F_p = C/H_p`, in the cleared form `H_p F_p = C`. -/
theorem pencilPolyDenom_mul_reciprocalPencil {A C : Polynomial S} {d : ℕ → S} (p : S)
    (hf : (C : PowerSeries S) * (1 - hSeries d) = (A : PowerSeries S)) :
    (pencilPolyDenom A C p : PowerSeries S) * reciprocalPencil (hSeries d) p
      = (C : PowerSeries S) := by
  rw [← coe_denom_mul_pencilDenom p hf, mul_assoc, pencilDenom_mul_reciprocalPencil, mul_one]

/-- Paper `eq:fAC` — the symbol of the rational pair `(A, C)`.  Its generating function is
`A/C`, obtained by inverting `C` as a power series; `C(0) = 1` makes the inverse available
and `A(0) = 1` normalizes `d_0 = 1`. -/
noncomputable def ratSymbol (A C : Polynomial S) : ℕ → S := fun n =>
  if n = 0 then 1
  else (-1) ^ (n + 1) *
    coeff n (1 - (A : PowerSeries S) * PowerSeries.invOfUnit (C : PowerSeries S) 1)

@[simp] theorem ratSymbol_zero (A C : Polynomial S) : ratSymbol A C 0 = 1 := ite_eq_left rfl

theorem constantCoeff_coe_of_coeff_zero {C : Polynomial S} (hC0 : C.coeff 0 = 1) :
    constantCoeff ((C : PowerSeries S)) = ((1 : Sˣ) : S) := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, Polynomial.coeff_coe, hC0, Units.val_one]

/-- `h = 1 - f` for the rational symbol: the defining coefficient identity of `ratSymbol`,
read back as an identity of power series.  Only `A(0) = 1` is needed; the identity is an
unfolding, and `C(0) = 1` enters where `invOfUnit` has to be an inverse. -/
theorem hSeries_ratSymbol {A C : Polynomial S} (hA0 : A.coeff 0 = 1) :
    hSeries (ratSymbol A C)
      = 1 - (A : PowerSeries S) * PowerSeries.invOfUnit (C : PowerSeries S) 1 := by
  ext n
  rw [coeff_hSeries]
  by_cases hn : n = 0
  · subst hn
    rw [ite_eq_left rfl, PowerSeries.coeff_zero_eq_constantCoeff_apply, map_sub, map_one, map_mul,
      PowerSeries.constantCoeff_invOfUnit, constantCoeff_coe_of_coeff_zero hA0, Units.val_one,
      inv_one, Units.val_one, mul_one, sub_self]
  · rw [ite_eq_right hn, ratSymbol, ite_eq_right hn, ← mul_assoc, ← pow_add,
      Even.neg_one_pow ⟨n + 1, rfl⟩, one_mul]

/-- **`eq:fAC` holds for `ratSymbol`.**  The class of rational symbols is inhabited by an
explicit construction, so nothing stated about it is vacuous. -/
theorem ratSymbol_spec {A C : Polynomial S} (hA0 : A.coeff 0 = 1) (hC0 : C.coeff 0 = 1) :
    (C : PowerSeries S) * (1 - hSeries (ratSymbol A C)) = (A : PowerSeries S) := by
  rw [hSeries_ratSymbol hA0, sub_sub_cancel, ← mul_assoc,
    mul_comm (C : PowerSeries S) (A : PowerSeries S), mul_assoc,
    PowerSeries.mul_invOfUnit _ 1 (constantCoeff_coe_of_coeff_zero hC0), mul_one]

/-- **The terminal factorization on the paper's own determinant.**  For any symbol whose
generating function is `A/C` in the sense of `eq:fAC`, and any anchor `b ≥ deg C`, the
terminal staircase minor `𝒟_{n,R}(p)` of `eq:candD` factors as
`K_{A,C} p^b ((-1)^R ℓ(p))^{n-b}`.

The remaining hypothesis is the initial value `𝒟_{b,R}(p) = K_{A,C} p^b`, which is the
resultant evaluation `eq:terminal-resultant`; this development does not prove it. -/
theorem terminal_staircaseMinor_of_spec {A C : Polynomial S} {d : ℕ → S} {p K : S} {r b : ℕ}
    (hA0 : A.coeff 0 = 1) (hC0 : C.coeff 0 = 1)
    (hf : (C : PowerSeries S) * (1 - hSeries d) = (A : PowerSeries S))
    (hAr : A.natDegree ≤ r) (hCr : C.natDegree ≤ r) (hr : 0 < r) (hCb : C.natDegree ≤ b)
    (hinit : staircaseMinor p d r b = K * p ^ b) (j : ℕ) :
    staircaseMinor p d r (b + j) = K * p ^ b * ((-1) ^ r * ellCoeff A C p r) ^ j := by
  rw [← toeplitzMinor_pencilCoeffZ, pencilCoeffZ_eq_psCoeff] at hinit ⊢
  rw [show ((b + j : ℕ) : ℤ) = (b : ℤ) + (j : ℤ) by push_cast; ring]
  exact terminal_factorization hA0 hC0
    (pencilPolyDenom_mul_reciprocalPencil p hf) hAr hCr hr hCb hinit j

/-- The same for the explicit symbol `ratSymbol A C`, whose generating function is `A/C` by
construction. -/
theorem terminal_staircaseMinor {A C : Polynomial S} {p K : S} {r b : ℕ}
    (hA0 : A.coeff 0 = 1) (hC0 : C.coeff 0 = 1)
    (hAr : A.natDegree ≤ r) (hCr : C.natDegree ≤ r) (hr : 0 < r) (hCb : C.natDegree ≤ b)
    (hinit : staircaseMinor p (ratSymbol A C) r b = K * p ^ b) (j : ℕ) :
    staircaseMinor p (ratSymbol A C) r (b + j)
      = K * p ^ b * ((-1) ^ r * ellCoeff A C p r) ^ j :=
  terminal_staircaseMinor_of_spec hA0 hC0 (ratSymbol_spec hA0 hC0) hAr hCr hr hCb hinit j

/-! ### The three consequences of the terminal-rank trichotomy -/

/-- On `a > b` the terminal rank is `R = a`, so `C_R = 0` and `(-1)^R ℓ(p) = p A_*`. -/
theorem ell_case_numer {A C : Polynomial S} {p Astar : S} {r : ℕ}
    (hC : C.natDegree < r) (hA : A.coeff r = (-1) ^ r * Astar) :
    (-1) ^ r * ellCoeff A C p r = p * Astar := by
  rw [ellCoeff, Polynomial.coeff_eq_zero_of_natDegree_lt hC, hA, mul_zero, zero_add]
  calc (-1 : S) ^ r * (p * ((-1) ^ r * Astar))
      = ((-1 : S) ^ r * (-1 : S) ^ r) * (p * Astar) := by ring
    _ = p * Astar := by rw [neg_one_sq_pow, one_mul]

/-- On `b > a` the terminal rank is `R = b`, so `A_R = 0` and
`(-1)^R ℓ(p) = (-1)^R (1-p) B_*`. -/
theorem ell_case_denom {A C : Polynomial S} {p Bstar : S} {r : ℕ}
    (hA : A.natDegree < r) (hC : C.coeff r = Bstar) :
    (-1) ^ r * ellCoeff A C p r = (-1) ^ r * ((1 - p) * Bstar) := by
  rw [ellCoeff, Polynomial.coeff_eq_zero_of_natDegree_lt hA, hC, mul_zero, add_zero]

/-- On `a = b = R` both leading coefficients are present and
`(-1)^R ℓ(p) = p A_* + (-1)^R (1-p) B_*`. -/
theorem ell_case_balanced {A C : Polynomial S} {p Astar Bstar : S} {r : ℕ}
    (hA : A.coeff r = (-1) ^ r * Astar) (hC : C.coeff r = Bstar) :
    (-1) ^ r * ellCoeff A C p r = p * Astar + (-1) ^ r * ((1 - p) * Bstar) := by
  rw [ellCoeff, hA, hC]
  linear_combination (p * Astar) * neg_one_sq_pow (S := S) r

/-- The terminal factorization on the factored data of `eq:fAC`:
`𝒟_{n,R}(p) = K_{A,C} p^b ((-1)^R ℓ(p))^{n-b}` for the symbol `∏(1+α_i z)/∏(1-β_j z)` at
any rank `R ≥ max(a,b)`. -/
theorem terminal_staircaseMinor_rational {a b r : ℕ} (α : Fin a → S) (β : Fin b → S)
    {p K : S} (har : a ≤ r) (hbr : b ≤ r) (hr : 0 < r)
    (hinit : staircaseMinor p (ratSymbol (numerPoly α) (denomPoly β)) r b = K * p ^ b)
    (j : ℕ) :
    staircaseMinor p (ratSymbol (numerPoly α) (denomPoly β)) r (b + j)
      = K * p ^ b * ((-1) ^ r * ellCoeff (numerPoly α) (denomPoly β) p r) ^ j :=
  terminal_staircaseMinor (numerPoly_coeff_zero α) (denomPoly_coeff_zero β)
    ((numerPoly_natDegree_le α).trans har) ((denomPoly_natDegree_le β).trans hbr) hr
    (denomPoly_natDegree_le β) hinit j

/-- For `a > b` the terminal rank is `R = a` and `𝒟_{n,a}(p) = K_{A,C} A_*^{n-b} p^n` with
`A_* = ∏_i α_i`. -/
theorem terminal_staircaseMinor_numer {a b : ℕ} (α : Fin a → S) (β : Fin b → S) {p K : S}
    (hab : b < a)
    (hinit : staircaseMinor p (ratSymbol (numerPoly α) (denomPoly β)) a b = K * p ^ b)
    (j : ℕ) :
    staircaseMinor p (ratSymbol (numerPoly α) (denomPoly β)) a (b + j)
      = K * (∏ i, α i) ^ j * p ^ (b + j) := by
  rw [terminal_staircaseMinor_rational α β le_rfl hab.le (by omega) hinit j,
    ell_case_numer ((denomPoly_natDegree_le β).trans_lt hab) (numerPoly_coeff_top α),
    mul_pow, pow_add]
  ring

/-- For `b > a` the terminal rank is `R = b` and
`𝒟_{n,b}(p) = (-1)^{b(n-b)} K_{A,C} B_*^{n-b} p^b (1-p)^{n-b}` with `B_* = ∏_j β_j`. -/
theorem terminal_staircaseMinor_denom {a b : ℕ} (α : Fin a → S) (β : Fin b → S) {p K : S}
    (hab : a < b)
    (hinit : staircaseMinor p (ratSymbol (numerPoly α) (denomPoly β)) b b = K * p ^ b)
    (j : ℕ) :
    staircaseMinor p (ratSymbol (numerPoly α) (denomPoly β)) b (b + j)
      = (-1) ^ (b * j) * K * (∏ i, β i) ^ j * p ^ b * (1 - p) ^ j := by
  rw [terminal_staircaseMinor_rational α β hab.le le_rfl (by omega) hinit j,
    ell_case_denom ((numerPoly_natDegree_le α).trans_lt hab) (denomPoly_coeff_top β),
    mul_pow, mul_pow, ← pow_mul]
  ring

/-- **The balanced terminal rank.**  For `a = b = R` both leading coefficients survive and
`𝒟_{n,R}(p) = K_{A,C} p^R (p A_* + (-1)^R (1-p) B_*)^{n-R}`. -/
theorem terminal_staircaseMinor_balanced {r : ℕ} (hr : 0 < r) (α β : Fin r → S) {p K : S}
    (hinit : staircaseMinor p (ratSymbol (numerPoly α) (denomPoly β)) r r = K * p ^ r)
    (j : ℕ) :
    staircaseMinor p (ratSymbol (numerPoly α) (denomPoly β)) r (r + j)
      = K * p ^ r * (p * (∏ i, α i) + (-1) ^ r * ((1 - p) * ∏ i, β i)) ^ j := by
  rw [terminal_staircaseMinor_rational α β le_rfl le_rfl hr hinit j,
    ell_case_balanced (numerPoly_coeff_top α) (denomPoly_coeff_top β)]

/-- The balanced terminal rank for any symbol whose generating function is
`∏(1+α_i z)/∏(1-β_j z)`, the hypothesis being the identity `eq:fAC` itself rather than a
pointwise description of the coefficients. -/
theorem terminal_staircaseMinor_balanced_of_spec {r : ℕ} (hr : 0 < r) (α β : Fin r → S)
    {d : ℕ → S} {p K : S}
    (hf : (denomPoly β : PowerSeries S) * (1 - hSeries d) = (numerPoly α : PowerSeries S))
    (hinit : staircaseMinor p d r r = K * p ^ r) (j : ℕ) :
    staircaseMinor p d r (r + j)
      = K * p ^ r * (p * (∏ i, α i) + (-1) ^ r * ((1 - p) * ∏ i, β i)) ^ j := by
  rw [terminal_staircaseMinor_of_spec (numerPoly_coeff_zero α) (denomPoly_coeff_zero β) hf
      (numerPoly_natDegree_le α) (denomPoly_natDegree_le β) hr (denomPoly_natDegree_le β)
      hinit j,
    ell_case_balanced (numerPoly_coeff_top α) (denomPoly_coeff_top β)]

end Rational

/-! ## The balanced terminal rank on an ordered field

The classification states these for `ℝ`.  They are stated here for any ordered field,
because `prop:terminal-Xi` reads them on `ℝ` while the witness determinants of
`prop:no-Markov` are rational; at `F = ℝ` each is the classification's statement
unchanged. -/

section Balanced

variable {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]

omit [LinearOrder F] [IsStrictOrderedRing F] in
/-- **Paper `eq:balanced-collapse`.**  For odd `R` the affine factor collapses to
`(A_* + B_*)(p - p_*)` with `p_* = B_*/(A_* + B_*)`. -/
theorem balanced_odd_collapse {Astar Bstar p : F} {r : ℕ} (hr : Odd r)
    (hAB : Astar + Bstar ≠ 0) :
    p * Astar + (-1 : F) ^ r * ((1 - p) * Bstar)
      = (Astar + Bstar) * (p - Bstar / (Astar + Bstar)) := by
  rw [hr.neg_one_pow]
  field_simp
  ring

/-- **Paper `eq:balanced-collapse`.**  `p_* = B_*/(A_*+B_*) ∈ (0,1)`. -/
theorem pStar_mem_Ioo {Astar Bstar : F} (hA : 0 < Astar) (hB : 0 < Bstar) :
    Bstar / (Astar + Bstar) ∈ Set.Ioo (0 : F) 1 := by
  have hsum : 0 < Astar + Bstar := by linarith
  refine ⟨div_pos hB hsum, ?_⟩
  rw [div_lt_one hsum]
  linarith

/-- **Paper `cor:atomic-compactification`, even `R`.**  The affine factor is strictly
positive on `[0,1]`, so the terminal rank carries no spectral content there. -/
theorem balanced_even_pos {Astar Bstar p : F} {r : ℕ} (hr : Even r)
    (hA : 0 < Astar) (hB : 0 < Bstar) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    0 < p * Astar + (-1 : F) ^ r * ((1 - p) * Bstar) := by
  rw [hr.neg_one_pow, one_mul]
  rcases le_or_gt p (1 / 2) with hc | hc
  · nlinarith [mul_nonneg hp0 hA.le]
  · nlinarith [mul_nonneg (by linarith : (0 : F) ≤ 1 - p) hB.le]

omit [LinearOrder F] [IsStrictOrderedRing F] in
/-- The single zero of the even-`R` affine factor sits at `B_*/(B_* - A_*)`. -/
theorem balanced_even_root {Astar Bstar : F} (h : Bstar - Astar ≠ 0) :
    (Bstar / (Bstar - Astar)) * Astar + (1 - Bstar / (Bstar - Astar)) * Bstar = 0 := by
  field_simp
  ring

/-- **Paper `cor:atomic-compactification`, even `R`.**  That zero exceeds `1` when
`B_* > A_*`. -/
theorem balanced_even_root_gt_one {Astar Bstar : F} (hA : 0 < Astar) (hAB : Astar < Bstar) :
    1 < Bstar / (Bstar - Astar) := by
  rw [lt_div_iff₀ (by linarith)]
  linarith

/-- **Paper `cor:atomic-compactification`, even `R`.**  That zero is negative when
`A_* > B_*`. -/
theorem balanced_even_root_neg {Astar Bstar : F} (hB : 0 < Bstar) (hAB : Bstar < Astar) :
    Bstar / (Bstar - Astar) < 0 :=
  div_neg_of_pos_of_neg hB (by linarith)

end Balanced

/-! ## `eq:terminal-resultant` in the paper's own symbols

The classification states the collapse for its parametrization.  This block restates it in
the symbols `eq:terminal-resultant` defines — `A_*`, `B_*`, `K_{A,C}` and `p_*` — for a
balanced terminal stratum `a = b = R` with every parameter positive. -/

section TerminalResultant

variable {F : Type*} [Field F] {r : ℕ}

/-- Paper `eq:terminal-resultant` — `A_* = ∏_i α_i`. -/
def prodAlpha (α : Fin r → F) : F := ∏ i, α i

/-- Paper `eq:terminal-resultant` — `B_* = ∏_j β_j`. -/
def prodBeta (β : Fin r → F) : F := ∏ j, β j

/-- Paper `eq:balanced-collapse` — the terminal collapse point `p_* = B_*/(A_* + B_*)`. -/
def collapsePoint (α β : Fin r → F) : F := prodBeta β / (prodAlpha α + prodBeta β)

/-- Paper `eq:terminal-resultant` — `K_{A,C} = ∏_j β_j^R A(-β_j^{-1})`.  On a balanced
stratum that resultant is the double product `∏_{i,j}(α_i + β_j)`, which is the form taken
as the definition here; `terminalResultant_eq_eval` is the identification with the paper's
expression. -/
def terminalResultant (α β : Fin r → F) : F := ∏ j, ∏ i, (α i + β j)

/-- **The definition above is the paper's `eq:terminal-resultant`.**
`∏_{i,j}(α_i+β_j) = ∏_j β_j^R A(-β_j^{-1})` with `A = ∏_i(1 - α_i t)` of `eq:fAC`. -/
theorem terminalResultant_eq_eval (α β : Fin r → F) (hβ : ∀ j, β j ≠ 0) :
    terminalResultant α β = ∏ j, (β j) ^ r * (numerPoly α).eval (-(β j)⁻¹) := by
  rw [terminalResultant]
  refine Finset.prod_congr rfl fun j _ => ?_
  have hj := hβ j
  rw [numerPoly, Polynomial.eval_prod,
    show ((β j) ^ r : F) = ∏ _i : Fin r, β j by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin],
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp only [Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_X]
  field_simp
  ring

/-- The deformed coefficients `candCoeffZ` of `eq:candD`, read on a symbol already indexed
by `ℤ`: `c_m(p) = 0` for `m < 0`, `c_0(p) = 1`, and `c_m(p) = p d_m` for `m ≥ 1`. -/
theorem candCoeffZ_of_intSeq (p : F) (d : ℤ → F) :
    candCoeffZ p (fun n : ℕ => d (n : ℤ))
      = fun m : ℤ => if m < 0 then 0 else if m = 0 then 1 else p * d m := by
  funext m
  rw [candCoeffZ, extendZ]
  by_cases hm : m < 0
  · rw [ite_eq_left hm, ite_eq_left hm]
  · rw [ite_eq_right hm, ite_eq_right hm, candCoeff]
    by_cases h0 : m = 0
    · rw [ite_eq_left (by omega : m.toNat = 0), ite_eq_left h0]
    · rw [ite_eq_right (by omega : ¬ m.toNat = 0), ite_eq_right h0,
        show ((m.toNat : ℕ) : ℤ) = m by omega]

section Ordered

variable [LinearOrder F] [IsStrictOrderedRing F]

theorem prodAlpha_pos {α : Fin r → F} (hα : ∀ i, 0 < α i) : 0 < prodAlpha α :=
  Finset.prod_pos fun i _ => hα i

theorem prodBeta_pos {β : Fin r → F} (hβ : ∀ j, 0 < β j) : 0 < prodBeta β :=
  Finset.prod_pos fun j _ => hβ j

/-- **Paper `eq:balanced-collapse`.**  `p_* ∈ (0,1)`. -/
theorem collapsePoint_mem_Ioo {α β : Fin r → F} (hα : ∀ i, 0 < α i) (hβ : ∀ j, 0 < β j) :
    collapsePoint α β ∈ Set.Ioo (0 : F) 1 :=
  pStar_mem_Ioo (prodAlpha_pos hα) (prodBeta_pos hβ)

/-- **Paper `eq:terminal-resultant`.**  `K_{A,C} > 0`. -/
theorem terminalResultant_pos {α β : Fin r → F} (hα : ∀ i, 0 < α i) (hβ : ∀ j, 0 < β j) :
    0 < terminalResultant α β :=
  Finset.prod_pos fun j _ => Finset.prod_pos fun i _ => by linarith [hα i, hβ j]

/-- **Paper `eq:balanced-collapse`, on the `k × k` form of `eq:candD`.**  On a balanced
terminal stratum `a = b = R` with `R` odd and every parameter positive,
`𝒟_{n,R}(p) = K_{A,C}(A_*+B_*)^{n-R} p^R (p-p_*)^{n-R}`.

`hf` is `eq:fAC` for the symbol `∏(1+α_i z)/∏(1-β_j z)`.  The initial value
`𝒟_{R,R}(p) = K_{A,C} p^R` is the resultant evaluation of `eq:terminal-resultant` and is a
hypothesis; nothing else is assumed. -/
theorem balanced_collapse_staircaseMinor (hr : Odd r) (hr0 : 0 < r)
    (α β : Fin r → F) (hα : ∀ i, 0 < α i) (hβ : ∀ j, 0 < β j) (d : ℕ → F) (p : F)
    (hf : (denomPoly β : PowerSeries F) * (1 - hSeries d) = (numerPoly α : PowerSeries F))
    (hinit : staircaseMinor p d r r = terminalResultant α β * p ^ r) (j : ℕ) :
    staircaseMinor p d r (r + j)
      = terminalResultant α β * (prodAlpha α + prodBeta β) ^ j * p ^ r
          * (p - collapsePoint α β) ^ j := by
  have hsum : prodAlpha α + prodBeta β ≠ 0 :=
    ne_of_gt (by linarith [prodAlpha_pos (α := α) hα, prodBeta_pos (β := β) hβ])
  rw [terminal_staircaseMinor_balanced_of_spec hr0 α β hf hinit j,
    show (p * (∏ i, α i) + (-1 : F) ^ r * ((1 - p) * ∏ i, β i))
        = (prodAlpha α + prodBeta β) * (p - collapsePoint α β) from
      balanced_odd_collapse hr hsum,
    mul_pow]
  ring

/-- **Paper `eq:balanced-collapse`, on the `n × n` form of `eq:candD`.**  The same identity
read on the Toeplitz determinant `det[c_{k+j-i}(p)]_{i,j=0}^{n-1}` in the deformed
coefficients — the form the recognition statements are phrased in.  `DualJacobiTrudi`
supplies the passage between the two forms.

`hd0` is the normalization `d_0 = 1` of `eq:SE-symbol`, `hf` is `eq:fAC`, and `hinit` is
the resultant evaluation `eq:terminal-resultant` at `n = R`. -/
theorem balanced_collapse_candCoeffZ (hr : Odd r) (hr0 : 0 < r)
    (α β : Fin r → F) (hα : ∀ i, 0 < α i) (hβ : ∀ j, 0 < β j) (d : ℕ → F) (p : F)
    (hd0 : d 0 = 1)
    (hf : (denomPoly β : PowerSeries F) * (1 - hSeries d) = (numerPoly α : PowerSeries F))
    (hinit : toeplitzMinor (candCoeffZ p d) r (r : ℤ) = terminalResultant α β * p ^ r)
    (j : ℕ) :
    toeplitzMinor (candCoeffZ p d) (r + j) (r : ℤ)
      = terminalResultant α β * (prodAlpha α + prodBeta β) ^ j * p ^ r
          * (p - collapsePoint α β) ^ j := by
  rw [toeplitzMinor_candCoeffZ, candMinor_eq_staircaseMinor p d hd0]
  refine balanced_collapse_staircaseMinor hr hr0 α β hα hβ d p hf ?_ j
  rw [← candMinor_eq_staircaseMinor p d hd0, ← toeplitzMinor_candCoeffZ]
  exact hinit

end Ordered

/-! ### The two witnesses of `prop:no-Markov`

`D₁(z) = ((1+z)/(1-z))^k` has every `α_i = β_j = 1`; `D₂(z) = (1+z)^k/((1-2z)(1-z)^{k-1})`
has every `α_i = 1` and one pole parameter `2` among `k-1` ones.  Both are balanced, so
`R = k`, and their terminal points are `1/2` and `2/3`. -/

/-- The parameter family of `D₁(z) = ((1+z)/(1-z))^k`, on both sides. -/
def cayleyParams (k : ℕ) : Fin k → F := fun _ => 1

/-- The pole parameters of `D₂(z) = (1+z)^k/((1-2z)(1-z)^{k-1})`: one `2` and `k-1` ones. -/
def shiftedPoleParams (m : ℕ) : Fin (m + 1) → F := Fin.cons 2 (fun _ => 1)

@[simp] theorem prodAlpha_cayleyParams (k : ℕ) : prodAlpha (cayleyParams (F := F) k) = 1 := by
  simp [prodAlpha, cayleyParams]

@[simp] theorem prodBeta_cayleyParams (k : ℕ) : prodBeta (cayleyParams (F := F) k) = 1 := by
  simp [prodBeta, cayleyParams]

@[simp] theorem prodBeta_shiftedPoleParams (m : ℕ) :
    prodBeta (shiftedPoleParams (F := F) m) = 2 := by
  rw [prodBeta, shiftedPoleParams, Fin.prod_cons]
  simp

/-- `K_{A,C} = 2^{k²}` for the first witness. -/
theorem terminalResultant_cayley (k : ℕ) :
    terminalResultant (cayleyParams (F := F) k) (cayleyParams k) = 2 ^ (k * k) := by
  simp only [terminalResultant, cayleyParams, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, ← pow_mul]
  norm_num

/-- `K_{A,C} = 3^k 2^{k(k-1)}` for the second witness, written at `k = m+1`. -/
theorem terminalResultant_shiftedPole (m : ℕ) :
    terminalResultant (cayleyParams (F := F) (m + 1)) (shiftedPoleParams m)
      = 3 ^ (m + 1) * 2 ^ ((m + 1) * m) := by
  have h : ∀ j : Fin (m + 1),
      (∏ _i : Fin (m + 1), ((cayleyParams (F := F) (m + 1)) _i + (shiftedPoleParams m) j))
        = (1 + shiftedPoleParams (F := F) m j) ^ (m + 1) := by
    intro j
    simp only [cayleyParams, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have h0 : shiftedPoleParams (F := F) m 0 = 2 := by rw [shiftedPoleParams, Fin.cons_zero]
  have hs : ∀ i : Fin m, shiftedPoleParams (F := F) m i.succ = 1 := by
    intro i; rw [shiftedPoleParams, Fin.cons_succ]
  rw [terminalResultant, Finset.prod_congr rfl fun j _ => h j, Fin.prod_univ_succ, h0]
  simp only [hs]
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul]
  norm_num

section OrderedWitness

variable [LinearOrder F] [IsStrictOrderedRing F]

theorem cayleyParams_pos (k : ℕ) (i : Fin k) : 0 < cayleyParams (F := F) k i := zero_lt_one

theorem shiftedPoleParams_pos (m : ℕ) (j : Fin (m + 1)) :
    0 < shiftedPoleParams (F := F) m j := by
  refine Fin.cases ?_ (fun j => ?_) j
  · rw [shiftedPoleParams, Fin.cons_zero]; norm_num
  · rw [shiftedPoleParams, Fin.cons_succ]; norm_num

/-- The first witness collapses at `p_* = 1/2`. -/
theorem collapsePoint_cayley (k : ℕ) :
    collapsePoint (cayleyParams (F := F) k) (cayleyParams k) = 1 / 2 := by
  rw [collapsePoint, prodAlpha_cayleyParams, prodBeta_cayleyParams]
  norm_num

/-- The second witness collapses at `p_* = 2/3`. -/
theorem collapsePoint_shiftedPole (m : ℕ) :
    collapsePoint (cayleyParams (F := F) (m + 1)) (shiftedPoleParams m) = 2 / 3 := by
  rw [collapsePoint, prodAlpha_cayleyParams, prodBeta_shiftedPoleParams]
  norm_num

/-- Regression against the exact values of `prop:no-Markov` at `k = 3`: `K_{A,C} = 512`,
`A_* + B_* = 2`, `p_* = 1/2` for `D₁(z) = ((1+z)/(1-z))^3`. -/
theorem cayley_three_values :
    terminalResultant (cayleyParams (F := F) 3) (cayleyParams 3) = 512
      ∧ prodAlpha (cayleyParams (F := F) 3) + prodBeta (cayleyParams (F := F) 3) = 2
      ∧ collapsePoint (cayleyParams (F := F) 3) (cayleyParams 3) = 1 / 2 := by
  refine ⟨?_, ?_, collapsePoint_cayley 3⟩
  · rw [terminalResultant_cayley]; norm_num
  · rw [prodAlpha_cayleyParams, prodBeta_cayleyParams]; norm_num

/-- Regression against the exact values of `prop:no-Markov` at `k = 3`: `K_{A,C} = 1728`,
`A_* + B_* = 3`, `p_* = 2/3` for `D₂(z) = (1+z)^3/((1-2z)(1-z)^2)`. -/
theorem shiftedPole_three_values :
    terminalResultant (cayleyParams (F := F) 3) (shiftedPoleParams 2) = 1728
      ∧ prodAlpha (cayleyParams (F := F) 3) + prodBeta (shiftedPoleParams (F := F) 2) = 3
      ∧ collapsePoint (cayleyParams (F := F) 3) (shiftedPoleParams 2) = 2 / 3 := by
  refine ⟨?_, ?_, collapsePoint_shiftedPole 2⟩
  · refine (terminalResultant_shiftedPole 2).trans ?_; norm_num
  · rw [prodAlpha_cayleyParams, prodBeta_shiftedPoleParams]; norm_num

/-- **`eq:balanced-collapse` at the first witness of `prop:no-Markov`.**
`𝒟_{n,3}(p) = 512 · 2^{n-3} p^3 (p - 1/2)^{n-3}` for `D₁(z) = ((1+z)/(1-z))^3`. -/
theorem cayley_three_collapse (d : ℕ → F) (p : F) (hd0 : d 0 = 1)
    (hf : (denomPoly (cayleyParams (F := F) 3) : PowerSeries F) * (1 - hSeries d)
      = (numerPoly (cayleyParams (F := F) 3) : PowerSeries F))
    (hinit : toeplitzMinor (candCoeffZ p d) 3 (3 : ℤ) = 512 * p ^ 3) (j : ℕ) :
    toeplitzMinor (candCoeffZ p d) (3 + j) (3 : ℤ)
      = 512 * 2 ^ j * p ^ 3 * (p - 1 / 2) ^ j := by
  obtain ⟨hK, hsum, hp⟩ := cayley_three_values (F := F)
  have h := balanced_collapse_candCoeffZ (F := F) (r := 3) (by decide) (by norm_num)
    (cayleyParams 3) (cayleyParams 3) (cayleyParams_pos 3) (cayleyParams_pos 3) d p hd0 hf
    (by rw [hK]; exact hinit) j
  rw [hK, hsum, hp] at h
  exact h

/-- **`eq:balanced-collapse` at the second witness of `prop:no-Markov`.**
`𝒟_{n,3}(p) = 1728 · 3^{n-3} p^3 (p - 2/3)^{n-3}` for `D₂(z) = (1+z)^3/((1-2z)(1-z)^2)`. -/
theorem shiftedPole_three_collapse (d : ℕ → F) (p : F) (hd0 : d 0 = 1)
    (hf : (denomPoly (shiftedPoleParams (F := F) 2) : PowerSeries F) * (1 - hSeries d)
      = (numerPoly (cayleyParams (F := F) 3) : PowerSeries F))
    (hinit : toeplitzMinor (candCoeffZ p d) 3 (3 : ℤ) = 1728 * p ^ 3) (j : ℕ) :
    toeplitzMinor (candCoeffZ p d) (3 + j) (3 : ℤ)
      = 1728 * 3 ^ j * p ^ 3 * (p - 2 / 3) ^ j := by
  obtain ⟨hK, hsum, hp⟩ := shiftedPole_three_values (F := F)
  have h := balanced_collapse_candCoeffZ (F := F) (r := 3) (by decide) (by norm_num)
    (cayleyParams 3) (shiftedPoleParams 2) (cayleyParams_pos 3) (shiftedPoleParams_pos 2) d p
    hd0 hf (by rw [hK]; exact hinit) j
  rw [hK, hsum, hp] at h
  exact h

end OrderedWitness

end TerminalResultant

/-! ## Endpoint weights (`cor:atomic-compactification`)

The multiplicity `δ_0(n,k)` of the endpoint atom is a sum of `k - b` ceilings, each of
which grows like `n/(a-b)`; dividing by `n - k` and letting `n → ∞` gives the atom mass
`θ_0 = (k-b)/(a-b)` of `eq:atomic-measure`.  The proof is a squeeze between a ceiling's
argument and its argument plus one, so no measure theory enters.

The count the density runs on is proved in `EndpointMultiplicity`: for a finite symbol
`eq:SE-symbol` of numerator-dominant type with `k ≤ a`, the multiplicity of `p = 0` as a
zero of `P_{n,k}` is exactly `δ_0(n,k)`.  So the sum of ceilings below is not an
abstraction the paper quotes — `delta0_cast_eq_sum` identifies it with `Packing.delta0`,
and `tendsto_normPoly_rootMultiplicity_density` runs the whole chain from the
multiplicity to `θ_0`.

**Two clauses of `cor:atomic-compactification` are not proved here.**

* The **absolute continuity** of the residual `μ^cont_{f,k}`.  The paper attributes it to
  the Delvaux–Duits decomposition, and nothing here bears on it.
* The **existence** of the limiting measure `μ_{f,k}` and the identification
  `eq:atomic-measure` itself.

**Scope.**  The corollary is stated for fixed odd `k < R`; its `θ_0` branch carries the
side conditions `a > b` and `k > b`.  What is proved here is wider in one direction and
silent in another.  `tendsto_theta_zero` assumes `b < a` and `b ≤ k`, so it covers
`k = b` as well, where both the formula and the "otherwise" branch give `0`.  Neither
`k` odd nor `k < R` enters the limit: they are hypotheses on the *input*, fixing what
`δ_0(n,k)` counts.  `k < R` reappears below in `omega_pos`, which is the one statement
here that needs it. -/

section Density

open Filter Topology

private theorem div_le_div_pos_right {x y d : ℝ} (h : x ≤ y) (hd : 0 < d) : x / d ≤ y / d := by
  rw [div_eq_mul_inv, div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_right h (inv_pos.mpr hd).le

private theorem tendsto_sub_const_atTop (k : ℕ) :
    Tendsto (fun n : ℕ => (n : ℝ) - k) atTop atTop := by
  simpa [sub_eq_add_neg] using
    Filter.tendsto_atTop_add_const_right atTop (-(k : ℝ)) tendsto_natCast_atTop_atTop

private theorem tendsto_const_div_sub (k : ℕ) (c : ℝ) :
    Tendsto (fun n : ℕ => c / ((n : ℝ) - k)) atTop (𝓝 0) := by
  have h := (tendsto_sub_const_atTop k).inv_tendsto_atTop
  simpa [div_eq_mul_inv] using h.const_mul c

/-- The ratio `(n - c)/(n - k)` tends to `1`. -/
private theorem tendsto_ratio (k : ℕ) (c : ℝ) :
    Tendsto (fun n : ℕ => ((n : ℝ) - c) / ((n : ℝ) - k)) atTop (𝓝 1) := by
  have h : Tendsto (fun n : ℕ => 1 + ((k : ℝ) - c) / ((n : ℝ) - k)) atTop (𝓝 (1 + 0)) :=
    tendsto_const_nhds.add (tendsto_const_div_sub k ((k : ℝ) - c))
  rw [add_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop k] with n hn
  have hne : ((n : ℝ) - k) ≠ 0 := by
    have : (k : ℝ) < n := by exact_mod_cast hn
    linarith
  field_simp
  ring

/-- One ceiling term of the endpoint multiplicity, divided by `n - k`, tends to
`1/(a-b)`. -/
theorem tendsto_ceil_term {a b k : ℕ} (hab : b < a) (j : ℕ) :
    Tendsto (fun n : ℕ => (⌈((n : ℝ) - a - j + 1) / ((a : ℝ) - b)⌉ : ℝ) / ((n : ℝ) - k))
      atTop (𝓝 (1 / ((a : ℝ) - b))) := by
  have hba : (b : ℝ) < a := by exact_mod_cast hab
  have hD : (0 : ℝ) < (a : ℝ) - b := by linarith
  set c : ℝ := (a : ℝ) + j - 1 with hc
  have hxn : ∀ n : ℕ, ((n : ℝ) - a - j + 1) / ((a : ℝ) - b) = ((n : ℝ) - c) / ((a : ℝ) - b) := by
    intro n; rw [hc]; ring_nf
  -- lower envelope
  have hlow : Tendsto (fun n : ℕ => (((n : ℝ) - c) / ((a : ℝ) - b)) / ((n : ℝ) - k))
      atTop (𝓝 (1 / ((a : ℝ) - b))) := by
    have h := (tendsto_ratio k c).const_mul (1 / ((a : ℝ) - b))
    rw [mul_one] at h
    refine h.congr fun n => ?_
    field_simp
  -- upper envelope
  have hhigh : Tendsto
      (fun n : ℕ => (((n : ℝ) - c) / ((a : ℝ) - b)) / ((n : ℝ) - k) + 1 / ((n : ℝ) - k))
      atTop (𝓝 (1 / ((a : ℝ) - b))) := by
    have h := hlow.add (tendsto_const_div_sub k 1)
    rwa [add_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hhigh ?_ ?_
  · filter_upwards [eventually_gt_atTop k] with n hn
    have hpos : (0 : ℝ) < (n : ℝ) - k := by
      have : (k : ℝ) < n := by exact_mod_cast hn
      linarith
    rw [hxn n]
    exact div_le_div_pos_right (Int.le_ceil _) hpos
  · filter_upwards [eventually_gt_atTop k] with n hn
    have hpos : (0 : ℝ) < (n : ℝ) - k := by
      have : (k : ℝ) < n := by exact_mod_cast hn
      linarith
    rw [hxn n, ← add_div]
    exact div_le_div_pos_right (Int.ceil_lt_add_one _).le hpos

/-- **Paper `cor:atomic-compactification`, the `θ_0` weight.**  Dividing the sum of
`k - b` ceilings that `eq:delta0` evaluates `δ_0(n,k)` to by `n - k` and letting
`n → ∞` gives `(k-b)/(a-b)`.  `tendsto_delta0_density` is this limit stated on
`Packing.delta0` itself. -/
theorem tendsto_delta_zero_density {a b k : ℕ} (hab : b < a) (hbk : b ≤ k) :
    Tendsto
      (fun n : ℕ =>
        (∑ j ∈ Finset.Icc 1 (k - b), (⌈((n : ℝ) - a - j + 1) / ((a : ℝ) - b)⌉ : ℝ))
          / ((n : ℝ) - k))
      atTop (𝓝 (((k : ℝ) - b) / ((a : ℝ) - b))) := by
  have hsum : Tendsto
      (fun n : ℕ => ∑ j ∈ Finset.Icc 1 (k - b),
        (⌈((n : ℝ) - a - j + 1) / ((a : ℝ) - b)⌉ : ℝ) / ((n : ℝ) - k))
      atTop (𝓝 (∑ _j ∈ Finset.Icc 1 (k - b), 1 / ((a : ℝ) - b))) :=
    tendsto_finsetSum _ fun j _ => tendsto_ceil_term hab j
  have hval : (∑ _j ∈ Finset.Icc 1 (k - b), 1 / ((a : ℝ) - b))
      = ((k : ℝ) - b) / ((a : ℝ) - b) := by
    rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
    have h : ((k - b + 1 - 1 : ℕ) : ℝ) = (k : ℝ) - b := by
      have hkb : k - b + 1 - 1 = k - b := by omega
      rw [hkb]
      have : (b : ℝ) ≤ k := by exact_mod_cast hbk
      push_cast [Nat.cast_sub hbk]
      ring
    rw [h]
    ring
  rw [← hval]
  refine hsum.congr fun n => ?_
  rw [Finset.sum_div]

/-- **Paper `cor:atomic-compactification`, the `θ_1` weight.**  The two multiplicities are
the same expression with `a` and `b` exchanged, so this is `tendsto_delta_zero_density`
read at the transposed pair. -/
theorem tendsto_delta_one_density {a b k : ℕ} (hab : a < b) (hak : a ≤ k) :
    Tendsto
      (fun n : ℕ =>
        (∑ j ∈ Finset.Icc 1 (k - a), (⌈((n : ℝ) - b - j + 1) / ((b : ℝ) - a)⌉ : ℝ))
          / ((n : ℝ) - k))
      atTop (𝓝 (((k : ℝ) - a) / ((b : ℝ) - a))) :=
  tendsto_delta_zero_density (a := b) (b := a) hab hak

/-! ### The weights in the paper's own notation

`eq:atomic-measure` writes the two endpoint masses piecewise.  Carrying the cases in the
definition rather than in the hypotheses is what makes `θ_0`, `θ_1` and `ω_k` objects one
can state facts about at every `(a, b, k)`, including the strata where they vanish. -/

/-- Paper `cor:atomic-compactification` — the endpoint weight `θ_0` of
`eq:atomic-measure`, `(k-b)/(a-b)` when `a > b` and `k > b`, and `0` otherwise. -/
noncomputable def theta0 (a b k : ℕ) : ℝ :=
  if b < a ∧ b < k then ((k : ℝ) - b) / ((a : ℝ) - b) else 0

/-- Paper `cor:atomic-compactification` — the endpoint weight `θ_1` of
`eq:atomic-measure`, `(k-a)/(b-a)` when `b > a` and `k > a`, and `0` otherwise. -/
noncomputable def theta1 (a b k : ℕ) : ℝ :=
  if a < b ∧ a < k then ((k : ℝ) - a) / ((b : ℝ) - a) else 0

theorem theta0_of_lt {a b k : ℕ} (hab : b < a) (hbk : b < k) :
    theta0 a b k = ((k : ℝ) - b) / ((a : ℝ) - b) := ite_eq_left ⟨hab, hbk⟩

theorem theta1_of_lt {a b k : ℕ} (hab : a < b) (hak : a < k) :
    theta1 a b k = ((k : ℝ) - a) / ((b : ℝ) - a) := ite_eq_left ⟨hab, hak⟩

theorem theta0_eq_zero_of_le {a b k : ℕ} (h : a ≤ b) : theta0 a b k = 0 :=
  ite_eq_right fun hc => absurd hc.1 (by omega)

theorem theta0_eq_zero_of_le_rank {a b k : ℕ} (h : k ≤ b) : theta0 a b k = 0 :=
  ite_eq_right fun hc => absurd hc.2 (by omega)

theorem theta1_eq_zero_of_le {a b k : ℕ} (h : b ≤ a) : theta1 a b k = 0 :=
  ite_eq_right fun hc => absurd hc.1 (by omega)

theorem theta1_eq_zero_of_le_rank {a b k : ℕ} (h : k ≤ a) : theta1 a b k = 0 :=
  ite_eq_right fun hc => absurd hc.2 (by omega)

theorem theta0_nonneg (a b k : ℕ) : 0 ≤ theta0 a b k := by
  rw [theta0]
  split_ifs with h
  · have h1 : (b : ℝ) ≤ k := by exact_mod_cast h.2.le
    have h2 : (b : ℝ) < a := by exact_mod_cast h.1
    exact div_nonneg (by linarith) (by linarith)
  · exact le_rfl

theorem theta1_nonneg (a b k : ℕ) : 0 ≤ theta1 a b k := theta0_nonneg b a k

/-- **At most one endpoint carries an atom.**  The two branches of `eq:atomic-measure`
ask for `a > b` and `b > a`, which cannot both hold. -/
theorem theta0_eq_zero_or_theta1_eq_zero (a b k : ℕ) :
    theta0 a b k = 0 ∨ theta1 a b k = 0 := by
  rcases le_or_gt a b with h | h
  · exact Or.inl (theta0_eq_zero_of_le h)
  · exact Or.inr (theta1_eq_zero_of_le h.le)

/-- **The `a = b` case `prop:no-Markov` uses.**  On a balanced stratum both endpoint
weights vanish. -/
theorem theta_eq_zero_of_balanced {a b k : ℕ} (h : a = b) :
    theta0 a b k = 0 ∧ theta1 a b k = 0 :=
  ⟨theta0_eq_zero_of_le h.le, theta1_eq_zero_of_le h.ge⟩

/-- **Paper `cor:atomic-compactification`, the `θ_0` weight.**  Under the corollary's
hypotheses the density of the endpoint multiplicity is `θ_0` as `eq:atomic-measure`
defines it.  Stated at `b ≤ k` rather than the corollary's `k > b`: at `k = b` both the
formula and the "otherwise" branch give `0`, so the wider range costs nothing. -/
theorem tendsto_theta_zero {a b k : ℕ} (hab : b < a) (hbk : b ≤ k) :
    Tendsto
      (fun n : ℕ =>
        (∑ j ∈ Finset.Icc 1 (k - b), (⌈((n : ℝ) - a - j + 1) / ((a : ℝ) - b)⌉ : ℝ))
          / ((n : ℝ) - k))
      atTop (𝓝 (theta0 a b k)) := by
  have hval : theta0 a b k = ((k : ℝ) - b) / ((a : ℝ) - b) := by
    rcases eq_or_lt_of_le hbk with h | h
    · rw [theta0_eq_zero_of_le_rank h.ge, ← h]
      simp
    · exact theta0_of_lt hab h
  rw [hval]
  exact tendsto_delta_zero_density hab hbk

/-- **Paper `cor:atomic-compactification`, the `θ_1` weight.** -/
theorem tendsto_theta_one {a b k : ℕ} (hab : a < b) (hak : a ≤ k) :
    Tendsto
      (fun n : ℕ =>
        (∑ j ∈ Finset.Icc 1 (k - a), (⌈((n : ℝ) - b - j + 1) / ((b : ℝ) - a)⌉ : ℝ))
          / ((n : ℝ) - k))
      atTop (𝓝 (theta1 a b k)) :=
  tendsto_theta_zero (a := b) (b := a) hab hak

/-- Below the terminal rank the endpoint atom is not all of the mass: `θ_0 < 1` when
`k < a`. -/
theorem theta0_lt_one {a b k : ℕ} (hka : k < a) : theta0 a b k < 1 := by
  rw [theta0]
  split_ifs with h
  · have hba : (b : ℝ) < a := by exact_mod_cast h.1
    rw [div_lt_one (by linarith)]
    have : (k : ℝ) < a := by exact_mod_cast hka
    linarith
  · exact zero_lt_one

theorem theta1_lt_one {a b k : ℕ} (hkb : k < b) : theta1 a b k < 1 :=
  theta0_lt_one (a := b) (b := a) hkb

/-- **Paper `eq:atomic-measure` — the continuous mass `ω_k = 1 - θ_0 - θ_1` is
positive.**  This is the one statement here that consumes the corollary's hypothesis
`k < R`: at `k = R` the terminal stratum takes over and the mass collapses onto a point,
which is `eq:balanced-collapse` above. -/
theorem omega_pos {a b k : ℕ} (hk : k < max a b) :
    0 < 1 - theta0 a b k - theta1 a b k := by
  rcases lt_trichotomy a b with h | h | h
  · rw [theta0_eq_zero_of_le h.le]
    have := theta1_lt_one (a := a) (b := b) (k := k) (by omega)
    linarith
  · obtain ⟨h0, h1⟩ := theta_eq_zero_of_balanced (k := k) h
    rw [h0, h1]
    norm_num
  · rw [theta1_eq_zero_of_le h.le]
    have := theta0_lt_one (a := a) (b := b) (k := k) (by omega)
    linarith

/-- **Paper §5.3, the atom the fugacity compactification recovers.**  For
`D(z) = (1+z)^a`, where `b = 0` and `R = a`, the rank-one endpoint weight is
`θ_0 = 1/a`.  This is a nonzero instance, so the weights above are not vacuously zero. -/
theorem theta0_pure_numerator {a : ℕ} (ha : 0 < a) : theta0 a 0 1 = 1 / (a : ℝ) := by
  rw [theta0_of_lt (by omega) (by omega)]
  norm_num

/-- **Paper `prop:no-Markov`.**  On a balanced stratum the whole mass is continuous,
`ω_k = 1`, which is what makes each witness measure a probability measure on `(0,1)`. -/
theorem omega_eq_one_of_balanced {a b k : ℕ} (h : a = b) :
    1 - theta0 a b k - theta1 a b k = 1 := by
  obtain ⟨h0, h1⟩ := theta_eq_zero_of_balanced (k := k) h
  rw [h0, h1]
  ring

/-! ### The count itself

`eq:delta0` is `Packing.delta0`, and `EndpointMultiplicity` proves it *is* the
multiplicity of `p = 0` as a zero of `P_{n,k}`.  The bridge below carries the
`Int` ceilings of the closed form to the real ceilings the density argument
runs on, so the two weights become statements about the count rather than about
an abstract sum. -/

section Count

open Filter Topology

/-- `eq:delta0` read over `ℝ`.  `Packing.ceilDivInt` is a `ℚ`-ceiling of an
integer quotient; `Rat.ceil_cast` moves it to `ℝ` term by term.  The `k = b`
edge is covered too, where both sides are empty sums. -/
theorem delta0_cast_eq_sum {a b k : ℕ} (n : ℕ) (hab : b < a) (hbk : b ≤ k) :
    ((Packing.delta0 n k a b : ℤ) : ℝ)
      = ∑ j ∈ Finset.Icc 1 (k - b), (⌈((n : ℝ) - a - j + 1) / ((a : ℝ) - b)⌉ : ℝ) := by
  rcases eq_or_lt_of_le hbk with h | hbk'
  · rw [Packing.delta0, ite_eq_right (by omega : ¬(b < a ∧ b < k))]
    have : k - b = 0 := by omega
    simp [this]
  · rw [Packing.delta0, ite_eq_left ⟨hab, hbk'⟩]
    push_cast
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Packing.ceilDivInt, ← Rat.ceil_cast (α := ℝ)]
    push_cast
    ring_nf

/-- **`cor:atomic-compactification`, the `θ_0` weight, on the multiplicity.**
`δ_0(n,k)/(n-k) → θ_0`, with `δ_0` the closed form of `eq:delta0` rather than an
unnamed sum. -/
theorem tendsto_delta0_density {a b k : ℕ} (hab : b < a) (hbk : b ≤ k) :
    Tendsto (fun n : ℕ => ((Packing.delta0 n k a b : ℤ) : ℝ) / ((n : ℝ) - k))
      atTop (𝓝 (theta0 a b k)) := by
  have h := tendsto_theta_zero hab hbk
  refine h.congr fun n => ?_
  rw [delta0_cast_eq_sum n hab hbk]

/-- The transposed reading of `tendsto_delta0_density`. -/
theorem tendsto_delta1_density {a b k : ℕ} (hab : a < b) (hak : a ≤ k) :
    Tendsto (fun n : ℕ => ((Packing.delta1 n k a b : ℤ) : ℝ) / ((n : ℝ) - k))
      atTop (𝓝 (theta1 a b k)) := by
  have h := tendsto_delta0_density (a := b) (b := a) hab hak
  refine h.congr fun n => ?_
  rw [Packing.delta0, Packing.delta1]

/-- **`cor:atomic-compactification`, the `θ_0` weight, on the order of vanishing
of `P_{n,k}` at the origin.**  For a finite symbol `eq:SE-symbol` of
numerator-dominant type with `k ≤ a`, the multiplicity of `p = 0` as a zero of
the normalized staircase polynomial `eq:Pnk`, divided by `n - k`, converges to
`θ_0 = (k-b)/(a-b)`.  Nothing here is quoted: the count is
`EndpointMultiplicity.rootMultiplicity_of_eq_X_pow_mul` and the density is
`tendsto_delta0_density`. -/
theorem tendsto_normPoly_rootMultiplicity_density {d : ℕ → ℝ} {b a k : ℕ} {β α : ℕ → ℝ}
    (hd : ∀ j, d j = Shields.superHom b a j β α) (hd0 : d 0 = 1)
    (hab : b < a) (hbk : b ≤ k) (hka : k ≤ a)
    (hβ : ∀ i, i < b → 0 < β i) (hα : ∀ i, i < a → 0 < α i)
    (Q : ℕ → Polynomial ℝ)
    (hQ : ∀ n, EndpointMultiplicity.candPoly d k n = Polynomial.X ^ k * Q n) :
    Tendsto (fun n : ℕ => (((Q n).rootMultiplicity 0 : ℕ) : ℝ) / ((n : ℝ) - k))
      atTop (𝓝 (theta0 a b k)) := by
  refine (tendsto_delta0_density hab hbk).congr' ?_
  filter_upwards [eventually_ge_atTop k] with n hn
  have hmul : (Q n).rootMultiplicity 0 = (Packing.delta0 n k a b).toNat :=
    EndpointMultiplicity.rootMultiplicity_of_eq_X_pow_mul hd hd0 hn hab.le hka hβ hα (hQ n)
  rw [hmul]
  congr 1
  rw [← Int.cast_natCast, Int.toNat_of_nonneg (Packing.delta0_nonneg n k a b hn)]

end Count

end Density

end EdreiRecon
