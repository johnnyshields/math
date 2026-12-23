/-
# Terminal hook rank and the Casorati scaling law

Formalizes `shields-2026-edrei-spectral-classification.tex`, §10 «Rational hook
compactification» (`sec:rational`, `thm:terminal-rank`, `cor:atomic-compactification`)
and Appendix B (`prop:app-terminal-factorization`).

At the terminal rank `R = max(a,b)` the staircase determinant `eq:dualJT-main` is an
`R × R` window of the coefficient sequence of `F_p = C/H_p`, and that sequence obeys
the order-`R` linear recurrence carried by the coefficients of `H_p` exactly beyond
the degree of `C`.  The route taken here is elementary — a Casoratian of a linear
recurrence scales by a fixed ring element at each step — and replaces the paper's
rectangular Berele–Regev factorization.

* `casoratian_succ`: over any commutative ring, if `∑_{u=0}^{r} h_u B_{m-u} = 0` for
  every `m > N` with `h_0 = 1`, then the windows `W_n = det[B_{n-i+j}]_{i,j=1}^{r}`
  satisfy `W_{n+1} = (-1)^r h_r W_n` for `n ≥ N`.  One row replacement and one row
  cycle; the sign is that of an `r`-cycle.
* `casoratian_add_nat`: the geometric consequence `W_{N+j} = ((-1)^r h_r)^j W_N`.
* `staircaseMinor_eq_casoratian`: the paper's `𝒟_{n,k}` is such a window.
* `terminal_casoratian_succ`, `terminal_casoratian_pow`, `terminal_factorization`:
  the rational instance, with `H_p = (1-p)C + pA`, `h_r = ℓ(p) = (1-p)C_R + pA_R`
  and any anchor `b ≥ deg C`.  Together with the initial value
  `𝒟_{b,R}(p) = K_{A,C} p^b` this is `eq:terminal-general`; that initial value is a
  hypothesis of `terminal_factorization`, not proved here.
* `exists_pencil_kernel`: the hypothesis `H_p F = C` is inhabited whenever
  `A(0) = C(0) = 1`, so nothing downstream of it is vacuous.
* `ratSymbol`, `ratSymbol_spec`, `pencilPolyDenom_mul_pencilInv`: the bridge from
  the polynomial pair `(A, C)` to the `Base` parametrization by `d`.  With
  `f = A/C` the pencil denominator of `Base` is `H_p/C`, so `H_p · pencilInv = C`
  and the abstract `F` above is the paper's own `F_p`.  `ratSymbol A C` is the `d`
  that realizes a given `(A, C)`.
* `terminal_staircaseMinor`, `terminal_candMinor`: `eq:terminal-general` stated on
  the paper's `𝒟_{n,k}` of `eq:dualJT-main` and on the `n × n` Toeplitz form
  `eq:candD`, no longer on an abstract sequence.
* `terminal_staircaseMinor_rational` and its `_numer` / `_denom` / `_balanced`
  specializations: the same, in the root coordinates `α, β` of `thm:terminal-rank`.
* `numerPoly_coeff_top`, `denomPoly_coeff_top`: `[t^a]A = (-1)^a A_*`, `[t^b]C = B_*`.
* `ell_case_numer`, `ell_case_denom`, `ell_case_balanced`: the three consequences of
  `thm:terminal-rank`, as identities for `(-1)^R ℓ(p)`; `terminal_case_numer`,
  `terminal_case_denom`, `terminal_case_balanced` print them as the paper does.
* `balanced_odd_collapse`, `pStar_mem_Ioo`: `eq:balanced-collapse` and
  `p_* = B_*/(A_*+B_*) ∈ (0,1)` for odd `R`.
* `balanced_even_pos`: for even `R` the affine factor of `eq:balanced-terminal-full`
  is strictly positive on `[0,1]`; `balanced_even_root_gt_one` and
  `balanced_even_root_neg` place its single zero outside `[0,1]`.
* `tendsto_delta_zero_density`, `tendsto_delta_one_density`: the endpoint densities
  `θ_0 = (k-b)/(a-b)` and `θ_1 = (k-a)/(b-a)` of `cor:atomic-compactification`, as
  the limits of `δ_0(n,k)/(n-k)` and `δ_1(n,k)/(n-k)`.

Sorry-free.
-/
import EdreiClass.Base
import EdreiClass.StaircaseLink

open scoped BigOperators
open PowerSeries

namespace EdreiClass

/-! ## The Casorati window of a linear recurrence

Nothing here knows about pencils.  A sequence indexed by `ℤ` — so the paper's
convention `B_m = 0` for `m < 0` is carried by the sequence rather than by the
determinant — obeying one linear recurrence past a threshold has windows that
scale by a single ring element. -/

section Casoratian

variable {S : Type*} [CommRing S]

/-- The length-`r` window `(B_s, B_{s+1}, …, B_{s+r-1})` starting at `s`. -/
def casoRow (B : ℤ → S) (r : ℕ) (s : ℤ) : Fin r → S := fun j => B (s + (j : ℕ))

/-- Paper `eq:dualJT-main` — the `r × r` Casorati window
`W_n = det[B_{n-i+j}]_{i,j=1}^{r}`.  Indices are zero-based here, which leaves
`n - i + j` unchanged: the paper's `i, j = 1..r` shifts both by one. -/
noncomputable def casoratian (B : ℤ → S) (r : ℕ) (n : ℤ) : S :=
  (Matrix.of fun i : Fin r => casoRow B r (n - (i : ℕ))).det

theorem casoratian_eq_det (B : ℤ → S) (r : ℕ) (n : ℤ) :
    casoratian B r n = (Matrix.of fun i j : Fin r => B (n - (i : ℕ) + (j : ℕ))).det := rfl

/-- The recurrence read on whole windows: each component is the scalar recurrence
one index further along. -/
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

/-- Multilinearity of `det` in one row over an arbitrary index set: replacing a row
by a finite linear combination of arbitrary vectors expands the determinant. -/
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

/-- **Paper `prop:app-terminal-factorization`, the scaling step.**  For a sequence
obeying `∑_{u=0}^{r} h_u B_{m-u} = 0` at every `m > N`, with `h_0 = 1`, the Casorati
windows satisfy `W_{n+1} = (-1)^r h_r W_n` for every `n ≥ N`.

Replacing the new top row by the combination the recurrence supplies leaves every
term but one with a repeated row; the survivor is the previous window with its
bottom row cycled to the top, whence the sign of an `r`-cycle. -/
theorem casoratian_succ {B : ℤ → S} {h : ℕ → S} {r : ℕ} (hr : 0 < r) {N : ℤ}
    (h0 : h 0 = 1)
    (hrec : ∀ m : ℤ, N < m → ∑ u ∈ Finset.range (r + 1), h u * B (m - u) = 0)
    {n : ℤ} (hn : N ≤ n) :
    casoratian B r (n + 1) = (-1) ^ r * h r * casoratian B r n := by
  classical
  obtain ⟨m, rfl⟩ : ∃ m, r = m + 1 := ⟨r - 1, by omega⟩
  obtain ⟨M, hM⟩ : ∃ M : Matrix (Fin (m + 1)) (Fin (m + 1)) S,
      M = Matrix.of fun i : Fin (m + 1) => casoRow B (m + 1) (n + 1 - ((i : ℕ) : ℤ)) := ⟨_, rfl⟩
  have hMapp : ∀ i : Fin (m + 1), M i = casoRow B (m + 1) (n + 1 - ((i : ℕ) : ℤ)) := by
    intro i; rw [hM]; rfl
  have hMdet : casoratian B (m + 1) (n + 1) = M.det := by rw [hM]; rfl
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
  have hsign : casoratian B (m + 1) n
      = (-1 : S) ^ m * (M.updateRow 0 (casoRow B (m + 1) (n - (m : ℤ)))).det := by
    rw [casoratian, hperm, Matrix.det_permute, sign_finRotate]
    simp
  have hsq : ((-1 : S)) ^ m * (-1 : S) ^ m = 1 := by
    rw [← pow_add]; exact Even.neg_one_pow ⟨m, rfl⟩
  have hA' : (M.updateRow 0 (casoRow B (m + 1) (n - (m : ℤ)))).det
      = (-1 : S) ^ m * casoratian B (m + 1) n := by
    rw [hsign, ← mul_assoc, hsq, one_mul]
  rw [hMdet, hdet, hA']
  ring

/-- **Paper `eq:app-terminal-product`, geometric form.**  Iterating
`casoratian_succ`: `W_{n+j} = ((-1)^r h_r)^j W_n`. -/
theorem casoratian_add_nat {B : ℤ → S} {h : ℕ → S} {r : ℕ} (hr : 0 < r) {N : ℤ}
    (h0 : h 0 = 1)
    (hrec : ∀ m : ℤ, N < m → ∑ u ∈ Finset.range (r + 1), h u * B (m - u) = 0)
    {n : ℤ} (hn : N ≤ n) (j : ℕ) :
    casoratian B r (n + j) = ((-1) ^ r * h r) ^ j * casoratian B r n := by
  induction j with
  | zero => simp
  | succ j ih =>
      rw [show n + ((j + 1 : ℕ) : ℤ) = (n + (j : ℕ)) + 1 by push_cast; ring,
        casoratian_succ hr h0 hrec (by omega : N ≤ n + (j : ℕ)), ih]
      ring

end Casoratian

/-! ## The rational instance

`F_p = C/H_p` with `H_p = (1-p)C + pA` polynomial of degree at most `R = max(a,b)`
and `C` of degree `b`.  Then `H_p F_p = C` gives the exact order-`R` recurrence
`∑_{u=0}^{R} (H_p)_u B_{m-u} = C_m`, vanishing for `m > b`. -/

section Rational

variable {S : Type*} [CommRing S]

/-- Paper `eq:Hp` — the pencil denominator `H_p = (1-p)C + pA`. -/
noncomputable def pencilPolyDenom (A C : Polynomial S) (p : S) : Polynomial S :=
  Polynomial.C (1 - p) * C + Polynomial.C p * A

@[simp] theorem pencilPolyDenom_coeff (A C : Polynomial S) (p : S) (u : ℕ) :
    (pencilPolyDenom A C p).coeff u = (1 - p) * C.coeff u + p * A.coeff u := by
  rw [pencilPolyDenom, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul]

/-- Paper `thm:terminal-rank` — `ℓ(p) = [t^R] H_p = (1-p)C_R + pA_R`. -/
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
`A(0) = C(0) = 1`, so the hypothesis `H_p F = C` carried by the terminal theorems
below is inhabited rather than vacuous. -/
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

/-- The coefficient sequence of a power series, extended by zero to negative
indices — the paper's convention `B_m = 0` for `m < 0`. -/
noncomputable def psCoeff (F : PowerSeries S) : ℤ → S :=
  fun m => if 0 ≤ m then PowerSeries.coeff m.toNat F else 0

@[simp] theorem psCoeff_natCast (F : PowerSeries S) (m : ℕ) :
    psCoeff F (m : ℤ) = PowerSeries.coeff m F := by
  simp [psCoeff]

theorem psCoeff_of_neg (F : PowerSeries S) {m : ℤ} (hm : m < 0) : psCoeff F m = 0 := by
  rw [psCoeff, ite_eq_right (by omega)]

/-- The exact linear recurrence carried by a power-series product `H F = G` when `H`
is supported in degrees `≤ r`: the paper's `∑_{u=0}^{R} (H_p)_u B_{m-u} = C_m`. -/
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

/-- **Paper `prop:app-terminal-factorization`, the scaling step for a rational
symbol.**  With `H_p = (1-p)C + pA` and `F` the reciprocal kernel `F_p = C/H_p`, the
terminal windows scale by `(-1)^r ℓ(p)` from `n = deg C` onward. -/
theorem terminal_casoratian_succ {A C : Polynomial S} {p : S} {F : PowerSeries S} {r : ℕ}
    (hA0 : A.coeff 0 = 1) (hC0 : C.coeff 0 = 1)
    (hF : (pencilPolyDenom A C p : PowerSeries S) * F = (C : PowerSeries S))
    (hAr : A.natDegree ≤ r) (hCr : C.natDegree ≤ r) (hr : 0 < r)
    {n : ℤ} (hn : (C.natDegree : ℤ) ≤ n) :
    casoratian (psCoeff F) r (n + 1)
      = (-1) ^ r * ellCoeff A C p r * casoratian (psCoeff F) r n := by
  rw [ellCoeff_eq_coeff]
  refine casoratian_succ (h := fun u => (pencilPolyDenom A C p).coeff u) hr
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

/-- **Paper `eq:app-terminal-product`, structural form.**
`𝒟_{n₀+j,R}(p) = ((-1)^R ℓ(p))^j 𝒟_{n₀,R}(p)`, unconditional, from any anchor `n₀` at
or beyond `deg C`.  The paper anchors at `n₀ = b`, which is `deg C` when no `β_j`
vanishes and strictly beyond it otherwise. -/
theorem terminal_casoratian_pow {A C : Polynomial S} {p : S} {F : PowerSeries S} {r : ℕ}
    (hA0 : A.coeff 0 = 1) (hC0 : C.coeff 0 = 1)
    (hF : (pencilPolyDenom A C p : PowerSeries S) * F = (C : PowerSeries S))
    (hAr : A.natDegree ≤ r) (hCr : C.natDegree ≤ r) (hr : 0 < r)
    {n₀ : ℤ} (hn₀ : (C.natDegree : ℤ) ≤ n₀) (j : ℕ) :
    casoratian (psCoeff F) r (n₀ + j)
      = ((-1) ^ r * ellCoeff A C p r) ^ j * casoratian (psCoeff F) r n₀ := by
  rw [ellCoeff_eq_coeff]
  refine casoratian_add_nat (h := fun u => (pencilPolyDenom A C p).coeff u) hr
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

/-- **Paper `eq:terminal-general`.**  Given the initial value
`𝒟_{b,R}(p) = K_{A,C} p^b` of `eq:terminal-resultant`, the terminal staircase
determinant factors as `K_{A,C} p^b ((-1)^R ℓ(p))^{n-b}`.

The initial value is a hypothesis: it is the resultant evaluation
`K_{A,C} = ∏_j β_j^R A(-β_j^{-1})`, which this development does not prove. -/
theorem terminal_factorization {A C : Polynomial S} {p K : S} {F : PowerSeries S} {r b : ℕ}
    (hA0 : A.coeff 0 = 1) (hC0 : C.coeff 0 = 1)
    (hF : (pencilPolyDenom A C p : PowerSeries S) * F = (C : PowerSeries S))
    (hAr : A.natDegree ≤ r) (hCr : C.natDegree ≤ r) (hr : 0 < r) (hCb : C.natDegree ≤ b)
    (hinit : casoratian (psCoeff F) r (b : ℤ) = K * p ^ b) (j : ℕ) :
    casoratian (psCoeff F) r ((b : ℤ) + j)
      = K * p ^ b * ((-1) ^ r * ellCoeff A C p r) ^ j := by
  rw [terminal_casoratian_pow hA0 hC0 hF hAr hCr hr (by exact_mod_cast hCb) j, hinit]
  ring

/-! ### The paper's staircase determinant is such a window -/

/-- Paper `eq:dualJT-main` — `𝒟_{n,k}(p)` as built in `Base.Staircase` is the
Casorati window of the pencil coefficients, once the negative-index convention is
moved into the sequence. -/
theorem staircaseMinor_eq_casoratian (p : S) (d : ℕ → S) (k n : ℕ) :
    staircaseMinor p d k n = casoratian (psCoeff (pencilInv p d)) k (n : ℤ) := by
  rw [staircaseMinor, casoratian]
  congr 1
  ext i j
  rw [Matrix.of_apply, Matrix.of_apply, staircaseEntry, casoRow]
  by_cases hij : n + (j : ℕ) < (i : ℕ)
  · rw [ite_eq_left hij, psCoeff_of_neg _ (by omega)]
  · rw [ite_eq_right hij,
      show (n : ℤ) - ((i : ℕ) : ℤ) + ((j : ℕ) : ℤ) = ((n + (j : ℕ) - (i : ℕ) : ℕ) : ℤ) by omega,
      psCoeff_natCast]

/-! ### Leading coefficients of the factored numerator and denominator -/

/-- Paper `eq:rational-f` — `A(t) = ∏_{i=1}^{a}(1 - α_i t)`. -/
noncomputable def numerPoly {a : ℕ} (α : Fin a → S) : Polynomial S :=
  ∏ i, (1 - Polynomial.C (α i) * Polynomial.X)

/-- Paper `eq:rational-f` — `C(t) = ∏_{j=1}^{b}(1 + β_j t)`. -/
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

/-- Paper `thm:terminal-rank` — `[t^a]A = (-1)^a ∏_i α_i`. -/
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

/-- Paper `thm:terminal-rank` — `[t^b]C = ∏_j β_j`. -/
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

/-! ### The symbol of `eq:rational-f`, and its pencil kernel

The paper's symbol enters through the sequence `d`, with `f(t) = ∑_n (-1)^n d_n t^n` and
`pencilDenom p d = (1-p) + p f`.  On `eq:rational-f` that denominator is `H_p/C`, so its
inverse `F_p = pencilInv p d` satisfies `H_p F_p = C` — which is exactly the hypothesis
`terminal_factorization` runs on.  Everything in this block is an identification of the
two parametrizations; no new analysis. -/

theorem coe_pencilPolyDenom (A C : Polynomial S) (p : S) :
    ((pencilPolyDenom A C p : Polynomial S) : PowerSeries S)
      = (1 - PowerSeries.C p) * (C : PowerSeries S)
        + PowerSeries.C p * (A : PowerSeries S) := by
  rw [pencilPolyDenom, Polynomial.coe_add, Polynomial.coe_mul, Polynomial.coe_mul,
    Polynomial.coe_C, Polynomial.coe_C, map_sub, map_one]

/-- Paper `eq:rational-f` — for a symbol whose generating function is `A/C`, the pencil
denominator `1 - p h` of `Base.PencilRecurrence` is `H_p/C`, in the cleared form. -/
theorem coe_denom_mul_pencilDenom {A C : Polynomial S} {d : ℕ → S} (p : S)
    (hf : (C : PowerSeries S) * (1 - hSeries d) = (A : PowerSeries S)) :
    (C : PowerSeries S) * pencilDenom p d = (pencilPolyDenom A C p : PowerSeries S) := by
  have hCh : (C : PowerSeries S) * hSeries d = (C : PowerSeries S) - (A : PowerSeries S) := by
    rw [← hf]; ring
  rw [pencilDenom, coe_pencilPolyDenom]
  linear_combination (-PowerSeries.C p) * hCh

/-- **The hypothesis of `terminal_factorization`, discharged for a rational symbol.**
The reciprocal pencil is `F_p = C/H_p`, in the cleared form `H_p F_p = C`. -/
theorem pencilPolyDenom_mul_pencilInv {A C : Polynomial S} {d : ℕ → S} (p : S)
    (hf : (C : PowerSeries S) * (1 - hSeries d) = (A : PowerSeries S)) :
    (pencilPolyDenom A C p : PowerSeries S) * pencilInv p d = (C : PowerSeries S) := by
  rw [← coe_denom_mul_pencilDenom p hf, mul_assoc, pencilDenom_mul_pencilInv, mul_one]

/-- Paper `eq:rational-f` — the symbol of the rational pair `(A, C)`.  Its generating
function is `A/C`, obtained by inverting `C` as a power series; `C(0) = 1` makes the
inverse available and `A(0) = 1` normalizes `d_0 = 1`. -/
noncomputable def ratSymbol (A C : Polynomial S) : ℕ → S := fun n =>
  if n = 0 then 1
  else (-1) ^ (n + 1) *
    coeff n (1 - (A : PowerSeries S) * PowerSeries.invOfUnit (C : PowerSeries S) 1)

@[simp] theorem ratSymbol_zero (A C : Polynomial S) : ratSymbol A C 0 = 1 := ite_eq_left rfl

theorem constantCoeff_coe_of_coeff_zero {C : Polynomial S} (hC0 : C.coeff 0 = 1) :
    constantCoeff ((C : PowerSeries S)) = ((1 : Sˣ) : S) := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, Polynomial.coeff_coe, hC0, Units.val_one]

/-- `h = 1 - f` for the rational symbol: the defining coefficient identity of
`ratSymbol`, read back as an identity of power series.  Only `A(0) = 1` is needed; the
identity is an unfolding, and `C(0) = 1` enters where `invOfUnit` has to be an inverse. -/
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

/-- **`eq:rational-f` holds for `ratSymbol`.**  The class of rational symbols is
inhabited by an explicit construction, so nothing stated about it is vacuous. -/
theorem ratSymbol_spec {A C : Polynomial S} (hA0 : A.coeff 0 = 1) (hC0 : C.coeff 0 = 1) :
    (C : PowerSeries S) * (1 - hSeries (ratSymbol A C)) = (A : PowerSeries S) := by
  rw [hSeries_ratSymbol hA0, sub_sub_cancel, ← mul_assoc,
    mul_comm (C : PowerSeries S) (A : PowerSeries S), mul_assoc,
    PowerSeries.mul_invOfUnit _ 1 (constantCoeff_coe_of_coeff_zero hC0), mul_one]

/-- **Paper `eq:terminal-general`, on the paper's own determinant.**  For the rational
symbol of `eq:rational-f` and any anchor `b ≥ deg C`, the terminal staircase minor
`𝒟_{n,R}(p)` of `eq:dualJT-main` factors as `K_{A,C} p^b ((-1)^R ℓ(p))^{n-b}`.

The remaining hypothesis is the initial value `𝒟_{b,R}(p) = K_{A,C} p^b`, which is the
resultant evaluation `eq:terminal-resultant`; this development does not prove it. -/
theorem terminal_staircaseMinor {A C : Polynomial S} {p K : S} {r b : ℕ}
    (hA0 : A.coeff 0 = 1) (hC0 : C.coeff 0 = 1)
    (hAr : A.natDegree ≤ r) (hCr : C.natDegree ≤ r) (hr : 0 < r) (hCb : C.natDegree ≤ b)
    (hinit : staircaseMinor p (ratSymbol A C) r b = K * p ^ b) (j : ℕ) :
    staircaseMinor p (ratSymbol A C) r (b + j)
      = K * p ^ b * ((-1) ^ r * ellCoeff A C p r) ^ j := by
  rw [staircaseMinor_eq_casoratian] at hinit ⊢
  rw [show ((b + j : ℕ) : ℤ) = (b : ℤ) + (j : ℤ) by push_cast; ring]
  exact terminal_factorization hA0 hC0
    (pencilPolyDenom_mul_pencilInv p (ratSymbol_spec hA0 hC0)) hAr hCr hr hCb hinit j

/-- **Paper `eq:terminal-general` in the `eq:candD` form.**  The same statement for the
`n × n` Toeplitz determinant in the deformed coefficients `c_0 = 1`, `c_m = p d_m`. -/
theorem terminal_candMinor {A C : Polynomial S} {p K : S} {r b : ℕ}
    (hA0 : A.coeff 0 = 1) (hC0 : C.coeff 0 = 1)
    (hAr : A.natDegree ≤ r) (hCr : C.natDegree ≤ r) (hr : 0 < r) (hCb : C.natDegree ≤ b)
    (hinit : candMinor p (ratSymbol A C) r b = K * p ^ b) (j : ℕ) :
    candMinor p (ratSymbol A C) r (b + j) = K * p ^ b * ((-1) ^ r * ellCoeff A C p r) ^ j := by
  rw [candMinor_eq_staircaseMinor p _ (ratSymbol_zero A C)] at hinit ⊢
  exact terminal_staircaseMinor hA0 hC0 hAr hCr hr hCb hinit j

/-! ### The three consequences of `thm:terminal-rank` -/

/-- **Paper `thm:terminal-rank`(1).**  On `a > b` the terminal rank is `R = a`, so
`C_R = 0` and `(-1)^R ℓ(p) = p A_*`; `eq:terminal-general` becomes
`𝒟_{n,a}(p) = K_{A,C} A_*^{n-b} p^n`. -/
theorem ell_case_numer {A C : Polynomial S} {p Astar : S} {r : ℕ}
    (hC : C.natDegree < r) (hA : A.coeff r = (-1) ^ r * Astar) :
    (-1) ^ r * ellCoeff A C p r = p * Astar := by
  rw [ellCoeff, Polynomial.coeff_eq_zero_of_natDegree_lt hC, hA, mul_zero, zero_add]
  calc (-1 : S) ^ r * (p * ((-1) ^ r * Astar))
      = ((-1 : S) ^ r * (-1 : S) ^ r) * (p * Astar) := by ring
    _ = p * Astar := by rw [neg_one_sq_pow, one_mul]

/-- **Paper `thm:terminal-rank`(2).**  On `b > a` the terminal rank is `R = b`, so
`A_R = 0` and `(-1)^R ℓ(p) = (-1)^R (1-p) B_*`. -/
theorem ell_case_denom {A C : Polynomial S} {p Bstar : S} {r : ℕ}
    (hA : A.natDegree < r) (hC : C.coeff r = Bstar) :
    (-1) ^ r * ellCoeff A C p r = (-1) ^ r * ((1 - p) * Bstar) := by
  rw [ellCoeff, Polynomial.coeff_eq_zero_of_natDegree_lt hA, hC, mul_zero, add_zero]

/-- **Paper `eq:balanced-terminal-full`.**  On `a = b = R` both leading coefficients
are present and `(-1)^R ℓ(p) = p A_* + (-1)^R (1-p) B_*`. -/
theorem ell_case_balanced {A C : Polynomial S} {p Astar Bstar : S} {r : ℕ}
    (hA : A.coeff r = (-1) ^ r * Astar) (hC : C.coeff r = Bstar) :
    (-1) ^ r * ellCoeff A C p r = p * Astar + (-1) ^ r * ((1 - p) * Bstar) := by
  rw [ellCoeff, hA, hC]
  linear_combination (p * Astar) * neg_one_sq_pow (S := S) r

/-- **Paper `thm:terminal-rank`(1).**  For `a > b` the terminal rank is `R = a` and
`eq:terminal-general` collapses to `𝒟_{n,a}(p) = K_{A,C} A_*^{n-b} p^n`. -/
theorem terminal_case_numer {A C : Polynomial S} {p K Astar : S} {F : PowerSeries S} {r b : ℕ}
    (hA0 : A.coeff 0 = 1) (hC0 : C.coeff 0 = 1)
    (hF : (pencilPolyDenom A C p : PowerSeries S) * F = (C : PowerSeries S))
    (hAr : A.natDegree ≤ r) (hCr : C.natDegree < r) (hr : 0 < r) (hCb : C.natDegree ≤ b)
    (hAtop : A.coeff r = (-1) ^ r * Astar)
    (hinit : casoratian (psCoeff F) r (b : ℤ) = K * p ^ b) (j : ℕ) :
    casoratian (psCoeff F) r ((b : ℤ) + j) = K * Astar ^ j * p ^ (b + j) := by
  rw [terminal_factorization hA0 hC0 hF hAr hCr.le hr hCb hinit j, ell_case_numer hCr hAtop,
    mul_pow, pow_add]
  ring

/-- **Paper `thm:terminal-rank`(2).**  For `b > a` the terminal rank is `R = b = deg C`
and `eq:terminal-general` collapses to
`𝒟_{n,b}(p) = (-1)^{b(n-b)} K_{A,C} B_*^{n-b} p^b (1-p)^{n-b}`. -/
theorem terminal_case_denom {A C : Polynomial S} {p K Bstar : S} {F : PowerSeries S} {r b : ℕ}
    (hA0 : A.coeff 0 = 1) (hC0 : C.coeff 0 = 1)
    (hF : (pencilPolyDenom A C p : PowerSeries S) * F = (C : PowerSeries S))
    (hAr : A.natDegree < r) (hCr : C.natDegree ≤ r) (hr : 0 < r) (hCb : C.natDegree ≤ b)
    (hCtop : C.coeff r = Bstar)
    (hinit : casoratian (psCoeff F) r (b : ℤ) = K * p ^ b) (j : ℕ) :
    casoratian (psCoeff F) r ((b : ℤ) + j)
      = (-1) ^ (r * j) * K * Bstar ^ j * p ^ b * (1 - p) ^ j := by
  rw [terminal_factorization hA0 hC0 hF hAr.le hCr hr hCb hinit j, ell_case_denom hAr hCtop,
    mul_pow, mul_pow, ← pow_mul]
  ring

/-- **Paper `eq:balanced-terminal-full`.**  For `a = b = R` both leading coefficients
survive and `𝒟_{n,R}(p) = K_{A,C} p^R (p A_* + (-1)^R (1-p) B_*)^{n-R}`. -/
theorem terminal_case_balanced {A C : Polynomial S} {p K Astar Bstar : S} {F : PowerSeries S}
    {r b : ℕ} (hA0 : A.coeff 0 = 1) (hC0 : C.coeff 0 = 1)
    (hF : (pencilPolyDenom A C p : PowerSeries S) * F = (C : PowerSeries S))
    (hAr : A.natDegree ≤ r) (hCr : C.natDegree ≤ r) (hr : 0 < r) (hCb : C.natDegree ≤ b)
    (hAtop : A.coeff r = (-1) ^ r * Astar) (hCtop : C.coeff r = Bstar)
    (hinit : casoratian (psCoeff F) r (b : ℤ) = K * p ^ b) (j : ℕ) :
    casoratian (psCoeff F) r ((b : ℤ) + j)
      = K * p ^ b * (p * Astar + (-1) ^ r * ((1 - p) * Bstar)) ^ j := by
  rw [terminal_factorization hA0 hC0 hF hAr hCr hr hCb hinit j, ell_case_balanced hAtop hCtop]

/-- **Paper `eq:terminal-general`, on the factored data of `eq:rational-f`.**
`𝒟_{n,R}(p) = K_{A,C} p^b ((-1)^R ℓ(p))^{n-b}` for the symbol `∏(1-α_i t)/∏(1+β_j t)`
at any rank `R ≥ max(a,b)`. -/
theorem terminal_staircaseMinor_rational {a b r : ℕ} (α : Fin a → S) (β : Fin b → S)
    {p K : S} (har : a ≤ r) (hbr : b ≤ r) (hr : 0 < r)
    (hinit : staircaseMinor p (ratSymbol (numerPoly α) (denomPoly β)) r b = K * p ^ b)
    (j : ℕ) :
    staircaseMinor p (ratSymbol (numerPoly α) (denomPoly β)) r (b + j)
      = K * p ^ b * ((-1) ^ r * ellCoeff (numerPoly α) (denomPoly β) p r) ^ j :=
  terminal_staircaseMinor (numerPoly_coeff_zero α) (denomPoly_coeff_zero β)
    ((numerPoly_natDegree_le α).trans har) ((denomPoly_natDegree_le β).trans hbr) hr
    (denomPoly_natDegree_le β) hinit j

/-- **Paper `thm:terminal-rank`(1).**  For `a > b` the terminal rank is `R = a` and
`𝒟_{n,a}(p) = K_{A,C} A_*^{n-b} p^n` with `A_* = ∏_i α_i`. -/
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

/-- **Paper `thm:terminal-rank`(2).**  For `b > a` the terminal rank is `R = b` and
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

/-- **Paper `eq:balanced-terminal-full`.**  For `a = b = R` both leading coefficients
survive and `𝒟_{n,R}(p) = K_{A,C} p^R (p A_* + (-1)^R (1-p) B_*)^{n-R}`. -/
theorem terminal_staircaseMinor_balanced {r : ℕ} (hr : 0 < r) (α β : Fin r → S) {p K : S}
    (hinit : staircaseMinor p (ratSymbol (numerPoly α) (denomPoly β)) r r = K * p ^ r)
    (j : ℕ) :
    staircaseMinor p (ratSymbol (numerPoly α) (denomPoly β)) r (r + j)
      = K * p ^ r * (p * (∏ i, α i) + (-1) ^ r * ((1 - p) * ∏ i, β i)) ^ j := by
  rw [terminal_staircaseMinor_rational α β le_rfl le_rfl hr hinit j,
    ell_case_balanced (numerPoly_coeff_top α) (denomPoly_coeff_top β)]

end Rational

/-! ## The balanced terminal rank on the real line -/

section Balanced

/-- **Paper `eq:balanced-collapse`.**  For odd `R` the affine factor collapses to
`(A_* + B_*)(p - p_*)` with `p_* = B_*/(A_* + B_*)`. -/
theorem balanced_odd_collapse {Astar Bstar p : ℝ} {r : ℕ} (hr : Odd r)
    (hAB : Astar + Bstar ≠ 0) :
    p * Astar + (-1 : ℝ) ^ r * ((1 - p) * Bstar)
      = (Astar + Bstar) * (p - Bstar / (Astar + Bstar)) := by
  rw [hr.neg_one_pow]
  field_simp
  ring

/-- **Paper `eq:balanced-collapse`.**  `p_* = B_*/(A_*+B_*) ∈ (0,1)`. -/
theorem pStar_mem_Ioo {Astar Bstar : ℝ} (hA : 0 < Astar) (hB : 0 < Bstar) :
    Bstar / (Astar + Bstar) ∈ Set.Ioo (0 : ℝ) 1 := by
  constructor
  · positivity
  · rw [div_lt_one (by linarith)]
    linarith

/-- **Paper `thm:terminal-rank`(3), even `R`.**  The affine factor of
`eq:balanced-terminal-full` is strictly positive on `[0,1]`, so the terminal rank
carries no spectral content there. -/
theorem balanced_even_pos {Astar Bstar p : ℝ} {r : ℕ} (hr : Even r)
    (hA : 0 < Astar) (hB : 0 < Bstar) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    0 < p * Astar + (-1 : ℝ) ^ r * ((1 - p) * Bstar) := by
  rw [hr.neg_one_pow, one_mul]
  rcases le_or_gt p (1 / 2) with hc | hc
  · nlinarith [mul_nonneg hp0 hA.le]
  · nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - p) hB.le]

/-- The single zero of the even-`R` affine factor sits at `B_*/(B_* - A_*)`. -/
theorem balanced_even_root {Astar Bstar : ℝ} (h : Bstar - Astar ≠ 0) :
    (Bstar / (Bstar - Astar)) * Astar + (1 - Bstar / (Bstar - Astar)) * Bstar = 0 := by
  field_simp
  ring

/-- **Paper `thm:terminal-rank`(3), even `R`.**  That zero exceeds `1` when
`B_* > A_*`. -/
theorem balanced_even_root_gt_one {Astar Bstar : ℝ} (hA : 0 < Astar) (hAB : Astar < Bstar) :
    1 < Bstar / (Bstar - Astar) := by
  rw [lt_div_iff₀ (by linarith)]
  linarith

/-- **Paper `thm:terminal-rank`(3), even `R`.**  That zero is negative when
`A_* > B_*`. -/
theorem balanced_even_root_neg {Astar Bstar : ℝ} (hB : 0 < Bstar) (hAB : Bstar < Astar) :
    Bstar / (Bstar - Astar) < 0 :=
  div_neg_of_pos_of_neg hB (by linarith)

end Balanced

/-! ## Endpoint densities (`cor:atomic-compactification`)

`δ_0(n,k)` of `eq:delta0` is a sum of `k - b` ceilings, each of which grows like
`n/(a-b)`; dividing by `n - k` and letting `n → ∞` gives the atom mass
`θ_0 = (k-b)/(a-b)`.  The proof is a squeeze between a ceiling's argument and its
argument plus one, so no measure theory enters. -/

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

/-- One ceiling term of `eq:delta0`, divided by `n - k`, tends to `1/(a-b)`. -/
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

/-- **Paper `cor:atomic-compactification`.**  The endpoint atom mass
`θ_0 = (k-b)/(a-b)`: dividing the multiplicity `δ_0(n,k)` of `eq:delta0` by `n - k`
and letting `n → ∞` gives the stated linear density. -/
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
    have : ((k - b + 1 - 1 : ℕ) : ℝ) = (k : ℝ) - b := by
      have : k - b + 1 - 1 = k - b := by omega
      rw [this]
      have : (b : ℝ) ≤ k := by exact_mod_cast hbk
      push_cast [Nat.cast_sub hbk]
      ring
    rw [this]
    ring
  rw [← hval]
  refine hsum.congr fun n => ?_
  rw [Finset.sum_div]

/-- **Paper `cor:atomic-compactification`.**  The other endpoint atom mass
`θ_1 = (k-a)/(b-a)`, from the multiplicity `δ_1(n,k)` of `eq:delta1`.  The two
multiplicities are the same expression with `a` and `b` exchanged, so this is
`tendsto_delta_zero_density` read at the transposed pair. -/
theorem tendsto_delta_one_density {a b k : ℕ} (hab : a < b) (hak : a ≤ k) :
    Tendsto
      (fun n : ℕ =>
        (∑ j ∈ Finset.Icc 1 (k - a), (⌈((n : ℝ) - b - j + 1) / ((b : ℝ) - a)⌉ : ℝ))
          / ((n : ℝ) - k))
      atTop (𝓝 (((k : ℝ) - a) / ((b : ℝ) - a))) :=
  tendsto_delta_zero_density (a := b) (b := a) hab hak

end Density

end EdreiClass
