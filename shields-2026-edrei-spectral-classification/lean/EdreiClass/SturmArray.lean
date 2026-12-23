/-
# Finite Sturm arrays and strict interlacing

Formalizes `shields-2026-edrei-spectral-classification.tex`, §5 «Finite Sturm arrays and exact
spectral confinement» (`sec:sturm`, `subsec:sturm-interlace`, `subsec:sturm-first`, `thm:sturm`,
`cor:nonrational-sturm`, `thm:first-staircase`).

The mathematical content is an abstract strict-interlacing theorem, `exists_isSturmRoots`
together with `exists_strict_interlacing`, which is unconditional and mentions no Toeplitz
minor.  A family `Q : ℕ → ℝ[X]` on an interval `(u,v)` is a `IsSturmFamily` when

* `Q m` has degree `m`;
* at every zero `x` of `Q m` inside `(u,v)`, with `m ≥ 1`, one has
  `(Q (m+1)).eval x * (Q (m-1)).eval x < 0` — the Desnanot–Jacobi sign relation `eq:Toda-new`
  reads this way once `prop:degree-parity-new` makes the two even-rank determinants positive;
* the endpoint signs alternate: `(-1)^m * (Q m).eval u > 0` and `(Q m).eval v > 0`.

Then `Q m` has exactly `m` roots, each simple and each in `(u,v)`, and consecutive members
strictly interlace.  The induction is the paper's: the previous member alternates in sign on the
zeros of `Q m`, the sign relation flips that alternation onto `Q (m+1)`, the intermediate value
theorem puts one zero of `Q (m+1)` in each of the `m+1` intervals cut out by `u`, the zeros of
`Q m`, and `v`, and `deg (Q (m+1)) = m+1` exhausts them.

`sturm_roots` and `sturm_interlacing` are `thm:sturm`: the instantiation `Q m = P_{m+k,k}` at odd
`k` on `(0,1)`, with `prop:degree-parity-new`, the endpoint signs of `subsec:sturm-interlace`, and
the Toda sign relation collected in `IsStaircaseArray` and carried as explicit hypotheses.
`sturm_nonrational` is `cor:nonrational-sturm`.

`first_staircase` is `thm:first-staircase`.  Its scalar normalization `Q_n = B_n/(p d_1^n)` is
built here from `pencilPoly`: `firstStaircase` is monic of degree `n-1`
(`firstStaircase_monic`, `firstStaircase_natDegree`) with `X * (C (d 1 ^ n) * firstStaircase d n)
= pencilPoly d n`, and its endpoint values are `Q_n(0) = (-1)^{n+1} d_n / d_1^n` and
`Q_n(1) = B_n(1)/d_1^n`.  The rank-one Toda identity is proved over `ℝ[X]` from the `k = 2`
staircase minor itself (`secondStaircase_eq`, `toda_rank_one_poly`), so the positivity hypothesis
`hD2` is a statement about the paper's `D_{n,2}` and not about an invented expression.

Sorry-free.
-/
import Mathlib
import EdreiClass.Base.PencilRecurrence
import EdreiClass.Base.Staircase
import Shields.Analysis.Polynomial.Sturm

namespace EdreiClass

open Polynomial

namespace SturmArray

export Shields (IsSturmFamily IsSturmFamily.ne_zero IsSturmRoots IsSturmRoots.step
  IsSturmFamily.card_roots
  eval_mul_pos_of_no_root exists_isSturmRoots exists_root_of_eval_mul_nonpos
  exists_strict_interlacing isSturmRoots_zero)

/-! ### Two consequences of the intermediate value theorem -/

/-! ### The abstract hypotheses -/

variable {Q : ℕ → Polynomial ℝ} {u v : ℝ}

/-! ### The invariant carried by the induction -/

/-! ### Base case -/

/-! ### The induction step -/

/-! ### The abstract strict Sturm array -/

/-! ### `thm:sturm`: the odd staircase ranks -/

/-- The three imported facts `thm:sturm` runs on, at a fixed rank `k`, for the family
`P n = P_{n,k}`.

`degree` and `endpoint_zero` are `prop:degree-parity-new` and the endpoint sign
`sgn P_{n,k}(0) = (-1)^{k(n-k)}`; `endpoint_one` is `P_{n,k}(1) = det T_{n,k} > 0`;
`toda` is what `eq:Toda-new` gives at a zero once `prop:degree-parity-new` makes the two
even-rank determinants `D_{n,k±1}` positive on `(0,1)`. -/
structure IsStaircaseArray (P : ℕ → Polynomial ℝ) (k : ℕ) : Prop where
  /-- `deg P_{n,k} = n - k`. -/
  degree : ∀ n, k ≤ n → (P n).natDegree = n - k
  /-- `sgn P_{n,k}(0) = (-1)^{k(n-k)}`. -/
  endpoint_zero : ∀ n, k ≤ n → 0 < (-1 : ℝ) ^ (k * (n - k)) * (P n).eval 0
  /-- `P_{n,k}(1) = det T_{n,k} > 0`. -/
  endpoint_one : ∀ n, k ≤ n → 0 < (P n).eval 1
  /-- `D_{n+1,k}(x) D_{n-1,k}(x) = -D_{n,k-1}(x) D_{n,k+1}(x) < 0` at a zero `x` of
  `P_{n,k}` in `(0,1)`. -/
  toda : ∀ n, k + 1 ≤ n → ∀ x ∈ Set.Ioo (0 : ℝ) 1, (P n).eval x = 0 →
      (P (n + 1)).eval x * (P (n - 1)).eval x < 0

/-- At odd rank the staircase array is a Sturm family on `(0,1)`.  Oddness enters exactly
once: it turns the endpoint sign `(-1)^{k(n-k)}` into the alternation `(-1)^{n-k}`. -/
theorem IsStaircaseArray.isSturmFamily {P : ℕ → Polynomial ℝ} {k : ℕ} (hk : Odd k)
    (hP : IsStaircaseArray P k) : IsSturmFamily (fun j => P (j + k)) 0 1 := by
  refine ⟨zero_lt_one, fun m => ?_, fun m hm y hy hroot => ?_, fun m => ?_, fun m => ?_⟩
  · simpa using hP.degree (m + k) (Nat.le_add_left k m)
  · have h := hP.toda (m + k) (by omega) y hy hroot
    rw [show m + k + 1 = m + 1 + k by omega, show m + k - 1 = m - 1 + k by omega] at h
    exact h
  · have h := hP.endpoint_zero (m + k) (Nat.le_add_left k m)
    rw [Nat.add_sub_cancel, pow_mul, hk.neg_one_pow] at h
    exact h
  · exact hP.endpoint_one (m + k) (Nat.le_add_left k m)

/-- **`thm:sturm`.**  At odd rank `k`, `P_{n,k}` has exactly `n - k` zeros, every one of them
simple and inside `(0,1)`. -/
theorem sturm_roots {P : ℕ → Polynomial ℝ} {k : ℕ} (hk : Odd k) (hP : IsStaircaseArray P k)
    (n : ℕ) (hn : k ≤ n) :
    Multiset.card (P n).roots = n - k ∧
      (∀ y ∈ (P n).roots, y ∈ Set.Ioo (0 : ℝ) 1) ∧
      (∀ y ∈ (P n).roots, (P n).rootMultiplicity y = 1) := by
  obtain ⟨x, hx⟩ := exists_isSturmRoots (hP.isSturmFamily hk) (n - k)
  have hnk : n - k + k = n := Nat.sub_add_cancel hn
  have hcard := hx.card
  have hexh := hx.exhaust
  have hmem := hx.mem
  have hsim := hx.simple
  simp only [hnk] at hcard hexh hsim
  refine ⟨hcard, fun y hy => ?_, fun y hy => ?_⟩
  · obtain ⟨i, rfl⟩ := hexh y (Polynomial.mem_roots'.mp hy).2
    exact hmem i
  · obtain ⟨i, rfl⟩ := hexh y (Polynomial.mem_roots'.mp hy).2
    exact hsim i

/-- **`thm:sturm`, the interlacing half.**  At odd rank the `n + 1 - k` zeros of `P_{n+1,k}`
strictly separate the `n - k` zeros of `P_{n,k}`:
`z_0 < x_0 < z_1 < ⋯ < x_{n-k-1} < z_{n-k}`. -/
theorem sturm_interlacing {P : ℕ → Polynomial ℝ} {k : ℕ} (hk : Odd k)
    (hP : IsStaircaseArray P k) (n : ℕ) (hn : k ≤ n) :
    ∃ (x : Fin (n - k) → ℝ) (z : Fin (n - k + 1) → ℝ),
      StrictMono x ∧ StrictMono z ∧
        (∀ i, x i ∈ Set.Ioo (0 : ℝ) 1) ∧ (∀ i, z i ∈ Set.Ioo (0 : ℝ) 1) ∧
          (∀ i, (P n).eval (x i) = 0) ∧ (∀ i, (P (n + 1)).eval (z i) = 0) ∧
            ∀ i : Fin (n - k), z i.castSucc < x i ∧ x i < z i.succ := by
  obtain ⟨x, z, hx, hz, hint⟩ := exists_strict_interlacing (hP.isSturmFamily hk) (n - k)
  have hnk : n - k + k = n := Nat.sub_add_cancel hn
  have hnk' : n - k + 1 + k = n + 1 := by omega
  have hxr := hx.isRoot
  have hzr := hz.isRoot
  simp only [hnk] at hxr
  simp only [hnk'] at hzr
  exact ⟨x, z, hx.mono, hz.mono, hx.mem, hz.mem, hxr, hzr, hint⟩

/-- **`cor:nonrational-sturm`.**  A symbol supplying `IsStaircaseArray` at every odd rank —
which by `cor:joint-minors` is exactly the nonrational case, where every rectangular Toeplitz
block is strict and `prop:degree-parity-new` applies at every rank — carries the full strict
odd staircase hierarchy. -/
theorem sturm_nonrational {P : ℕ → ℕ → Polynomial ℝ}
    (hP : ∀ k, Odd k → IsStaircaseArray (P k) k) (k : ℕ) (hk : Odd k) (n : ℕ) (hn : k ≤ n) :
    Multiset.card (P k n).roots = n - k ∧
      (∀ y ∈ (P k n).roots, y ∈ Set.Ioo (0 : ℝ) 1) ∧
      (∀ y ∈ (P k n).roots, (P k n).rootMultiplicity y = 1) ∧
      ∃ (x : Fin (n - k) → ℝ) (z : Fin (n - k + 1) → ℝ),
        StrictMono x ∧ StrictMono z ∧
          (∀ i, x i ∈ Set.Ioo (0 : ℝ) 1) ∧ (∀ i, z i ∈ Set.Ioo (0 : ℝ) 1) ∧
            (∀ i, (P k n).eval (x i) = 0) ∧ (∀ i, (P k (n + 1)).eval (z i) = 0) ∧
              ∀ i : Fin (n - k), z i.castSucc < x i ∧ x i < z i.succ := by
  obtain ⟨h1, h2, h3⟩ := sturm_roots hk (hP k hk) n hn
  exact ⟨h1, h2, h3, sturm_interlacing hk (hP k hk) n hn⟩

/-! ### `subsec:sturm-first`: the first staircase

`thm:first-staircase` is the rank-one instance, and at rank one the normalization
`Q_n = B_n/(p d_1^n)` can be built rather than posited: the recurrence
`B_n = p ∑_{j=1}^n (-1)^{j+1} d_j B_{n-j}` exhibits `B_n` as `p` times a polynomial, and that
polynomial is what is rescaled. -/

/-- The bracket of the pencil recurrence, `B_n/p = ∑_{j=1}^n (-1)^{j+1} d_j B_{n-j}`. -/
noncomputable def firstStaircaseNum (d : ℕ → ℝ) (n : ℕ) : Polynomial ℝ :=
  ∑ j ∈ Finset.Icc 1 n,
    (-1 : Polynomial ℝ) ^ (j + 1) * Polynomial.C (d j) * pencilPoly d (n - j)

/-- `subsec:sturm-first` — the monic rank-one staircase `Q_n(p) = B_n(p)/(p d_1^n)`. -/
noncomputable def firstStaircase (d : ℕ → ℝ) (n : ℕ) : Polynomial ℝ :=
  Polynomial.C ((d 1 ^ n)⁻¹) * firstStaircaseNum d n

/-- `subsec:sturm-first` — the rank-two staircase minor `D_{n,2}` as a polynomial in the
spectral parameter. -/
noncomputable def secondStaircase (d : ℕ → ℝ) (n : ℕ) : Polynomial ℝ :=
  staircaseMinor (Polynomial.X : Polynomial ℝ) (fun j => Polynomial.C (d j)) 2 n

/-- The pencil recurrence, read as a factorization: `B_n = p · (B_n/p)`. -/
theorem X_mul_firstStaircaseNum (d : ℕ → ℝ) (n : ℕ) (hn : 1 ≤ n) :
    Polynomial.X * firstStaircaseNum d n = pencilPoly d n :=
  (pencil_recurrence (Polynomial.X : Polynomial ℝ) (fun j => Polynomial.C (d j)) _
    (pencilDenom_mul_pencilInv _ _) n hn).symm

/-- `D_{n,2} = B_n² − B_{n+1}B_{n−1}`, over the ring of polynomials in the spectral
parameter. -/
theorem secondStaircase_eq (d : ℕ → ℝ) (n : ℕ) (hn : 1 ≤ n) :
    secondStaircase d n = pencilPoly d n ^ 2 - pencilPoly d (n + 1) * pencilPoly d (n - 1) := by
  have h11 : n + 1 - 1 = n := by omega
  rw [secondStaircase, staircaseMinor, Matrix.det_fin_two]
  simp only [Matrix.of_apply, staircaseEntry, Fin.val_zero, Fin.val_one,
    Nat.add_zero, Nat.sub_zero, ite_eq_right (by omega : ¬ n < 0),
    ite_eq_right (by omega : ¬ n + 1 < 0), ite_eq_right (by omega : ¬ n < 1),
    ite_eq_right (by omega : ¬ n + 1 < 1), h11]
  simp only [pencilPoly]
  ring

/-- **`eq:Toda-new` at `k = 1`**, over the spectral-parameter ring: `B_n² = B_{n+1}B_{n−1} +
D_{n,2}`, with `D_{n,0} = 1`.  This is the identity the paper writes as
`B_{n+1}B_{n-1} = B_n² - D_{n,2}`. -/
theorem toda_rank_one_poly (d : ℕ → ℝ) (n : ℕ) (hn : 1 ≤ n) :
    pencilPoly d n ^ 2 = pencilPoly d (n + 1) * pencilPoly d (n - 1) + secondStaircase d n := by
  rw [secondStaircase_eq d n hn]; ring

/-- `B_0 = 1`. -/
theorem pencilPoly_zero (d : ℕ → ℝ) : pencilPoly d 0 = 1 :=
  pencil_coeff_zero (Polynomial.X : Polynomial ℝ) (fun j => Polynomial.C (d j)) _
    (pencilDenom_mul_pencilInv _ _)

/-- `B_n(0) = 0` for `n ≥ 1`: the pencil coefficients past the first vanish at `p = 0`. -/
theorem pencilPoly_eval_zero (d : ℕ → ℝ) (n : ℕ) (hn : 1 ≤ n) :
    (pencilPoly d n).eval 0 = 0 := by
  rw [← X_mul_firstStaircaseNum d n hn, Polynomial.eval_mul, Polynomial.eval_X, zero_mul]

theorem firstStaircaseNum_ne_zero (d : ℕ → ℝ) (n : ℕ) (hn : 1 ≤ n) (hd : d 1 ≠ 0) :
    firstStaircaseNum d n ≠ 0 := by
  intro h0
  have h := X_mul_firstStaircaseNum d n hn
  rw [h0, mul_zero] at h
  have hdeg : (pencilPoly d n).natDegree = n := pencilPoly_natDegree d n hn (pow_ne_zero n hd)
  rw [← h] at hdeg
  simp only [Polynomial.natDegree_zero] at hdeg
  omega

theorem firstStaircaseNum_natDegree (d : ℕ → ℝ) (n : ℕ) (hn : 1 ≤ n) (hd : d 1 ≠ 0) :
    (firstStaircaseNum d n).natDegree = n - 1 := by
  have hdeg : (pencilPoly d n).natDegree = n := pencilPoly_natDegree d n hn (pow_ne_zero n hd)
  rw [← X_mul_firstStaircaseNum d n hn,
    Polynomial.natDegree_mul Polynomial.X_ne_zero (firstStaircaseNum_ne_zero d n hn hd),
    Polynomial.natDegree_X] at hdeg
  omega

theorem firstStaircaseNum_leadingCoeff (d : ℕ → ℝ) (n : ℕ) (hn : 1 ≤ n) (hd : d 1 ≠ 0) :
    (firstStaircaseNum d n).leadingCoeff = d 1 ^ n := by
  have hlc := pencilPoly_leadingCoeff d n hn (pow_ne_zero n hd)
  rw [← X_mul_firstStaircaseNum d n hn, Polynomial.leadingCoeff_mul,
    Polynomial.leadingCoeff_X, one_mul] at hlc
  exact hlc

/-- **`thm:first-staircase`, monicity.**  `Q_n = B_n/(p d_1^n)` is monic. -/
theorem firstStaircase_monic (d : ℕ → ℝ) (n : ℕ) (hn : 1 ≤ n) (hd : d 1 ≠ 0) :
    (firstStaircase d n).Monic := by
  change (firstStaircase d n).leadingCoeff = 1
  rw [firstStaircase, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
    firstStaircaseNum_leadingCoeff d n hn hd, inv_mul_cancel₀ (pow_ne_zero n hd)]

/-- **`thm:first-staircase`, degree.**  `Q_n` has degree `n - 1`. -/
theorem firstStaircase_natDegree (d : ℕ → ℝ) (n : ℕ) (hn : 1 ≤ n) (hd : d 1 ≠ 0) :
    (firstStaircase d n).natDegree = n - 1 := by
  rw [firstStaircase, Polynomial.natDegree_C_mul (inv_ne_zero (pow_ne_zero n hd)),
    firstStaircaseNum_natDegree d n hn hd]

/-- `B_n = p d_1^n Q_n`. -/
theorem X_mul_C_mul_firstStaircase (d : ℕ → ℝ) (n : ℕ) (hn : 1 ≤ n) (hd : d 1 ≠ 0) :
    Polynomial.X * (Polynomial.C (d 1 ^ n) * firstStaircase d n) = pencilPoly d n := by
  have hc : Polynomial.C (d 1 ^ n) * firstStaircase d n = firstStaircaseNum d n := by
    rw [firstStaircase, ← mul_assoc, ← Polynomial.C_mul, mul_inv_cancel₀ (pow_ne_zero n hd),
      Polynomial.C_1, one_mul]
  rw [hc, X_mul_firstStaircaseNum d n hn]

theorem firstStaircase_eval (d : ℕ → ℝ) (n : ℕ) (hn : 1 ≤ n) (hd : d 1 ≠ 0) (y : ℝ) :
    y * (d 1 ^ n * (firstStaircase d n).eval y) = (pencilPoly d n).eval y := by
  simpa using congrArg (fun P : Polynomial ℝ => P.eval y) (X_mul_C_mul_firstStaircase d n hn hd)

/-- **`thm:first-staircase`, left endpoint.**  `Q_n(0) = (-1)^{n+1} d_n/d_1^n`. -/
theorem firstStaircase_eval_zero (d : ℕ → ℝ) (n : ℕ) (hn : 1 ≤ n) :
    (firstStaircase d n).eval 0 = (-1 : ℝ) ^ (n + 1) * d n / d 1 ^ n := by
  have hnum : (firstStaircaseNum d n).eval 0 = (-1 : ℝ) ^ (n + 1) * d n := by
    rw [firstStaircaseNum, Polynomial.eval_finsetSum, Finset.sum_eq_single n]
    · rw [Nat.sub_self, pencilPoly_zero]
      simp
    · intro j hj hjn
      have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
      have hj2 : j ≤ n := (Finset.mem_Icc.mp hj).2
      simp [pencilPoly_eval_zero d (n - j) (by omega : 1 ≤ n - j)]
    · intro hmem
      exact absurd (Finset.mem_Icc.mpr ⟨hn, le_rfl⟩) hmem
  rw [firstStaircase, Polynomial.eval_mul, Polynomial.eval_C, hnum]
  ring

/-- **`thm:first-staircase`, right endpoint.**  `Q_n(1) = det T_{n,1}/d_1^n`, the numerator
being the value `B_n(1)` of the pencil coefficient at `p = 1`. -/
theorem firstStaircase_eval_one (d : ℕ → ℝ) (n : ℕ) (hn : 1 ≤ n) :
    (firstStaircase d n).eval 1 = (pencilPoly d n).eval 1 / d 1 ^ n := by
  have hnum : (firstStaircaseNum d n).eval 1 = (pencilPoly d n).eval 1 := by
    rw [← X_mul_firstStaircaseNum d n hn, Polynomial.eval_mul, Polynomial.eval_X, one_mul]
  rw [firstStaircase, Polynomial.eval_mul, Polynomial.eval_C, hnum]
  ring

/-- **`thm:first-staircase`.**  The rank-one staircase is a Sturm family on `(0,1)`.

The two analytic inputs sit in the hypotheses: `hD2` is `thm:mobius-rigidity`, `D_{n,2}(p) > 0`
on `(0,1)`, for a two-sided non-Möbius symbol; `hT1` is `det T_{n,1} = B_n(1) > 0`.  Everything
else — monicity, the degree, both endpoint values, and the sign relation at a zero — comes from
the recurrence and from `toda_rank_one_poly`. -/
theorem isSturmFamily_firstStaircase {d : ℕ → ℝ} (hd : ∀ j, 1 ≤ j → 0 < d j)
    (hD2 : ∀ n, 1 ≤ n → ∀ y ∈ Set.Ioo (0 : ℝ) 1, 0 < (secondStaircase d n).eval y)
    (hT1 : ∀ n, 1 ≤ n → 0 < (pencilPoly d n).eval 1) :
    IsSturmFamily (fun m => firstStaircase d (m + 1)) 0 1 := by
  have hd1 : 0 < d 1 := hd 1 le_rfl
  have hd1' : d 1 ≠ 0 := ne_of_gt hd1
  refine ⟨zero_lt_one, fun m => ?_, fun m hm y hy hroot => ?_, fun m => ?_, fun m => ?_⟩
  · rw [firstStaircase_natDegree d (m + 1) (by omega) hd1', Nat.add_sub_cancel]
  · -- The rank-one Toda identity at `n = m + 1`, transported through `B_n = p d_1^n Q_n`.
    have hy0 : 0 < y := hy.1
    rw [show m - 1 + 1 = m by omega]
    have hB : (pencilPoly d (m + 1)).eval y = 0 := by
      rw [← firstStaircase_eval d (m + 1) (by omega) hd1' y, hroot, mul_zero, mul_zero]
    have htoda : (pencilPoly d (m + 1)).eval y ^ 2
        = (pencilPoly d (m + 1 + 1)).eval y * (pencilPoly d m).eval y
          + (secondStaircase d (m + 1)).eval y := by
      have hid := toda_rank_one_poly d (m + 1) (by omega)
      rw [Nat.add_sub_cancel] at hid
      simpa using congrArg (fun P : Polynomial ℝ => P.eval y) hid
    rw [hB] at htoda
    have hD2pos := hD2 (m + 1) (by omega) y hy
    have hprod : (pencilPoly d (m + 1 + 1)).eval y * (pencilPoly d m).eval y < 0 := by
      nlinarith [htoda, hD2pos]
    rw [← firstStaircase_eval d (m + 1 + 1) (by omega) hd1' y,
      ← firstStaircase_eval d m (by omega) hd1' y] at hprod
    have hK : 0 < y * d 1 ^ (m + 1 + 1) * (y * d 1 ^ m) := by positivity
    by_contra hcon
    rw [not_lt] at hcon
    nlinarith [mul_nonneg hK.le hcon]
  · -- `Q_n(0) = (-1)^{n+1} d_n/d_1^n`, so `(-1)^{n-1} Q_n(0) = d_n/d_1^n > 0`.
    have hexp : (-1 : ℝ) ^ (m + 1 + 1) = (-1 : ℝ) ^ m := by
      rw [show m + 1 + 1 = m + 2 by omega, pow_add, neg_one_sq, mul_one]
    have hsq : (-1 : ℝ) ^ m * ((-1 : ℝ) ^ m * d (m + 1) / d 1 ^ (m + 1))
        = d (m + 1) / d 1 ^ (m + 1) := by
      rcases neg_one_pow_eq_or ℝ m with ha | ha <;> rw [ha] <;> ring
    rw [firstStaircase_eval_zero d (m + 1) (by omega), hexp, hsq]
    exact div_pos (hd (m + 1) (by omega)) (pow_pos hd1 _)
  · rw [firstStaircase_eval_one d (m + 1) (by omega)]
    exact div_pos (hT1 (m + 1) (by omega)) (pow_pos hd1 _)

/-- **`thm:first-staircase`.**  For a two-sided non-Möbius symbol, `Q_n = B_n/(p d_1^n)` is
monic of degree `n - 1` with `n - 1` simple zeros in `(0,1)`, and the sequence `(Q_n)` is
strictly interlacing.

`hd` is the positivity of the Schoenberg--Edrei coefficients, `hD2` is `thm:mobius-rigidity`,
and `hT1` is `det T_{n,1} > 0`. -/
theorem first_staircase {d : ℕ → ℝ} (hd : ∀ j, 1 ≤ j → 0 < d j)
    (hD2 : ∀ n, 1 ≤ n → ∀ y ∈ Set.Ioo (0 : ℝ) 1, 0 < (secondStaircase d n).eval y)
    (hT1 : ∀ n, 1 ≤ n → 0 < (pencilPoly d n).eval 1) (n : ℕ) (hn : 1 ≤ n) :
    (firstStaircase d n).Monic ∧ (firstStaircase d n).natDegree = n - 1 ∧
      Multiset.card (firstStaircase d n).roots = n - 1 ∧
        (∀ y ∈ (firstStaircase d n).roots, y ∈ Set.Ioo (0 : ℝ) 1) ∧
        (∀ y ∈ (firstStaircase d n).roots, (firstStaircase d n).rootMultiplicity y = 1) ∧
        ∃ (x : Fin (n - 1) → ℝ) (z : Fin (n - 1 + 1) → ℝ),
          StrictMono x ∧ StrictMono z ∧
            (∀ i, x i ∈ Set.Ioo (0 : ℝ) 1) ∧ (∀ i, z i ∈ Set.Ioo (0 : ℝ) 1) ∧
              (∀ i, (firstStaircase d n).eval (x i) = 0) ∧
              (∀ i, (firstStaircase d (n + 1)).eval (z i) = 0) ∧
                ∀ i : Fin (n - 1), z i.castSucc < x i ∧ x i < z i.succ := by
  have hd1' : d 1 ≠ 0 := ne_of_gt (hd 1 le_rfl)
  have hfam := isSturmFamily_firstStaircase hd hD2 hT1
  obtain ⟨x, z, hx, hz, hint⟩ := exists_strict_interlacing hfam (n - 1)
  have hn1 : n - 1 + 1 = n := Nat.succ_pred_eq_of_pos hn
  have hn2 : n - 1 + 1 + 1 = n + 1 := by omega
  have hcard := hx.card
  have hexh := hx.exhaust
  have hsim := hx.simple
  have hxr := hx.isRoot
  have hzr := hz.isRoot
  simp only [hn1] at hcard hexh hsim hxr
  simp only [hn2] at hzr
  refine ⟨firstStaircase_monic d n hn hd1', firstStaircase_natDegree d n hn hd1', hcard,
    fun y hy => ?_, fun y hy => ?_, x, z, hx.mono, hz.mono, hx.mem, hz.mem, hxr, hzr, hint⟩
  · obtain ⟨i, rfl⟩ := hexh y (Polynomial.mem_roots'.mp hy).2
    exact hx.mem i
  · obtain ⟨i, rfl⟩ := hexh y (Polynomial.mem_roots'.mp hy).2
    exact hsim i

end SturmArray

end EdreiClass
