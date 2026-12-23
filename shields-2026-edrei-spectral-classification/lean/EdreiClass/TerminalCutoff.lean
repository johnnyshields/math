/-
# The rational cut-off and terminality of `R = max(a,b)`

Formalizes `shields-2026-edrei-spectral-classification.tex`, §10 «Rational hook
compactification» (`sec:rational`, `thm:rational-orders`, `eq:rational-cutoff`,
`thm:terminal-rank`) and Appendix B (`prop:app-cutoff`).

`eq:rational-cutoff` reads `𝒟_{n,k} ≡ 0 ⟺ k > R and n > b` with `R = max(a,b)`.  The
vanishing direction is proved here in full, over an arbitrary commutative ring, and the
non-vanishing direction at the terminal rank `k = R` is proved from the Casorati scaling
law of `Terminal`, unconditionally when `b = 0` and conditionally on the resultant anchor
`eq:terminal-resultant` otherwise.

The mechanism of the vanishing half is one instantiation away from
`det_hookMatrix_eq_zero_of_recurrence`.  The `eq:candD` matrix is a hook window in the
deformed coefficients,

  `candMatrix p d k n = hookMatrix (candCoeff p d) n k`,

because the guard `k + j < i` and the negative-index convention of `coeffExt` are the same
condition.  The symbol of a rational pair obeys `∑_{r=0}^{b} (-1)^r C_r d_{m-r} = 0` for
`m > deg A`; the deformation `c_0 = 1`, `c_m = p d_m` preserves that recurrence but only
where every index `m - r` in the window is at least `1`, which needs `m > b` as well.  So
the threshold moves from `a` to `R = max(a,b)`, and that move is exactly the difference
between `thm:hook`'s cut-off and `eq:rational-cutoff`'s.  It is load-bearing: on `a < b`
the lifted recurrence genuinely fails on `a < m ≤ R`, with residue `(1-p)·(-1)^m C_m`.

* `candMatrix_eq_hookMatrix`, `candMinor_eq_det_hookMatrix`: the bridge.
* `candMinor_one_eq_det_hookMatrix`: `𝒟_{n,k}(1) = Δ_{n,k}` over any commutative ring.
* `candCoeff_recurrence`: the recurrence lift, with its threshold `max a b`.
* `candMinor_eq_zero_of_recurrence`, `staircaseMinor_eq_zero_of_recurrence`: the vanishing
  half from an abstract recurrence.
* `denomRec_recurrence`: `eq:rational-f` read coefficientwise.
* `candMinor_eq_zero_of_rational`, `staircaseMinor_eq_zero_of_rational`,
  `candMinor_ratSymbol_eq_zero`, `candMinor_rational_eq_zero`: `eq:rational-cutoff`'s
  vanishing direction, on the polynomial pair `(A, C)` and in the root coordinates
  `numerPoly α`, `denomPoly β` of `eq:rational-f`.
* `denom_lt_of_terminal_lt`: on the staircase domain `n ≥ k` the second cut-off condition
  is automatic, since `n ≥ k > R ≥ b`.
* `staircaseMinor_zero`, `candMinor_zero`: the `n = 0` anchor is `1`.
* `terminal_staircaseMinor_polynomial`, `terminal_staircaseMinor_poly`: for `b = 0` the
  anchor of `eq:terminal-general` is discharged, and `𝒟_{n,R}(p) = (p A_*)^n` holds with no
  resultant hypothesis.
* `candMinor_forall_eq_zero_iff_poly`: `eq:rational-cutoff` as a two-sided statement, for
  a polynomial symbol and ranks `k ≥ R`.
* `isGreatest_nonvanishing_rank_poly`, `isGreatest_nonvanishing_rank`: `thm:terminal-rank`,
  terminality of `R` — the largest rank at which `𝒟_{n,k}` is not identically zero.
* `candMinor_one_row`, `candMinor_geometric_eq_zero`, `candMinor_geometric_one`: the
  sharpness of `prop:app-cutoff` in `n`.  On `D(z) = 1/(1-yz)` (`a = 0`, `b = 1`, `R = 1`)
  the determinant vanishes for `k ≥ 2` and `n ≥ 2`, while `𝒟_{1,k}(p) = p y^k ≠ 0` — so
  `k > R` alone does not force identical vanishing when `n ≤ b`.

Sorry-free.
-/
import EdreiClass.Hook
import EdreiClass.Terminal

open Finset PowerSeries

namespace EdreiClass

variable {S : Type*} [CommRing S]

/-! ## The `eq:candD` matrix is a hook window in the deformed coefficients

`hookMatrix` reads the entry `d_{k+j-i}` through `coeffExt`, which returns `0` on a
negative index; `candMatrix` reads it through the guard `k + j < i`, `ℕ` subtraction being
truncated.  The two conditions coincide, so the two matrices are equal and everything
proved about `Δ_{n,k}` in `Hook` transfers to `𝒟_{n,k}(p)` by changing the sequence. -/

theorem candMatrix_eq_hookMatrix (p : S) (d : ℕ → S) (k n : ℕ) :
    candMatrix p d k n = hookMatrix (candCoeff p d) n k := by
  ext i j
  rw [candMatrix, Matrix.of_apply]
  by_cases h : k + (j : ℕ) < (i : ℕ)
  · rw [ite_eq_left h, hookMatrix_apply_of_lt _ h]
  · rw [ite_eq_right h, hookMatrix_apply_of_le _ (by omega)]

theorem candMinor_eq_det_hookMatrix (p : S) (d : ℕ → S) (k n : ℕ) :
    candMinor p d k n = (hookMatrix (candCoeff p d) n k).det := by
  rw [candMinor, candMatrix_eq_hookMatrix]

/-- **`Δ_{n,k} = 𝒟_{n,k}(1)`.**  At `p = 1` the deformed coefficients of `eq:candD` are
the symbol's own, the normalization `c_0 = 1 = d_0` included.  Nothing but `d_0 = 1` is
used, so this holds over any commutative ring and with no positivity. -/
theorem candMinor_one_eq_det_hookMatrix (d : ℕ → S) (hd0 : d 0 = 1) (k n : ℕ) :
    candMinor 1 d k n = (hookMatrix d n k).det := by
  have h : candCoeff (1 : S) d = d := by
    funext m
    rcases Nat.eq_zero_or_pos m with hm | hm
    · rw [hm, candCoeff_zero, hd0]
    · rw [candCoeff_of_pos 1 d hm, one_mul]
  rw [candMinor_eq_det_hookMatrix, h]

/-! ## The recurrence lift, and its threshold `R = max(a,b)` -/

theorem coeffExt_candCoeff_of_pos (p : S) (d : ℕ → S) {m : ℤ} (hm : 1 ≤ m) :
    coeffExt (candCoeff p d) m = p * coeffExt d m := by
  rw [coeffExt, coeffExt, ite_eq_left (by omega : (0 : ℤ) ≤ m),
      ite_eq_left (by omega : (0 : ℤ) ≤ m),
    candCoeff_of_pos p d (by omega : 1 ≤ m.toNat)]

/-- **The threshold of `eq:rational-cutoff` is `R = max(a,b)`, not `a`.**  If `d` obeys the
order-`b` recurrence `∑_{r=0}^{b} c_r d_{m-r} = 0` beyond `m = a`, then the deformed
sequence `c_0(p) = 1`, `c_m(p) = p d_m` obeys the same recurrence beyond `m = max(a,b)`.

The extra `m > b` is what the deformation costs: the window reaches down to index `m - b`,
and the identity `c_j(p) = p d_j` holds only for `j ≥ 1`, the deformation having replaced
`d_0` by `1`.  Below the threshold the lift is false, not merely unproved — on `a < b` the
sum at `a < m ≤ b` is `(1-p) c_m`, which vanishes only at `p = 1`. -/
theorem candCoeff_recurrence {d c : ℕ → S} {a b : ℕ} (p : S)
    (hrec : ∀ m : ℤ, (a : ℤ) < m → ∑ r ∈ Finset.range (b + 1), c r * coeffExt d (m - r) = 0)
    (m : ℤ) (hm : ((max a b : ℕ) : ℤ) < m) :
    ∑ r ∈ Finset.range (b + 1), c r * coeffExt (candCoeff p d) (m - r) = 0 := by
  have hab : ((max a b : ℕ) : ℤ) = max (a : ℤ) (b : ℤ) := by push_cast; ring
  rw [hab] at hm
  have hma : (a : ℤ) < m := lt_of_le_of_lt (le_max_left _ _) hm
  have hmb : (b : ℤ) < m := lt_of_le_of_lt (le_max_right _ _) hm
  have key : ∀ r ∈ Finset.range (b + 1),
      c r * coeffExt (candCoeff p d) (m - r) = p * (c r * coeffExt d (m - r)) := by
    intro r hr
    rw [Finset.mem_range, Nat.lt_succ_iff] at hr
    have hrb : (r : ℤ) ≤ (b : ℤ) := by exact_mod_cast hr
    rw [coeffExt_candCoeff_of_pos p d (by omega : (1 : ℤ) ≤ m - r)]
    ring
  rw [Finset.sum_congr rfl key, ← Finset.mul_sum, hrec m hma, mul_zero]

/-- **`eq:rational-cutoff`, vanishing direction, from an abstract recurrence.**  If `d`
obeys a monic order-`b` linear recurrence from index `a+1` onward, then the `eq:candD`
determinant vanishes identically above the cut-off: `𝒟_{n,k}(p) = 0` for `k > max(a,b)`
and `n > b`, at every `p` and over any commutative ring. -/
theorem candMinor_eq_zero_of_recurrence {d c : ℕ → S} {a b n k : ℕ} (p : S)
    (hc0 : c 0 = 1)
    (hrec : ∀ m : ℤ, (a : ℤ) < m → ∑ r ∈ Finset.range (b + 1), c r * coeffExt d (m - r) = 0)
    (hk : max a b < k) (hn : b < n) :
    candMinor p d k n = 0 := by
  rw [candMinor_eq_det_hookMatrix]
  exact det_hookMatrix_eq_zero_of_recurrence (a := max a b) (b := b) hc0
    (fun m hm => candCoeff_recurrence p hrec m hm) hk hn

/-- **`eq:rational-cutoff`, vanishing direction, on the `k × k` form `eq:dualJT-main`.** -/
theorem staircaseMinor_eq_zero_of_recurrence {d c : ℕ → S} {a b n k : ℕ} (p : S)
    (hd0 : d 0 = 1) (hc0 : c 0 = 1)
    (hrec : ∀ m : ℤ, (a : ℤ) < m → ∑ r ∈ Finset.range (b + 1), c r * coeffExt d (m - r) = 0)
    (hk : max a b < k) (hn : b < n) :
    staircaseMinor p d k n = 0 := by
  rw [← candMinor_eq_staircaseMinor p d hd0]
  exact candMinor_eq_zero_of_recurrence p hc0 hrec hk hn

/-! ## The recurrence a rational symbol obeys

`eq:rational-f` is `f(t) = A(t)/C(t)` with `d_n = (-1)^n [t^n] f`, so the cleared identity
`C · f = A` reads `∑_{r=0}^{b} (-1)^r C_r d_{m-r} = (-1)^m A_m`, and the right side is `0`
past `deg A`. -/

/-- The coefficients of the recurrence `eq:rational-f` carries: `c_r = (-1)^r [t^r] C`, the
sign absorbing the alternation between `f` and the symbol sequence `d`. -/
def denomRec (C : Polynomial S) (r : ℕ) : S := (-1) ^ r * C.coeff r

theorem denomRec_zero {C : Polynomial S} (hC0 : C.coeff 0 = 1) : denomRec C 0 = 1 := by
  rw [denomRec, hC0, pow_zero, mul_one]

theorem denomRec_eq_zero {C : Polynomial S} {b r : ℕ} (hb : C.natDegree ≤ b) (hr : b < r) :
    denomRec C r = 0 := by
  rw [denomRec, Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hb hr), mul_zero]

/-- `1 - h = f` coefficientwise: the pencil's `h` of `Base.PencilRecurrence` is built so
that `[t^u](1-h) = (-1)^u d_u`, the `u = 0` case using `d_0 = 1`. -/
theorem coeff_one_sub_hSeries {d : ℕ → S} (hd0 : d 0 = 1) (u : ℕ) :
    coeff u (1 - hSeries d) = (-1) ^ u * d u := by
  rw [map_sub, coeff_hSeries, PowerSeries.coeff_one]
  by_cases hu : u = 0
  · rw [ite_eq_left hu, ite_eq_left hu, hu, hd0, pow_zero]
    ring
  · rw [ite_eq_right hu, ite_eq_right hu, pow_succ]
    ring

/-- **`eq:rational-f` read coefficientwise.**  The symbol of a rational pair obeys the
monic order-`deg C` recurrence `∑_{r=0}^{b} (-1)^r C_r d_{m-r} = 0` for every `m > deg A`.
This is the hypothesis `candMinor_eq_zero_of_recurrence` runs on. -/
theorem denomRec_recurrence {A C : Polynomial S} {d : ℕ → S} {a b : ℕ}
    (hd0 : d 0 = 1) (hf : (C : PowerSeries S) * (1 - hSeries d) = (A : PowerSeries S))
    (ha : A.natDegree ≤ a) (hb : C.natDegree ≤ b) :
    ∀ m : ℤ, (a : ℤ) < m →
      ∑ r ∈ Finset.range (b + 1), denomRec C r * coeffExt d (m - r) = 0 := by
  intro m hm
  obtain ⟨M, rfl⟩ : ∃ M : ℕ, m = (M : ℤ) := ⟨m.toNat, by omega⟩
  have haM : a < M := by exact_mod_cast hm
  have hsign : ∀ u : ℕ, u ≤ M → ((-1 : S)) ^ (M - u) = (-1) ^ M * (-1) ^ u := by
    intro u hu
    rw [← pow_add, show M + u = (M - u) + 2 * u by omega, pow_add, pow_mul, neg_one_sq,
      one_pow, mul_one]
  have hconv : convCoeff (denomRec C) d M
      = (-1) ^ M * coeff M ((C : PowerSeries S) * (1 - hSeries d)) := by
    rw [← convCoeff_coeff, convCoeff, convCoeff, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u hu => ?_
    rw [Finset.mem_range, Nat.lt_succ_iff] at hu
    simp only [denomRec]
    rw [coeff_one_sub_hSeries hd0 u, Polynomial.coeff_coe, hsign u hu]
    ring
  rw [← convCoeff_eq_sum_range_of_support (fun r hr => denomRec_eq_zero hb hr) M, hconv, hf,
    Polynomial.coeff_coe,
    Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt ha haM), mul_zero]

/-! ## `eq:rational-cutoff`, vanishing direction -/

/-- **Paper `eq:rational-cutoff` / `prop:app-cutoff`, vanishing direction, `eq:candD`
form.**  For a symbol with `f = A/C`, `A(0) = C(0) = 1`, `deg A ≤ a` and `deg C ≤ b`, the
staircase determinant vanishes identically once `k > R = max(a,b)` and `n > b`. -/
theorem candMinor_eq_zero_of_rational {A C : Polynomial S} {d : ℕ → S} {a b n k : ℕ} (p : S)
    (hd0 : d 0 = 1) (hC0 : C.coeff 0 = 1)
    (hf : (C : PowerSeries S) * (1 - hSeries d) = (A : PowerSeries S))
    (ha : A.natDegree ≤ a) (hb : C.natDegree ≤ b)
    (hk : max a b < k) (hn : b < n) :
    candMinor p d k n = 0 :=
  candMinor_eq_zero_of_recurrence p (denomRec_zero hC0) (denomRec_recurrence hd0 hf ha hb) hk hn

/-- **Paper `eq:rational-cutoff`, vanishing direction, `eq:dualJT-main` form.** -/
theorem staircaseMinor_eq_zero_of_rational {A C : Polynomial S} {d : ℕ → S} {a b n k : ℕ}
    (p : S) (hd0 : d 0 = 1) (hC0 : C.coeff 0 = 1)
    (hf : (C : PowerSeries S) * (1 - hSeries d) = (A : PowerSeries S))
    (ha : A.natDegree ≤ a) (hb : C.natDegree ≤ b)
    (hk : max a b < k) (hn : b < n) :
    staircaseMinor p d k n = 0 := by
  rw [← candMinor_eq_staircaseMinor p d hd0]
  exact candMinor_eq_zero_of_rational p hd0 hC0 hf ha hb hk hn

/-- The same, on the explicit symbol `ratSymbol A C` of `eq:rational-f`, so nothing here
is vacuous: the hypothesis class is inhabited by a construction. -/
theorem candMinor_ratSymbol_eq_zero {A C : Polynomial S} {a b n k : ℕ} (p : S)
    (hA0 : A.coeff 0 = 1) (hC0 : C.coeff 0 = 1)
    (ha : A.natDegree ≤ a) (hb : C.natDegree ≤ b)
    (hk : max a b < k) (hn : b < n) :
    candMinor p (ratSymbol A C) k n = 0 :=
  candMinor_eq_zero_of_rational p (ratSymbol_zero A C) hC0 (ratSymbol_spec hA0 hC0) ha hb hk hn

theorem staircaseMinor_ratSymbol_eq_zero {A C : Polynomial S} {a b n k : ℕ} (p : S)
    (hA0 : A.coeff 0 = 1) (hC0 : C.coeff 0 = 1)
    (ha : A.natDegree ≤ a) (hb : C.natDegree ≤ b)
    (hk : max a b < k) (hn : b < n) :
    staircaseMinor p (ratSymbol A C) k n = 0 :=
  staircaseMinor_eq_zero_of_rational p (ratSymbol_zero A C) hC0 (ratSymbol_spec hA0 hC0)
    ha hb hk hn

/-- **Paper `eq:rational-cutoff`, vanishing direction, in the root coordinates of
`eq:rational-f`.**  For `f(t) = ∏_{i=1}^{a}(1-α_i t) / ∏_{j=1}^{b}(1+β_j t)` the
determinant `𝒟_{n,k}` is identically zero once `k > R = max(a,b)` and `n > b`. -/
theorem candMinor_rational_eq_zero {a b : ℕ} (α : Fin a → S) (β : Fin b → S) {n k : ℕ}
    (p : S) (hk : max a b < k) (hn : b < n) :
    candMinor p (ratSymbol (numerPoly α) (denomPoly β)) k n = 0 :=
  candMinor_ratSymbol_eq_zero p (numerPoly_coeff_zero α) (denomPoly_coeff_zero β)
    (numerPoly_natDegree_le α) (denomPoly_natDegree_le β) hk hn

theorem staircaseMinor_rational_eq_zero {a b : ℕ} (α : Fin a → S) (β : Fin b → S) {n k : ℕ}
    (p : S) (hk : max a b < k) (hn : b < n) :
    staircaseMinor p (ratSymbol (numerPoly α) (denomPoly β)) k n = 0 :=
  staircaseMinor_ratSymbol_eq_zero p (numerPoly_coeff_zero α) (denomPoly_coeff_zero β)
    (numerPoly_natDegree_le α) (denomPoly_natDegree_le β) hk hn

/-! ## The second cut-off condition on the staircase domain -/

/-- **`n > b` is automatic on the staircase domain.**  Under the standing convention
`n ≥ k`, the first cut-off condition already forces the second: `n ≥ k > R ≥ b`.  This is
why `prop:app-cutoff` can state `k > R` alone there, and why the sharp form has to name
`n > b` once `n < k` is admitted. -/
theorem denom_lt_of_terminal_lt {a b k n : ℕ} (hk : max a b < k) (hkn : k ≤ n) : b < n := by
  omega

/-- **Paper `prop:app-cutoff` as stated, on the staircase domain.** -/
theorem candMinor_rational_eq_zero_of_staircase {a b : ℕ} (α : Fin a → S) (β : Fin b → S)
    {n k : ℕ} (p : S) (hk : max a b < k) (hkn : k ≤ n) :
    candMinor p (ratSymbol (numerPoly α) (denomPoly β)) k n = 0 :=
  candMinor_rational_eq_zero α β p hk (denom_lt_of_terminal_lt hk hkn)

theorem staircaseMinor_rational_eq_zero_of_staircase {a b : ℕ} (α : Fin a → S) (β : Fin b → S)
    {n k : ℕ} (p : S) (hk : max a b < k) (hkn : k ≤ n) :
    staircaseMinor p (ratSymbol (numerPoly α) (denomPoly β)) k n = 0 :=
  staircaseMinor_rational_eq_zero α β p hk (denom_lt_of_terminal_lt hk hkn)

/-! ## The non-vanishing direction

The cut-off is an equivalence, so something has to survive at `k = R`.  The Casorati law
of `Terminal` gives `𝒟_{n,R}(p) = K_{A,C} p^b ((-1)^R ℓ(p))^{n-b}` from the anchor
`𝒟_{b,R}(p) = K_{A,C} p^b`, and at `b = 0` that anchor is the empty determinant `1` — so
for a polynomial symbol the factorization, and with it the non-vanishing, is
unconditional. -/

/-- The constant coefficient of the pencil kernel is `1`, from `H_p(0) = 1`. -/
theorem coeff_zero_pencilInv (p : S) (d : ℕ → S) : coeff 0 (pencilInv p d) = 1 := by
  have h := congrArg PowerSeries.constantCoeff (pencilDenom_mul_pencilInv p d)
  rw [map_mul, constantCoeff_pencilDenom, one_mul, map_one] at h
  rwa [PowerSeries.coeff_zero_eq_constantCoeff_apply]

/-- `𝒟_{0,k}(p) = 1`: at `n = 0` the staircase matrix is upper triangular with every
diagonal entry `B_0 = 1`.  This is the `b = 0` anchor of `eq:terminal-general`, and it
needs no hypothesis at all. -/
theorem staircaseMinor_zero (p : S) (d : ℕ → S) (k : ℕ) : staircaseMinor p d k 0 = 1 := by
  rw [staircaseMinor]
  have hBT : (Matrix.of fun i j : Fin k => staircaseEntry p d 0 i j).BlockTriangular id := by
    intro i j hij
    have h : (j : ℕ) < (i : ℕ) := hij
    rw [Matrix.of_apply, staircaseEntry, ite_eq_left (by omega)]
  rw [Matrix.det_of_isUpperTriangular hBT]
  refine Finset.prod_eq_one fun i _ => ?_
  rw [Matrix.of_apply, staircaseEntry, ite_eq_right (by omega), Nat.zero_add, Nat.sub_self,
    coeff_zero_pencilInv]

/-- `𝒟_{0,k}(p) = 1` in the `eq:candD` form — the determinant of the empty matrix. -/
theorem candMinor_zero (p : S) (d : ℕ → S) (k : ℕ) : candMinor p d k 0 = 1 :=
  Matrix.det_isEmpty

/-- **Paper `eq:terminal-general` with the anchor discharged.**  When `C` is constant —
the polynomial symbols, `b = 0` — the initial value of `terminal_staircaseMinor` is the
empty determinant, so the terminal factorization `𝒟_{n,R}(p) = ((-1)^R ℓ(p))^n` needs no
resultant input. -/
theorem terminal_staircaseMinor_polynomial {A C : Polynomial S} {p : S} {r : ℕ}
    (hA0 : A.coeff 0 = 1) (hC0 : C.coeff 0 = 1) (hAr : A.natDegree ≤ r) (hr : 0 < r)
    (hC : C.natDegree = 0) (n : ℕ) :
    staircaseMinor p (ratSymbol A C) r n = ((-1) ^ r * ellCoeff A C p r) ^ n := by
  have h := terminal_staircaseMinor (p := p) (K := (1 : S)) hA0 hC0 hAr (by omega) hr
    (le_of_eq hC) (by rw [staircaseMinor_zero]; ring) n
  simpa using h

/-- **Paper `thm:terminal-rank`(1) at `b = 0`, unconditionally.**  For the polynomial
symbol `f(t) = ∏_{i=1}^{a}(1-α_i t)` — so `R = max(a,0) = a` — the terminal determinant is
`𝒟_{n,a}(p) = (p A_*)^n` with `A_* = ∏_i α_i`.  This is `eq:terminal-general` with
`K_{A,C} = 1` and `b = 0`. -/
theorem terminal_staircaseMinor_poly {a : ℕ} (α : Fin a → S) (β : Fin 0 → S) (p : S)
    (ha : 0 < a) (n : ℕ) :
    staircaseMinor p (ratSymbol (numerPoly α) (denomPoly β)) a n = (p * ∏ i, α i) ^ n := by
  have hC : (denomPoly β).natDegree = 0 := Nat.le_zero.mp (denomPoly_natDegree_le β)
  rw [terminal_staircaseMinor_polynomial (numerPoly_coeff_zero α) (denomPoly_coeff_zero β)
      (numerPoly_natDegree_le α) ha hC n,
    ell_case_numer (by omega) (numerPoly_coeff_top α)]

theorem terminal_candMinor_poly {a : ℕ} (α : Fin a → S) (β : Fin 0 → S) (p : S)
    (ha : 0 < a) (n : ℕ) :
    candMinor p (ratSymbol (numerPoly α) (denomPoly β)) a n = (p * ∏ i, α i) ^ n := by
  rw [candMinor_eq_staircaseMinor p _ (ratSymbol_zero _ _), terminal_staircaseMinor_poly α β p ha]

/-- The terminal determinant of a polynomial symbol is nonzero at every `p ≠ 0`, provided
no root `α_i` vanishes.  This is the non-vanishing direction of `eq:rational-cutoff` at
`k = R`, with no anchor hypothesis. -/
theorem terminal_candMinor_poly_ne_zero [NoZeroDivisors S] [Nontrivial S] {a : ℕ}
    (α : Fin a → S) (β : Fin 0 → S) {p : S} (ha : 0 < a) (hp : p ≠ 0) (hα : ∀ i, α i ≠ 0)
    (n : ℕ) :
    candMinor p (ratSymbol (numerPoly α) (denomPoly β)) a n ≠ 0 := by
  rw [terminal_candMinor_poly α β p ha n]
  exact pow_ne_zero _ (mul_ne_zero hp (Finset.prod_ne_zero_iff.mpr fun i _ => hα i))

/-! ## `eq:rational-cutoff` as an equivalence, and terminality of `R` -/

/-- **Paper `eq:rational-cutoff`, both directions, for a polynomial symbol at ranks
`k ≥ R`.**  With `f(t) = ∏_{i=1}^{a}(1-α_i t)` the parameters are `a`, `b = 0` and
`R = max(a,0) = a`, and

  `𝒟_{n,k} ≡ 0 ⟺ k > R and n > b`.

The restriction `k ≥ R` is where the statement is proved, not where it is true: the
missing range `k < R` asks for `Δ_{n,k} > 0` at every rank below the terminal one, which
is the positivity half of `eq:hook-criterion` and is not available in this development. -/
theorem candMinor_forall_eq_zero_iff_poly [NoZeroDivisors S] [Nontrivial S] {a : ℕ}
    (α : Fin a → S) (β : Fin 0 → S) {n k : ℕ} (ha : 0 < a) (hα : ∀ i, α i ≠ 0) (hk : a ≤ k) :
    (∀ p : S, candMinor p (ratSymbol (numerPoly α) (denomPoly β)) k n = 0)
      ↔ (max a 0 < k ∧ 0 < n) := by
  constructor
  · intro H
    refine ⟨?_, ?_⟩
    · rw [Nat.max_zero]
      rcases lt_or_eq_of_le hk with h | h
      · exact h
      · exact absurd (H 1) (h ▸ terminal_candMinor_poly_ne_zero α β ha one_ne_zero hα n)
    · by_contra hn
      exact absurd (H 1) (by rw [Nat.eq_zero_of_not_pos hn, candMinor_zero]; exact one_ne_zero)
  · rintro ⟨hkR, hn⟩ p
    exact candMinor_rational_eq_zero α β p hkR hn

/-- **Paper `thm:terminal-rank`, terminality of `R`, for a polynomial symbol.**
`R = max(a,0) = a` is the largest rank at which `𝒟_{n,k}` is not identically zero. -/
theorem isGreatest_nonvanishing_rank_poly [NoZeroDivisors S] [Nontrivial S] {a : ℕ}
    (α : Fin a → S) (β : Fin 0 → S) {n : ℕ} (ha : 0 < a) (hα : ∀ i, α i ≠ 0) (hn : 0 < n) :
    IsGreatest {k | ∃ p : S, candMinor p (ratSymbol (numerPoly α) (denomPoly β)) k n ≠ 0} a := by
  constructor
  · exact ⟨1, terminal_candMinor_poly_ne_zero α β ha one_ne_zero hα n⟩
  · rintro k ⟨p, hp⟩
    by_contra hk
    exact hp (candMinor_rational_eq_zero α β p (by omega) hn)

/-- **Paper `thm:terminal-rank`, terminality of `R = max(a,b)`, general rational symbol.**
Conditional on the resultant anchor `eq:terminal-resultant`: at one parameter value `p₀`
the initial condition `𝒟_{b,R}(p₀) = K p₀^b` is assumed, together with the non-degeneracy
of the value it propagates to.  Given those, no rank above `R` survives and `R` itself
does, so `R` is terminal.

The anchor is a hypothesis in the type rather than a `sorry`: `terminal_staircaseMinor`
leaves the resultant evaluation `K_{A,C} = ∏_j β_j^R A(-β_j^{-1})` unproved, and the
`b = 0` case above is where it is discharged outright. -/
theorem isGreatest_nonvanishing_rank {a b r n : ℕ} (α : Fin a → S) (β : Fin b → S) {p₀ K : S}
    (hr : r = max a b) (hrpos : 0 < r) (hbn : b < n)
    (hinit : staircaseMinor p₀ (ratSymbol (numerPoly α) (denomPoly β)) r b = K * p₀ ^ b)
    (hne : K * p₀ ^ b * ((-1) ^ r * ellCoeff (numerPoly α) (denomPoly β) p₀ r) ^ (n - b) ≠ 0) :
    IsGreatest {k | ∃ p : S, candMinor p (ratSymbol (numerPoly α) (denomPoly β)) k n ≠ 0} r := by
  constructor
  · refine ⟨p₀, ?_⟩
    rw [candMinor_eq_staircaseMinor p₀ _ (ratSymbol_zero _ _),
      show n = b + (n - b) by omega,
      terminal_staircaseMinor_rational α β (hr ▸ le_max_left a b) (hr ▸ le_max_right a b)
        hrpos hinit (n - b)]
    exact hne
  · rintro k ⟨p, hp⟩
    by_contra hk
    exact hp (candMinor_rational_eq_zero α β p (by omega) hbn)

/-- The two hypotheses of `isGreatest_nonvanishing_rank` are satisfiable, so nothing
downstream of that theorem is vacuous: at `b = 0` the anchor is the empty determinant,
`K = 1`, and the propagated value is `(p₀ A_*)^n`. -/
theorem isGreatest_nonvanishing_rank_hyp_sat [NoZeroDivisors S] [Nontrivial S] {a : ℕ}
    (α : Fin a → S) (β : Fin 0 → S) {p₀ : S} (ha : 0 < a) (hp : p₀ ≠ 0)
    (hα : ∀ i, α i ≠ 0) (n : ℕ) :
    staircaseMinor p₀ (ratSymbol (numerPoly α) (denomPoly β)) a 0 = 1 * p₀ ^ 0 ∧
      (1 : S) * p₀ ^ 0 *
        ((-1) ^ a * ellCoeff (numerPoly α) (denomPoly β) p₀ a) ^ (n - 0) ≠ 0 := by
  refine ⟨by rw [staircaseMinor_zero]; ring, ?_⟩
  have hC : (denomPoly β).natDegree < a :=
    lt_of_le_of_lt (denomPoly_natDegree_le β) (by simpa using ha)
  rw [ell_case_numer hC (numerPoly_coeff_top α)]
  have hval : p₀ * ∏ i, α i ≠ 0 :=
    mul_ne_zero hp (Finset.prod_ne_zero_iff.mpr fun i _ => hα i)
  simpa using pow_ne_zero n hval

/-! ## Sharpness of `prop:app-cutoff` in `n`

Above the cut-off the determinant is identically zero only once `n > b` as well.  At
`n = 1` the determinant is a single entry, `𝒟_{1,k}(p) = p d_k`, which is nonzero at every
`p ≠ 0` for any symbol with `d_k ≠ 0` — so the unqualified `k > R` is false whenever
`n ≤ b`.

The witness is the smallest rational symbol with `b ≥ 1`: `D(z) = 1/(1-yz)`, coefficients
`d_m = y^m`, parameters `a = 0`, `b = 1`, `R = 1`.  It also separates the two thresholds.
`Hook`'s `det_hookMatrix_geometric_eq_zero` kills `Δ_{n,k}` already at `k ≥ 1 > a`, whereas
the deformed determinant needs `k ≥ 2 > R`; the rank `k = 1` is where the lift of the
recurrence genuinely fails. -/

/-- `𝒟_{1,k}(p) = p d_k`. -/
theorem candMinor_one_row (p : S) (d : ℕ → S) {k : ℕ} (hk : 1 ≤ k) :
    candMinor p d k 1 = p * d k := by
  rw [candMinor_eq_det_hookMatrix, det_hookMatrix_one, candCoeff_of_pos p d hk]

/-- The cut-off holds for the geometric symbol at `k > R = 1` and `n > b = 1`. -/
theorem candMinor_geometric_eq_zero (y p : S) {n k : ℕ} (hk : 2 ≤ k) (hn : 2 ≤ n) :
    candMinor p (fun t => y ^ t) k n = 0 := by
  refine candMinor_eq_zero_of_recurrence (a := 0) (b := 1) (c := rootProdCoeff [-y]) p
    (rootProdCoeff_zero _) ?_ (by omega) (by omega)
  intro m hm
  obtain ⟨M, rfl⟩ : ∃ M : ℕ, m = (M : ℤ) := ⟨m.toNat, by omega⟩
  have hsupp : ∀ s, 1 < s → rootProdCoeff ([-y] : List S) s = 0 := fun s hs =>
    rootProdCoeff_eq_zero_of_length_lt (by simpa using hs)
  have hM : M ≠ 0 := by
    intro h
    rw [h] at hm
    exact absurd hm (by norm_num)
  rw [← convCoeff_eq_sum_range_of_support hsupp M, convCoeff_geometric, rootProdCoeff_nil,
    ite_eq_right hM]

/-- **The cut-off fails at `n = 1 ≤ b`, even though `k > R`.**  `𝒟_{1,k}(p) = p y^k`, which
is nonzero at every `p ≠ 0` and `y ≠ 0`, for every `k`.  So `k > R` alone does not force
identical vanishing, and the second condition `n > b` of `eq:rational-cutoff` is
necessary. -/
theorem candMinor_geometric_one (y p : S) {k : ℕ} (hk : 1 ≤ k) :
    candMinor p (fun t => y ^ t) k 1 = p * y ^ k :=
  candMinor_one_row p _ hk

theorem candMinor_geometric_one_ne_zero [NoZeroDivisors S] {y p : S} {k : ℕ} (hk : 1 ≤ k)
    (hy : y ≠ 0) (hp : p ≠ 0) : candMinor p (fun t => y ^ t) k 1 ≠ 0 := by
  rw [candMinor_geometric_one y p hk]
  exact mul_ne_zero hp (pow_ne_zero _ hy)

end EdreiClass
