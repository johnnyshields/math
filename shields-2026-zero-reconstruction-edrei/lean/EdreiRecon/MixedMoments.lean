import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Algebra.BigOperators.Intervals
import EdreiRecon.Reflection
import EdreiRecon.LagrangeInversion

/-!
# Mixed moments

Formalizes `shields-2026-zero-reconstruction-edrei.tex`, §3.5 «Reflection duality and
mixed moments» (`subsec:scalar-weak`, `prop:mixed-moments`).

The mixed moment `m_{r,s} = ∫ p^r (1-p)^s dμ_f(p)` of `eq:mab` is taken here in the
form the binomial expansion of `(1-p)^s` gives it,

    mixedMoment m r s = Σ_{q=0}^{s} (-1)^q C(s,q) m (r+q),

for an arbitrary sequence `m : ℕ → R` over a commutative ring.  That is the whole
measure-free content of `prop:mixed-moments`: no integral, no positivity, and no
normalization of `m 0` is used anywhere below.

* `mixedMoment_zero_left` is the join to `EdreiRecon.Reflection`: `m_{0,s}` is the
  moment reflection `momentRefl m s` of `cor:tau-duality`, so `mixedMoment` extends
  `momentRefl` in the first index.
* `mixedMoment_powerSum` is the first display of `prop:mixed-moments`: `eq:exact-powers`
  extended to `ℓ = 0` propagates through the binomial expansion to
  `P_{r,s} = n m_{r,s} + γ_{r,s}`, with the *same* rule `mixedMoment` applied to the
  correction sequence.  `correction_zero` is the normalization the paper reads off
  `Σ_{j=1}^{n-1} 1 = n-1`: `m_0 = 1` forces `γ_0 = -1`.
* `mixedMoment_add_succ` is the Pascal recurrence `m_{r,s+1} + m_{r+1,s} = m_{r,s}`,
  the algebraic form of `p^r(1-p)^s (p + (1-p)) = p^r(1-p)^s`.  It carries the
  bivariate transform on its own.
* `mixedMoment_dual` is `eq:mixed-dual`, `m^f_{r,s} = m^{f^∨}_{s,r}`, proved from the
  recurrence and `momentRefl_involutive` by induction on `s`.
* `coeff_mixedMoment` is `eq:mab-coeff`,
  `m_{r,s} = (-1)^s [t^{r+s}] f^s (t/(1-f))^{r+s}`.  It is stated pole-free: the
  symbol enters as `h = X · hQ` with `hQ · hQinv = 1`, so `f = 1 - h` and the formal
  quotient `t/h` is the power series `hQinv`, and the moments are
  `momentSeq hQinv ℓ = [t^ℓ] hQinv^ℓ`, which is the second form of `eq:moments`
  supplied by `EdreiRecon.LagrangeInversion`.  `momentSeq_eq_logOf_chi` records that
  identification.
* `bivariate_transform` is `eq:bivariate-transform`,
  `(u+v-uv) Σ_{r,s} m_{r,s} u^r v^s = u M_f(u) + v M_{f^∨}(v)`, as an identity of
  genuine two-variable formal power series in `R⟦u⟧⟦v⟧`, together with its
  coefficientwise form `bicoeff_bivariate_transform`.  The partial-fraction identity
  the paper integrates against `μ_f` is not used; the recurrence replaces it.
* `witnessMoment` carries the moments of `f(t) = (1-t)/((1+t)(1+2t))` and pins the
  convention against five computed values of `m_{r,s}`.

Sorry-free.
-/

namespace EdreiRecon

open PowerSeries

variable {R : Type*} [CommRing R]

/-! ### The mixed moment sequence -/

/-- **`eq:mab`, binomially expanded.**  The mixed moment `m_{r,s} = ∫ p^r(1-p)^s dμ`
written out against the ordinary moments `m_ℓ = ∫ p^ℓ dμ`:

    m_{r,s} = Σ_{q=0}^{s} (-1)^q C(s,q) m_{r+q}.

Defined for an arbitrary sequence, which is where every identity of
`prop:mixed-moments` other than `eq:mab-coeff` actually lives. -/
def mixedMoment (m : ℕ → R) (r s : ℕ) : R :=
  ∑ q ∈ Finset.range (s + 1), (-1) ^ q * (s.choose q : R) * m (r + q)

/-- The mixed moment is the moment reflection of the shifted sequence. -/
theorem mixedMoment_eq_momentRefl_shift (m : ℕ → R) (r s : ℕ) :
    mixedMoment m r s = momentRefl (fun j => m (r + j)) s := rfl

@[simp] theorem mixedMoment_zero_right (m : ℕ → R) (r : ℕ) : mixedMoment m r 0 = m r := by
  simp [mixedMoment]

/-- **The join to `EdreiRecon.Reflection`.**  In the first index `0` the mixed moment is
the moment reflection `momentRefl` of `cor:tau-duality`: `m_{0,s} = ∫ (1-p)^s dμ`. -/
theorem mixedMoment_zero_left (m : ℕ → R) (s : ℕ) :
    mixedMoment m 0 s = momentRefl m s := by
  simp [mixedMoment, momentRefl]

theorem mixedMoment_one_right (m : ℕ → R) (r : ℕ) :
    mixedMoment m r 1 = m r - m (r + 1) := by
  simp [mixedMoment, Finset.sum_range_succ]
  ring

theorem mixedMoment_two_right (m : ℕ → R) (r : ℕ) :
    mixedMoment m r 2 = m r - 2 * m (r + 1) + m (r + 2) := by
  simp [mixedMoment, Finset.sum_range_succ]
  ring

/-- **The Pascal recurrence.**  `m_{r,s+1} + m_{r+1,s} = m_{r,s}`, the algebraic form of
`p^r(1-p)^s\,(p + (1-p)) = p^r(1-p)^s`.  This single identity carries
`eq:bivariate-transform` and, with `momentRefl_involutive`, `eq:mixed-dual`. -/
theorem mixedMoment_add_succ (m : ℕ → R) (r s : ℕ) :
    mixedMoment m r (s + 1) + mixedMoment m (r + 1) s = mixedMoment m r s := by
  classical
  -- Peel the `q = 0` term off `m_{r,s+1}` and off `m_{r,s}`, then match the two
  -- shifted sums using Pascal's rule `C(s+1,q+1) = C(s,q) + C(s,q+1)`.
  have hA : mixedMoment m r (s + 1)
      = (∑ q ∈ Finset.range (s + 1),
          (-1 : R) ^ (q + 1) * (((s + 1).choose (q + 1) : ℕ) : R) * m (r + (q + 1))) + m r := by
    rw [mixedMoment, Finset.sum_range_succ'
      (fun q => (-1 : R) ^ q * (((s + 1).choose q : ℕ) : R) * m (r + q)) (s + 1)]
    simp
  have hC : mixedMoment m r s
      = (∑ q ∈ Finset.range s,
          (-1 : R) ^ (q + 1) * ((s.choose (q + 1) : ℕ) : R) * m (r + (q + 1))) + m r := by
    rw [mixedMoment, Finset.sum_range_succ'
      (fun q => (-1 : R) ^ q * ((s.choose q : ℕ) : R) * m (r + q)) s]
    simp
  -- The extra `q = s` term of the shifted sum vanishes, `C(s, s+1) = 0`.
  have hC' : mixedMoment m r s
      = (∑ q ∈ Finset.range (s + 1),
          (-1 : R) ^ (q + 1) * ((s.choose (q + 1) : ℕ) : R) * m (r + (q + 1))) + m r := by
    rw [hC, Finset.sum_range_succ]
    simp
  rw [hA, hC', mixedMoment, add_right_comm, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [Nat.choose_succ_succ]
  push_cast
  rw [show r + 1 + q = r + (q + 1) by omega]
  ring

/-- **`eq:mixed-dual`.**  `m^f_{r,s} = m^{f^∨}_{s,r}`, where the reflected symbol's
moment sequence is `momentRefl m` by `eq:mu-reflection`.  No normalization of `m 0` is
used: the identity is linear in `m` and holds for every sequence. -/
theorem mixedMoment_dual (m : ℕ → R) (r s : ℕ) :
    mixedMoment m r s = mixedMoment (momentRefl m) s r := by
  induction s generalizing r with
  | zero => rw [mixedMoment_zero_right, mixedMoment_zero_left, momentRefl_involutive]
  | succ s ih =>
      have hL : mixedMoment m r (s + 1) = mixedMoment m r s - mixedMoment m (r + 1) s := by
        rw [← mixedMoment_add_succ m r s]; ring
      have hR : mixedMoment (momentRefl m) (s + 1) r
          = mixedMoment (momentRefl m) s r - mixedMoment (momentRefl m) s (r + 1) := by
        rw [← mixedMoment_add_succ (momentRefl m) s r]; ring
      rw [hL, hR, ih r, ih (r + 1)]

/-- **The first display of `prop:mixed-moments`.**  The mixed moment is linear in the
sequence, so `eq:exact-powers` in the form `P_ℓ = n m_ℓ + γ_ℓ` propagates through the
binomial expansion: the mixed power sum `P_{r,s}` is `n m_{r,s} + γ_{r,s}`, with
`γ_{r,s} = Σ_q (-1)^q C(s,q) γ_{r+q}` the same rule applied to the corrections. -/
theorem mixedMoment_powerSum {P m γ : ℕ → R} {n : R} (hP : ∀ l, P l = n * m l + γ l)
    (r s : ℕ) :
    mixedMoment P r s = n * mixedMoment m r s + mixedMoment γ r s := by
  simp only [mixedMoment, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [hP]
  ring

/-- **The `ℓ = 0` normalization.**  `Σ_{j=1}^{n-1} 1 = n - 1` together with `m_0 = 1`
forces `γ_0 = -1`; the paper's "exactly that pair of values". -/
theorem correction_zero {P m γ : ℕ → R} {n : R} (hP : ∀ l, P l = n * m l + γ l)
    (hP0 : P 0 = n - 1) (hm0 : m 0 = 1) : γ 0 = -1 := by
  have h := hP 0
  rw [hP0, hm0, mul_one] at h
  linear_combination -h

/-! ### `eq:mab-coeff`

The symbol enters pole-free.  Write `h = 1 - f` with `constantCoeff h = 0` and
`coeff 1 h` a unit, i.e. `h = X · hQ` with `hQ` a unit of `R⟦X⟧`, witnessed by
`hQ · hQinv = 1`.  Then the formal quotient `t/h(t)` of `eq:moments` is the honest
power series `hQinv`, and `(t/h)^{r+s}` is `hQinv^{r+s}`. -/

/-- **`eq:moments`, second form.**  `m_ℓ = [t^ℓ](t/h)^ℓ = [t^ℓ] hQinv^ℓ`. -/
noncomputable def momentSeq (hQinv : R⟦X⟧) (l : ℕ) : R := coeff l (hQinv ^ l)

/-- `m_0 = 1` is forced, not assumed. -/
@[simp] theorem momentSeq_zero (hQinv : R⟦X⟧) : momentSeq hQinv 0 = 1 := by
  simp [momentSeq]

theorem momentSeq_one (hQinv : R⟦X⟧) : momentSeq hQinv 1 = coeff 1 hQinv := by
  simp [momentSeq]

/-- `hQ^j` cancels `j` of the `r+s` factors of `hQinv^{r+s}`. -/
theorem pow_mul_pow_of_mul_eq_one {hQ hQinv : R⟦X⟧} (huv : hQ * hQinv = 1) {j n : ℕ} (hj : j ≤ n) :
    hQ ^ j * hQinv ^ n = hQinv ^ (n - j) := by
  rw [show hQinv ^ n = hQinv ^ j * hQinv ^ (n - j) by rw [← pow_add]; congr 1; omega,
    ← mul_assoc, ← mul_pow, huv, one_pow, one_mul]

/-- The binomial expansion of `f^s = (1 - X·hQ)^s`, with the coefficients kept as
constant series so that `coeff_C_mul` and `coeff_X_pow_mul'` apply directly. -/
theorem one_sub_X_mul_pow (hQ : R⟦X⟧) (s : ℕ) :
    (1 - X * hQ : R⟦X⟧) ^ s
      = ∑ j ∈ Finset.range (s + 1),
          C ((-1 : R) ^ j * ((s.choose j : ℕ) : R)) * (X ^ j * hQ ^ j) := by
  rw [show (1 - X * hQ : R⟦X⟧) = -(X * hQ) + 1 by ring, add_pow]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [neg_pow, one_pow, mul_one, mul_pow]
  simp only [map_mul, map_pow, map_neg, map_one, map_natCast]
  ring

/-- **`eq:mab-coeff`.**  With `h = X·hQ`, `f = 1 - h` and `hQ·hQinv = 1`,

    m_{r,s} = (-1)^s [t^{r+s}] f(t)^s (t/h(t))^{r+s},

the formal quotient `t/h` being the power series `hQinv`. -/
theorem coeff_mixedMoment {hQ hQinv : R⟦X⟧} (huv : hQ * hQinv = 1) (r s : ℕ) :
    mixedMoment (momentSeq hQinv) r s
      = (-1) ^ s * coeff (r + s) ((1 - X * hQ) ^ s * hQinv ^ (r + s)) := by
  have hsign : ∀ j ≤ s, ((-1 : R)) ^ s * (-1) ^ (s - j) = (-1) ^ j := by
    intro j hj
    rw [← pow_add, show s + (s - j) = j + 2 * (s - j) by omega, pow_add, pow_mul]
    norm_num
  -- Expand `f^s`, cancel `hQ^j` against `hQinv^{r+s}`, and read off `[t^{r+s}]`.
  have hexp : coeff (r + s) ((1 - X * hQ) ^ s * hQinv ^ (r + s))
      = ∑ j ∈ Finset.range (s + 1),
          (-1 : R) ^ j * ((s.choose j : ℕ) : R) * momentSeq hQinv (r + s - j) := by
    rw [one_sub_X_mul_pow, Finset.sum_mul, map_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjs : j ≤ s := by simpa [Nat.lt_succ_iff] using hj
    rw [show C ((-1 : R) ^ j * ((s.choose j : ℕ) : R)) * (X ^ j * hQ ^ j) * hQinv ^ (r + s)
        = C ((-1 : R) ^ j * ((s.choose j : ℕ) : R)) * (X ^ j * (hQ ^ j * hQinv ^ (r + s))) by
        ring,
      pow_mul_pow_of_mul_eq_one huv (by omega : j ≤ r + s), coeff_C_mul, coeff_X_pow_mul',
      ite_eq_left (by omega : j ≤ r + s)]
    rfl
  rw [hexp, Finset.mul_sum, mixedMoment,
    ← Finset.sum_range_reflect
      (fun j => (-1 : R) ^ s * ((-1) ^ j * ((s.choose j : ℕ) : R) * momentSeq hQinv (r + s - j)))
      (s + 1)]
  refine Finset.sum_congr rfl fun q hq => ?_
  have hqs : q ≤ s := by simpa [Nat.lt_succ_iff] using hq
  rw [show s + 1 - 1 - q = s - q by omega, Nat.choose_symm hqs,
    show r + s - (s - q) = r + q by omega,
    show (-1 : R) ^ s * ((-1) ^ (s - q) * ((s.choose q : ℕ) : R) * momentSeq hQinv (r + q))
        = ((-1 : R) ^ s * (-1) ^ (s - q)) * ((s.choose q : ℕ) : R) * momentSeq hQinv (r + q) by
      ring,
    hsign q hqs]

/-- The hypotheses of `coeff_mixedMoment` are satisfiable: `hQ = hQinv = 1` is the
symbol `h = t`, `f = 1 - t`, whose measure is `δ_0`, so `m_{r,s} = [r = 0]`. -/
theorem coeff_mixedMoment_witness (r s : ℕ) :
    mixedMoment (momentSeq (1 : R⟦X⟧)) r s
      = (-1) ^ s * coeff (r + s) ((1 - X * (1 : R⟦X⟧)) ^ s * (1 : R⟦X⟧) ^ (r + s)) :=
  coeff_mixedMoment (by simp) r s

/-- `eq:mab-coeff` in the form the paper displays it, with `f` named. -/
theorem coeff_mixedMoment' {f hQ hQinv : R⟦X⟧} (huv : hQ * hQinv = 1)
    (hf : f = 1 - X * hQ) (r s : ℕ) :
    mixedMoment (momentSeq hQinv) r s
      = (-1) ^ s * coeff (r + s) (f ^ s * hQinv ^ (r + s)) := by
  rw [hf]; exact coeff_mixedMoment huv r s

/-! ### `eq:bivariate-transform`

Two-variable formal series are taken as `R⟦u⟧⟦v⟧ = (R⟦X⟧)⟦X⟧`: the outer variable is
`v` and indexes `s`, the inner variable is `u` and indexes `r`.  `bicoeff F r s` is
`[u^r v^s] F`, and `bicoeff` separates points, so the two-variable identity and its
coefficientwise form are equivalent — both are recorded. -/

section Bivariate

/-- `u`, the inner variable of `R⟦u⟧⟦v⟧`. -/
noncomputable def uVar : (R⟦X⟧)⟦X⟧ := C X

/-- `v`, the outer variable of `R⟦u⟧⟦v⟧`. -/
noncomputable def vVar : (R⟦X⟧)⟦X⟧ := X

/-- `[u^r v^s]`. -/
noncomputable def bicoeff (F : (R⟦X⟧)⟦X⟧) (r s : ℕ) : R := coeff r (coeff s F)

theorem bicoeff_ext {F G : (R⟦X⟧)⟦X⟧} (h : ∀ r s, bicoeff F r s = bicoeff G r s) : F = G :=
  PowerSeries.ext fun s => PowerSeries.ext fun r => h r s

@[simp] theorem bicoeff_add (F G : (R⟦X⟧)⟦X⟧) (r s : ℕ) :
    bicoeff (F + G) r s = bicoeff F r s + bicoeff G r s := by
  simp [bicoeff]

@[simp] theorem bicoeff_sub (F G : (R⟦X⟧)⟦X⟧) (r s : ℕ) :
    bicoeff (F - G) r s = bicoeff F r s - bicoeff G r s := by
  simp [bicoeff]

/-- `M_f(w) = Σ_ℓ m_ℓ w^ℓ`, the moment transform of `eq:M-transform` as a formal
series. -/
noncomputable def momentGF (m : ℕ → R) : R⟦X⟧ := mk m

/-- A one-variable series read in `u`. -/
noncomputable def inU (F : R⟦X⟧) : (R⟦X⟧)⟦X⟧ := C F

/-- A one-variable series read in `v`. -/
noncomputable def inV (F : R⟦X⟧) : (R⟦X⟧)⟦X⟧ := PowerSeries.map C F

/-- `Σ_{r,s ≥ 0} m_{r,s} u^r v^s`. -/
noncomputable def mixedGF (m : ℕ → R) : (R⟦X⟧)⟦X⟧ :=
  mk fun s => mk fun r => mixedMoment m r s

@[simp] theorem bicoeff_mixedGF (m : ℕ → R) (r s : ℕ) :
    bicoeff (mixedGF m) r s = mixedMoment m r s := by
  simp [bicoeff, mixedGF]

@[simp] theorem bicoeff_inU (F : R⟦X⟧) (r s : ℕ) :
    bicoeff (inU F) r s = if s = 0 then coeff r F else 0 := by
  rw [bicoeff, inU, coeff_C]
  split_ifs <;> simp

@[simp] theorem bicoeff_inV (F : R⟦X⟧) (r s : ℕ) :
    bicoeff (inV F) r s = if r = 0 then coeff s F else 0 := by
  rw [bicoeff, inV, coeff_map, coeff_C]

theorem bicoeff_uVar_mul (F : (R⟦X⟧)⟦X⟧) (r s : ℕ) :
    bicoeff (uVar * F) r s = if r = 0 then 0 else bicoeff F (r - 1) s := by
  rw [bicoeff, uVar, coeff_C_mul]
  cases r with
  | zero => simp
  | succ r => simp [coeff_succ_X_mul, bicoeff]

theorem bicoeff_vVar_mul (F : (R⟦X⟧)⟦X⟧) (r s : ℕ) :
    bicoeff (vVar * F) r s = if s = 0 then 0 else bicoeff F r (s - 1) := by
  rw [bicoeff, vVar]
  cases s with
  | zero => simp
  | succ s => simp [coeff_succ_X_mul, bicoeff]

/-- **`eq:bivariate-transform`, coefficientwise.**  The four index regimes of

    (u + v - uv) Σ m_{r,s} u^r v^s = u M_f(u) + v M_{f^∨}(v).

The `(r+1,s+1)` case is the Pascal recurrence; the two edge cases are
`mixedMoment_zero_right` and `mixedMoment_zero_left`. -/
theorem bicoeff_bivariate_transform (m : ℕ → R) (r s : ℕ) :
    bicoeff ((uVar + vVar - uVar * vVar) * mixedGF m) r s
      = bicoeff (uVar * inU (momentGF m) + vVar * inV (momentGF (momentRefl m))) r s := by
  have hsplit : (uVar + vVar - uVar * vVar) * mixedGF m
      = uVar * mixedGF m + vVar * mixedGF m - uVar * (vVar * mixedGF m) := by ring
  rw [hsplit]
  simp only [bicoeff_sub, bicoeff_add, bicoeff_uVar_mul, bicoeff_vVar_mul, bicoeff_mixedGF,
    bicoeff_inU, bicoeff_inV, momentGF, coeff_mk]
  cases r with
  | zero =>
      cases s with
      | zero => simp
      | succ s => simpa using mixedMoment_zero_left m s
  | succ r =>
      cases s with
      | zero => simp
      | succ s =>
          simp only [Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel]
          linear_combination mixedMoment_add_succ m r s

/-- **`eq:bivariate-transform`.**  As an identity of two-variable formal power series in
`R⟦u⟧⟦v⟧`, with `M_{f^∨}` built from the reflected moment sequence `momentRefl m` of
`eq:mu-reflection`. -/
theorem bivariate_transform (m : ℕ → R) :
    (uVar + vVar - uVar * vVar) * mixedGF m
      = uVar * inU (momentGF m) + vVar * inV (momentGF (momentRefl m)) :=
  bicoeff_ext fun r s => bicoeff_bivariate_transform m r s

end Bivariate

/-! ### Compatibility with `eq:moments`

`EdreiRecon.LagrangeInversion` proves the two formulas of `eq:moments` agree.  Reading
its conclusion through `momentSeq` names the sequence this module's `mixedMoment` is
applied to in the paper. -/

section MomentsBridge

variable {A : Type*} [CommRing A] [Algebra ℚ A] [IsAddTorsionFree A] {hQ hQinv chiQ : A⟦X⟧}

/-- `m_ℓ = ℓ [w^ℓ] log(d₁ χ(w)/w)` for `ℓ ≥ 1`, the first form of `eq:moments`, with
`m_ℓ` the sequence `momentSeq hQinv` that `coeff_mixedMoment` expands. -/
theorem momentSeq_eq_logOf_chi (huv : hQ * hQinv = 1)
    (hchi1 : (X * chiQ).subst (X * hQ) = X) (hchi2 : (X * hQ).subst (X * chiQ) = X)
    (d₁ : A) (hd₁ : constantCoeff hQ = d₁) (m : ℕ) :
    (m + 1) • coeff (m + 1) (logOf (C d₁ * chiQ)) = momentSeq hQinv (m + 1) :=
  nsmul_coeff_logOf_chi huv hchi1 hchi2 d₁ hd₁ m

end MomentsBridge

/-! ### A witness symbol

`f(t) = (1-t)/((1+t)(1+2t))`, so `h = 1 - f = (4t + 2t²)/((1+t)(1+2t))`, `d₁ = 4`, and
`t/h = (1+t)(1+2t)/(4+2t)`.  The moments `m_ℓ = [t^ℓ](t/h)^ℓ` below are that
computation; the five `mixedMoment` values pin this module's index convention against
the paper's. -/

/-- Moments `m_ℓ` of the witness symbol, `ℓ ≤ 7`. -/
def witnessMoment : ℕ → ℚ
  | 0 => 1
  | 1 => 5 / 8
  | 2 => 31 / 64
  | 3 => 103 / 256
  | 4 => 1411 / 4096
  | 5 => 4915 / 16384
  | 6 => 34619 / 131072
  | 7 => 122867 / 524288
  | _ => 0

theorem witness_mixedMoment_0_1 : mixedMoment witnessMoment 0 1 = 3 / 8 := by
  norm_num [mixedMoment, Finset.sum_range_succ, witnessMoment]

theorem witness_mixedMoment_1_1 : mixedMoment witnessMoment 1 1 = 9 / 64 := by
  norm_num [mixedMoment, Finset.sum_range_succ, witnessMoment]

theorem witness_mixedMoment_2_1 : mixedMoment witnessMoment 2 1 = 21 / 256 := by
  norm_num [mixedMoment, Finset.sum_range_succ, witnessMoment]

theorem witness_mixedMoment_1_2 : mixedMoment witnessMoment 1 2 = 15 / 256 := by
  norm_num [mixedMoment, Finset.sum_range_succ, witnessMoment]

theorem witness_mixedMoment_3_3 : mixedMoment witnessMoment 3 3 = 621 / 131072 := by
  norm_num [mixedMoment, Finset.sum_range_succ, witnessMoment]

end EdreiRecon
