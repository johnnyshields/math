/-
# Reduced Sturm arrays on a rational stratum

Formalizes `shields-2026-edrei-spectral-classification.tex`, §10 «Rational hook compactification»
(`sec:rational`, `thm:rational-sturm`, `eq:residual-degree`, `eq:equal-degree-alternation`,
`eq:equal-degree-alternation-dual`), together with the arithmetic half of
`prop:app-residual-degree`.

Three independent pieces.

**The residual degree.**  `residualDegreeInt n k a b` is `eq:residual-degree`,
`n - k - δ₀(n,k) - δ₁(n,k)`, over `ℤ` — the reading `eq:delta0` and `eq:delta1` are stated in,
their ceiling arguments genuinely going negative.  At `k < max a b` it starts at `0`
(`residualDegreeInt_self`), is nonnegative (`residualDegreeInt_nonneg`), and increases by `0` or
`1` at each step (`residualDegreeInt_succ`).  The increment is proved by telescoping the window
sum of `eq:delta0` rather than by counting divisibilities: raising `n` by one shifts the window
by one place, so all but the two end terms cancel (`delta0_succ_sub`) and the difference is a
gap of two ceilings whose arguments differ by `s = k - b < r = a - b`
(`Packing.ceilDivInt`, `ceilDivInt_sub_mem`).  `residualDegree_succ_eq_iff` reads the paper's
"a degree not gained by the residual is a degree gained by an endpoint": the increment is zero
exactly when `δ₀ + δ₁` rises by one.  `residualDegreeInt_succ_of_eq` is the `a = b` collapse, so
an equal-degree step forces `a ≠ b`.

**The abstract variable-degree Sturm array.**  `IsVarSturmFamily Q m u v` weakens
`SturmArray.IsSturmFamily` in exactly one place: `Q n` has degree `m n` for a sequence `m`
starting at `0` and rising by `0` or `1`, rather than degree `n`.  The endpoint conditions become
`0 < (-1)^(m n) * (Q n).eval u` and `0 < (Q n).eval v`, and the Toda sign relation is unchanged.
`exists_isVarSturmRoots` gives `m n` simple interior zeros, and `IsVarSturmRoots.step` gives one
interlacing statement covering both regimes, indexed by `absorb m n = m n + 1 - m (n+1) ∈ {0,1}`:
`x i < z j` when `i < j + absorb`, and `z j < x i` when `j + absorb ≤ i`.  At `absorb = 0` this
is ordinary interlacing `z i < x i < z (i+1)`; at `absorb = 1` it is
`x j < z j < x (j+1)`, `eq:equal-degree-alternation` with the smallest zero absorbed at the left
endpoint.

**The rational stratum.**  `IsRationalStaircase D Dlo Dhi Dh k a b` collects, at an odd rank
`k < max a b`, the inputs `thm:rational-sturm` consumes: `eq:Toda-new`, the structural
factorization `eq:app-full-factor`, the residual degree `prop:app-residual-degree`, the two
endpoint signs of `prop:app-order-one`, and `prop:app-even-positive` at the ranks `k ± 1`.
`toda_residual` transports the Toda sign relation through the structural factors, which are
positive on `(0,1)`.  The direct family `Dh (· + k)` is a `IsVarSturmFamily` when `b ≤ a`
(`IsRationalStaircase.isVarSturmFamily`); when `a < b` the endpoint signs are wrong and the
reflection `eq:D-duality` is used instead, in the twisted form
`dualResidual Dh k j = (-1)^j • (Dh (j+k)).comp (1 - X)` — the twist is what preserves the Toda
sign, and `δ₁ + m = n - k` on that stratum is what makes it work.  `rational_sturm` is the zero
count on both strata; `rational_sturm_alternation` and `rational_sturm_alternation_dual` are the
alternation, and `equal_degree_alternation` and `equal_degree_alternation_dual` are their
equal-degree specializations, `eq:equal-degree-alternation` and its dual.  Reflection carries a
left absorption to a right one, which is why the two strata get two statements: on the direct
side the comparison is `i < q + absorbRat n k a b`, on the reflected side it is `i < q` at every
step.

The even-rank positivity of `prop:app-even-positive` enters as the two fields
`even_lo : EvenRankPositive Dlo k` and `even_hi : EvenRankPositive Dhi (k + 1)` of
`IsRationalStaircase`, and so sits in the *type* of every theorem below — never as an `axiom` and
never as a `sorry`.  The thresholds are the ones the proposition supplies: it gives
`𝒟_{n,m}(p) > 0` for even `m ≤ R` and `n ≥ m`, so at the flanking ranks `k - 1` and `k + 1` it
covers `n ≥ k - 1` and `n ≥ k + 1`, and the fields ask for no more.

`evenRankPositive_staircasePoly` fills the predicate on a concrete symbol from
`RationalOrders.candMinor_pos_of_even`, which asks less than the predicate delivers: the
amplitudes of `eq:app-Laplace` are independent of the spectral parameter, so one point where the
determinant is nonzero forces positivity throughout `(0,1)`.  That reading needs a nonzero hook
minor, but `prop:app-even-positive` does not: the paper notes after its proof that the
proposition holds at every rank `m ≤ R` *including those where* `Δ_{n,m} = 0`, and
`scripts/verify_appB_even_rank_positivity_3.py` exhibits six such configurations.  `EvenRank`
proves it in that generality (`staircasePoly_pos_of_even`), so `even_lo` and `even_hi` are
discharged and `EvenRank.exists_isRationalStaircase` builds this structure with no field
assumed.

Sorry-free.
-/
import Mathlib
import EdreiClass.Packing
import EdreiClass.Parity
import EdreiClass.RationalOrders
import EdreiClass.EdreiDuality
import EdreiClass.SturmArray

namespace EdreiClass

open Polynomial

namespace RationalSturm

/-! ### Ceiling arithmetic -/

/-- The defining bracket of `Packing.ceilDivInt`: `⌈x/r⌉` is the unique integer `c` with
`r(c-1) < x ≤ rc`. -/
theorem ceilDivInt_spec {x r : ℤ} (hr : 0 < r) :
    (Packing.ceilDivInt x r - 1) * r < x ∧ x ≤ Packing.ceilDivInt x r * r := by
  have hrQ : (0 : ℚ) < (r : ℚ) := by exact_mod_cast hr
  have hle : ((x : ℚ)) / (r : ℚ) ≤ ((Packing.ceilDivInt x r : ℤ) : ℚ) := by
    rw [Packing.ceilDivInt]
    exact_mod_cast Int.le_ceil ((x : ℚ) / (r : ℚ))
  have hlt : ((Packing.ceilDivInt x r : ℤ) : ℚ) < (x : ℚ) / (r : ℚ) + 1 := by
    rw [Packing.ceilDivInt]
    exact_mod_cast Int.ceil_lt_add_one ((x : ℚ) / (r : ℚ))
  constructor
  · have h1 : ((Packing.ceilDivInt x r : ℤ) : ℚ) - 1 < (x : ℚ) / (r : ℚ) := by linarith
    have h2 : (((Packing.ceilDivInt x r : ℤ) : ℚ) - 1) * (r : ℚ) < (x : ℚ) :=
      (lt_div_iff₀ hrQ).mp h1
    exact_mod_cast h2
  · have h2 : (x : ℚ) ≤ ((Packing.ceilDivInt x r : ℤ) : ℚ) * (r : ℚ) := (div_le_iff₀ hrQ).mp hle
    exact_mod_cast h2

/-- Two ceilings whose arguments differ by less than the modulus differ by `0` or `1`.  This is
the whole of the increment claim of `prop:app-residual-degree`, once the window sum of
`eq:delta0` has been telescoped. -/
theorem ceilDivInt_sub_mem {x y r : ℤ} (hr : 0 < r) (hxy : x ≤ y) (hlt : y - x < r) :
    Packing.ceilDivInt y r - Packing.ceilDivInt x r = 0 ∨
      Packing.ceilDivInt y r - Packing.ceilDivInt x r = 1 := by
  obtain ⟨h1x, h2x⟩ := ceilDivInt_spec (x := x) hr
  obtain ⟨h1y, h2y⟩ := ceilDivInt_spec (x := y) hr
  set cx := Packing.ceilDivInt x r with hcx
  set cy := Packing.ceilDivInt y r with hcy
  have hlo : cx ≤ cy := by
    by_contra hcon
    push Not at hcon
    have : cy * r ≤ (cx - 1) * r := mul_le_mul_of_nonneg_right (by omega) hr.le
    linarith
  have hhi : cy ≤ cx + 1 := by
    by_contra hcon
    push Not at hcon
    have hexp : (cx + 1) * r = cx * r + r := by ring
    have : (cx + 1) * r ≤ (cy - 1) * r := mul_le_mul_of_nonneg_right (by omega) hr.le
    linarith
  omega

/-! ### The excess exponents `eq:delta0` and `eq:delta1` -/

/-- Reindexing a window sum `∑_{j=1}^{s}` as a range sum. -/
theorem sum_Icc_one_eq_sum_range {M : Type*} [AddCommMonoid M] (g : ℕ → M) (s : ℕ) :
    ∑ j ∈ Finset.Icc 1 s, g j = ∑ i ∈ Finset.range s, g (i + 1) := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ s + 1), ih, Finset.sum_range_succ]

/-- `eq:delta1` is `eq:delta0` with the two degrees exchanged — the dual symbol of
`eq:D-duality`, at the level of the excess exponents. -/
theorem delta1_eq_delta0_swap (n k a b : ℕ) :
    Packing.delta1 n k a b = Packing.delta0 n k b a := rfl

/-- Raising `n` by one slides the window of `eq:delta0` by one place, so the sum telescopes to
the incoming ceiling minus the outgoing one. -/
theorem delta0_succ_sub (n k a b : ℕ) (hba : b < a) (hbk : b < k) :
    Packing.delta0 (n + 1) k a b - Packing.delta0 n k a b
      = Packing.ceilDivInt ((n : ℤ) - a + 1) ((a : ℤ) - b)
        - Packing.ceilDivInt ((n : ℤ) - a + 1 - ((k - b : ℕ) : ℤ)) ((a : ℤ) - b) := by
  set r : ℤ := (a : ℤ) - b with hr
  set s : ℕ := k - b with hs
  set N : ℤ := (n : ℤ) - a + 1 with hN
  have hd0 : Packing.delta0 n k a b
      = ∑ i ∈ Finset.range s, Packing.ceilDivInt (N - ((i : ℤ) + 1)) r := by
    rw [Packing.delta0, ite_eq_left ⟨hba, hbk⟩, sum_Icc_one_eq_sum_range]
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    push_cast [hN]
    ring
  have hd1 : Packing.delta0 (n + 1) k a b
      = ∑ i ∈ Finset.range s, Packing.ceilDivInt (N - (i : ℤ)) r := by
    rw [Packing.delta0, ite_eq_left ⟨hba, hbk⟩, sum_Icc_one_eq_sum_range]
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    push_cast [hN]
    ring
  have htel : ∑ i ∈ Finset.range s,
      (Packing.ceilDivInt (N - (i : ℤ)) r - Packing.ceilDivInt (N - ((i : ℤ) + 1)) r)
        = Packing.ceilDivInt (N - ((0 : ℕ) : ℤ)) r - Packing.ceilDivInt (N - ((s : ℕ) : ℤ)) r :=
    Finset.sum_range_sub' (fun i : ℕ => Packing.ceilDivInt (N - (i : ℤ)) r) s
  rw [hd0, hd1, ← Finset.sum_sub_distrib, htel]
  push_cast
  ring_nf

/-- **The increment lemma for `eq:delta0`**, the arithmetic half of `prop:app-residual-degree`.
Below the terminal rank the excess exponent at `p = 0` grows by `0` or `1` per step.  The
hypothesis `k < a` is load-bearing: at `k ≥ a` the window is at least as long as the period and
the increment can exceed `1`. -/
theorem delta0_succ_sub_mem (n k a b : ℕ) (hka : k < a) :
    Packing.delta0 (n + 1) k a b - Packing.delta0 n k a b = 0 ∨
      Packing.delta0 (n + 1) k a b - Packing.delta0 n k a b = 1 := by
  by_cases hcond : b < a ∧ b < k
  · obtain ⟨hba, hbk⟩ := hcond
    rw [delta0_succ_sub n k a b hba hbk]
    have hr : (0 : ℤ) < (a : ℤ) - b := by omega
    have hcast : ((k - b : ℕ) : ℤ) = (k : ℤ) - b := by omega
    refine ceilDivInt_sub_mem hr ?_ ?_ <;> rw [hcast] <;> omega
  · rw [Packing.delta0, Packing.delta0, ite_eq_right hcond, ite_eq_right hcond]
    simp

/-- The increment lemma for `eq:delta1`, by the degree swap of `delta1_eq_delta0_swap`. -/
theorem delta1_succ_sub_mem (n k a b : ℕ) (hkb : k < b) :
    Packing.delta1 (n + 1) k a b - Packing.delta1 n k a b = 0 ∨
      Packing.delta1 (n + 1) k a b - Packing.delta1 n k a b = 1 := by
  simpa only [delta1_eq_delta0_swap] using delta0_succ_sub_mem n k b a hkb

/-- The base of the induction: at `n = k` no degree has yet been absorbed at `p = 0`.  Every
window entry `k - a - j + 1` lies in `[1 - r, -1]`, so every ceiling is `0`. -/
theorem delta0_self (k a b : ℕ) (hka : k < a) : Packing.delta0 k k a b = 0 := by
  by_cases hcond : b < a ∧ b < k
  · obtain ⟨hba, hbk⟩ := hcond
    rw [Packing.delta0, ite_eq_left ⟨hba, hbk⟩]
    refine Finset.sum_eq_zero fun j hj => ?_
    obtain ⟨hj1, hj2⟩ := Finset.mem_Icc.mp hj
    have hr : (0 : ℤ) < (a : ℤ) - b := by omega
    have hjb : (j : ℤ) ≤ (k : ℤ) - b := by
      have : j ≤ k - b := hj2
      omega
    have hj1' : (1 : ℤ) ≤ (j : ℤ) := by exact_mod_cast hj1
    refine Packing.ceilDivInt_eq_of hr ?_ ?_ <;> omega
  · rw [Packing.delta0, ite_eq_right hcond]

/-- The base of the induction for `eq:delta1`. -/
theorem delta1_self (k a b : ℕ) (hkb : k < b) : Packing.delta1 k k a b = 0 := by
  simpa only [delta1_eq_delta0_swap] using delta0_self k b a hkb

/-- Below the terminal rank the excess exponent at `p = 1` is nonnegative on the hook: it starts
at `0` and never decreases. -/
theorem delta1_nonneg (n k a b : ℕ) (hkb : k < b) (hn : k ≤ n) :
    0 ≤ Packing.delta1 n k a b := by
  obtain ⟨j, rfl⟩ : ∃ j, n = k + j := ⟨n - k, by omega⟩
  induction j with
  | zero => rw [Nat.add_zero, delta1_self k a b hkb]
  | succ j ih =>
    have hs := delta1_succ_sub_mem (k + j) k a b hkb
    rw [show k + (j + 1) = (k + j) + 1 by omega]
    have := ih (by omega)
    omega

/-! ### The residual degree `eq:residual-degree` -/

/-- `eq:residual-degree`, `m_{n,k} = n - k - δ₀(n,k) - δ₁(n,k)`, read over `ℤ`. -/
noncomputable def residualDegreeInt (n k a b : ℕ) : ℤ :=
  (n : ℤ) - k - Packing.delta0 n k a b - Packing.delta1 n k a b

/-- The residual degree as a natural number, which is what `natDegree` asks for. -/
noncomputable def residualDegree (n k a b : ℕ) : ℕ := (residualDegreeInt n k a b).toNat

/-- `residualDegreeInt` and `RationalOrders.residualDeg` are the same function of the same four
arguments, so `prop:app-residual-degree` and `thm:rational-sturm` count the same degree.

The two increment lemmas are not the same statement.  `RationalOrders.residualDeg_increment_mem`
holds for `k ≤ max a b` and `max a b ≤ n`; `residualDegreeInt_succ` holds for `k < max a b` and
every `n`.  Neither implies the other, and the Sturm induction needs the second: it starts at
`n = k`, which on a stratum with `k < R` is below `R`, and the closed packing form the first is
proved from is only available from `n = R` on.  In exchange, `residualDegreeInt_succ` stops one
rank short: at `k = R` the block count `k - b` equals the period `a - b`, and `ceilDivInt_sub_mem`
asks for a gap strictly below the period, so the telescoped route does not reach that rank. -/
theorem residualDegreeInt_eq_residualDeg (n k a b : ℕ) :
    residualDegreeInt n k a b = RationalOrders.residualDeg n k a b := rfl

/-- `m_{k,k} = 0`: the paper's start of the induction, at the top of the hook. -/
theorem residualDegreeInt_self (k a b : ℕ) (hk : k < max a b) :
    residualDegreeInt k k a b = 0 := by
  rw [residualDegreeInt]
  rcases lt_trichotomy a b with hab | hab | hab
  · have hkb : k < b := lt_of_lt_of_le hk (by simp [max_eq_right hab.le])
    rw [delta1_self k a b hkb, Packing.delta0, ite_eq_right (by omega)]
    omega
  · subst hab
    obtain ⟨h0, h1⟩ := Packing.delta_eq_zero_of_eq k k a
    rw [h0, h1]; omega
  · have hka : k < a := lt_of_lt_of_le hk (by simp [max_eq_left hab.le])
    rw [delta0_self k a b hka, Packing.delta1, ite_eq_right (by omega)]
    omega

/-- **The increment of `eq:residual-degree` lies in `{0,1}`**, `prop:app-residual-degree`.  The
step gains one degree in `n`; it is spent either on the residual or on exactly one of the two
structural endpoint factors. -/
theorem residualDegreeInt_succ (n k a b : ℕ) (hk : k < max a b) :
    residualDegreeInt (n + 1) k a b = residualDegreeInt n k a b ∨
      residualDegreeInt (n + 1) k a b = residualDegreeInt n k a b + 1 := by
  simp only [residualDegreeInt]
  rcases lt_trichotomy a b with hab | hab | hab
  · have hkb : k < b := lt_of_lt_of_le hk (by simp [max_eq_right hab.le])
    have h0 : Packing.delta0 n k a b = 0 := by rw [Packing.delta0, ite_eq_right (by omega)]
    have h0' : Packing.delta0 (n + 1) k a b = 0 := by rw [Packing.delta0, ite_eq_right (by omega)]
    rcases delta1_succ_sub_mem n k a b hkb with h | h <;> push_cast <;> omega
  · subst hab
    obtain ⟨h0, h1⟩ := Packing.delta_eq_zero_of_eq n k a
    obtain ⟨h0', h1'⟩ := Packing.delta_eq_zero_of_eq (n + 1) k a
    rw [h0, h1, h0', h1']
    push_cast; omega
  · have hka : k < a := lt_of_lt_of_le hk (by simp [max_eq_left hab.le])
    have h1 : Packing.delta1 n k a b = 0 := by rw [Packing.delta1, ite_eq_right (by omega)]
    have h1' : Packing.delta1 (n + 1) k a b = 0 := by rw [Packing.delta1, ite_eq_right (by omega)]
    rcases delta0_succ_sub_mem n k a b hka with h | h <;> push_cast <;> omega

/-- On the balanced stratum `a = b` there is no excess exponent at either endpoint, so the
residual degree gains the full step.  Hence an equal-degree step forces `a ≠ b`, which is what
splits `thm:rational-sturm` into `eq:equal-degree-alternation` and its dual. -/
theorem residualDegreeInt_succ_of_eq (n k a : ℕ) :
    residualDegreeInt (n + 1) k a a = residualDegreeInt n k a a + 1 := by
  simp only [residualDegreeInt]
  obtain ⟨h0, h1⟩ := Packing.delta_eq_zero_of_eq n k a
  obtain ⟨h0', h1'⟩ := Packing.delta_eq_zero_of_eq (n + 1) k a
  rw [h0, h1, h0', h1']
  push_cast; omega

/-- The residual degree is nonnegative on the hook, by induction from `m_{k,k} = 0`. -/
theorem residualDegreeInt_nonneg (n k a b : ℕ) (hk : k < max a b) (hn : k ≤ n) :
    0 ≤ residualDegreeInt n k a b := by
  obtain ⟨j, rfl⟩ : ∃ j, n = k + j := ⟨n - k, by omega⟩
  induction j with
  | zero => rw [Nat.add_zero, residualDegreeInt_self k a b hk]
  | succ j ih =>
    have hstep := residualDegreeInt_succ (k + j) k a b hk
    rw [show k + (j + 1) = (k + j) + 1 by omega]
    have := ih (by omega)
    omega

/-- `m_{k,k} = 0` in natural-number form. -/
theorem residualDegree_self (k a b : ℕ) (hk : k < max a b) : residualDegree k k a b = 0 := by
  rw [residualDegree, residualDegreeInt_self k a b hk]; rfl

/-- The increment of `eq:residual-degree`, in natural-number form. -/
theorem residualDegree_succ (n k a b : ℕ) (hk : k < max a b) (hn : k ≤ n) :
    residualDegree (n + 1) k a b = residualDegree n k a b ∨
      residualDegree (n + 1) k a b = residualDegree n k a b + 1 := by
  have h1 := residualDegreeInt_nonneg n k a b hk hn
  have h2 := residualDegreeInt_nonneg (n + 1) k a b hk (by omega)
  have h3 := Int.toNat_of_nonneg h1
  have h4 := Int.toNat_of_nonneg h2
  rcases residualDegreeInt_succ n k a b hk with h | h <;>
    simp only [residualDegree] <;> omega

/-- The balanced collapse, in natural-number form. -/
theorem residualDegree_succ_of_eq (n k a : ℕ) (hk : k < a) (hn : k ≤ n) :
    residualDegree (n + 1) k a a = residualDegree n k a a + 1 := by
  have hmax : k < max a a := by simpa using hk
  have h1 := residualDegreeInt_nonneg n k a a hmax hn
  have h2 := residualDegreeInt_nonneg (n + 1) k a a hmax (by omega)
  have h3 := Int.toNat_of_nonneg h1
  have h4 := Int.toNat_of_nonneg h2
  have h := residualDegreeInt_succ_of_eq n k a
  simp only [residualDegree]
  omega

/-- **The endpoint ledger.**  The residual degree stays put exactly when the step's one new
degree is absorbed by a structural endpoint zero — `δ₀ + δ₁` rising by one.  This is the paper's
"the increase falls on `δ₀(n,k)` when `a > b` and on `δ₁(n,k)` when `b > a`", read as an
equivalence. -/
theorem residualDegree_succ_eq_iff (n k a b : ℕ) (hk : k < max a b) (hn : k ≤ n) :
    residualDegree (n + 1) k a b = residualDegree n k a b ↔
      Packing.delta0 (n + 1) k a b + Packing.delta1 (n + 1) k a b
        = Packing.delta0 n k a b + Packing.delta1 n k a b + 1 := by
  have h1 := residualDegreeInt_nonneg n k a b hk hn
  have h2 := residualDegreeInt_nonneg (n + 1) k a b hk (by omega)
  have h3 := Int.toNat_of_nonneg h1
  have h4 := Int.toNat_of_nonneg h2
  simp only [residualDegree, residualDegreeInt] at *
  push_cast at *
  omega

/-! ### The abstract variable-degree Sturm array -/

variable {Q : ℕ → Polynomial ℝ} {m : ℕ → ℕ} {u v : ℝ}

/-- A **variable-degree Sturm family** on `(u,v)`: `SturmArray.IsSturmFamily` with the degree
sequence `m` in place of the index, `m` starting at `0` and rising by `0` or `1`.  The endpoint
alternation is read off `m n`, not off `n`; the Toda sign relation `eq:Toda-new` is unchanged. -/
structure IsVarSturmFamily (Q : ℕ → Polynomial ℝ) (m : ℕ → ℕ) (u v : ℝ) : Prop where
  /-- The interval is nondegenerate. -/
  lt : u < v
  /-- `Q n` has degree `m n`. -/
  degree : ∀ n, (Q n).natDegree = m n
  /-- The array starts with a constant. -/
  base : m 0 = 0
  /-- The degree rises by `0` or `1`, `prop:app-residual-degree`. -/
  step : ∀ n, m (n + 1) = m n ∨ m (n + 1) = m n + 1
  /-- `eq:Toda-new` at an interior zero. -/
  toda : ∀ n : ℕ, 1 ≤ n → ∀ x ∈ Set.Ioo u v, (Q n).eval x = 0 →
      (Q (n + 1)).eval x * (Q (n - 1)).eval x < 0
  /-- The sign at the left endpoint alternates with the degree. -/
  left : ∀ n, 0 < (-1 : ℝ) ^ (m n) * (Q n).eval u
  /-- The sign at the right endpoint is positive. -/
  right : ∀ n, 0 < (Q n).eval v

/-- The degree sequence never outruns the index. -/
theorem IsVarSturmFamily.deg_le (h : IsVarSturmFamily Q m u v) (n : ℕ) : m n ≤ n := by
  induction n with
  | zero => exact le_of_eq h.base
  | succ n ih => rcases h.step n with h1 | h1 <;> omega

/-- No member vanishes identically: each is positive at `v`. -/
theorem IsVarSturmFamily.ne_zero (h : IsVarSturmFamily Q m u v) (n : ℕ) : Q n ≠ 0 := by
  intro hz
  have := h.right n
  rw [hz] at this
  simp at this

/-- The conclusion at index `n`: `m n` simple interior zeros, in increasing order, exhausting
`Q n`, together with the two sign statements the induction propagates. -/
structure IsVarSturmRoots (Q : ℕ → Polynomial ℝ) (m : ℕ → ℕ) (u v : ℝ) (n : ℕ)
    (x : Fin (m n) → ℝ) : Prop where
  /-- The zeros are listed in increasing order. -/
  mono : StrictMono x
  /-- Every zero is interior. -/
  mem : ∀ i, x i ∈ Set.Ioo u v
  /-- Every listed point is a zero. -/
  isRoot : ∀ i, (Q n).eval (x i) = 0
  /-- The list is exhaustive. -/
  exhaust : ∀ t : ℝ, (Q n).eval t = 0 → ∃ i, t = x i
  /-- Every zero is simple. -/
  simple : ∀ i, (Q n).rootMultiplicity (x i) = 1
  /-- The root count is the degree. -/
  card : Multiset.card (Q n).roots = m n
  /-- The sign of `Q n` on the `j`-th gap. -/
  gapSign : ∀ j : ℕ, j ≤ m n → ∀ t : ℝ, t ∈ Set.Ioo u v →
      (∀ i : Fin (m n), i.val < j → x i < t) → (∀ i : Fin (m n), j ≤ i.val → t < x i) →
      0 < (-1 : ℝ) ^ (m n - j) * (Q n).eval t
  /-- The previous member alternates on the zeros of `Q n`. -/
  prevSign : ∀ i : Fin (m n), 0 < (-1 : ℝ) ^ (m n - 1 - i.val) * (Q (n - 1)).eval (x i)

/-- The absorption index of the step `n → n+1`: `0` when the residual degree rises, `1` when it
stays put and the extreme zero is absorbed at the left endpoint. -/
def absorb (m : ℕ → ℕ) (n : ℕ) : ℕ := m n + 1 - m (n + 1)

theorem absorb_le_one (h : IsVarSturmFamily Q m u v) (n : ℕ) : absorb m n ≤ 1 := by
  rcases h.step n with h1 | h1 <;> simp only [absorb, h1] <;> omega

theorem add_absorb (h : IsVarSturmFamily Q m u v) (n : ℕ) : m (n + 1) + absorb m n = m n + 1 := by
  rcases h.step n with h1 | h1 <;> simp only [absorb, h1] <;> omega

/-! ### Base case -/

/-- The induction starts at `n = 0`, where `Q 0` is a positive constant.  This is the paper's
start at `n = k`, where `m_{k,k} = 0`. -/
theorem isVarSturmRoots_zero (h : IsVarSturmFamily Q m u v) :
    ∃ x : Fin (m 0) → ℝ, IsVarSturmRoots Q m u v 0 x := by
  have hm0 : m 0 = 0 := h.base
  have hdeg : (Q 0).natDegree = 0 := by rw [h.degree 0, hm0]
  have hconst : ∀ t : ℝ, (Q 0).eval t = (Q 0).coeff 0 := by
    intro t
    conv_lhs => rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg]
    simp
  have hpos : ∀ t : ℝ, 0 < (Q 0).eval t := by
    intro t
    rw [hconst t, ← hconst v]
    exact h.right 0
  have hempty : ∀ i : Fin (m 0), False := fun i => absurd i.isLt (by omega)
  refine ⟨fun i => (hempty i).elim, ⟨fun a b _ => (hempty a).elim, fun i => (hempty i).elim,
    fun i => (hempty i).elim, ?_, fun i => (hempty i).elim, ?_, ?_, fun i => (hempty i).elim⟩⟩
  · intro t ht
    exact absurd ht (ne_of_gt (hpos t))
  · have hle := Polynomial.card_roots' (Q 0)
    rw [h.degree 0, hm0] at hle
    rw [hm0]
    exact Nat.le_zero.mp hle
  · intro j hj t _ _ _
    have hj0 : j = 0 := by omega
    subst hj0
    simpa [hm0] using hpos t

/-! ### The induction step -/

/-- **The variable-degree induction step.**  The previous member alternates on the zeros of
`Q n`; the sign relation `eq:Toda-new` transfers that alternation to `Q (n+1)`; the intermediate
value theorem places one zero of `Q (n+1)` in each of the `m (n+1)` gaps cut out by the wall list
truncated by `absorb m n` at the left; and `deg (Q (n+1)) = m (n+1)` exhausts them.

The single interlacing conclusion covers both regimes.  When `absorb m n = 0` it is ordinary
strict interlacing `z i < x i < z (i+1)`; when `absorb m n = 1` the left endpoint has swallowed
one zero and it is `x j < z j < x (j+1)`, `eq:equal-degree-alternation`. -/
theorem IsVarSturmRoots.step {n : ℕ} {x : Fin (m n) → ℝ} (hx : IsVarSturmRoots Q m u v n x)
    (h : IsVarSturmFamily Q m u v) :
    ∃ z : Fin (m (n + 1)) → ℝ, IsVarSturmRoots Q m u v (n + 1) z ∧
      ∀ (j : Fin (m (n + 1))) (i : Fin (m n)),
        (i.val < j.val + absorb m n → x i < z j) ∧
        (j.val + absorb m n ≤ i.val → z j < x i) := by
  set c : ℕ := absorb m n with hcdef
  have hc : m (n + 1) + c = m n + 1 := add_absorb h n
  have hc1 : c ≤ 1 := absorb_le_one h n
  have hmn : m n ≤ n := h.deg_le n
  -- The `m n + 2` walls `u, x 0, …, x (m n - 1), v`.
  obtain ⟨w, hw0, hwsucc, hwtop⟩ :
      ∃ w : ℕ → ℝ, w 0 = u ∧ (∀ (j : ℕ) (hj : j < m n), w (j + 1) = x ⟨j, hj⟩) ∧
        w (m n + 1) = v := by
    refine ⟨fun j => if j = 0 then u else if hj : j - 1 < m n then x ⟨j - 1, hj⟩ else v, ?_, ?_,
      ?_⟩
    · simp
    · intro j hj
      dsimp only
      rw [ite_eq_right (Nat.succ_ne_zero j)]
      simp only [Nat.add_sub_cancel]
      rw [dite_eq_left hj]
    · dsimp only
      rw [ite_eq_right (Nat.succ_ne_zero (m n))]
      simp only [Nat.add_sub_cancel]
      rw [dite_eq_right (lt_irrefl (m n))]
  have hwroot : ∀ i : Fin (m n), w (i.val + 1) = x i := fun i => hwsucc i.val i.isLt
  have hwlt : ∀ j : ℕ, j ≤ m n → w j < w (j + 1) := by
    intro j hj
    by_cases hj0 : j = 0
    · subst hj0
      rw [hw0]
      by_cases hm : 0 < m n
      · rw [hwsucc 0 hm]
        exact (hx.mem ⟨0, hm⟩).1
      · have hm0 : m n = 0 := by omega
        rw [show (0 : ℕ) + 1 = m n + 1 by omega, hwtop]
        exact h.lt
    · obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
      have him : i < m n := by omega
      rw [hwsucc i him]
      by_cases hi1 : i + 1 < m n
      · rw [hwsucc (i + 1) hi1]
        exact hx.mono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self i))
      · rw [show i + 1 + 1 = m n + 1 by omega, hwtop]
        exact (hx.mem ⟨i, him⟩).2
  have hwmono : ∀ a b : ℕ, a < b → b ≤ m n + 1 → w a < w b := by
    intro a b
    induction b with
    | zero => intro hab; omega
    | succ b ih =>
      intro hab hb
      rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hab) with h1 | h1
      · exact (ih h1 (by omega)).trans (hwlt b (by omega))
      · subst h1; exact hwlt a (by omega)
  have hwmono' : ∀ a b : ℕ, a ≤ b → b ≤ m n + 1 → w a ≤ w b := by
    intro a b hab hb
    rcases eq_or_lt_of_le hab with rfl | hlt
    · exact le_rfl
    · exact (hwmono a b hlt hb).le
  -- `Q (n+1)` alternates along the shifted wall list `w (· + c)`.
  have hwsign : ∀ j : ℕ, j ≤ m (n + 1) →
      0 < (-1 : ℝ) ^ (m (n + 1) - j) * (Q (n + 1)).eval (w (j + c)) := by
    intro j hj
    by_cases hj0 : j + c = 0
    · have hj00 : j = 0 := by omega
      subst hj00
      rw [show (0 : ℕ) + c = 0 by omega, hw0, Nat.sub_zero]
      exact h.left (n + 1)
    by_cases hjt : j + c = m n + 1
    · have hjm : j = m (n + 1) := by omega
      subst hjm
      rw [hjt, hwtop, Nat.sub_self, pow_zero, one_mul]
      exact h.right (n + 1)
    obtain ⟨i, hi⟩ : ∃ i, j + c = i + 1 := ⟨j + c - 1, by omega⟩
    have him : i < m n := by omega
    have hn1 : 1 ≤ n := by omega
    have hprev := hx.prevSign ⟨i, him⟩
    have htoda := h.toda n hn1 (x ⟨i, him⟩) (hx.mem ⟨i, him⟩) (hx.isRoot ⟨i, him⟩)
    rw [hi, hwsucc i him, show m (n + 1) - j = (m n - 1 - i) + 1 by omega, pow_succ]
    rcases neg_one_pow_eq_or ℝ (m n - 1 - i) with ha | ha <;> rw [ha] at hprev ⊢ <;> nlinarith
  -- One zero of `Q (n+1)` in each of the `m (n+1)` gaps.
  have hzex : ∀ j : Fin (m (n + 1)), ∃ y : ℝ,
      w (j.val + c) < y ∧ y < w (j.val + c + 1) ∧ (Q (n + 1)).eval y = 0 := by
    intro j
    have hjm : j.val + c ≤ m n := by omega
    have hs1 := hwsign j.val (by omega)
    have hs2 := hwsign (j.val + 1) (by omega)
    rw [show j.val + 1 + c = j.val + c + 1 by omega] at hs2
    rw [show m (n + 1) - j.val = (m (n + 1) - 1 - j.val) + 1 by omega, pow_succ] at hs1
    rw [show m (n + 1) - (j.val + 1) = m (n + 1) - 1 - j.val by omega] at hs2
    have hneg : (Q (n + 1)).eval (w (j.val + c)) * (Q (n + 1)).eval (w (j.val + c + 1)) < 0 := by
      rcases neg_one_pow_eq_or ℝ (m (n + 1) - 1 - j.val) with ha | ha <;>
        rw [ha] at hs1 hs2 <;> nlinarith
    obtain ⟨y, hy, hy0⟩ := SturmArray.exists_root_of_eval_mul_nonpos _ hneg.le
    rw [Set.uIcc_of_le (hwlt (j.val + c) hjm).le] at hy
    refine ⟨y, lt_of_le_of_ne hy.1 ?_, lt_of_le_of_ne hy.2 ?_, hy0⟩
    · intro heq
      rw [← heq] at hy0
      rw [hy0, zero_mul] at hneg
      exact lt_irrefl 0 hneg
    · intro heq
      rw [heq] at hy0
      rw [hy0, mul_zero] at hneg
      exact lt_irrefl 0 hneg
  choose z hzlo hzhi hzroot using hzex
  have hzmono : StrictMono z := by
    intro p q hpq
    have hpq' : p.val < q.val := hpq
    have h3 : w (p.val + c + 1) ≤ w (q.val + c) := hwmono' _ _ (by omega) (by omega)
    have h1 := hzhi p
    have h2 := hzlo q
    linarith
  have hzmem : ∀ j : Fin (m (n + 1)), z j ∈ Set.Ioo u v := by
    intro j
    refine ⟨?_, ?_⟩
    · calc u = w 0 := hw0.symm
        _ ≤ w (j.val + c) := hwmono' 0 _ (Nat.zero_le _) (by omega)
        _ < z j := hzlo j
    · calc z j < w (j.val + c + 1) := hzhi j
        _ ≤ w (m n + 1) := hwmono' _ _ (by omega) le_rfl
        _ = v := hwtop
  -- Exhaustion by degree.
  have hPne : Q (n + 1) ≠ 0 := h.ne_zero (n + 1)
  have hsnodup : (Multiset.map z Finset.univ.val).Nodup :=
    Multiset.Nodup.map hzmono.injective Finset.univ.nodup
  have hscard : Multiset.card (Multiset.map z Finset.univ.val) = m (n + 1) := by
    rw [Multiset.card_map]; simp
  have hsle : Multiset.map z Finset.univ.val ≤ (Q (n + 1)).roots := by
    rw [Multiset.le_iff_count]
    intro y
    by_cases hmem : y ∈ Multiset.map z Finset.univ.val
    · have h1 : Multiset.count y (Multiset.map z Finset.univ.val) ≤ 1 :=
        Multiset.nodup_iff_count_le_one.mp hsnodup y
      obtain ⟨j, -, rfl⟩ := Multiset.mem_map.mp hmem
      have h2 : 0 < Multiset.count (z j) (Q (n + 1)).roots :=
        Multiset.count_pos.mpr (Polynomial.mem_roots'.mpr ⟨hPne, hzroot j⟩)
      omega
    · rw [Multiset.count_eq_zero.mpr hmem]
      exact Nat.zero_le _
  have hseq : Multiset.map z Finset.univ.val = (Q (n + 1)).roots := by
    refine Multiset.eq_of_le_of_card_le hsle ?_
    rw [hscard]
    have hle := Polynomial.card_roots' (Q (n + 1))
    rw [h.degree (n + 1)] at hle
    exact hle
  have hexhaust : ∀ t : ℝ, (Q (n + 1)).eval t = 0 → ∃ j, t = z j := by
    intro t ht
    have hmem : t ∈ (Q (n + 1)).roots := Polynomial.mem_roots'.mpr ⟨hPne, ht⟩
    rw [← hseq] at hmem
    obtain ⟨j, -, hj⟩ := Multiset.mem_map.mp hmem
    exact ⟨j, hj.symm⟩
  have hsimple : ∀ j, (Q (n + 1)).rootMultiplicity (z j) = 1 := by
    intro j
    rw [← Polynomial.count_roots, ← hseq]
    have h1 : Multiset.count (z j) (Multiset.map z Finset.univ.val) ≤ 1 :=
      Multiset.nodup_iff_count_le_one.mp hsnodup _
    have h2 : 0 < Multiset.count (z j) (Multiset.map z Finset.univ.val) :=
      Multiset.count_pos.mpr (Multiset.mem_map_of_mem z (Finset.mem_val.mpr (Finset.mem_univ j)))
    omega
  have hgap : ∀ j' : ℕ, j' ≤ m (n + 1) → ∀ t : ℝ, t ∈ Set.Ioo u v →
      (∀ i : Fin (m (n + 1)), i.val < j' → z i < t) →
      (∀ i : Fin (m (n + 1)), j' ≤ i.val → t < z i) →
      0 < (-1 : ℝ) ^ (m (n + 1) - j') * (Q (n + 1)).eval t := by
    intro j' hj' t _ hlo hhi
    have hanchor := hwsign j' hj'
    have hsame : 0 < (Q (n + 1)).eval (w (j' + c)) * (Q (n + 1)).eval t := by
      refine SturmArray.eval_mul_pos_of_no_root _ ?_
      intro y hy hy0
      obtain ⟨i, rfl⟩ := hexhaust y hy0
      have him : i.val < m (n + 1) := i.isLt
      rcases Set.mem_uIcc.mp hy with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rcases lt_or_ge i.val j' with hij | hij
        · have hlt : z i < w (j' + c) :=
            lt_of_lt_of_le (hzhi i) (hwmono' (i.val + c + 1) (j' + c) (by omega) (by omega))
          linarith
        · have := hhi i hij
          linarith
      · rcases lt_or_ge i.val j' with hij | hij
        · have := hlo i hij
          linarith
        · have hlt : w (j' + c) < z i :=
            lt_of_le_of_lt (hwmono' (j' + c) (i.val + c) (by omega) (by omega)) (hzlo i)
          linarith
    rcases neg_one_pow_eq_or ℝ (m (n + 1) - j') with ha | ha <;> rw [ha] at hanchor ⊢ <;> nlinarith
  have hprevNew : ∀ j : Fin (m (n + 1)),
      0 < (-1 : ℝ) ^ (m (n + 1) - 1 - j.val) * (Q (n + 1 - 1)).eval (z j) := by
    intro j
    simp only [Nat.add_sub_cancel]
    have hjm : j.val + c ≤ m n := by omega
    have hres := hx.gapSign (j.val + c) hjm (z j) (hzmem j) ?_ ?_
    · rw [show m n - (j.val + c) = m (n + 1) - 1 - j.val by omega] at hres
      exact hres
    · intro i hi
      rw [← hwroot i]
      calc w (i.val + 1) ≤ w (j.val + c) := hwmono' _ _ (by omega) (by omega)
        _ < z j := hzlo j
    · intro i hi
      rw [← hwroot i]
      calc z j < w (j.val + c + 1) := hzhi j
        _ ≤ w (i.val + 1) := hwmono' _ _ (by omega) (by omega)
  refine ⟨z, ⟨hzmono, hzmem, hzroot, hexhaust, hsimple, ?_, hgap, hprevNew⟩, ?_⟩
  · rw [← hseq, hscard]
  · intro j i
    refine ⟨fun hij => ?_, fun hij => ?_⟩
    · calc x i = w (i.val + 1) := (hwroot i).symm
        _ ≤ w (j.val + c) := hwmono' _ _ (by omega) (by omega)
        _ < z j := hzlo j
    · calc z j < w (j.val + c + 1) := hzhi j
        _ ≤ w (i.val + 1) := hwmono' _ _ (by omega) (by omega)
        _ = x i := hwroot i

/-! ### The abstract conclusion -/

/-- **The variable-degree Sturm array.**  Every member carries exactly as many simple interior
zeros as its degree. -/
theorem exists_isVarSturmRoots (h : IsVarSturmFamily Q m u v) (n : ℕ) :
    ∃ x : Fin (m n) → ℝ, IsVarSturmRoots Q m u v n x := by
  induction n with
  | zero => exact isVarSturmRoots_zero h
  | succ n ih =>
    obtain ⟨x, hx⟩ := ih
    obtain ⟨z, hz, -⟩ := hx.step h
    exact ⟨z, hz⟩

/-- **Alternation of consecutive members**, in the single form that covers both regimes. -/
theorem exists_var_interlacing (h : IsVarSturmFamily Q m u v) (n : ℕ) :
    ∃ (x : Fin (m n) → ℝ) (z : Fin (m (n + 1)) → ℝ),
      IsVarSturmRoots Q m u v n x ∧ IsVarSturmRoots Q m u v (n + 1) z ∧
        ∀ (j : Fin (m (n + 1))) (i : Fin (m n)),
          (i.val < j.val + absorb m n → x i < z j) ∧
          (j.val + absorb m n ≤ i.val → z j < x i) := by
  obtain ⟨x, hx⟩ := exists_isVarSturmRoots h n
  obtain ⟨z, hz, hint⟩ := hx.step h
  exact ⟨x, z, hx, hz, hint⟩

/-- The zero count. -/
theorem var_card_roots (h : IsVarSturmFamily Q m u v) (n : ℕ) :
    Multiset.card (Q n).roots = m n := by
  obtain ⟨x, hx⟩ := exists_isVarSturmRoots h n
  exact hx.card

/-! ### The rational stratum -/

/-- `prop:app-even-positive` in the form `thm:rational-sturm` consumes it: an even-rank staircase
minor is strictly positive on `(0,1)` from the degree `n₀` on.

It enters `IsRationalStaircase` as the two fields `even_lo` and `even_hi`, at the ranks `k - 1`
and `k + 1` flanking the odd rank `k`, and so appears in the type of every theorem of this
section.  The thresholds are the ones `prop:app-even-positive` supplies — it gives
`𝒟_{n,m}(p) > 0` for even `m ≤ R` and `n ≥ m`, so `even_lo` is asked only from `n = k` (the
proposition covers `n ≥ k - 1`) and `even_hi` only from `n = k + 1`.

The family is abstract so that the Sturm argument does not carry the symbol.  On a concrete
symbol `evenRankPositive_staircasePoly` fills the predicate from
`RationalOrders.candMinor_pos_of_even`. -/
def EvenRankPositive (E : ℕ → Polynomial ℝ) (n₀ : ℕ) : Prop :=
  ∀ n, n₀ ≤ n → ∀ y ∈ Set.Ioo (0 : ℝ) 1, 0 < (E n).eval y

/-- The `eq:candD` determinant is the evaluation of the staircase polynomial. -/
theorem eval_staircasePoly_eq_candMinor (d : ℕ → ℝ) (k n : ℕ) (hd0 : d 0 = 1) (p : ℝ) :
    (staircasePoly d k n).eval p = candMinor p d k n := by
  rw [staircasePoly_eval]
  exact (candMinor_eq_staircaseMinor p d hd0).symm

/-- **`EvenRankPositive` from `prop:app-even-positive`.**  On a concrete symbol the predicate is
`RationalOrders.candMinor_pos_of_even` read through `eval_staircasePoly_eq_candMinor`.

What the proposition asks for is weaker than the predicate it fills.  The amplitudes of
`eq:app-Laplace` do not depend on the spectral parameter, so at an even rank a single point where
the determinant is nonzero forces positivity on all of `(0,1)`; the analytic hypothesis becomes
the determinantal one `hne`, and no endpoint argument is needed to supply it. -/
theorem evenRankPositive_staircasePoly {d : ℕ → ℝ} {m n₀ : ℕ} (hd0 : d 0 = 1) (hm : Even m)
    (hTN : ∀ n r, MinorsNonneg r (symbolWindow d m n))
    (hne : ∀ n, n₀ ≤ n → ∃ p₀ : ℝ, candMinor p₀ d m n ≠ 0) :
    EvenRankPositive (fun n => staircasePoly d m n) n₀ := by
  intro n hn y hy
  obtain ⟨p₀, hp₀⟩ := hne n hn
  rw [eval_staircasePoly_eq_candMinor d m n hd0]
  exact RationalOrders.candMinor_pos_of_even hd0 hm (hTN n) hp₀ hy.1 hy.2

/-- **`EvenRankPositive` on a finite Pólya-frequency symbol.**  Total nonnegativity is discharged
outright by `minorsNonneg_symbolWindow_rootProd`, so the only remaining input is the hook minor of
`eq:hook-criterion`.

`hΔ` asks for a nonzero hook minor, which is *sufficient but not necessary*:
`EvenRank.staircasePoly_pos_of_even` proves `prop:app-even-positive` with no such hypothesis,
reaching also the stratum `a < k ≤ b` where `Δ_{n,k}` genuinely vanishes.  This route is kept
because it applies to a `rootProdCoeff` alphabet, which is not syntactically `superHom`; the
bridge between the two is the one lemma missing here. -/
theorem evenRankPositive_rootProd {ys : List ℝ} {m n₀ : ℕ} (hys : ∀ y ∈ ys, 0 ≤ y) (hm : Even m)
    (hΔ : ∀ n, n₀ ≤ n → (hookMatrix (rootProdCoeff ys) n m).det ≠ 0) :
    EvenRankPositive (fun n => staircasePoly (rootProdCoeff ys) m n) n₀ := by
  intro n hn y hy
  rw [eval_staircasePoly_eq_candMinor _ m n (rootProdCoeff_zero ys)]
  exact RationalOrders.candMinor_pos_of_even_rootProd hys hm (hΔ n hn) hy.1 hy.2

/-- `𝒟_{n,0} = 1`: the `eq:dualJT-main` form of the staircase minor is a `k × k` determinant,
so at rank `0` it is the empty one. -/
theorem staircasePoly_rank_zero (d : ℕ → ℝ) (n : ℕ) : staircasePoly d 0 n = 1 := by
  rw [staircasePoly, staircaseMinor, Matrix.det_fin_zero]

/-- **The rank-zero even field, discharged.**  At the lowest odd rank `k = 1` the flanking even
rank below is `0`, where the determinant is identically `1`, so `even_lo` costs nothing there —
for every symbol, with no total-nonnegativity and no hook-minor input.  The predicate is
therefore inhabited outright, and on the `k = 1` stratum only `even_hi` remains open. -/
theorem evenRankPositive_rank_zero (d : ℕ → ℝ) (n₀ : ℕ) :
    EvenRankPositive (fun n => staircasePoly d 0 n) n₀ := by
  intro n _ y _
  simp only [staircasePoly_rank_zero, Polynomial.eval_one]
  norm_num

/-- `eq:Toda-new` for the staircase polynomials themselves.  `EdreiClass.toda` holds over any
commutative ring, hence over `ℝ[X]` with `p = X`, which is the form the `toda` field of
`IsRationalStaircase` asks for — so that field is a fact about the paper's own determinants and
not an invented hypothesis. -/
theorem toda_staircasePoly (d : ℕ → ℝ) {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) :
    staircasePoly d k n ^ 2
      = staircasePoly d k (n + 1) * staircasePoly d k (n - 1)
        + staircasePoly d (k - 1) n * staircasePoly d (k + 1) n :=
  EdreiClass.toda (Polynomial.X : Polynomial ℝ) (fun j => Polynomial.C (d j)) hk hn

/-- The data `thm:rational-sturm` runs on, at a fixed odd rank `k` below the terminal rank
`R = max a b` of a rational symbol `eq:rational-f` with `deg A = a` and `deg C = b`.

`D n` is `𝒟_{n,k}`, `Dlo n` is `𝒟_{n,k-1}`, `Dhi n` is `𝒟_{n,k+1}`, and `Dh n` is the residual
`𝒟̂_{n,k}` of `eq:app-full-factor`.  Every field is a statement of the paper: `toda` is
`eq:Toda-new`, `factor` and `degree` are `eq:app-full-factor` and `prop:app-residual-degree`,
`sign_zero` and `sign_one` are the residual endpoint signs that `prop:app-order-one` and the
positivity of the leading coefficient of `𝒟_{n,k}` give, and `even_lo`, `even_hi` are
`prop:app-even-positive` at the two flanking even ranks. -/
structure IsRationalStaircase (D Dlo Dhi Dh : ℕ → Polynomial ℝ) (k a b : ℕ) : Prop where
  /-- The rank is odd, so both neighbors are even. -/
  odd_rank : Odd k
  /-- The rank is below the terminal rank `R = max a b`. -/
  rank_lt : k < max a b
  /-- `eq:Toda-new`, the Desnanot–Jacobi condensation of the staircase minors. -/
  toda : ∀ n, k + 1 ≤ n → D n ^ 2 = D (n + 1) * D (n - 1) + Dlo n * Dhi n
  /-- `prop:app-even-positive` at rank `k - 1`. -/
  even_lo : EvenRankPositive Dlo k
  /-- `prop:app-even-positive` at rank `k + 1`. -/
  even_hi : EvenRankPositive Dhi (k + 1)
  /-- `eq:app-full-factor`: the structural endpoint zeros, divided out. -/
  factor : ∀ n, k ≤ n → D n = Polynomial.X ^ (k + (Packing.delta0 n k a b).toNat)
      * (1 - Polynomial.X) ^ (Packing.delta1 n k a b).toNat * Dh n
  /-- `prop:app-residual-degree`: the residual degree is `eq:residual-degree`. -/
  degree : ∀ n, k ≤ n → (Dh n).natDegree = residualDegree n k a b
  /-- The residual sign at `p = 0`. -/
  sign_zero : ∀ n, k ≤ n →
      0 < (-1 : ℝ) ^ ((Packing.delta1 n k a b).toNat + residualDegree n k a b) * (Dh n).eval 0
  /-- The residual sign at `p = 1`. -/
  sign_one : ∀ n, k ≤ n → 0 < (-1 : ℝ) ^ (Packing.delta1 n k a b).toNat * (Dh n).eval 1

variable {D Dlo Dhi Dh : ℕ → Polynomial ℝ} {k a b : ℕ}

/-- **The Toda sign relation on a rational stratum.**  At an interior zero of the residual
polynomial the two neighboring residuals take values of opposite sign.  This is the displayed
step in the proof of `thm:rational-sturm`: `eq:Toda-new` with `prop:app-even-positive` on the two
adjacent even ranks, transported through the structural factors of `eq:app-full-factor`, which
are strictly positive on `(0,1)`.

Conditional on `prop:app-even-positive` through the `even_lo` and `even_hi` fields. -/
theorem IsRationalStaircase.toda_residual (hR : IsRationalStaircase D Dlo Dhi Dh k a b)
    (n : ℕ) (hn : k + 1 ≤ n) (y : ℝ) (hy : y ∈ Set.Ioo (0 : ℝ) 1)
    (hroot : (Dh n).eval y = 0) :
    (Dh (n + 1)).eval y * (Dh (n - 1)).eval y < 0 := by
  obtain ⟨hy0, hy1⟩ := hy
  have hy1' : (0 : ℝ) < 1 - y := by linarith
  have hev : ∀ j : ℕ, k ≤ j → (D j).eval y
      = y ^ (k + (Packing.delta0 j k a b).toNat) * (1 - y) ^ (Packing.delta1 j k a b).toNat
        * (Dh j).eval y := by
    intro j hj
    rw [hR.factor j hj]
    simp
  have hposfac : ∀ j : ℕ, (0 : ℝ) < y ^ (k + (Packing.delta0 j k a b).toNat)
      * (1 - y) ^ (Packing.delta1 j k a b).toNat := by
    intro j
    exact mul_pos (pow_pos hy0 _) (pow_pos hy1' _)
  have hDn : (D n).eval y = 0 := by rw [hev n (by omega), hroot]; ring
  have htoda := congrArg (Polynomial.eval y) (hR.toda n hn)
  simp only [Polynomial.eval_pow, Polynomial.eval_mul, Polynomial.eval_add] at htoda
  rw [hDn] at htoda
  have hlo := hR.even_lo n (by omega) y ⟨hy0, hy1⟩
  have hhi := hR.even_hi n (by omega) y ⟨hy0, hy1⟩
  have hprod : (D (n + 1)).eval y * (D (n - 1)).eval y < 0 := by nlinarith
  rw [hev (n + 1) (by omega), hev (n - 1) (by omega)] at hprod
  have hAB := mul_pos (hposfac (n + 1)) (hposfac (n - 1))
  by_contra hcon
  push Not at hcon
  nlinarith [mul_nonneg hAB.le hcon]

/-! ### The numerator-dominant direction -/

/-- On the stratum `b ≤ a` the excess exponent at `p = 1` vanishes identically. -/
theorem delta1_eq_zero_of_le (n k a b : ℕ) (hba : b ≤ a) : Packing.delta1 n k a b = 0 := by
  rw [Packing.delta1, ite_eq_right (by omega)]

/-- **`thm:rational-sturm` as a variable-degree Sturm family, `a ≥ b`.**  With no excess
exponent at `p = 1` the residual polynomials themselves alternate correctly at both endpoints,
so `Dh (· + k)` is a `IsVarSturmFamily` on `(0,1)` with degree sequence `eq:residual-degree`.

Conditional on `prop:app-even-positive` through `even_lo` and `even_hi`. -/
theorem IsRationalStaircase.isVarSturmFamily (hR : IsRationalStaircase D Dlo Dhi Dh k a b)
    (hba : b ≤ a) :
    IsVarSturmFamily (fun j => Dh (j + k)) (fun j => residualDegree (j + k) k a b) 0 1 where
  lt := zero_lt_one
  degree j := hR.degree (j + k) (Nat.le_add_left k j)
  base := by simpa using residualDegree_self k a b hR.rank_lt
  step j := by
    have := residualDegree_succ (j + k) k a b hR.rank_lt (Nat.le_add_left k j)
    rwa [show j + 1 + k = (j + k) + 1 by omega]
  toda j hj y hy hroot := by
    have h1 := hR.toda_residual (j + k) (by omega) y hy hroot
    rwa [show j + 1 + k = (j + k) + 1 by omega, show j - 1 + k = (j + k) - 1 by omega]
  left j := by
    have h1 := hR.sign_zero (j + k) (Nat.le_add_left k j)
    rwa [delta1_eq_zero_of_le (j + k) k a b hba, Int.toNat_zero, Nat.zero_add] at h1
  right j := by
    have h1 := hR.sign_one (j + k) (Nat.le_add_left k j)
    rwa [delta1_eq_zero_of_le (j + k) k a b hba, Int.toNat_zero, pow_zero, one_mul] at h1

/-! ### The denominator-dominant direction, through `eq:D-duality` -/

/-- The reflected residual of `eq:D-duality`, with the alternating twist that preserves the Toda
sign relation.  The bare reflection `p ↦ 1 - p` does not: the twist is what makes
`prop:app-even-positive` usable on the reflected family. -/
noncomputable def dualResidual (Dh : ℕ → Polynomial ℝ) (k j : ℕ) : Polynomial ℝ :=
  Polynomial.C ((-1 : ℝ) ^ j) * (Dh (j + k)).comp (1 - Polynomial.X)

theorem dualResidual_eval (Dh : ℕ → Polynomial ℝ) (k j : ℕ) (y : ℝ) :
    (dualResidual Dh k j).eval y = (-1 : ℝ) ^ j * (Dh (j + k)).eval (1 - y) := by
  simp [dualResidual]

theorem dualResidual_natDegree (Dh : ℕ → Polynomial ℝ) (k j : ℕ) :
    (dualResidual Dh k j).natDegree = (Dh (j + k)).natDegree := by
  rw [dualResidual, Polynomial.natDegree_C_mul (pow_ne_zero j (by norm_num : (-1 : ℝ) ≠ 0)),
    Polynomial.natDegree_comp, natDegree_one_sub_X, mul_one]

/-- On the stratum `a < b` the excess exponent at `p = 0` vanishes identically, so
`δ₁(n,k) + m_{n,k} = n - k`.  This is the parity identity the twist of `dualResidual` needs, and
it is exactly what fails when `δ₀` is nonzero. -/
theorem delta1_add_residualDegree (n k a b : ℕ) (hab : a < b) (hk : k < max a b) (hn : k ≤ n) :
    (Packing.delta1 n k a b).toNat + residualDegree n k a b = n - k := by
  have hkb : k < b := by rwa [max_eq_right hab.le] at hk
  have h0 : Packing.delta0 n k a b = 0 := by rw [Packing.delta0, ite_eq_right (by omega)]
  have h1 : 0 ≤ Packing.delta1 n k a b := delta1_nonneg n k a b hkb hn
  have hnn := residualDegreeInt_nonneg n k a b hk hn
  simp only [residualDegreeInt, h0] at hnn
  simp only [residualDegree, residualDegreeInt, h0]
  omega

/-- **`thm:rational-sturm` as a variable-degree Sturm family, `b > a`.**  The residual signs at
the two endpoints are wrong for the direct family here — they alternate with `δ₁(n,k)`, which is
not eventually constant.  Reflecting through `eq:D-duality` and twisting by `(-1)^j` fixes both
endpoint conditions at once, because `δ₁ + m = n - k` on this stratum, and leaves the Toda sign
relation intact because the twist exponents at `j ± 1` sum to the even number `2j`.

Conditional on `prop:app-even-positive` through `even_lo` and `even_hi`. -/
theorem IsRationalStaircase.isVarSturmFamily_dual (hR : IsRationalStaircase D Dlo Dhi Dh k a b)
    (hab : a < b) :
    IsVarSturmFamily (dualResidual Dh k) (fun j => residualDegree (j + k) k a b) 0 1 where
  lt := zero_lt_one
  degree j := by rw [dualResidual_natDegree, hR.degree (j + k) (Nat.le_add_left k j)]
  base := by simpa using residualDegree_self k a b hR.rank_lt
  step j := by
    have := residualDegree_succ (j + k) k a b hR.rank_lt (Nat.le_add_left k j)
    rwa [show j + 1 + k = (j + k) + 1 by omega]
  toda j hj y hy hroot := by
    obtain ⟨hy0, hy1⟩ := hy
    have hy' : (1 : ℝ) - y ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
    have hroot' : (Dh (j + k)).eval (1 - y) = 0 := by
      rw [dualResidual_eval] at hroot
      rcases mul_eq_zero.mp hroot with h | h
      · exact absurd h (pow_ne_zero j (by norm_num))
      · exact h
    have h1 := hR.toda_residual (j + k) (by omega) (1 - y) hy' hroot'
    rw [dualResidual_eval, dualResidual_eval,
      show j + 1 + k = (j + k) + 1 by omega, show j - 1 + k = (j + k) - 1 by omega]
    have hsign : (-1 : ℝ) ^ (j + 1) * (-1 : ℝ) ^ (j - 1) = 1 := by
      rw [← pow_add, show j + 1 + (j - 1) = 2 * j by omega, pow_mul]
      norm_num
    nlinarith [h1, hsign]
  left j := by
    have h1 := hR.sign_one (j + k) (Nat.le_add_left k j)
    have hpar := delta1_add_residualDegree (j + k) k a b hab hR.rank_lt (Nat.le_add_left k j)
    have hexp : residualDegree (j + k) k a b + j
        = 2 * residualDegree (j + k) k a b + (Packing.delta1 (j + k) k a b).toNat := by omega
    have hsq : ((-1 : ℝ) ^ 2) ^ (residualDegree (j + k) k a b) = 1 := by norm_num
    rw [dualResidual_eval, show (1 : ℝ) - 0 = 1 by norm_num, ← mul_assoc, ← pow_add, hexp,
      pow_add, pow_mul, hsq, one_mul]
    exact h1
  right j := by
    have h1 := hR.sign_zero (j + k) (Nat.le_add_left k j)
    have hpar := delta1_add_residualDegree (j + k) k a b hab hR.rank_lt (Nat.le_add_left k j)
    have hexp : (Packing.delta1 (j + k) k a b).toNat + residualDegree (j + k) k a b = j := by
      omega
    rw [hexp] at h1
    rw [dualResidual_eval, show (1 : ℝ) - 1 = 0 by norm_num]
    exact h1

/-! ### `thm:rational-sturm` -/

/-- The reversal `i ↦ M - 1 - i` of `Fin M`, which is what the reflection `p ↦ 1 - p` of
`eq:D-duality` does to an increasing list of zeros. -/
def rev (M : ℕ) (i : Fin M) : Fin M := ⟨M - 1 - i.val, by have := i.isLt; omega⟩

@[simp] theorem rev_val {M : ℕ} (i : Fin M) : (rev M i).val = M - 1 - i.val := rfl

theorem rev_anti {M : ℕ} {i j : Fin M} (h : i < j) : rev M j < rev M i := by
  have hi := i.isLt
  have hj := j.isLt
  have hij : i.val < j.val := h
  simp only [Fin.lt_def, rev_val]
  omega

/-- The zeros of a residual polynomial, as `thm:rational-sturm` describes them: exactly `M` of
them, all simple, all in the open unit interval, and no others anywhere in `ℝ`. -/
structure RootList (P : Polynomial ℝ) (M : ℕ) (x : Fin M → ℝ) : Prop where
  /-- Listed in increasing order. -/
  mono : StrictMono x
  /-- All in the open unit interval. -/
  mem : ∀ i, x i ∈ Set.Ioo (0 : ℝ) 1
  /-- All zeros of `P`. -/
  isRoot : ∀ i, P.eval (x i) = 0
  /-- `P` has no other real zero. -/
  exhaust : ∀ t : ℝ, P.eval t = 0 → ∃ i, t = x i
  /-- Every zero is simple. -/
  simple : ∀ i, P.rootMultiplicity (x i) = 1
  /-- There are exactly `M` of them. -/
  card : Multiset.card P.roots = M

/-- A degree-`M` real polynomial with `M` distinct listed zeros in `(0,1)` has no others, and
each of them is simple. -/
theorem rootList_of_strictMono {P : Polynomial ℝ} {M : ℕ} (hdeg : P.natDegree = M) (hP : P ≠ 0)
    {x : Fin M → ℝ} (hmono : StrictMono x) (hmem : ∀ i, x i ∈ Set.Ioo (0 : ℝ) 1)
    (hroot : ∀ i, P.eval (x i) = 0) : RootList P M x := by
  have hnodup : (Multiset.map x Finset.univ.val).Nodup :=
    Multiset.Nodup.map hmono.injective Finset.univ.nodup
  have hcard : Multiset.card (Multiset.map x Finset.univ.val) = M := by
    rw [Multiset.card_map]; simp
  have hle : Multiset.map x Finset.univ.val ≤ P.roots := by
    rw [Multiset.le_iff_count]
    intro y
    by_cases hy : y ∈ Multiset.map x Finset.univ.val
    · have h1 : Multiset.count y (Multiset.map x Finset.univ.val) ≤ 1 :=
        Multiset.nodup_iff_count_le_one.mp hnodup y
      obtain ⟨i, -, rfl⟩ := Multiset.mem_map.mp hy
      have h2 : 0 < Multiset.count (x i) P.roots :=
        Multiset.count_pos.mpr (Polynomial.mem_roots'.mpr ⟨hP, hroot i⟩)
      omega
    · rw [Multiset.count_eq_zero.mpr hy]
      exact Nat.zero_le _
  have heq : Multiset.map x Finset.univ.val = P.roots := by
    refine Multiset.eq_of_le_of_card_le hle ?_
    rw [hcard]
    have hb := Polynomial.card_roots' P
    rw [hdeg] at hb
    exact hb
  refine ⟨hmono, hmem, hroot, ?_, ?_, ?_⟩
  · intro t ht
    have hy : t ∈ P.roots := Polynomial.mem_roots'.mpr ⟨hP, ht⟩
    rw [← heq] at hy
    obtain ⟨i, -, hi⟩ := Multiset.mem_map.mp hy
    exact ⟨i, hi.symm⟩
  · intro i
    rw [← Polynomial.count_roots, ← heq]
    have h1 : Multiset.count (x i) (Multiset.map x Finset.univ.val) ≤ 1 :=
      Multiset.nodup_iff_count_le_one.mp hnodup _
    have h2 : 0 < Multiset.count (x i) (Multiset.map x Finset.univ.val) :=
      Multiset.count_pos.mpr (Multiset.mem_map_of_mem x (Finset.mem_val.mpr (Finset.mem_univ i)))
    omega
  · rw [← heq, hcard]

/-- Re-indexing a root list along an equality of lengths. -/
theorem RootList.congr_len {P : Polynomial ℝ} {M N : ℕ} {z : Fin N → ℝ} (h : RootList P N z)
    (hMN : N = M) : RootList P M (fun i => z (Fin.cast hMN.symm i)) := by
  subst hMN
  exact h

/-- No residual polynomial vanishes identically: `prop:app-order-one` pins its value at `p = 1`
away from zero. -/
theorem IsRationalStaircase.residual_ne_zero (hR : IsRationalStaircase D Dlo Dhi Dh k a b)
    (n : ℕ) (hn : k ≤ n) : Dh n ≠ 0 := by
  intro hz
  have h1 := hR.sign_one n hn
  rw [hz] at h1
  simp at h1

/-- The reflected zeros of the dual family, transported back to the residual itself through
`eq:D-duality`.  Reflection reverses the order, so the increasing list of zeros of `𝒟̂_{n,k}` is
the reversal of the increasing list produced for the dual family. -/
theorem IsRationalStaircase.rootList_dual (hR : IsRationalStaircase D Dlo Dhi Dh k a b) (j : ℕ)
    {X : Fin (residualDegree (j + k) k a b) → ℝ}
    (hX : IsVarSturmRoots (dualResidual Dh k) (fun t => residualDegree (t + k) k a b) 0 1 j X) :
    RootList (Dh (j + k)) (residualDegree (j + k) k a b)
      (fun i => 1 - X (rev (residualDegree (j + k) k a b) i)) := by
  have hmono : StrictMono fun i => 1 - X (rev (residualDegree (j + k) k a b) i) := by
    intro p q hpq
    have h1 := hX.mono (rev_anti hpq)
    simpa using h1
  have hmem : ∀ i, (1 - X (rev (residualDegree (j + k) k a b) i)) ∈ Set.Ioo (0 : ℝ) 1 := by
    intro i
    obtain ⟨h1, h2⟩ := hX.mem (rev (residualDegree (j + k) k a b) i)
    exact ⟨by linarith, by linarith⟩
  have hroot : ∀ i, (Dh (j + k)).eval (1 - X (rev (residualDegree (j + k) k a b) i)) = 0 := by
    intro i
    have h1 := hX.isRoot (rev (residualDegree (j + k) k a b) i)
    rw [dualResidual_eval] at h1
    rcases mul_eq_zero.mp h1 with h | h
    · exact absurd h (pow_ne_zero _ (by norm_num))
    · exact h
  exact rootList_of_strictMono (hR.degree (j + k) (Nat.le_add_left k j))
    (hR.residual_ne_zero (j + k) (Nat.le_add_left k j)) hmono hmem hroot

/-- The absorption index of `thm:rational-sturm`: `0` on an increment-one step, where the zeros
interlace in the ordinary sense, and `1` on an equal-degree step, where one structural endpoint
zero has absorbed the new degree. -/
noncomputable def absorbRat (n k a b : ℕ) : ℕ :=
  residualDegree n k a b + 1 - residualDegree (n + 1) k a b

/-- **`thm:rational-sturm`, the zero count.**  At an odd rank `k` below the terminal rank
`R = max a b`, the residual polynomial `𝒟̂_{n,k}` has exactly `m_{n,k}` zeros, all of them
simple and all of them in the open interval `(0,1)`.

Conditional on `prop:app-even-positive` through the `even_lo` and `even_hi` fields of
`IsRationalStaircase`. -/
theorem rational_sturm (hR : IsRationalStaircase D Dlo Dhi Dh k a b) (n : ℕ) (hn : k ≤ n) :
    ∃ x : Fin (residualDegree n k a b) → ℝ, RootList (Dh n) (residualDegree n k a b) x := by
  obtain ⟨j, rfl⟩ : ∃ j, n = j + k := ⟨n - k, by omega⟩
  rcases Nat.lt_or_ge a b with hab | hba
  · obtain ⟨X, hX⟩ := exists_isVarSturmRoots (hR.isVarSturmFamily_dual hab) j
    exact ⟨_, hR.rootList_dual j hX⟩
  · obtain ⟨x, hx⟩ := exists_isVarSturmRoots (hR.isVarSturmFamily hba) j
    exact ⟨x, rootList_of_strictMono (hR.degree (j + k) (Nat.le_add_left k j))
      (hR.residual_ne_zero (j + k) (Nat.le_add_left k j)) hx.mono hx.mem hx.isRoot⟩

/-- **`thm:rational-sturm`, the alternation, numerator-dominant stratum.**  Consecutive residual
polynomials strictly alternate, in the single form that covers both regimes: with
`c = absorbRat n k a b`, the `i`-th zero of `𝒟̂_{n,k}` lies below the `q`-th zero of
`𝒟̂_{n+1,k}` exactly when `i < q + c`.

At `c = 0` the residual degree has risen and this is ordinary interlacing,
`z 0 < x 0 < z 1 < ⋯`.  At `c = 1` the degree has stayed put, one zero has been absorbed at
`p = 0`, and this is `eq:equal-degree-alternation`.

Conditional on `prop:app-even-positive`. -/
theorem rational_sturm_alternation (hR : IsRationalStaircase D Dlo Dhi Dh k a b) (hba : b ≤ a)
    (n : ℕ) (hn : k ≤ n) :
    ∃ (x : Fin (residualDegree n k a b) → ℝ) (z : Fin (residualDegree (n + 1) k a b) → ℝ),
      RootList (Dh n) (residualDegree n k a b) x ∧
      RootList (Dh (n + 1)) (residualDegree (n + 1) k a b) z ∧
      ∀ (q : Fin (residualDegree (n + 1) k a b)) (i : Fin (residualDegree n k a b)),
        (i.val < q.val + absorbRat n k a b → x i < z q) ∧
        (q.val + absorbRat n k a b ≤ i.val → z q < x i) := by
  obtain ⟨j, rfl⟩ : ∃ j, n = j + k := ⟨n - k, by omega⟩
  have hrc : j + k + 1 = j + 1 + k := by omega
  have habs : absorbRat (j + k) k a b = absorb (fun t => residualDegree (t + k) k a b) j := by
    simp only [absorbRat, absorb, hrc]
  rw [hrc]
  obtain ⟨x, z, hx, hz, hint⟩ := exists_var_interlacing (hR.isVarSturmFamily hba) j
  refine ⟨x, z, ?_, ?_, ?_⟩
  · exact rootList_of_strictMono (hR.degree (j + k) (Nat.le_add_left k j))
      (hR.residual_ne_zero (j + k) (Nat.le_add_left k j)) hx.mono hx.mem hx.isRoot
  · exact rootList_of_strictMono (hR.degree (j + 1 + k) (Nat.le_add_left k (j + 1)))
      (hR.residual_ne_zero (j + 1 + k) (Nat.le_add_left k (j + 1))) hz.mono hz.mem hz.isRoot
  · rw [habs]
    exact hint

/-- **`thm:rational-sturm`, the alternation, denominator-dominant stratum.**  Reflection reverses
the order, and it turns an absorption at the left endpoint into one at the right, so on this
stratum the alternation takes the same shape at every step: the `i`-th zero of `𝒟̂_{n,k}` lies
below the `q`-th zero of `𝒟̂_{n+1,k}` exactly when `i < q`.

At an increment-one step this is again ordinary interlacing; at an equal-degree step it is
`eq:equal-degree-alternation-dual`, with the largest zero absorbed at `p = 1`.

Conditional on `prop:app-even-positive`. -/
theorem rational_sturm_alternation_dual (hR : IsRationalStaircase D Dlo Dhi Dh k a b)
    (hab : a < b) (n : ℕ) (hn : k ≤ n) :
    ∃ (x : Fin (residualDegree n k a b) → ℝ) (z : Fin (residualDegree (n + 1) k a b) → ℝ),
      RootList (Dh n) (residualDegree n k a b) x ∧
      RootList (Dh (n + 1)) (residualDegree (n + 1) k a b) z ∧
      ∀ (q : Fin (residualDegree (n + 1) k a b)) (i : Fin (residualDegree n k a b)),
        (i.val < q.val → x i < z q) ∧ (q.val ≤ i.val → z q < x i) := by
  obtain ⟨j, rfl⟩ : ∃ j, n = j + k := ⟨n - k, by omega⟩
  have hrc : j + k + 1 = j + 1 + k := by omega
  rw [hrc]
  obtain ⟨X, Z, hX, hZ, hint⟩ := exists_var_interlacing (hR.isVarSturmFamily_dual hab) j
  have hc : residualDegree (j + 1 + k) k a b
      + absorb (fun t => residualDegree (t + k) k a b) j = residualDegree (j + k) k a b + 1 :=
    add_absorb (hR.isVarSturmFamily_dual hab) j
  refine ⟨_, _, hR.rootList_dual j hX, hR.rootList_dual (j + 1) hZ, ?_⟩
  intro q i
  have hqlt := q.isLt
  have hilt := i.isLt
  constructor
  · intro hlt
    have h := (hint (rev (residualDegree (j + 1 + k) k a b) q)
      (rev (residualDegree (j + k) k a b) i)).2 (by simp only [rev_val]; omega)
    linarith
  · intro hle
    have h := (hint (rev (residualDegree (j + 1 + k) k a b) q)
      (rev (residualDegree (j + k) k a b) i)).1 (by simp only [rev_val]; omega)
    linarith

/-- **`eq:equal-degree-alternation`.**  On the numerator-dominant stratum an equal-degree step
absorbs the smallest zero at `p = 0`: writing both zero sets in increasing order as
`x_0 < ⋯ < x_{m-1}` and `z_0 < ⋯ < z_{m-1}`, one has `x_i < z_i` for every `i` and
`z_i < x_{i+1}` for every consecutive pair.  In the paper's decreasing indexing
`ρ_{n,1} > ⋯ > ρ_{n,m}` this is
`ρ_{n+1,1} > ρ_{n,1} > ρ_{n+1,2} > ⋯ > ρ_{n+1,m} > ρ_{n,m}`.

The hypothesis is an equal-degree step; by `residualDegree_succ_of_eq` such a step cannot occur
when `a = b`, so `a > b` is forced here rather than assumed.

Conditional on `prop:app-even-positive`. -/
theorem equal_degree_alternation (hR : IsRationalStaircase D Dlo Dhi Dh k a b) (hba : b ≤ a)
    (n : ℕ) (hn : k ≤ n)
    (hstep : residualDegree (n + 1) k a b = residualDegree n k a b) :
    ∃ x z : Fin (residualDegree n k a b) → ℝ,
      RootList (Dh n) (residualDegree n k a b) x ∧
      RootList (Dh (n + 1)) (residualDegree n k a b) z ∧
      (∀ i, x i < z i) ∧
      ∀ i q : Fin (residualDegree n k a b), i.val + 1 = q.val → z i < x q := by
  obtain ⟨x, z, hx, hz, hint⟩ := rational_sturm_alternation hR hba n hn
  have hc : absorbRat n k a b = 1 := by
    simp only [absorbRat, hstep]
    omega
  refine ⟨x, fun i => z (Fin.cast hstep.symm i), hx, hz.congr_len hstep, ?_, ?_⟩
  · intro i
    refine (hint (Fin.cast hstep.symm i) i).1 ?_
    change (i : ℕ) < (i : ℕ) + absorbRat n k a b
    omega
  · intro i q hiq
    refine (hint (Fin.cast hstep.symm i) q).2 ?_
    change (i : ℕ) + absorbRat n k a b ≤ (q : ℕ)
    omega

/-- **`eq:equal-degree-alternation-dual`.**  On the denominator-dominant stratum an equal-degree
step absorbs the *largest* zero at `p = 1`, the mirror image of `equal_degree_alternation` under
`eq:D-duality`: `z_i < x_i` for every `i` and `x_i < z_{i+1}` for every consecutive pair.  In the
paper's decreasing indexing this is
`ρ_{n,1} > ρ_{n+1,1} > ρ_{n,2} > ⋯ > ρ_{n,m} > ρ_{n+1,m}`.

Conditional on `prop:app-even-positive`. -/
theorem equal_degree_alternation_dual (hR : IsRationalStaircase D Dlo Dhi Dh k a b)
    (hab : a < b) (n : ℕ) (hn : k ≤ n)
    (hstep : residualDegree (n + 1) k a b = residualDegree n k a b) :
    ∃ x z : Fin (residualDegree n k a b) → ℝ,
      RootList (Dh n) (residualDegree n k a b) x ∧
      RootList (Dh (n + 1)) (residualDegree n k a b) z ∧
      (∀ i, z i < x i) ∧
      ∀ i q : Fin (residualDegree n k a b), i.val + 1 = q.val → x i < z q := by
  obtain ⟨x, z, hx, hz, hint⟩ := rational_sturm_alternation_dual hR hab n hn
  refine ⟨x, fun i => z (Fin.cast hstep.symm i), hx, hz.congr_len hstep, ?_, ?_⟩
  · intro i
    refine (hint (Fin.cast hstep.symm i) i).2 ?_
    change (i : ℕ) ≤ (i : ℕ)
    omega
  · intro i q hiq
    refine (hint (Fin.cast hstep.symm q) i).1 ?_
    change (i : ℕ) < (q : ℕ)
    omega

end RationalSturm

end EdreiClass
