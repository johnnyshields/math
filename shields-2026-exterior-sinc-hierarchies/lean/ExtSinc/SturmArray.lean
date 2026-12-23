/-
# Finite Sturm arrays and strict interlacing

Formalizes `../shields-2026-exterior-sinc-hierarchies.tex`, §3 «Staircase Toeplitz pencils and
Sturm arrays» (`sec:toeplitz`, `thm:odd-staircase`).

The mathematical content is an abstract strict-interlacing theorem, `exists_isSturmRoots`
together with `exists_strict_interlacing`, which is unconditional and mentions no Toeplitz
minor.  A family `Q : ℕ → ℝ[X]` on an interval `(u,v)` is a `IsSturmFamily` when

* `Q m` has degree `m`;
* at every zero `x` of `Q m` inside `(u,v)`, with `m ≥ 1`, one has
  `(Q (m+1)).eval x * (Q (m-1)).eval x < 0` — the Desnanot–Jacobi sign relation `eq:Toda`
  reads this way once `prop:degree-parity` makes the two even-rank determinants positive;
* the endpoint signs alternate: `(-1)^m * (Q m).eval u > 0` and `(Q m).eval v > 0`.

Then `Q m` has exactly `m` roots, each simple and each in `(u,v)`, and consecutive members
strictly interlace.  The induction is the paper's: the previous member alternates in sign on the
zeros of `Q m`, the sign relation flips that alternation onto `Q (m+1)`, the intermediate value
theorem puts one zero of `Q (m+1)` in each of the `m+1` intervals cut out by `u`, the zeros of
`Q m`, and `v`, and `deg (Q (m+1)) = m+1` exhausts them.

`sturm_roots` and `sturm_interlacing` are `thm:odd-staircase`: the instantiation
`Q m = P_{m+k,k}` at odd `k` on `(0,1)`, with the degree, the two endpoint signs of
`eq:Pk-endpoints` and the Toda sign relation collected in `IsStaircaseArray` and carried as
explicit hypotheses.  `StaircaseSturm` discharges those hypotheses for the staircase minor
itself, so nothing here is left assumed there.

Sorry-free and axiom-clean.
-/
import Mathlib
import ExtSinc.PencilRecurrence
import ExtSinc.Staircase
import Shields.Analysis.Polynomial.Sturm

namespace ExtSinc

open Polynomial

/-
[COPIED] SturmArray.lean — the whole of this module is
`edrei-spectral-classification/lean/EdreiClass/SturmArray.lean`, verbatim apart from the
namespace and the label names of the two papers.  Its abstract half mentions no Toeplitz
minor and rests on `Mathlib` alone; `IsStaircaseArray` and the two theorems below are that
file's instantiation at odd rank, which is `thm:odd-staircase` word for word.  Its
rank-one `firstStaircase` section is not carried over: it is stated against a
`thm:first-staircase` and a nonrationality corollary that this paper does not have.
-/

namespace SturmArray

export Shields (IsSturmFamily IsSturmFamily.ne_zero IsSturmRoots IsSturmRoots.step
  IsSturmFamily.card_roots eval_mul_pos_of_no_root exists_isSturmRoots
  exists_root_of_eval_mul_nonpos exists_strict_interlacing isSturmRoots_zero)

/-! ### Two consequences of the intermediate value theorem -/

/-! ### The abstract hypotheses -/

variable {Q : ℕ → Polynomial ℝ} {u v : ℝ}

/-! ### The invariant carried by the induction -/

/-! ### Base case -/

/-! ### The induction step -/

/-! ### The abstract strict Sturm array -/

/-! ### `thm:odd-staircase`: the odd staircase ranks -/

/-- The three imported facts `thm:odd-staircase` runs on, at a fixed rank `k`, for the family
`P n = P_{n,k}`.

`degree` and `endpoint_zero` are `prop:degree-parity` and the endpoint sign
`sgn P_{n,k}(0) = (-1)^{k(n-k)}`; `endpoint_one` is `P_{n,k}(1) = det T_{n,k} > 0`;
`toda` is what `eq:Toda` gives at a zero once `prop:degree-parity` makes the two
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

/-- **`thm:odd-staircase`.**  At odd rank `k`, `P_{n,k}` has exactly `n - k` zeros, every one of
them simple and inside `(0,1)`. -/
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

/-- **`thm:odd-staircase`, the interlacing half.**  At odd rank the `n + 1 - k` zeros of `P_{n+1,k}`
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

end SturmArray

end ExtSinc
