/-
# `thm:odd-staircase` for the staircase minor

Formalizes `../shields-2026-exterior-sinc-hierarchies.tex`, §3 «Staircase Toeplitz pencils
and Sturm arrays» (`thm:odd-staircase`), and `thm:main-hierarchy` (i).

`SturmArray` proves the strict Sturm array from the abstract bundle `IsStaircaseArray`;
`Parity` proves the three facts that bundle asks for, about `staircaseReduced` itself.
`isStaircaseArray_of_staircase` puts them together, so `odd_staircase_roots` and
`odd_staircase_interlacing` are `thm:odd-staircase` for the paper's own `P_{n,k}` with
nothing left assumed about it: at odd rank `k` and every `n ≥ k`, `P_{n,k}` has degree
`n - k` and exactly `n - k` zeros, every one simple and in `(0,1)`, and the zeros of
`P_{n,k}` and `P_{n+1,k}` strictly interlace.

**What the hypotheses are.**  Total nonnegativity of every Toeplitz window of the symbol,
and strict positivity of every window determinant.  That is `lem:strict-pf` and
`eq:strict-rect` verbatim, quantified over all window shapes rather than at the single
rank `k`: the Toda relation of `eq:Toda` reaches ranks `k ± 1`, and the endpoint value
`P_{n,k}(0)` of `eq:Pk-endpoints` is read off the window with the two indices exchanged.
`Main.main_endpoint_pos` needs them at rank `k` alone, so this is a genuinely stronger
hypothesis than that theorem carries, and it is the one the paper states.

**They are not inhabited by any symbol built here.**  `eq:strict-rect` is strict at every
shape, which rules out the two symbols this tree carries: for the one-root symbol of
`PencilSpectrum` the first row of `T_{n,k}` is `d_k, d_{k+1}, …`, identically zero at
`k ≥ 2`, so `det T_{n,k} = 0` for every `n ≥ 1` there; and the geometric symbol `d_j = 1`
gives the all-ones `T_{2,1}`, of determinant `0`.  Strictness at every shape is the
Aissen–Schoenberg–Whitney–Edrei input recorded in `MathlibGaps`, so the statements here
are conditional on hypotheses no module in this tree discharges.

Sorry-free and axiom-clean.
-/
import ExtSinc.Parity
import ExtSinc.SturmArray

namespace ExtSinc

open Polynomial

/-
[COPIED] MainTheorems.lean — `even_sign_endpoint` and the bundle construction below are
`edrei-spectral-classification/lean/EdreiClass/MainTheorems.lean`, verbatim apart from the
namespace and the theorem's name.  Both trees have the same `staircaseReduced`, so the
construction transports with nothing adjusted.
-/

/-- The endpoint sign of `thm:odd-staircase` and the endpoint value of `prop:degree-parity`
agree at odd rank: `k(n-k) + (n+1)k = k(2n-k+1)` is even. -/
theorem even_sign_endpoint {k n : ℕ} (hodd : Odd k) (hkn : k ≤ n) :
    Even (k * (n - k) + (n + 1) * k) := by
  obtain ⟨m, hm⟩ := hodd
  refine ⟨k * (n - m), ?_⟩
  have h1 : n - k + n + 1 = 2 * (n - m) := by omega
  calc k * (n - k) + (n + 1) * k = k * (n - k + n + 1) := by ring
    _ = k * (2 * (n - m)) := by rw [h1]
    _ = k * (n - m) + k * (n - m) := by ring

/-- **The instantiation `thm:odd-staircase` needs.**  For a symbol whose Toeplitz windows
are totally nonnegative with strictly positive determinants, the residual polynomials
`P_{n,k} = D_{n,k}/p^k` at odd rank `k` form a staircase array on `(0,1)`.

`degree` is `prop:degree-parity`; `endpoint_zero` is its endpoint value combined with
`even_sign_endpoint`; `endpoint_one` is `eq:Pk-endpoints`; `toda` is `eq:Toda` at a zero,
where oddness of `k` makes the two neighboring ranks even and hence their determinants
strictly positive on `(0,1)`. -/
theorem isStaircaseArray_of_staircase {d : ℕ → ℝ} (hd0 : d 0 = 1) {k : ℕ} (hodd : Odd k)
    (hTN : ∀ j n : ℕ, ∀ r, MinorsNonneg r (symbolWindow d j n))
    (hpos : ∀ j n : ℕ, 0 < (symbolWindow d j n).det) :
    SturmArray.IsStaircaseArray (fun n => staircaseReduced d k n) k := by
  have hk1 : 1 ≤ k := by obtain ⟨m, hm⟩ := hodd; omega
  have hlo : Even (k - 1) := by obtain ⟨m, hm⟩ := hodd; exact ⟨m, by omega⟩
  have hhi : Even (k + 1) := by obtain ⟨m, hm⟩ := hodd; exact ⟨m + 1, by omega⟩
  refine ⟨fun n hn => ?_, fun n hn => ?_, fun n hn => ?_, fun n hn x hx hroot => ?_⟩
  · exact natDegree_staircaseReduced_odd hd0 hn hodd (hTN k n) (hpos k n)
  · rw [staircaseReduced_eval_zero d hn, ← mul_assoc, ← pow_add,
      (even_sign_endpoint hodd hn).neg_one_pow, one_mul]
    exact hpos n k
  · have h1 := staircaseMinor_eq_eval d k n hn (1 : ℝ)
    rw [one_pow, one_mul] at h1
    have h2 := det_symbolWindow_eq (d := d) (k := k) (n := n) hd0
    rw [h1] at h2
    rw [← h2]
    exact hpos k n
  · obtain ⟨hx0, hx1⟩ := hx
    have hkn : k ≤ n := by omega
    have hn1 : 1 ≤ n := by omega
    have hDn : staircaseMinor x d k n = 0 := by
      rw [staircaseMinor_eq_eval d k n hkn x, hroot, mul_zero]
    have hT := toda x d hk1 hn1
    rw [hDn] at hT
    have hT' : staircaseMinor x d k (n + 1) * staircaseMinor x d k (n - 1)
        + staircaseMinor x d (k - 1) n * staircaseMinor x d (k + 1) n = 0 := by
      rw [← hT]; ring
    have hposlo : 0 < staircaseMinor x d (k - 1) n :=
      degree_parity_new_even hd0 hlo (hTN (k - 1) n) (hpos (k - 1) n) hx0 hx1
    have hposhi : 0 < staircaseMinor x d (k + 1) n :=
      degree_parity_new_even hd0 hhi (hTN (k + 1) n) (hpos (k + 1) n) hx0 hx1
    have hprod : staircaseMinor x d k (n + 1) * staircaseMinor x d k (n - 1) < 0 := by
      nlinarith [mul_pos hposlo hposhi]
    rw [staircaseMinor_eq_eval d k (n + 1) (by omega) x,
      staircaseMinor_eq_eval d k (n - 1) (by omega) x] at hprod
    have hxk : (0 : ℝ) < x ^ k * x ^ k := mul_pos (pow_pos hx0 k) (pow_pos hx0 k)
    have hsplit : x ^ k * (staircaseReduced d k (n + 1)).eval x
          * (x ^ k * (staircaseReduced d k (n - 1)).eval x)
        = x ^ k * x ^ k
          * ((staircaseReduced d k (n + 1)).eval x * (staircaseReduced d k (n - 1)).eval x) := by
      ring
    rw [hsplit] at hprod
    by_contra hcon
    exact absurd hprod (not_lt.mpr (mul_nonneg hxk.le (not_lt.mp hcon)))

/-! ### `thm:odd-staircase` -/

/-- **`thm:odd-staircase`, the zeros.**  At odd rank `k` and every `n ≥ k`, `P_{n,k}` has
degree `n - k`, exactly `n - k` zeros counted with multiplicity, every one of them simple
and lying in `(0,1)`. -/
theorem odd_staircase_roots {d : ℕ → ℝ} (hd0 : d 0 = 1) {k : ℕ} (hodd : Odd k)
    (hTN : ∀ j n : ℕ, ∀ r, MinorsNonneg r (symbolWindow d j n))
    (hpos : ∀ j n : ℕ, 0 < (symbolWindow d j n).det) (n : ℕ) (hn : k ≤ n) :
    (staircaseReduced d k n).natDegree = n - k ∧
      Multiset.card (staircaseReduced d k n).roots = n - k ∧
        (∀ y ∈ (staircaseReduced d k n).roots, y ∈ Set.Ioo (0 : ℝ) 1) ∧
          (∀ y ∈ (staircaseReduced d k n).roots,
            (staircaseReduced d k n).rootMultiplicity y = 1) := by
  obtain ⟨hcard, hmem, hsimple⟩ :=
    SturmArray.sturm_roots hodd (isStaircaseArray_of_staircase hd0 hodd hTN hpos) n hn
  exact ⟨natDegree_staircaseReduced_odd hd0 hn hodd (hTN k n) (hpos k n), hcard, hmem, hsimple⟩

/-- **`thm:odd-staircase`, the interlacing.**  At odd rank the `n + 1 - k` zeros of
`P_{n+1,k}` strictly separate the `n - k` zeros of `P_{n,k}`:
`z_0 < x_0 < z_1 < ⋯ < x_{n-k-1} < z_{n-k}`. -/
theorem odd_staircase_interlacing {d : ℕ → ℝ} (hd0 : d 0 = 1) {k : ℕ} (hodd : Odd k)
    (hTN : ∀ j n : ℕ, ∀ r, MinorsNonneg r (symbolWindow d j n))
    (hpos : ∀ j n : ℕ, 0 < (symbolWindow d j n).det) (n : ℕ) (hn : k ≤ n) :
    ∃ (x : Fin (n - k) → ℝ) (z : Fin (n - k + 1) → ℝ),
      StrictMono x ∧ StrictMono z ∧
        (∀ i, x i ∈ Set.Ioo (0 : ℝ) 1) ∧ (∀ i, z i ∈ Set.Ioo (0 : ℝ) 1) ∧
          (∀ i, (staircaseReduced d k n).eval (x i) = 0) ∧
            (∀ i, (staircaseReduced d k (n + 1)).eval (z i) = 0) ∧
              ∀ i : Fin (n - k), z i.castSucc < x i ∧ x i < z i.succ :=
  SturmArray.sturm_interlacing hodd (isStaircaseArray_of_staircase hd0 hodd hTN hpos) n hn

end ExtSinc
