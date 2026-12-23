/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johnny Shields
-/
import NewtonBoundary.Hypergeometric

/-!
# `eq:Phi-product` and `eq:Phi-sums`

Formalizes `shields-2026-toeplitz-newton-boundary.tex`, §3 (`sec:profiles`), `thm:ML-spectrum`,
the genus-zero product `eq:Phi-product` and the symmetric-function identity `eq:Phi-sums`.

`Φ_m` has order `1/m < 1`, so Hadamard factorization has genus zero and
\[ \Phi_m(\lambda)=\prod_{j\ge1}\Bigl(1-\frac{\lambda}{w_{m,j}}\Bigr). \]
**Hadamard factorization is absent from Mathlib** — `Analysis/Complex/Hadamard.lean` is the
three-lines theorem, not the factorization — so the product enters as the hypothesis it is: a
cited external theorem.  What the paper does with it, "on comparison of Taylor coefficients",
is proved here.

## What the comparison needs

Two things, and both are elementary.

* **Coefficients of an everywhere-convergent power series are determined by its sum**,
  `coeff_eq_zero_of_hasSum_zero`.  Proved directly: the terms of a convergent series are
  bounded, so past the first nonzero coefficient the tail is `O(|z|)` and the coefficient is
  squeezed to zero by choosing `|z|` in terms of it.  No power-series API and no analyticity.
* **Vieta for the partial products**, `prod_one_sub_div_eq`.  The `N`-th partial product is the
  generating polynomial of the elementary symmetric functions of the first `N` reciprocal
  zeros, `recEsymm`, and those are monotone in `N` because the zeros are positive.

Monotone convergence then interchanges the two limits: with the partial products converging to
`Φ_m` and the truncated symmetric functions to `e_j`, the coefficient series of the limit *is*
`Φ_m`'s, and comparison gives `eq:Phi-sums`.

## Main results

* `coeff_eq_zero_of_hasSum_zero`, `coeff_eq_of_hasSum` — the uniqueness.
* `recEsymm`, `prod_one_sub_div_eq`, `recEsymm_mono` — the truncations.
* `Phi_hasSum` — the defining series of `Φ_m` in the shape the comparison consumes.
* `Phi_sums` — **`eq:Phi-sums`**, `e_j(w^{-1}) = Γ(m)/Γ((j+1)m)`, from the product.

Sorry-free.
-/

open Filter Topology Finset

namespace NewtonBoundary

/-! ## Coefficients are determined by the sum -/

/-- The terms of a convergent series are bounded. -/
private theorem exists_bound_of_summable {b : ℕ → ℂ} (h : Summable b) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ k, ‖b k‖ ≤ C := by
  have h2 : Tendsto (fun k => ‖b k‖) atTop (𝓝 0) := by
    simpa using (h.tendsto_atTop_zero).norm
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp h2 1 one_pos
  have hsnn : (0 : ℝ) ≤ ∑ i ∈ range N, ‖b i‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  refine ⟨1 + ∑ i ∈ range N, ‖b i‖, by linarith, fun k => ?_⟩
  by_cases hk : N ≤ k
  · have := hN k hk
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at this
    linarith
  · push Not at hk
    have : ‖b k‖ ≤ ∑ i ∈ range N, ‖b i‖ :=
      Finset.single_le_sum (f := fun i => ‖b i‖) (fun _ _ => norm_nonneg _)
        (Finset.mem_range.mpr hk)
    linarith

/-- **Coefficients of an everywhere-convergent power series are determined by its sum.**  If
`∑ b_k z^k = 0` for every `z`, every `b_k` vanishes.

Proved by strong induction and a squeeze: past the first surviving coefficient the tail is
`O(|z|)` with an explicit constant, so choosing `|z|` in terms of `‖b_n‖` forces
`‖b_n‖ ≤ ‖b_n‖/2`. -/
theorem coeff_eq_zero_of_hasSum_zero {b : ℕ → ℂ}
    (hb : ∀ z : ℂ, HasSum (fun k => b k * z ^ k) 0) : ∀ n, b n = 0 := by
  obtain ⟨C, hC1, hC⟩ : ∃ C : ℝ, 1 ≤ C ∧ ∀ k, ‖b k‖ ≤ C := by
    refine exists_bound_of_summable ?_
    simpa using (hb 1).summable
  have hCpos : (0 : ℝ) < C := by linarith
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_contra hbn
    have hbnpos : 0 < ‖b n‖ := norm_pos_iff.mpr hbn
    set ε : ℝ := min (1 / 2) (‖b n‖ / (4 * C)) with hεdef
    have hεpos : 0 < ε := lt_min (by norm_num) (by positivity)
    have hεhalf : ε ≤ 1 / 2 := min_le_left _ _
    have hεb : ε ≤ ‖b n‖ / (4 * C) := min_le_right _ _
    set z : ℂ := (ε : ℂ) with hzdef
    have hznorm : ‖z‖ = ε := by
      rw [hzdef, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hεpos]
    have hzne : z ≠ 0 := by
      rw [← norm_ne_zero_iff, hznorm]
      exact hεpos.ne'
    -- the first `n` terms vanish, so the series shifts
    have hzerosum : ∑ i ∈ range n, b i * z ^ i = 0 :=
      Finset.sum_eq_zero fun i hi => by rw [ih i (Finset.mem_range.mp hi), zero_mul]
    have hshift : HasSum (fun i => b (i + n) * z ^ (i + n)) 0 := by
      refine (hasSum_nat_add_iff (f := fun k : ℕ => b k * z ^ k) n).mpr ?_
      rw [hzerosum, add_zero]
      exact hb z
    have hshift' : HasSum (fun i => z ^ n * (b (i + n) * z ^ i)) 0 := by
      have hfun : (fun i => z ^ n * (b (i + n) * z ^ i))
          = fun i => b (i + n) * z ^ (i + n) := by
        funext i
        rw [pow_add]
        ring
      rw [hfun]
      exact hshift
    have hS : HasSum (fun i => b (i + n) * z ^ i) 0 := by
      have h1 := hshift'.mul_left ((z ^ n)⁻¹)
      have hzp : (z : ℂ) ^ n ≠ 0 := pow_ne_zero n hzne
      have hfun : (fun i => (z ^ n)⁻¹ * (z ^ n * (b (i + n) * z ^ i)))
          = fun i => b (i + n) * z ^ i := by
        funext i
        field_simp
      rw [hfun, mul_zero] at h1
      exact h1
    -- split off the leading term
    have htsum : (0 : ℂ) = b n + ∑' i : ℕ, b (i + 1 + n) * z ^ (i + 1) := by
      have h1 : ∑' i : ℕ, b (i + n) * z ^ i = 0 := hS.tsum_eq
      rw [hS.summable.tsum_eq_zero_add] at h1
      simpa using h1.symm
    -- the tail is `O(ε)`
    have hgeo : Summable (fun i : ℕ => C * ε ^ (i + 1)) := by
      have hg := (summable_geometric_of_lt_one hεpos.le
        (show ε < 1 by linarith)).mul_left (C * ε)
      refine hg.congr fun i => ?_
      rw [pow_succ]
      ring
    have hterm : ∀ i : ℕ, ‖b (i + 1 + n) * z ^ (i + 1)‖ ≤ C * ε ^ (i + 1) := by
      intro i
      rw [norm_mul, norm_pow, hznorm]
      exact mul_le_mul_of_nonneg_right (hC _) (by positivity)
    have hnormsum : Summable (fun i : ℕ => ‖b (i + 1 + n) * z ^ (i + 1)‖) :=
      Summable.of_nonneg_of_le (fun i => norm_nonneg _) hterm hgeo
    have hgeoval : ∑' i : ℕ, C * ε ^ (i + 1) = C * ε * (1 - ε)⁻¹ := by
      have h1 : ∀ i : ℕ, C * ε ^ (i + 1) = (C * ε) * ε ^ i := fun i => by rw [pow_succ]; ring
      rw [tsum_congr h1, tsum_mul_left, tsum_geometric_of_lt_one hεpos.le (by linarith)]
    have htail : ‖∑' i : ℕ, b (i + 1 + n) * z ^ (i + 1)‖ ≤ C * ε * (1 - ε)⁻¹ := by
      refine (norm_tsum_le_tsum_norm hnormsum).trans ?_
      rw [← hgeoval]
      exact Summable.tsum_le_tsum hterm hnormsum hgeo
    have hinv : (1 - ε)⁻¹ ≤ 2 := by
      rw [inv_le_comm₀ (by linarith) (by norm_num)]
      linarith
    have hbn : ‖b n‖ = ‖∑' i : ℕ, b (i + 1 + n) * z ^ (i + 1)‖ := by
      have hneg : b n = -∑' i : ℕ, b (i + 1 + n) * z ^ (i + 1) := by
        linear_combination -htsum
      rw [hneg, norm_neg]
    have hfin : ‖b n‖ ≤ 2 * C * ε := by
      rw [hbn]
      refine htail.trans ?_
      have hnn : (0 : ℝ) ≤ C * ε := by positivity
      have := mul_le_mul_of_nonneg_left hinv hnn
      linarith
    have hcontr : ‖b n‖ ≤ ‖b n‖ / 2 := by
      have h4 : 2 * C * ε ≤ 2 * C * (‖b n‖ / (4 * C)) := by
        nlinarith [hCpos, hεb]
      have h5 : 2 * C * (‖b n‖ / (4 * C)) = ‖b n‖ / 2 := by
        field_simp
        ring
      linarith
    linarith

/-- Two everywhere-convergent power series with the same sum have the same coefficients. -/
theorem coeff_eq_of_hasSum {b c : ℕ → ℂ} {F : ℂ → ℂ}
    (hb : ∀ z : ℂ, HasSum (fun k => b k * z ^ k) (F z))
    (hc : ∀ z : ℂ, HasSum (fun k => c k * z ^ k) (F z)) : ∀ n, b n = c n := by
  have hzero : ∀ z : ℂ, HasSum (fun k => (b k - c k) * z ^ k) 0 := by
    intro z
    have h := (hb z).sub (hc z)
    rw [sub_self] at h
    refine h.congr_fun ?_
    intro k
    ring
  intro n
  have := coeff_eq_zero_of_hasSum_zero hzero n
  linear_combination this

/-! ## The truncated symmetric functions -/

/-- `e_j` of the first `N` reciprocal zeros: the `j`-th elementary symmetric function of
`w_1^{-1},…,w_N^{-1}`. -/
noncomputable def recEsymm (w : ℕ → ℝ) (j N : ℕ) : ℝ :=
  ∑ t ∈ (range N).powersetCard j, ∏ i ∈ t, (w i)⁻¹

theorem recEsymm_nonneg {w : ℕ → ℝ} (hw : ∀ i, 0 < w i) (j N : ℕ) : 0 ≤ recEsymm w j N :=
  Finset.sum_nonneg fun _t _ => Finset.prod_nonneg fun i _ => le_of_lt (inv_pos.mpr (hw i))

theorem recEsymm_eq_zero_of_lt {w : ℕ → ℝ} {j N : ℕ} (h : N < j) : recEsymm w j N = 0 := by
  rw [recEsymm, Finset.powersetCard_eq_empty.mpr (by simpa using h), Finset.sum_empty]

theorem recEsymm_mono {w : ℕ → ℝ} (hw : ∀ i, 0 < w i) (j : ℕ) :
    Monotone fun N => recEsymm w j N := by
  intro N M hNM
  refine Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.powersetCard_mono (Finset.range_mono hNM)) fun t _ _ => ?_
  exact Finset.prod_nonneg fun i _ => le_of_lt (inv_pos.mpr (hw i))

/-- **Vieta for the partial products.**  The `N`-th partial product of `eq:Phi-product` is the
generating polynomial of the truncated symmetric functions. -/
theorem prod_one_sub_div_eq {w : ℕ → ℝ} (N : ℕ) (lam : ℂ) :
    ∏ i ∈ range N, (1 - lam / (w i : ℂ))
      = ∑ j ∈ range (N + 1), (-lam) ^ j * ((recEsymm w j N : ℝ) : ℂ) := by
  classical
  have hstep : ∏ i ∈ range N, (1 - lam / (w i : ℂ))
      = ∑ t ∈ (range N).powerset, ∏ i ∈ t, (-lam / (w i : ℂ)) := by
    have hfun : ∀ i, (1 : ℂ) - lam / (w i : ℂ) = (-lam / (w i : ℂ)) + 1 := fun i => by ring
    rw [Finset.prod_congr rfl fun i _ => hfun i, Finset.prod_add]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Finset.prod_const_one, mul_one]
  rw [hstep, Finset.sum_powerset]
  simp only [Finset.card_range]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [recEsymm]
  push_cast
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun t ht => ?_
  obtain ⟨-, hcard⟩ := Finset.mem_powersetCard.mp ht
  rw [← hcard, ← Finset.prod_const, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => by rw [div_eq_mul_inv]

/-- The partial product is a convergent series in `j`, all but finitely many terms zero. -/
theorem hasSum_prod_one_sub {w : ℕ → ℝ} (N : ℕ) (lam : ℂ) :
    HasSum (fun j : ℕ => (-lam) ^ j * ((recEsymm w j N : ℝ) : ℂ))
      (∏ i ∈ range N, (1 - lam / (w i : ℂ))) := by
  rw [prod_one_sub_div_eq]
  refine hasSum_sum_of_ne_finset_zero fun j hj => ?_
  have hlt : N < j := by
    by_contra h
    exact hj (Finset.mem_range.mpr (by omega))
  rw [recEsymm_eq_zero_of_lt hlt]
  push_cast
  ring

/-! ## The monotone interchange -/

/-- **Monotone interchange for series.**  If `a N j` increases in `N` to `e j` from below and
`∑_j e j` converges, then `∑_j a N j → ∑_j e j`.  Mathlib carries dominated convergence for
integrals but not for `tsum`, so it is proved here by the `ε/2` split at a tail index. -/
theorem tendsto_tsum_of_monotone_le {a : ℕ → ℕ → ℝ} {e : ℕ → ℝ}
    (ha0 : ∀ N j, 0 ≤ a N j) (hale : ∀ N j, a N j ≤ e j)
    (hlim : ∀ j, Tendsto (fun N => a N j) atTop (𝓝 (e j)))
    (he : Summable e) :
    Tendsto (fun N => ∑' j : ℕ, a N j) atTop (𝓝 (∑' j : ℕ, e j)) := by
  have hsa : ∀ N, Summable (fun j => a N j) := fun N =>
    Summable.of_nonneg_of_le (fun j => ha0 N j) (fun j => hale N j) he
  refine Metric.tendsto_atTop.mpr fun δ hδ => ?_
  -- the tail of `e` past `J` is small
  obtain ⟨J, hJ⟩ := Metric.tendsto_atTop.mp (tendsto_sum_nat_add e) (δ / 2) (by linarith)
  have hJtail : ∑' k : ℕ, e (k + J) < δ / 2 := by
    have := hJ J le_rfl
    rw [Real.dist_eq, sub_zero] at this
    exact lt_of_le_of_lt (le_abs_self _) this
  -- the head converges
  have hhead : Tendsto (fun N => ∑ j ∈ range J, a N j) atTop (𝓝 (∑ j ∈ range J, e j)) :=
    tendsto_finsetSum _ fun j _ => hlim j
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp hhead (δ / 2) (by linarith)
  refine ⟨N₀, fun N hN => ?_⟩
  have hsplitA : ∑' j : ℕ, a N j = (∑ j ∈ range J, a N j) + ∑' k : ℕ, a N (k + J) :=
    ((hsa N).sum_add_tsum_nat_add J).symm
  have hsplitE : ∑' j : ℕ, e j = (∑ j ∈ range J, e j) + ∑' k : ℕ, e (k + J) :=
    (he.sum_add_tsum_nat_add J).symm
  have hta : Summable (fun k : ℕ => a N (k + J)) := (summable_nat_add_iff J).mpr (hsa N)
  have hte : Summable (fun k : ℕ => e (k + J)) := (summable_nat_add_iff J).mpr he
  have htail : |(∑' k : ℕ, a N (k + J)) - ∑' k : ℕ, e (k + J)| ≤ ∑' k : ℕ, e (k + J) := by
    have h1 : (0 : ℝ) ≤ ∑' k : ℕ, a N (k + J) :=
      tsum_nonneg fun k => ha0 N (k + J)
    have h2 : ∑' k : ℕ, a N (k + J) ≤ ∑' k : ℕ, e (k + J) :=
      Summable.tsum_le_tsum (fun k => hale N (k + J)) hta hte
    rw [abs_of_nonpos (by linarith)]
    linarith
  have hheadN := hN₀ N hN
  rw [Real.dist_eq] at hheadN
  rw [Real.dist_eq, hsplitA, hsplitE]
  calc |(∑ j ∈ range J, a N j) + (∑' k : ℕ, a N (k + J))
        - ((∑ j ∈ range J, e j) + ∑' k : ℕ, e (k + J))|
      = |((∑ j ∈ range J, a N j) - ∑ j ∈ range J, e j)
          + ((∑' k : ℕ, a N (k + J)) - ∑' k : ℕ, e (k + J))| := by
          congr 1
          ring
    _ ≤ |(∑ j ∈ range J, a N j) - ∑ j ∈ range J, e j|
          + |(∑' k : ℕ, a N (k + J)) - ∑' k : ℕ, e (k + J)| := abs_add_le _ _
    _ < δ := by linarith

/-! ## `eq:Phi-sums` -/

/-- `Φ_m`'s own defining series, in the shape the coefficient comparison consumes. -/
theorem Phi_hasSum {m : ℕ} (hm : 1 ≤ m) (lam : ℂ) :
    HasSum (fun j : ℕ => ((-1 : ℂ) ^ j * (Nat.factorial (m - 1) : ℂ)
        / (Nat.factorial (m * j + m - 1) : ℂ)) * lam ^ j) (Phi m lam) := by
  have hbase : HasSum (fun j : ℕ => (-lam) ^ j / (Nat.factorial (m * j + m - 1) : ℂ))
      (∑' j : ℕ, (-lam) ^ j / (Nat.factorial (m * j + m - 1) : ℂ)) :=
    (summable_phiSeries hm lam).hasSum
  have hmul := hbase.mul_left ((Nat.factorial (m - 1) : ℂ))
  rw [← Phi] at hmul
  refine hmul.congr_fun fun j => ?_
  rw [neg_pow]
  field_simp
  ring

/-- **`eq:Phi-sums`.**  Given the genus-zero product `eq:Phi-product` — Hadamard's theorem, the
cited external input, entering as the convergence of the partial products together with the
limits `e_j` of the truncated symmetric functions and their summability — the elementary
symmetric functions of the reciprocal zeros are the Taylor coefficients of `Φ_m`:
`e_j(w^{-1}) = Γ(m)/Γ((j+1)m)`. -/
theorem Phi_sums {m : ℕ} (hm : 1 ≤ m) {w e : ℕ → ℝ} (hw : ∀ i, 0 < w i)
    (he : ∀ j, Tendsto (fun N => recEsymm w j N) atTop (𝓝 (e j)))
    (hesum : ∀ r : ℝ, 0 ≤ r → Summable fun j : ℕ => e j * r ^ j)
    (hprod : ∀ lam : ℂ, Tendsto (fun N => ∏ i ∈ range N, (1 - lam / (w i : ℂ))) atTop
      (𝓝 (Phi m lam))) (j : ℕ) :
    (e j : ℝ) = (Nat.factorial (m - 1) : ℝ) / (Nat.factorial (m * j + m - 1) : ℝ) := by
  have hle : ∀ k N, recEsymm w k N ≤ e k := fun k N =>
    (recEsymm_mono hw k).ge_of_tendsto (he k) N
  have he0 : ∀ k, 0 ≤ e k := fun k => le_trans (recEsymm_nonneg hw k 0) (hle k 0)
  -- the limiting series sums to `Φ_m`
  have hkey : ∀ lam : ℂ, HasSum (fun k : ℕ => (-lam) ^ k * ((e k : ℝ) : ℂ)) (Phi m lam) := by
    intro lam
    set r : ℝ := ‖lam‖ with hr
    have hrnn : (0 : ℝ) ≤ r := norm_nonneg lam
    have hEsum : Summable fun k : ℕ => e k * r ^ k := hesum r hrnn
    have hAsum : ∀ N, Summable fun k : ℕ => recEsymm w k N * r ^ k := fun N =>
      Summable.of_nonneg_of_le (fun k => mul_nonneg (recEsymm_nonneg hw k N) (by positivity))
        (fun k => mul_le_mul_of_nonneg_right (hle k N) (by positivity)) hEsum
    have hAE : Tendsto (fun N => ∑' k : ℕ, recEsymm w k N * r ^ k) atTop
        (𝓝 (∑' k : ℕ, e k * r ^ k)) := by
      refine tendsto_tsum_of_monotone_le
        (fun N k => mul_nonneg (recEsymm_nonneg hw k N) (by positivity))
        (fun N k => mul_le_mul_of_nonneg_right (hle k N) (by positivity)) ?_ hEsum
      intro k
      exact (he k).mul_const (r ^ k)
    -- complex summability of both series
    have hCsum : ∀ c : ℕ → ℝ, (∀ k, 0 ≤ c k) → (∀ k, c k ≤ e k) →
        Summable fun k : ℕ => (-lam) ^ k * ((c k : ℝ) : ℂ) := by
      intro c hc0 hce
      refine Summable.of_norm (Summable.of_nonneg_of_le (fun k => norm_nonneg _)
        (fun k => ?_) hEsum)
      rw [norm_mul, norm_pow, norm_neg, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (hc0 k), ← hr]
      calc r ^ k * c k ≤ r ^ k * e k := mul_le_mul_of_nonneg_left (hce k) (by positivity)
        _ = e k * r ^ k := by ring
    have hE : Summable fun k : ℕ => (-lam) ^ k * ((e k : ℝ) : ℂ) :=
      hCsum e he0 fun k => le_rfl
    have hA : ∀ N, Summable fun k : ℕ => (-lam) ^ k * ((recEsymm w k N : ℝ) : ℂ) := fun N =>
      hCsum _ (fun k => recEsymm_nonneg hw k N) fun k => hle k N
    -- the two limits
    have hdist : ∀ N, ‖(∑' k : ℕ, (-lam) ^ k * ((recEsymm w k N : ℝ) : ℂ))
        - ∑' k : ℕ, (-lam) ^ k * ((e k : ℝ) : ℂ)‖
        ≤ (∑' k : ℕ, e k * r ^ k) - ∑' k : ℕ, recEsymm w k N * r ^ k := by
      intro N
      have hsub : (∑' k : ℕ, (-lam) ^ k * ((recEsymm w k N : ℝ) : ℂ))
          - ∑' k : ℕ, (-lam) ^ k * ((e k : ℝ) : ℂ)
          = ∑' k : ℕ, ((-lam) ^ k * ((recEsymm w k N : ℝ) : ℂ)
              - (-lam) ^ k * ((e k : ℝ) : ℂ)) := ((hA N).tsum_sub hE).symm
      have hnormbd : ∀ k, ‖(-lam) ^ k * ((recEsymm w k N : ℝ) : ℂ)
          - (-lam) ^ k * ((e k : ℝ) : ℂ)‖ ≤ e k * r ^ k - recEsymm w k N * r ^ k := by
        intro k
        have hfac : (-lam) ^ k * ((recEsymm w k N : ℝ) : ℂ) - (-lam) ^ k * ((e k : ℝ) : ℂ)
            = (-lam) ^ k * (((recEsymm w k N - e k : ℝ)) : ℂ) := by push_cast; ring
        rw [hfac, norm_mul, norm_pow, norm_neg, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonpos (by linarith [hle k N]), ← hr]
        have : r ^ k * -(recEsymm w k N - e k) = e k * r ^ k - recEsymm w k N * r ^ k := by ring
        linarith [this]
      have hnsum : Summable fun k : ℕ => ‖(-lam) ^ k * ((recEsymm w k N : ℝ) : ℂ)
          - (-lam) ^ k * ((e k : ℝ) : ℂ)‖ :=
        Summable.of_nonneg_of_le (fun k => norm_nonneg _) hnormbd (hEsum.sub (hAsum N))
      rw [hsub]
      refine (norm_tsum_le_tsum_norm hnsum).trans ?_
      have hfinal := Summable.tsum_le_tsum hnormbd hnsum (hEsum.sub (hAsum N))
      rwa [hEsum.tsum_sub (hAsum N)] at hfinal
    have hlim1 : Tendsto (fun N => ∑' k : ℕ, (-lam) ^ k * ((recEsymm w k N : ℝ) : ℂ)) atTop
        (𝓝 (∑' k : ℕ, (-lam) ^ k * ((e k : ℝ) : ℂ))) := by
      rw [tendsto_iff_dist_tendsto_zero]
      refine squeeze_zero (g := fun N => (∑' k : ℕ, e k * r ^ k)
        - ∑' k : ℕ, recEsymm w k N * r ^ k) (fun N => dist_nonneg) (fun N => ?_) ?_
      · rw [dist_eq_norm]
        exact hdist N
      · have hz : Tendsto (fun N => (∑' k : ℕ, e k * r ^ k)
            - ∑' k : ℕ, recEsymm w k N * r ^ k) atTop
            (𝓝 ((∑' k : ℕ, e k * r ^ k) - ∑' k : ℕ, e k * r ^ k)) :=
          tendsto_const_nhds.sub hAE
        simpa using hz
    have hlim2 : Tendsto (fun N => ∑' k : ℕ, (-lam) ^ k * ((recEsymm w k N : ℝ) : ℂ)) atTop
        (𝓝 (Phi m lam)) := by
      refine (hprod lam).congr fun N => ?_
      exact ((hasSum_prod_one_sub N lam).tsum_eq).symm
    have hval : ∑' k : ℕ, (-lam) ^ k * ((e k : ℝ) : ℂ) = Phi m lam :=
      tendsto_nhds_unique hlim1 hlim2
    rw [← hval]
    exact hE.hasSum
  -- coefficient comparison
  have hcoeff := coeff_eq_of_hasSum
    (b := fun k : ℕ => (-1 : ℂ) ^ k * ((e k : ℝ) : ℂ))
    (c := fun k : ℕ => (-1 : ℂ) ^ k * (Nat.factorial (m - 1) : ℂ)
      / (Nat.factorial (m * k + m - 1) : ℂ))
    (F := Phi m)
    (fun lam => by
      refine (hkey lam).congr_fun fun k => ?_
      have h1 : (-lam) ^ k = (-1 : ℂ) ^ k * lam ^ k := by
        rw [← neg_one_mul, mul_pow]
      rw [h1]
      ring)
    (fun lam => Phi_hasSum hm lam) j
  have hsign : ((-1 : ℂ)) ^ j ≠ 0 := pow_ne_zero j (by norm_num)
  have hfac : ((Nat.factorial (m * j + m - 1) : ℂ)) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hC : ((e j : ℝ) : ℂ)
      = ((Nat.factorial (m - 1) : ℂ)) / (Nat.factorial (m * j + m - 1) : ℂ) := by
    have h1 : ((-1 : ℂ)) ^ j * ((e j : ℝ) : ℂ)
        = ((-1 : ℂ)) ^ j
          * ((Nat.factorial (m - 1) : ℂ) / (Nat.factorial (m * j + m - 1) : ℂ)) := by
      rw [hcoeff, mul_div_assoc]
    exact mul_left_cancel₀ hsign h1
  have hcast : ((((Nat.factorial (m - 1) : ℝ)) / (Nat.factorial (m * j + m - 1) : ℝ) : ℝ) : ℂ)
      = ((Nat.factorial (m - 1) : ℂ)) / (Nat.factorial (m * j + m - 1) : ℂ) := by push_cast; ring
  exact_mod_cast hC.trans hcast.symm

end NewtonBoundary
