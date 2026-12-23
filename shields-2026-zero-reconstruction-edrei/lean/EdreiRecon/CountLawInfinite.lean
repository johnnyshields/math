/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
-/
import EdreiRecon.InfiniteSymbol
import EdreiRecon.CountLaw
import Mathlib.Analysis.Normed.Ring.InfiniteSum

/-!
# The count law at countably many parameters

`CountLaw` proves `cor:count-law` at *finitely* many Edrei parameters: `hasSum_coeff_symbolSeries`
says the coefficients of `D(z)/D(1)` sum to one, and `pgf_countLaw` identifies that series as the
probability generating function of an explicit independent sum.  The paper states the corollary for
a general Schoenberg--Edrei symbol, which may carry countably many parameters, and there the
independent sum is an infinite convolution.

This module proves the half that does not need one: at countably many parameters the coefficient
sequence of the symbol is still summable, so `D(1)` is finite and the normalized coefficients are
still a probability distribution on `ℕ₀`.  That is what makes the count law's law exist; naming it
as an independent sum of a Poisson, countably many Bernoullis and countably many geometrics needs
an infinite convolution of `PMF ℕ`, which is not attempted here.

The route is a summation calculus for the convolution that builds these sequences.
`hasSum_convCoeff` sums a Cauchy convolution of two nonnegative summable sequences to the product
of the sums, `hasSum_convSeqList` folds it along a list, and `hasSum_seSeq` evaluates the fold at
`eq:SE-symbol`'s own list, giving `∑_n d_n = e^γ ∏(1+α_i) ∏(1-β_j)^{-1}` -- the paper's `D(1)`, as
a theorem rather than as a definition.

For the infinite symbol the products are bounded rather than evaluated: `1+x ≤ e^x` and
`(1-y)^{-1} ≤ e^{y/(1-b)}` for `y ≤ b < 1`, so every truncation's total is at most
`(∑ e^γ-series)·e^{Σα}·e^{Σβ/(1-b)}`, a bound free of the truncation index.  The truncations
increase to `seSeqInf` coefficientwise, so the partial sums of `seSeqInf` inherit the bound and
`summable_seSeqInf` follows.  The uniform `b < 1` is `CountLaw.exists_bound_lt_one`, which the
normalization `γ + Σα_i + Σβ_j = 1` supplies once the degenerate symbol `(1-z)^{-1}` is excluded.

Sorry-free.
-/

namespace EdreiRecon

open Finset Filter Topology

/-! ## Summing a Cauchy convolution -/

section Conv

variable {a b : ℕ → ℝ}

theorem convCoeff_eq_range (a b : ℕ → ℝ) (n : ℕ) :
    convCoeff a b n = ∑ k ∈ Finset.range (n + 1), a k * b (n - k) := by
  rw [convCoeff, ← Finset.sum_range_reflect (fun k => a k * b (n - k)) (n + 1)]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hm' : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
  rw [show n + 1 - 1 - m = n - m from by omega, show n - (n - m) = m from by omega]

private theorem summable_norm_of_nonneg (h : ∀ n, 0 ≤ a n) (hs : Summable a) :
    Summable fun n => ‖a n‖ := by
  simpa [Real.norm_eq_abs, abs_of_nonneg (h _)] using hs

/-- **A Cauchy convolution of nonnegative summable sequences sums to the product of the sums.** -/
theorem hasSum_convCoeff (ha : ∀ n, 0 ≤ a n) (hb : ∀ n, 0 ≤ b n)
    {A B : ℝ} (hA : HasSum a A) (hB : HasSum b B) : HasSum (convCoeff a b) (A * B) := by
  have h := hasSum_sum_range_mul_of_summable_norm
    (summable_norm_of_nonneg ha hA.summable) (summable_norm_of_nonneg hb hB.summable)
  rw [hA.tsum_eq, hB.tsum_eq] at h
  simpa only [← convCoeff_eq_range] using h

/-- A nonnegative sequence whose zeroth term is `1` sums to at least `1`. -/
theorem one_le_of_hasSum_zero_eq_one {f : ℕ → ℝ} (h0 : f 0 = 1) (hnn : ∀ n, 0 ≤ f n) {A : ℝ}
    (hA : HasSum f A) : 1 ≤ A := by
  have h := sum_le_hasSum ({0} : Finset ℕ) (fun i _ => hnn i) hA
  rwa [Finset.sum_singleton, h0] at h

end Conv

/-! ## The three factors, and the fold along a list -/

section Factors

theorem hasSum_rootSeq (x : ℝ) : HasSum (rootSeq x) (1 + x) := by
  have hsub : ∀ n ∉ ({0, 1} : Finset ℕ), rootSeq x n = 0 := by
    intro n hn
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
    rw [rootSeq, ite_eq_right hn.1, ite_eq_right hn.2]
  have h : HasSum (rootSeq x) (∑ n ∈ ({0, 1} : Finset ℕ), rootSeq x n) :=
    hasSum_sum_of_ne_finset_zero hsub
  have hval : ∑ n ∈ ({0, 1} : Finset ℕ), rootSeq x n = 1 + x := by
    rw [Finset.sum_insert (by simp), Finset.sum_singleton, rootSeq_zero, rootSeq_one]
  rwa [hval] at h

theorem hasSum_geomSeq {y : ℝ} (h1 : |y| < 1) : HasSum (geomSeq y) (1 - y)⁻¹ :=
  hasSum_geometric_of_abs_lt_one h1

theorem summable_expSeq (g : ℝ) : Summable (expSeq g) :=
  Real.summable_pow_div_factorial g

theorem one_le_tsum_expSeq {g : ℝ} (hg : 0 ≤ g) : 1 ≤ ∑' n, expSeq g n :=
  one_le_of_hasSum_zero_eq_one (expSeq_zero g) (expSeq_nonneg hg) (summable_expSeq g).hasSum

theorem convSeqList_nonneg : ∀ (fs : List (ℕ → ℝ)), (∀ f ∈ fs, ∀ n, 0 ≤ f n) →
    ∀ n, 0 ≤ convSeqList fs n
  | [], _ => fun n => by rw [convSeqList_nil]; exact rootSeq_nonneg le_rfl n
  | f :: fs, h => fun n => by
      rw [convSeqList_cons]
      exact convCoeff_nonneg (h f (by simp))
        (convSeqList_nonneg fs (fun g hg => h g (by simp [hg]))) n

/-- **The fold.**  A Cauchy convolution of nonnegative summable sequences sums to the product of
their sums, at any length. -/
theorem hasSum_convSeqList : ∀ (fs : List (ℕ → ℝ)), (∀ f ∈ fs, ∀ n, 0 ≤ f n) →
    (∀ f ∈ fs, Summable f) → HasSum (convSeqList fs) ((fs.map (fun f => ∑' n, f n)).prod)
  | [], _, _ => by
      rw [convSeqList_nil, List.map_nil, List.prod_nil]
      have h := hasSum_rootSeq (0 : ℝ)
      rwa [add_zero] at h
  | f :: fs, hnn, hs => by
      have hfs : ∀ g ∈ fs, ∀ n, 0 ≤ g n := fun g hg => hnn g (by simp [hg])
      have hss : ∀ g ∈ fs, Summable g := fun g hg => hs g (by simp [hg])
      rw [convSeqList_cons, List.map_cons, List.prod_cons]
      exact hasSum_convCoeff (hnn f (by simp)) (convSeqList_nonneg fs hfs)
        ((hs f (by simp)).hasSum) (hasSum_convSeqList fs hfs hss)

end Factors

/-! ## `D(1)` at finitely many parameters, as a theorem -/

section Finite

/-- **`∑_n d_n = e^γ ∏_i(1+α_i) ∏_j(1-β_j)^{-1}`.**  The value the paper calls `D(1)`, computed
rather than posited, with `e^γ` appearing as the sum of its own series. -/
theorem hasSum_seSeq {gam : ℝ} (hgam : 0 ≤ gam) {num den : List ℝ}
    (hnum : ∀ x ∈ num, 0 ≤ x) (hden : ∀ y ∈ den, 0 ≤ y) (hden1 : ∀ y ∈ den, y < 1) :
    HasSum (seSeq gam num den)
      ((∑' n, expSeq gam n) * (num.map (fun x => 1 + x)).prod
        * (den.map (fun y => (1 - y)⁻¹)).prod) := by
  have habs : ∀ y ∈ den, |y| < 1 := fun y hy => by
    rw [abs_of_nonneg (hden y hy)]; exact hden1 y hy
  have hnn : ∀ f ∈ (expSeq gam :: (num.map rootSeq ++ den.map geomSeq)), ∀ n, 0 ≤ f n := by
    intro f hf
    rcases List.mem_cons.mp hf with rfl | hf'
    · exact expSeq_nonneg hgam
    · rcases List.mem_append.mp hf' with hf'' | hf''
      · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hf''
        exact rootSeq_nonneg (hnum x hx)
      · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hf''
        exact fun n => geomSeq_nonneg (hden y hy) n
  have hs : ∀ f ∈ (expSeq gam :: (num.map rootSeq ++ den.map geomSeq)), Summable f := by
    intro f hf
    rcases List.mem_cons.mp hf with rfl | hf'
    · exact summable_expSeq gam
    · rcases List.mem_append.mp hf' with hf'' | hf''
      · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hf''
        exact (hasSum_rootSeq x).summable
      · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hf''
        exact (hasSum_geomSeq (habs y hy)).summable
  have h := hasSum_convSeqList (expSeq gam :: (num.map rootSeq ++ den.map geomSeq)) hnn hs
  have heq : (((expSeq gam :: (num.map rootSeq ++ den.map geomSeq)).map
        (fun f : ℕ → ℝ => ∑' n, f n)).prod)
      = (∑' n, expSeq gam n) * (num.map (fun x => 1 + x)).prod
        * (den.map (fun y => (1 - y)⁻¹)).prod := by
    rw [List.map_cons, List.prod_cons, List.map_append, List.prod_append,
      List.map_map, List.map_map]
    have h1 : ((fun f : ℕ → ℝ => ∑' n, f n) ∘ rootSeq) = fun x : ℝ => 1 + x :=
      funext fun x => (hasSum_rootSeq x).tsum_eq
    have h2 : ∀ y ∈ den, ((fun f : ℕ → ℝ => ∑' n, f n) ∘ geomSeq) y = (1 - y)⁻¹ :=
      fun y hy => (hasSum_geomSeq (habs y hy)).tsum_eq
    rw [h1, List.map_congr_left h2]
    ring
  rw [seSeq, ← heq]
  exact h

end Finite

/-! ## `D(1)` at countably many parameters -/

section Infinite

variable {gam : ℝ} {α β : ℕ → ℝ}

theorem prod_one_add_le_exp : ∀ (l : List ℝ), (∀ x ∈ l, 0 ≤ x) →
    (l.map (fun x => 1 + x)).prod ≤ Real.exp l.sum
  | [], _ => by simp
  | x :: l, h => by
      have hx : 0 ≤ x := h x (by simp)
      have hl : ∀ y ∈ l, 0 ≤ y := fun y hy => h y (by simp [hy])
      have hpos : (0 : ℝ) ≤ (l.map (fun x => 1 + x)).prod := by
        refine List.prod_nonneg ?_
        intro z hz
        obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hz
        linarith [hl y hy]
      rw [List.map_cons, List.prod_cons, List.sum_cons, Real.exp_add]
      calc (1 + x) * (l.map (fun x => 1 + x)).prod
          ≤ Real.exp x * (l.map (fun x => 1 + x)).prod := by
            exact mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp x]) hpos
        _ ≤ Real.exp x * Real.exp l.sum := by
            exact mul_le_mul_of_nonneg_left (prod_one_add_le_exp l hl) (Real.exp_nonneg x)

theorem inv_one_sub_le_exp {b y : ℝ} (hb : b < 1) (hy0 : 0 ≤ y) (hyb : y ≤ b) :
    (1 - y)⁻¹ ≤ Real.exp (y / (1 - b)) := by
  have hb0 : (0 : ℝ) < 1 - b := by linarith
  have hy1 : (0 : ℝ) < 1 - y := by linarith
  have hpos : (0 : ℝ) < (1 - y)⁻¹ := by positivity
  have hlog : Real.log ((1 - y)⁻¹) ≤ y / (1 - b) := by
    have h1 := Real.log_le_sub_one_of_pos hpos
    have h2 : (1 - y)⁻¹ - 1 = y / (1 - y) := by
      field_simp
      ring
    have h3 : y / (1 - y) ≤ y / (1 - b) :=
      div_le_div_of_nonneg_left hy0 hb0 (by linarith)
    rw [h2] at h1
    linarith
  calc (1 - y)⁻¹ = Real.exp (Real.log ((1 - y)⁻¹)) := (Real.exp_log hpos).symm
    _ ≤ Real.exp (y / (1 - b)) := Real.exp_le_exp.mpr hlog

theorem prod_inv_one_sub_le_exp {b : ℝ} (hb : b < 1) : ∀ (l : List ℝ), (∀ y ∈ l, 0 ≤ y) →
    (∀ y ∈ l, y ≤ b) → (l.map (fun y => (1 - y)⁻¹)).prod ≤ Real.exp (l.sum / (1 - b))
  | [], _, _ => by simp
  | y :: l, h0, hb' => by
      have hy0 : 0 ≤ y := h0 y (by simp)
      have hyb : y ≤ b := hb' y (by simp)
      have hl0 : ∀ z ∈ l, 0 ≤ z := fun z hz => h0 z (by simp [hz])
      have hlb : ∀ z ∈ l, z ≤ b := fun z hz => hb' z (by simp [hz])
      have hpos : (0 : ℝ) ≤ (l.map (fun y => (1 - y)⁻¹)).prod := by
        refine List.prod_nonneg ?_
        intro z hz
        obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hz
        have := hl0 w hw
        have := hlb w hw
        have : (0 : ℝ) < 1 - w := by linarith
        positivity
      rw [List.map_cons, List.prod_cons, List.sum_cons,
        show (y + l.sum) / (1 - b) = y / (1 - b) + l.sum / (1 - b) from by ring, Real.exp_add]
      calc (1 - y)⁻¹ * (l.map (fun y => (1 - y)⁻¹)).prod
          ≤ Real.exp (y / (1 - b)) * (l.map (fun y => (1 - y)⁻¹)).prod :=
            mul_le_mul_of_nonneg_right (inv_one_sub_le_exp hb hy0 hyb) hpos
        _ ≤ Real.exp (y / (1 - b)) * Real.exp (l.sum / (1 - b)) :=
            mul_le_mul_of_nonneg_left (prod_inv_one_sub_le_exp hb l hl0 hlb) (Real.exp_nonneg _)

/-- The bound on `D(1)` free of the truncation index: `1+x ≤ e^x` and
`(1-y)^{-1} ≤ e^{y/(1-b)}`, with the parameter sums bounded by their tsums. -/
noncomputable def seTotalBound (gam : ℝ) (α β : ℕ → ℝ) (b : ℝ) : ℝ :=
  (∑' n, expSeq gam n) * Real.exp (∑' i, α i) * Real.exp ((∑' j, β j) / (1 - b))

theorem hasSum_seSeqTrunc (hgam : 0 ≤ gam) (hα : ∀ i, 0 ≤ α i) (hβ : ∀ j, 0 ≤ β j)
    {b : ℝ} (hb : b < 1) (hβb : ∀ j, β j ≤ b) (N : ℕ) :
    HasSum (seSeqTrunc gam α β N)
      ((∑' n, expSeq gam n) * ((paramList α N).map (fun x => 1 + x)).prod
        * ((paramList β N).map (fun y => (1 - y)⁻¹)).prod) := by
  refine hasSum_seSeq hgam (paramList_nonneg hα N) (paramList_nonneg hβ N) ?_
  intro y hy
  obtain ⟨j, -, rfl⟩ := mem_paramList hy
  exact lt_of_le_of_lt (hβb j) hb

theorem sum_seSeqTrunc_le (hgam : 0 ≤ gam) (hα : ∀ i, 0 ≤ α i) (hβ : ∀ j, 0 ≤ β j)
    (hsα : Summable α) (hsβ : Summable β) {b : ℝ} (hb : b < 1) (hβb : ∀ j, β j ≤ b)
    (N : ℕ) (s : Finset ℕ) :
    ∑ n ∈ s, seSeqTrunc gam α β N n ≤ seTotalBound gam α β b := by
  have hE : 0 ≤ ∑' n, expSeq gam n := le_trans zero_le_one (one_le_tsum_expSeq hgam)
  have h1 : ((paramList α N).map (fun x => 1 + x)).prod ≤ Real.exp (∑' i, α i) := by
    refine le_trans (prod_one_add_le_exp _ (paramList_nonneg hα N)) (Real.exp_le_exp.mpr ?_)
    rw [sum_paramList]
    exact hsα.sum_le_tsum _ (fun i _ => hα i)
  have h2 : ((paramList β N).map (fun y => (1 - y)⁻¹)).prod
      ≤ Real.exp ((∑' j, β j) / (1 - b)) := by
    refine le_trans (prod_inv_one_sub_le_exp hb _ (paramList_nonneg hβ N) ?_)
      (Real.exp_le_exp.mpr ?_)
    · intro y hy
      obtain ⟨j, -, rfl⟩ := mem_paramList hy
      exact hβb j
    · refine div_le_div_of_nonneg_right ?_ (by linarith)
      rw [sum_paramList]
      exact hsβ.sum_le_tsum _ (fun i _ => hβ i)
  have hprodpos : (0 : ℝ) ≤ ((paramList α N).map (fun x => 1 + x)).prod := by
    refine List.prod_nonneg ?_
    intro z hz
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hz
    linarith [paramList_nonneg hα N y hy]
  calc ∑ n ∈ s, seSeqTrunc gam α β N n
      ≤ (∑' n, expSeq gam n) * ((paramList α N).map (fun x => 1 + x)).prod
          * ((paramList β N).map (fun y => (1 - y)⁻¹)).prod :=
        sum_le_hasSum s (fun n _ => seSeqTrunc_nonneg hgam hα hβ N n)
          (hasSum_seSeqTrunc hgam hα hβ hb hβb N)
    _ ≤ seTotalBound gam α β b := by
        rw [seTotalBound]
        refine mul_le_mul (mul_le_mul_of_nonneg_left h1 hE) h2 ?_ (by positivity)
        · refine List.prod_nonneg ?_
          intro z hz
          obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hz
          have h0 := paramList_nonneg hβ N y hy
          obtain ⟨j, -, rfl⟩ := mem_paramList hy
          have : (0 : ℝ) < 1 - β j := by linarith [hβb j]
          positivity

/-- **`cor:count-law` at countably many parameters, the half that needs no infinite
convolution.**  The coefficient sequence of the limit symbol is summable, so `D(1)` is finite,
and its total is at least one. -/
theorem summable_seSeqInf (hgam : 0 ≤ gam) (hα : ∀ i, 0 ≤ α i) (hβ : ∀ j, 0 ≤ β j)
    (hsα : Summable α) (hsβ : Summable β) {b : ℝ} (hb : b < 1) (hβb : ∀ j, β j ≤ b) :
    Summable (seSeqInf gam α β) := by
  refine summable_of_sum_le (c := seTotalBound gam α β b) (fun n => ?_) (fun s => ?_)
  · exact le_ciSup_of_le (bddAbove_seSeqTrunc hgam hα hβ hsα hsβ n) 0
      (seSeqTrunc_nonneg hgam hα hβ 0 n)
  · have hlim : Tendsto (fun N => ∑ n ∈ s, seSeqTrunc gam α β N n) atTop
        (𝓝 (∑ n ∈ s, seSeqInf gam α β n)) :=
      tendsto_finsetSum s fun n _ => tendsto_seSeqTrunc hgam hα hβ hsα hsβ n
    refine le_of_tendsto hlim (Filter.Eventually.of_forall fun N => ?_)
    exact sum_seSeqTrunc_le hgam hα hβ hsα hsβ hb hβb N s

theorem one_le_tsum_seSeqInf (hgam : 0 ≤ gam) (hα : ∀ i, 0 ≤ α i) (hβ : ∀ j, 0 ≤ β j)
    (hsα : Summable α) (hsβ : Summable β) {b : ℝ} (hb : b < 1) (hβb : ∀ j, β j ≤ b) :
    1 ≤ ∑' n, seSeqInf gam α β n := by
  refine one_le_of_hasSum_zero_eq_one (seSeqInf_zero hgam hα hβ hsα hsβ) (fun n => ?_)
    (summable_seSeqInf hgam hα hβ hsα hsβ hb hβb).hasSum
  exact le_ciSup_of_le (bddAbove_seSeqTrunc hgam hα hβ hsα hsβ n) 0
    (seSeqTrunc_nonneg hgam hα hβ 0 n)

/-- **The normalized coefficients are a probability distribution on `ℕ₀`.**  This is what makes
the count law's law exist at countably many parameters; naming it as an independent sum needs an
infinite convolution of `PMF ℕ`, which is not attempted. -/
theorem hasSum_normalized_seSeqInf (hgam : 0 ≤ gam) (hα : ∀ i, 0 ≤ α i) (hβ : ∀ j, 0 ≤ β j)
    (hsα : Summable α) (hsβ : Summable β) {b : ℝ} (hb : b < 1) (hβb : ∀ j, β j ≤ b) :
    HasSum (fun n => seSeqInf gam α β n / (∑' m, seSeqInf gam α β m)) 1 := by
  have hL := one_le_tsum_seSeqInf hgam hα hβ hsα hsβ hb hβb
  have hLne : (∑' m, seSeqInf gam α β m) ≠ 0 := by positivity
  have h := (summable_seSeqInf hgam hα hβ hsα hsβ hb hβb).hasSum
  have h2 := h.div_const (∑' m, seSeqInf gam α β m)
  rwa [div_self hLne] at h2

end Infinite

/-! ## The paper's hypotheses in place of the uniform bound -/

section Normalized

variable {gam : ℝ} {α β : ℕ → ℝ}

/-- **`cor:count-law` at countably many parameters, from the paper's own hypotheses.**  The
uniform `b < 1` is not assumed: `CountLaw.exists_bound_lt_one` supplies it from `β_j < 1` and
summability, which is what the normalization `γ + Σα_i + Σβ_j = 1` gives once the degenerate
symbol `(1-z)^{-1}` is excluded. -/
theorem hasSum_normalized_seSeqInf_of_lt_one (hgam : 0 ≤ gam) (hα : ∀ i, 0 ≤ α i)
    (hβ0 : ∀ j, 0 ≤ β j) (hβ1 : ∀ j, β j < 1) (hsα : Summable α) (hsβ : Summable β) :
    Summable (seSeqInf gam α β) ∧ 1 ≤ ∑' n, seSeqInf gam α β n ∧
      HasSum (fun n => seSeqInf gam α β n / (∑' m, seSeqInf gam α β m)) 1 := by
  obtain ⟨b, hb, hβb⟩ := exists_bound_lt_one hβ0 hβ1 hsβ
  exact ⟨summable_seSeqInf hgam hα hβ0 hsα hsβ hb hβb,
    one_le_tsum_seSeqInf hgam hα hβ0 hsα hsβ hb hβb,
    hasSum_normalized_seSeqInf hgam hα hβ0 hsα hsβ hb hβb⟩

end Normalized

end EdreiRecon
