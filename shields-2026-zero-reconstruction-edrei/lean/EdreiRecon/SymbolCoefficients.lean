/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
-/
import EdreiRecon.InfiniteSymbol
import EdreiRecon.SymbolLogDerivative
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# The Taylor coefficients of the infinite-parameter symbol

`thm:spectral-image` (1)⇒(3) needs the two descriptions of a Schoenberg--Edrei symbol to agree.
The **analytic** one is `SymbolLogDerivative.seSymbol`, `e^{γu} ∏_i (1+α_i u) / ∏_j (1-β_j u)`,
built as an exponential of a convergent sum of logarithms.  The **combinatorial** one is
`InfiniteSymbol.seSeqInf`, whose `k`-th term is the limit of the coefficient sequences of the
truncated products; that is the sequence whose Toeplitz matrix `thm:Hausdorff-Toeplitz` works
with.  `isGenFun_seSeqInf` proves the analytic symbol is the generating function of the
combinatorial coefficients, absolutely convergent, on the disk

  `(1 + γ + Σ_i α_i + Σ_j β_j) ‖u‖ < 1/2`.

That is the coefficient identification `d_k = [u^k] D(u)`, in the form that carries its own
convergence.

## The two halves

The **finite** half has no limit in it.  `IsGenFun` bundles a nonnegative coefficient sequence
with the absolute convergence of its series and the value; `IsGenFun.mul` is then the Cauchy
product formula, so a convolution of sequences has the product of the generating functions, and
`isGenFun_convSeqList` folds that over a list.  `seSeqTrunc` *is* such a fold — over
`expSeq γ`, one `rootSeq α_i` per numerator factor, one `geomSeq β_j` per denominator factor —
and the three atoms are the exponential series, a two-term sum, and a geometric series.  That
gives `isGenFun_seSeqTrunc`, the finite product expansion.

The **limit** half is dominated convergence.  `InfiniteSymbol.seSeqTrunc_le_pow` bounds every
truncated coefficient by `seBound ^ k` with `seBound` reading the two total masses, so it does not
move with the truncation; against the geometric series in `seBound ‖u‖` Tannery's theorem
interchanges the limit with the sum.  The other side of the interchange is
`tendsto_seSymbolTrunc`: the partial products converge because `SymbolLogDerivative` already has
both infinite products as `HasProd`, and the denominator's limit is an exponential, hence nonzero,
so the inverse passes to the limit too.  No Cauchy integral and no local uniform convergence are
needed.

## The disk

`seBound ‖u‖ < 1/2` is conservative.  The coefficient series has radius `1 / sup_j β_j` -- the
nearest pole -- and `seBound` is at least `1 + Σ_j β_j`, so the disk here can be much smaller
than the true one.  It is chosen to match the `‖u‖ < 1/2` that `SymbolLogDerivative` needs for the
logarithms, and nothing downstream asks for a sharp radius: the identification of one coefficient
is an identity of real numbers once it holds anywhere.

Sorry-free.
-/

open Filter Topology Finset

namespace EdreiRecon

/-! ## Generating functions of nonnegative coefficient sequences -/

section GenFun

variable {u : ℂ} {a b : ℕ → ℝ} {A B : ℂ}

/-- `A` is the value at `u` of the generating function of the nonnegative sequence `a`, the
series converging absolutely.  Bundling absolute convergence with the sum is what makes the
convolution step below one application of the Cauchy product formula. -/
structure IsGenFun (a : ℕ → ℝ) (u : ℂ) (A : ℂ) : Prop where
  /-- The coefficients are nonnegative. -/
  nonneg : ∀ k, 0 ≤ a k
  /-- The series converges absolutely. -/
  summable : Summable fun k => a k * ‖u‖ ^ k
  /-- Its value is `A`. -/
  hasSum : HasSum (fun k => (a k : ℂ) * u ^ k) A

theorem IsGenFun.norm_summable (h : IsGenFun a u A) :
    Summable fun k => ‖(a k : ℂ) * u ^ k‖ := by
  refine h.summable.congr fun k => ?_
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (h.nonneg k)]

theorem IsGenFun.summable_norm_real (h : IsGenFun a u A) :
    Summable fun k => ‖a k * ‖u‖ ^ k‖ :=
  h.summable.congr fun k => by
    rw [Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg (h.nonneg k) (pow_nonneg (norm_nonneg u) k))]

theorem IsGenFun.tsum_eq (h : IsGenFun a u A) : (∑' k, (a k : ℂ) * u ^ k) = A :=
  h.hasSum.tsum_eq

/-- Splitting `u ^ n` across a convolution index. -/
private theorem pow_split {M : Type*} [Monoid M] (x : M) {m n : ℕ} (h : m ≤ n) :
    x ^ n = x ^ m * x ^ (n - m) := by
  rw [← pow_add]
  congr 1
  omega

/-- **The convolution step.**  The generating function of a Cauchy convolution is the product,
by the Cauchy product formula for absolutely convergent series. -/
theorem IsGenFun.mul (ha : IsGenFun a u A) (hb : IsGenFun b u B) :
    IsGenFun (convCoeff a b) u (A * B) where
  nonneg := fun k => convCoeff_nonneg ha.nonneg hb.nonneg k
  summable := by
    refine (summable_sum_mul_range_of_summable_norm' (f := fun k => b k * ‖u‖ ^ k)
      (g := fun k => a k * ‖u‖ ^ k) hb.summable_norm_real hb.summable
      ha.summable_norm_real ha.summable).congr fun n => ?_
    rw [convCoeff, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [pow_split ‖u‖ (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm))]
    ring
  hasSum := by
    have hkey := hasSum_sum_range_mul_of_summable_norm (f := fun k => (b k : ℂ) * u ^ k)
      (g := fun k => (a k : ℂ) * u ^ k) hb.norm_summable ha.norm_summable
    rw [ha.tsum_eq, hb.tsum_eq, mul_comm B A] at hkey
    have hfun : (fun n : ℕ => ∑ k ∈ Finset.range (n + 1),
          ((b k : ℂ) * u ^ k) * ((a (n - k) : ℂ) * u ^ (n - k)))
        = fun n : ℕ => ((convCoeff a b n : ℝ) : ℂ) * u ^ n := by
      funext n
      rw [convCoeff]
      push_cast
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun m hm => ?_
      rw [pow_split u (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm))]
      ring
    rwa [hfun] at hkey

/-- **The numerator atom.**  `1 + x z` has coefficient sequence `rootSeq x`. -/
theorem isGenFun_rootSeq {x : ℝ} (hx : 0 ≤ x) (u : ℂ) :
    IsGenFun (rootSeq x) u (1 + (x : ℂ) * u) where
  nonneg := fun k => by rcases k with _ | _ | k <;> simp [rootSeq, hx]
  summable := by
    refine summable_of_ne_finset_zero (s := {0, 1}) fun k hk => ?_
    have h0 : k ≠ 0 := fun h => hk (by simp [h])
    have h1 : k ≠ 1 := fun h => hk (by simp [h])
    simp [rootSeq, h0, h1]
  hasSum := by
    have hsupp : ∀ k ∉ ({0, 1} : Finset ℕ), ((rootSeq x k : ℝ) : ℂ) * u ^ k = 0 := by
      intro k hk
      have h0 : k ≠ 0 := fun h => hk (by simp [h])
      have h1 : k ≠ 1 := fun h => hk (by simp [h])
      simp [rootSeq, h0, h1]
    have h : HasSum (fun k => ((rootSeq x k : ℝ) : ℂ) * u ^ k)
        (∑ bb ∈ ({0, 1} : Finset ℕ), ((rootSeq x bb : ℝ) : ℂ) * u ^ bb) :=
      hasSum_sum_of_ne_finset_zero hsupp
    rwa [Finset.sum_pair (by norm_num : (0 : ℕ) ≠ 1),
      show ((rootSeq x 0 : ℝ) : ℂ) * u ^ 0 + ((rootSeq x 1 : ℝ) : ℂ) * u ^ 1
        = 1 + (x : ℂ) * u by simp [rootSeq]] at h

/-- The unit of the convolution, `δ₀`, has generating function `1`. -/
theorem isGenFun_rootSeq_zero (u : ℂ) : IsGenFun (rootSeq (0 : ℝ)) u 1 := by
  simpa using isGenFun_rootSeq (le_refl (0 : ℝ)) u

/-- **The exponential atom.**  `e^{γz}` has coefficient sequence `expSeq γ`. -/
theorem isGenFun_expSeq {gam : ℝ} (hgam : 0 ≤ gam) (u : ℂ) :
    IsGenFun (expSeq gam) u (Complex.exp ((gam : ℂ) * u)) where
  nonneg := fun k => by
    rw [expSeq]
    positivity
  summable := by
    refine (Real.summable_pow_div_factorial (gam * ‖u‖)).congr fun k => ?_
    rw [expSeq, mul_pow]
    ring
  hasSum := by
    have h := NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℂ) ((gam : ℂ) * u)
    rw [← Complex.exp_eq_exp_ℂ] at h
    have hfun : (fun k : ℕ => ((gam : ℂ) * u) ^ k / (k).factorial)
        = fun k : ℕ => ((expSeq gam k : ℝ) : ℂ) * u ^ k := by
      funext k
      rw [expSeq, mul_pow]
      push_cast
      ring
    rwa [hfun] at h

/-- **The denominator atom.**  `1 / (1 - y z)` has coefficient sequence `geomSeq y`. -/
theorem isGenFun_geomSeq {y : ℝ} (hy : 0 ≤ y) {u : ℂ} (hu : y * ‖u‖ < 1) :
    IsGenFun (geomSeq y) u (1 - (y : ℂ) * u)⁻¹ where
  nonneg := fun k => pow_nonneg hy k
  summable := by
    refine (summable_geometric_of_lt_one (by positivity) hu).congr fun k => ?_
    rw [geomSeq, mul_pow]
  hasSum := by
    have hnorm : ‖(y : ℂ) * u‖ < 1 := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hy]
      exact hu
    have hfun : (fun k : ℕ => ((y : ℂ) * u) ^ k)
        = fun k : ℕ => ((geomSeq y k : ℝ) : ℂ) * u ^ k := by
      funext k
      rw [geomSeq, mul_pow]
      push_cast
      ring
    rw [← hfun]
    exact hasSum_geometric_of_norm_lt_one hnorm

/-- Two lists built from the same source by mapping match up termwise. -/
private theorem forall₂_map_map {l : List ℝ} {f : ℝ → (ℕ → ℝ)} {g : ℝ → ℂ}
    (h : ∀ x ∈ l, IsGenFun (f x) u (g x)) :
    List.Forall₂ (fun c A => IsGenFun c u A) (l.map f) (l.map g) := by
  induction l with
  | nil => exact List.Forall₂.nil
  | cons x xs ih =>
      exact List.Forall₂.cons (h x (List.mem_cons_self ..))
        (ih fun y hy => h y (List.mem_cons_of_mem _ hy))

/-- **Folding the convolution over a list.**  The generating function of a convolution of
sequences is the product of theirs. -/
theorem isGenFun_convSeqList {L : List (ℕ → ℝ)} {V : List ℂ}
    (h : List.Forall₂ (fun f A => IsGenFun f u A) L V) :
    IsGenFun (convSeqList L) u V.prod := by
  induction h with
  | nil => simpa using isGenFun_rootSeq_zero u
  | cons hfA hrest ih => simpa using hfA.mul ih

end GenFun

/-! ## The truncated symbol -/

section Trunc

variable {gam : ℝ} {α β : ℕ → ℝ} {u : ℂ}

/-- Mapping over `paramList` and multiplying is the product over the first `N` indices. -/
theorem prod_map_paramList {M : Type*} [CommMonoid M] (g : ℝ → M) (α : ℕ → ℝ) (N : ℕ) :
    ((paramList α N).map g).prod = ∏ i ∈ Finset.range N, g (α i) := by
  induction N with
  | zero => simp [paramList]
  | succ N ih =>
      rw [paramList_succ, List.map_cons, List.prod_cons, ih, Finset.prod_range_succ, mul_comm]

/-- The Schoenberg--Edrei symbol truncated to the first `N` parameters of each family. -/
noncomputable def seSymbolTrunc (gam : ℝ) (α β : ℕ → ℝ) (N : ℕ) (u : ℂ) : ℂ :=
  Complex.exp ((gam : ℂ) * u) * (∏ i ∈ Finset.range N, (1 + (α i : ℂ) * u))
    * ∏ j ∈ Finset.range N, (1 - (β j : ℂ) * u)⁻¹

/-- **The truncated symbol is the generating function of the truncated coefficients.**  The
finite product expansion, with no limit involved: the coefficient sequence is a convolution over
a list of atoms, and each atom's generating function is one of `e^{γz}`, `1 + x z`,
`1 / (1 - y z)`. -/
theorem isGenFun_seSeqTrunc (hgam : 0 ≤ gam) (hα : ∀ i, 0 ≤ α i) (hβ : ∀ j, 0 ≤ β j)
    (hu : ∀ j, β j * ‖u‖ < 1) (N : ℕ) :
    IsGenFun (seSeqTrunc gam α β N) u (seSymbolTrunc gam α β N u) := by
  have hforall : List.Forall₂ (fun f A => IsGenFun f u A)
      (expSeq gam :: ((paramList α N).map rootSeq ++ (paramList β N).map geomSeq))
      (Complex.exp ((gam : ℂ) * u) :: ((paramList α N).map (fun x : ℝ => 1 + (x : ℂ) * u)
        ++ (paramList β N).map (fun y : ℝ => (1 - (y : ℂ) * u)⁻¹))) := by
    refine List.Forall₂.cons (isGenFun_expSeq hgam u) (List.rel_append ?_ ?_)
    · exact forall₂_map_map fun x hx => isGenFun_rootSeq (paramList_nonneg hα N x hx) u
    · refine forall₂_map_map fun y hy => isGenFun_geomSeq (paramList_nonneg hβ N y hy) ?_
      obtain ⟨j, -, rfl⟩ := mem_paramList hy
      exact hu j
  have h := isGenFun_convSeqList hforall
  rw [seSeqTrunc, seSeq]
  refine ⟨h.nonneg, h.summable, ?_⟩
  have hprod : (Complex.exp ((gam : ℂ) * u) :: ((paramList α N).map (fun x : ℝ => 1 + (x : ℂ) * u)
      ++ (paramList β N).map (fun y : ℝ => (1 - (y : ℂ) * u)⁻¹))).prod
      = seSymbolTrunc gam α β N u := by
    rw [List.prod_cons, List.prod_append, prod_map_paramList, prod_map_paramList,
      seSymbolTrunc, mul_assoc]
  rw [← hprod]
  exact h.hasSum

end Trunc

/-! ## The limit symbol -/

section Limit

variable {gam : ℝ} {α β : ℕ → ℝ} {u : ℂ}

theorem seSeqInf_nonneg (hgam : 0 ≤ gam) (hα : ∀ i, 0 ≤ α i) (hβ : ∀ j, 0 ≤ β j)
    (hsα : Summable α) (hsβ : Summable β) (k : ℕ) : 0 ≤ seSeqInf gam α β k :=
  (seSeqTrunc_nonneg hgam hα hβ 0 k).trans
    (le_ciSup (bddAbove_seSeqTrunc hgam hα hβ hsα hsβ k) 0)

theorem seSeqInf_le_pow (hgam : 0 ≤ gam) (hα : ∀ i, 0 ≤ α i) (hβ : ∀ j, 0 ≤ β j)
    (hsα : Summable α) (hsβ : Summable β) (k : ℕ) :
    seSeqInf gam α β k ≤ seBound gam α β ^ k :=
  ciSup_le fun N => seSeqTrunc_le_pow hgam hα hβ hsα hsβ N k

theorem one_le_seBound (hgam : 0 ≤ gam) (hα : ∀ i, 0 ≤ α i) (hβ : ∀ j, 0 ≤ β j)
    (_hsα : Summable α) (_hsβ : Summable β) : 1 ≤ seBound gam α β := by
  have h1 : 0 ≤ ∑' i, α i := tsum_nonneg hα
  have h2 : 0 ≤ ∑' j, β j := tsum_nonneg hβ
  rw [seBound]
  linarith

/-- **The truncations converge to the symbol.**  Both infinite products converge, so the partial
products do, and the denominator's limit is a nonzero exponential. -/
theorem tendsto_seSymbolTrunc (hα1 : ∀ i, α i ≤ 1) (hβ1 : ∀ j, β j ≤ 1)
    (hα : ∀ i, 0 ≤ α i) (hβ : ∀ j, 0 ≤ β j) (hsα : Summable α) (hsβ : Summable β)
    (hu : ‖u‖ < 1 / 2) :
    Tendsto (fun N => seSymbolTrunc gam α β N u) atTop (𝓝 (seSymbol gam α β u)) := by
  have habsα : ∀ i, |α i| ≤ 1 := fun i => by rw [abs_of_nonneg (hα i)]; exact hα1 i
  have habsβ : ∀ j, |β j| ≤ 1 := fun j => by rw [abs_of_nonneg (hβ j)]; exact hβ1 j
  have hsα' : Summable fun i => |α i| := hsα.congr fun i => (abs_of_nonneg (hα i)).symm
  have hsβ' : Summable fun j => |β j| := hsβ.congr fun j => (abs_of_nonneg (hβ j)).symm
  have hnum := (hasProd_seSymbolNumer habsα hsα' hu).tendsto_prod_nat
  have hden := (hasProd_seSymbolDenom habsβ hsβ' hu).tendsto_prod_nat
  have hdeninv : Tendsto (fun N => ∏ j ∈ Finset.range N, (1 - (β j : ℂ) * u)⁻¹) atTop
      (𝓝 (Complex.exp (logProdTerm (fun j => -(β j)) u))⁻¹) := by
    refine (hden.inv₀ (Complex.exp_ne_zero _)).congr fun N => ?_
    rw [Finset.prod_inv_distrib]
  have hval : Complex.exp ((gam : ℂ) * u) * Complex.exp (logProdTerm α u)
      * (Complex.exp (logProdTerm (fun j => -(β j)) u))⁻¹ = seSymbol gam α β u := by
    rw [seSymbol, logSeSymbol, Complex.exp_sub, Complex.exp_add, div_eq_mul_inv]
  simp only [seSymbolTrunc]
  rw [← hval]
  exact (tendsto_const_nhds.mul hnum).mul hdeninv

/-- **The coefficient side of `thm:spectral-image` (1)⇒(3), at infinitely many parameters.**  The
analytic symbol of `eq:SE-symbol` is the generating function of the combinatorial coefficients
`seSeqInf`, on the disk where the coefficient series converges.

The two halves are separate.  `isGenFun_seSeqTrunc` is the finite product expansion, with no
limit in it; the passage to the limit is dominated convergence against the geometric bound
`seBound ^ k`, which does not move with the truncation, together with convergence of the
truncated symbols themselves. -/
theorem isGenFun_seSeqInf (hgam : 0 ≤ gam) (hα : ∀ i, 0 ≤ α i) (hβ : ∀ j, 0 ≤ β j)
    (hα1 : ∀ i, α i ≤ 1) (hβ1 : ∀ j, β j ≤ 1) (hsα : Summable α) (hsβ : Summable β)
    (hu : seBound gam α β * ‖u‖ < 1 / 2) :
    IsGenFun (seSeqInf gam α β) u (seSymbol gam α β u) := by
  have hB1 : 1 ≤ seBound gam α β := one_le_seBound hgam hα hβ hsα hsβ
  have hBnn : (0 : ℝ) ≤ seBound gam α β := zero_le_one.trans hB1
  have hunorm : ‖u‖ < 1 / 2 :=
    lt_of_le_of_lt (le_mul_of_one_le_left (norm_nonneg u) hB1) hu
  have hbu : (0 : ℝ) ≤ seBound gam α β * ‖u‖ := mul_nonneg hBnn (norm_nonneg u)
  have hboundsum : Summable fun k : ℕ => (seBound gam α β * ‖u‖) ^ k :=
    summable_geometric_of_lt_one hbu (hu.trans (by norm_num))
  have hsum : Summable fun k => seSeqInf gam α β k * ‖u‖ ^ k := by
    refine hboundsum.of_nonneg_of_le
      (fun k => mul_nonneg (seSeqInf_nonneg hgam hα hβ hsα hsβ k)
        (pow_nonneg (norm_nonneg u) k)) fun k => ?_
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (seSeqInf_le_pow hgam hα hβ hsα hsβ k)
      (pow_nonneg (norm_nonneg u) k)
  have hbetau : ∀ j, β j * ‖u‖ < 1 := fun j => by
    have h1 : β j * ‖u‖ ≤ ‖u‖ := by
      calc β j * ‖u‖ ≤ 1 * ‖u‖ := mul_le_mul_of_nonneg_right (hβ1 j) (norm_nonneg u)
        _ = ‖u‖ := one_mul _
    linarith
  have htan : Tendsto (fun N => ∑' k, ((seSeqTrunc gam α β N k : ℝ) : ℂ) * u ^ k) atTop
      (𝓝 (∑' k, ((seSeqInf gam α β k : ℝ) : ℂ) * u ^ k)) := by
    refine tendsto_tsum_of_dominated_convergence hboundsum (fun k => ?_)
      (Eventually.of_forall fun N k => ?_)
    · exact ((Complex.continuous_ofReal.tendsto _).comp
        (tendsto_seSeqTrunc hgam hα hβ hsα hsβ k)).mul_const _
    · rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (seSeqTrunc_nonneg hgam hα hβ N k), mul_pow]
      exact mul_le_mul_of_nonneg_right (seSeqTrunc_le_pow hgam hα hβ hsα hsβ N k)
        (pow_nonneg (norm_nonneg u) k)
  have heq : (∑' k, ((seSeqInf gam α β k : ℝ) : ℂ) * u ^ k) = seSymbol gam α β u := by
    refine tendsto_nhds_unique ?_ (tendsto_seSymbolTrunc hα1 hβ1 hα hβ hsα hsβ hunorm)
    exact htan.congr fun N => (isGenFun_seSeqTrunc hgam hα hβ hbetau N).tsum_eq
  have hsumC : Summable fun k => ((seSeqInf gam α β k : ℝ) : ℂ) * u ^ k := by
    refine Summable.of_norm (hsum.congr fun k => ?_)
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (seSeqInf_nonneg hgam hα hβ hsα hsβ k)]
  refine ⟨seSeqInf_nonneg hgam hα hβ hsα hsβ, hsum, ?_⟩
  rw [← heq]
  exact hsumC.hasSum

end Limit

end EdreiRecon
