import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# The geometric `q`-Edrei model and its outward band nesting

Formalizes `shields-2026-edrei-spectral-classification.tex`, §11 «Cross-rank increments
and ordered subclasses» (`sec:increments`, `subsec:operators-q`, `thm:q-rank-order`).

The symbol is `D_q(z) = (-z;q)_∞/(z;q)_∞ = ∏_{m≥0}(1+q^m z)/(1-q^m z)` for `0 < q < 1`,
and `thm:q-rank-order` asserts that its limiting bands at odd ranks nest strictly
outward, `I_1 ⊊ I_3 ⊊ I_5 ⊊ ⋯`.  Setting `q = e^{-a}`, `s = √q e^u`, `A_m = (m+1/2)a`
and `ℓ(x) = log tanh(x/2)`, the proof runs through

  `L_k(u) = ∑_{m<k} ℓ(A_m+u) + ∑_{m≥0} ℓ(A_m-u)`,
  `M_{q,k} = max exp L_k`,  `p_{q,k} = (1+M_{q,k})⁻¹`,  `I_k = [1-p_{q,k}, p_{q,k}]`.

What is proved here:

* the three analytic properties of `ℓ` on `(0,∞)` — `ell_neg`, `ell_strictMonoOn`
  (through `hasDerivAt_ell`, `deriv ℓ = 1/sinh`), and `ell_strictConcaveOn`
  (through `hasDerivAt_inv_sinh`, `ℓ'' = -cosh/sinh²`);
* the rank recursion `bigL_add_two` and, on the parameter range, the strict pointwise
  decrease `bigL_add_two_lt`, the maximum comparison `bigL_max_lt`, and the strict band
  nesting `q_band_ssubset` — the content of `eq:q-band-order`;
* `bigL_neg`, hence `M_{q,k} < 1` and `p_{q,k} > 1/2`, which is what makes the bands
  nonempty intervals straddling `1/2` and the inclusion a genuine one;
* convergence of the reflected tail (`summable_tail`, from the bound `abs_ell_le`) and
  strict concavity of `L_k` on the parameter range (`bigL_strictConcaveOn`), with
  uniqueness of the maximizer (`bigL_isMaxOn_unique`);
* the closed form `ell_nodeA` of `ℓ(A_m)` and `exp_neg_nodeA`;
* self-duality of the truncated symbol, `qDTrunc_selfDual` — the reason `I_k` is
  symmetric about `1/2`, used in `prop:rank-increment`;
* the `q = 1/2` Euler coefficients `d_1, …, d_5 = 4, 8, 80/7, 96/7, 3264/217`.

The parameter range `q < s < 1` of the proof is `u ∈ (-a/2, a/2)`, since `s = √q e^u`
and `q = e^{-a}`; that is `uDomain`, and it is exactly the range on which every node
`A_m ± u` is positive, so it appears as an explicit hypothesis wherever a term of `L_k`
has to be negative.

What is NOT proved here, stated precisely:

* the geometric rate `eq:q-rate`,
  `p_q - p_{q,k} = 2M_q q^{k+1/2}/((1-q)(1+M_q)^2) + O(q^{2k+1})`.  It needs the tail
  estimate `eq:q-tail-closed` together with an expansion of the critical point
  `u_k = -2q^{k+1/2}/((1-q)A_q) + O(q^{2k+1})`, i.e. asymptotic expansion of an implicitly
  defined root with a `q`-geometric error term.  Mathlib carries `Asymptotics.IsBigO`
  but no machinery for expanding an implicit root of a transcendental equation to a
  named order, so this is left to `scripts/verify_qmodel.py`, which fits the constant
  and the `O(q^{2k+1})` correction numerically;
* that `M_{q,k}` is attained, i.e. that the maximum defining it exists.  The results
  here take an `IsGreatest` (or `IsMaxOn`) hypothesis rather than asserting it;
  `q_band_ssubset_nonvacuous` exhibits a set on which the hypothesis holds, so the
  nesting statement is not vacuous;
* that `eulerCoeff` are the Taylor coefficients of `D_q`, which is Euler's `q`-binomial
  identity, absent from Mathlib in this form.

Sorry-free.
-/

namespace EdreiClass.QModel

open Real Set

/-! ### The function `ℓ(x) = log tanh(x/2)` -/

/-- `ℓ(x) = log tanh(x/2)`, the summand of the log-transform `L_k` in the proof of
`thm:q-rank-order`. -/
noncomputable def ell (x : ℝ) : ℝ := Real.log (Real.tanh (x / 2))

theorem tanh_pos {x : ℝ} (hx : 0 < x) : 0 < Real.tanh x := by
  rw [Real.tanh_eq_sinh_div_cosh]
  exact div_pos (Real.sinh_pos_iff.mpr hx) (Real.cosh_pos x)

/-- `ℓ < 0` on `(0,∞)`: `tanh(x/2)` lies strictly between `0` and `1` there.  This is the
sign that drives the whole nesting argument. -/
theorem ell_neg {x : ℝ} (hx : 0 < x) : ell x < 0 :=
  Real.log_neg (tanh_pos (by linarith)) (Real.tanh_lt_one _)

/-- The derivative of `y ↦ tanh(y/2)`. -/
theorem hasDerivAt_tanh_half (x : ℝ) :
    HasDerivAt (fun y => Real.tanh (y / 2)) (1 / (2 * Real.cosh (x / 2) ^ 2)) x := by
  have hh : HasDerivAt (fun y : ℝ => y / 2) (1 / 2 : ℝ) x := by
    simpa using (hasDerivAt_id x).div_const 2
  have hs : HasDerivAt (fun y : ℝ => Real.sinh (y / 2))
      (Real.cosh (x / 2) * (1 / 2)) x := (Real.hasDerivAt_sinh _).comp x hh
  have hc : HasDerivAt (fun y : ℝ => Real.cosh (y / 2))
      (Real.sinh (x / 2) * (1 / 2)) x := (Real.hasDerivAt_cosh _).comp x hh
  have hcne : Real.cosh (x / 2) ≠ 0 := (Real.cosh_pos _).ne'
  have key : HasDerivAt (fun y => Real.tanh (y / 2))
      ((Real.cosh (x / 2) * (1 / 2) * Real.cosh (x / 2)
          - Real.sinh (x / 2) * (Real.sinh (x / 2) * (1 / 2))) / Real.cosh (x / 2) ^ 2) x := by
    simpa only [Pi.div_def, ← Real.tanh_eq_sinh_div_cosh] using hs.div hc hcne
  convert key using 1
  have hpyth : Real.cosh (x / 2) ^ 2 - Real.sinh (x / 2) ^ 2 = 1 :=
    Real.cosh_sq_sub_sinh_sq _
  field_simp
  linarith [hpyth]

/-- `ℓ'(x) = 1/sinh x` on `(0,∞)`.  The identity the proof of `thm:q-rank-order` uses to
write the critical equation `L_k'(u) = 0`. -/
theorem hasDerivAt_ell {x : ℝ} (hx : 0 < x) : HasDerivAt ell (1 / Real.sinh x) x := by
  have hne : Real.tanh (x / 2) ≠ 0 := (tanh_pos (by linarith)).ne'
  have key : HasDerivAt ell (1 / (2 * Real.cosh (x / 2) ^ 2) / Real.tanh (x / 2)) x :=
    (hasDerivAt_tanh_half x).log hne
  convert key using 1
  have hs : Real.sinh (x / 2) ≠ 0 := (Real.sinh_pos_iff.mpr (by linarith)).ne'
  have hc : Real.cosh (x / 2) ≠ 0 := (Real.cosh_pos _).ne'
  have hdbl : Real.sinh x = 2 * Real.sinh (x / 2) * Real.cosh (x / 2) := by
    have := Real.sinh_two_mul (x / 2)
    rwa [show (2 : ℝ) * (x / 2) = x by ring] at this
  rw [Real.tanh_eq_sinh_div_cosh, hdbl]
  field_simp

/-- `ℓ` is strictly increasing on `(0,∞)`, since `ℓ' = 1/sinh > 0` there. -/
theorem ell_strictMonoOn : StrictMonoOn ell (Ioi 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioi 0)
    (fun x hx => (hasDerivAt_ell hx).continuousAt.continuousWithinAt) fun x hx => ?_
  rw [interior_Ioi] at hx
  rw [(hasDerivAt_ell hx).deriv]
  exact one_div_pos.mpr (Real.sinh_pos_iff.mpr hx)

/-- The derivative of `ℓ'`: `(1/sinh)' = -cosh/sinh²`. -/
theorem hasDerivAt_inv_sinh {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (fun y => (Real.sinh y)⁻¹) (-Real.cosh x / Real.sinh x ^ 2) x := by
  simpa only [Pi.inv_def] using (Real.hasDerivAt_sinh x).inv (Real.sinh_ne_zero.mpr hx)

/-- `ℓ'' = -cosh/sinh² < 0` on `(0,∞)`, so `ℓ` is strictly concave there.  With `ℓ' > 0`
this is the entire analytic input to `thm:q-rank-order`. -/
theorem ell_strictConcaveOn : StrictConcaveOn ℝ (Ioi 0) ell := by
  refine strictConcaveOn_of_deriv2_neg (convex_Ioi 0)
    (fun x hx => (hasDerivAt_ell hx).continuousAt.continuousWithinAt) fun x hx => ?_
  rw [interior_Ioi] at hx
  have hx' : (0 : ℝ) < x := hx
  have heq : deriv ell =ᶠ[nhds x] fun y => (Real.sinh y)⁻¹ := by
    filter_upwards [Ioi_mem_nhds hx'] with y hy
    rw [(hasDerivAt_ell hy).deriv, one_div]
  have h2 : deriv^[2] ell x = -Real.cosh x / Real.sinh x ^ 2 := by
    simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq]
    rw [heq.deriv_eq, (hasDerivAt_inv_sinh hx'.ne').deriv]
  rw [h2]
  exact div_neg_of_neg_of_pos (by linarith [Real.cosh_pos x])
    (pow_pos (Real.sinh_pos_iff.mpr hx') 2)

/-- `tanh(x/2) = (1 - e^{-x})/(1 + e^{-x})`. -/
theorem tanh_half_eq (x : ℝ) :
    Real.tanh (x / 2) = (1 - Real.exp (-x)) / (1 + Real.exp (-x)) := by
  have hE : (0 : ℝ) < Real.exp (x / 2) := Real.exp_pos _
  have hF : (0 : ℝ) < Real.exp (-(x / 2)) := Real.exp_pos _
  have hEF : Real.exp (x / 2) * Real.exp (-(x / 2)) = 1 := by
    rw [← Real.exp_add]; simp
  have hF2 : Real.exp (-x) = Real.exp (-(x / 2)) * Real.exp (-(x / 2)) := by
    rw [← Real.exp_add]; ring_nf
  rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq, hF2]
  have hden : Real.exp (x / 2) + Real.exp (-(x / 2)) ≠ 0 := by positivity
  have hden2 : (1 : ℝ) + Real.exp (-(x / 2)) * Real.exp (-(x / 2)) ≠ 0 := by positivity
  field_simp
  nlinarith [hEF, hE, hF]

/-- `ℓ` written without `tanh`. -/
theorem ell_eq_log (x : ℝ) :
    ell x = Real.log ((1 - Real.exp (-x)) / (1 + Real.exp (-x))) := by
  rw [ell, tanh_half_eq]

/-- `|ℓ(x)| ≤ 3e^{-x}` once `e^{-x} ≤ 1/2`.  With `ℓ(x) = log((1-t)/(1+t))`, `t = e^{-x}`,
this is `log(1+t) ≤ t` and `-log(1-t) ≤ log(1+2t) ≤ 2t`.  It is the bound that makes the
reflected tail of `L_k` a geometric series. -/
theorem abs_ell_le {x : ℝ} (hx : Real.exp (-x) ≤ 1 / 2) :
    |ell x| ≤ 3 * Real.exp (-x) := by
  set t := Real.exp (-x) with ht
  have ht0 : 0 < t := Real.exp_pos _
  have h1t : 0 < 1 - t := by linarith
  have hlog1 : Real.log (1 + t) ≤ t := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 + t by linarith)
    linarith
  have hlog2 : -Real.log (1 - t) ≤ 2 * t := by
    have hprod : (1 : ℝ) ≤ (1 - t) * (1 + 2 * t) := by nlinarith
    have hmono : Real.log 1 ≤ Real.log ((1 - t) * (1 + 2 * t)) :=
      Real.log_le_log (by norm_num) hprod
    rw [Real.log_one, Real.log_mul h1t.ne' (by linarith)] at hmono
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 + 2 * t by linarith)
    linarith
  have hell : ell x = Real.log (1 - t) - Real.log (1 + t) := by
    rw [ell_eq_log, ← ht, Real.log_div h1t.ne' (by positivity)]
  have hn1 : Real.log (1 - t) ≤ 0 := Real.log_nonpos (by linarith) (by linarith)
  have hn2 : 0 ≤ Real.log (1 + t) := Real.log_nonneg (by linarith)
  rw [hell, abs_of_nonpos (by linarith)]
  linarith

/-! ### The nodes, the parameter range, and `L_k` -/

/-- The nodes `A_m = (m + 1/2)a` of the proof of `thm:q-rank-order`. -/
noncomputable def nodeA (a : ℝ) (m : ℕ) : ℝ := ((m : ℝ) + 1 / 2) * a

/-- The parameter range `q < s < 1` in the variable `u`, where `s = √q e^u` and
`q = e^{-a}`: the endpoints `s = q` and `s = 1` are `u = -a/2` and `u = a/2`. -/
def uDomain (a : ℝ) : Set ℝ := Ioo (-(a / 2)) (a / 2)

theorem convex_uDomain (a : ℝ) : Convex ℝ (uDomain a) := convex_Ioo _ _

theorem half_le_nodeA {a : ℝ} (ha : 0 < a) (m : ℕ) : a / 2 ≤ nodeA a m := by
  have hm : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  have : a / 2 = (0 + 1 / 2) * a := by ring
  rw [this, nodeA]
  exact mul_le_mul_of_nonneg_right (by linarith) ha.le

/-- On the parameter range, every node of the forward block is positive. -/
theorem nodeA_add_pos {a u : ℝ} (ha : 0 < a) (hu : u ∈ uDomain a) (m : ℕ) :
    0 < nodeA a m + u := by
  have h1 := half_le_nodeA ha m
  have h2 := hu.1
  linarith

/-- On the parameter range, every node of the reflected tail is positive. -/
theorem nodeA_sub_pos {a u : ℝ} (ha : 0 < a) (hu : u ∈ uDomain a) (m : ℕ) :
    0 < nodeA a m - u := by
  have h1 := half_le_nodeA ha m
  have h2 := hu.2
  linarith

/-- `L_k(u) = ∑_{m<k} ℓ(A_m+u) + ∑_{m≥0} ℓ(A_m-u)`: a finite forward block of `k` nodes
plus a reflected tail that does not depend on `k`. -/
noncomputable def bigL (a : ℝ) (k : ℕ) (u : ℝ) : ℝ :=
  (∑ m ∈ Finset.range k, ell (nodeA a m + u)) + ∑' m : ℕ, ell (nodeA a m - u)

/-- The rank recursion of `thm:q-rank-order`:
`L_{k+2}(u) = L_k(u) + ℓ(A_k+u) + ℓ(A_{k+1}+u)`.  The reflected tail cancels, so this
holds for every `a`, `k` and `u`. -/
theorem bigL_add_two (a : ℝ) (k : ℕ) (u : ℝ) :
    bigL a (k + 2) u = bigL a k u + ell (nodeA a k + u) + ell (nodeA a (k + 1) + u) := by
  simp only [bigL, Finset.sum_range_succ]
  ring

/-- The reflected tail is nonpositive on the parameter range.  No summability is needed:
a non-summable `tsum` is `0`, which is also `≤ 0`. -/
theorem tail_nonpos {a u : ℝ} (ha : 0 < a) (hu : u ∈ uDomain a) :
    ∑' m : ℕ, ell (nodeA a m - u) ≤ 0 :=
  tsum_nonpos fun m => (ell_neg (nodeA_sub_pos ha hu m)).le

/-- `L_k < 0` on the parameter range for `k ≥ 1`: every term of the forward block is
negative and the tail is nonpositive.  This is what gives `M_{q,k} = exp(max L_k) < 1`. -/
theorem bigL_neg {a u : ℝ} (ha : 0 < a) (hu : u ∈ uDomain a) {k : ℕ} (hk : 0 < k) :
    bigL a k u < 0 := by
  have hblock : (∑ m ∈ Finset.range k, ell (nodeA a m + u)) < 0 := by
    have hne : (Finset.range k).Nonempty := Finset.nonempty_range_iff.mpr hk.ne'
    have := Finset.sum_lt_sum_of_nonempty (g := fun _ : ℕ => (0 : ℝ)) hne
      fun m _ => ell_neg (nodeA_add_pos ha hu m)
    simpa using this
  have := tail_nonpos ha hu
  simp only [bigL]
  linarith

/-- The pointwise decrease behind `eq:q-band-order`: on the parameter range the rank
recursion adds two strictly negative terms, so `L_{k+2} < L_k`. -/
theorem bigL_add_two_lt {a u : ℝ} (ha : 0 < a) (hu : u ∈ uDomain a) (k : ℕ) :
    bigL a (k + 2) u < bigL a k u := by
  rw [bigL_add_two]
  have h1 := ell_neg (nodeA_add_pos ha hu k)
  have h2 := ell_neg (nodeA_add_pos ha hu (k + 1))
  linarith

/-- `M_{q,k+2} < M_{q,k}` at the level of the logarithms: a greatest value of `L_{k+2}`
on a subset of the parameter range is strictly below a greatest value of `L_k`.  Only
`IsGreatest` is assumed — that the maximum is attained is not proved here. -/
theorem bigL_max_lt {a : ℝ} (ha : 0 < a) {S : Set ℝ} (hS : S ⊆ uDomain a) (k : ℕ)
    {v w : ℝ} (hv : IsGreatest (bigL a (k + 2) '' S) v)
    (hw : IsGreatest (bigL a k '' S) w) : v < w := by
  obtain ⟨u, huS, rfl⟩ := hv.1
  exact lt_of_lt_of_le (bigL_add_two_lt ha (hS huS) k) (hw.2 ⟨u, huS, rfl⟩)

/-! ### From the maximum to the band -/

/-- `p = (1+M)⁻¹`, the upper band endpoint attached to `M = M_{q,k}`. -/
noncomputable def bandUpper (M : ℝ) : ℝ := (1 + M)⁻¹

/-- `I = [1-p, p]`, the band of `thm:q-rank-order`; self-duality of `D_q` is what makes
it symmetric about `1/2`. -/
def band (p : ℝ) : Set ℝ := Icc (1 - p) p

/-- `M ↦ (1+M)⁻¹` is strictly decreasing on `M > -1`, so `M_{q,k+2} < M_{q,k}` gives
`p_{q,k+2} > p_{q,k}`. -/
theorem bandUpper_lt_bandUpper {M M' : ℝ} (hM : -1 < M) (h : M < M') :
    bandUpper M' < bandUpper M :=
  (inv_lt_inv₀ (by linarith) (by linarith)).mpr (by linarith)

/-- `M < 1` forces `p = (1+M)⁻¹ > 1/2`, so `[1-p, p]` is a nonempty interval containing
`1/2` rather than the empty set. -/
theorem half_lt_bandUpper {M : ℝ} (hM : -1 < M) (h : M < 1) : 1 / 2 < bandUpper M := by
  have hpos : (0 : ℝ) < 1 + M := by linarith
  have hy : (0 : ℝ) < (1 + M)⁻¹ := inv_pos.mpr hpos
  have hid : (1 + M)⁻¹ * (1 + M) = 1 := inv_mul_cancel₀ hpos.ne'
  simp only [bandUpper]
  nlinarith [hy, hid]

/-- Strict outward nesting of the bands: `p < p'` and `1/2 < p'` give `[1-p,p] ⊊
[1-p',p']`, strict at both endpoints. -/
theorem band_ssubset {p p' : ℝ} (hp' : 1 / 2 < p') (h : p < p') : band p ⊂ band p' :=
  Icc_ssubset_Icc_left (by linarith) (by linarith) h.le

/-- `eq:q-band-order` for one step of the rank recursion.  With `M_{q,k} = exp(max L_k)`
and `p_{q,k} = (1+M_{q,k})⁻¹`, the band at rank `k` sits strictly inside the band at rank
`k+2`, strictly at both endpoints.  The maxima are hypotheses (`IsGreatest`), the domain
hypothesis is the parameter range `q < s < 1`, and `k ≥ 1` is what makes `L_k < 0`. -/
theorem q_band_ssubset {a : ℝ} (ha : 0 < a) {S : Set ℝ} (hS : S ⊆ uDomain a)
    {k : ℕ} (hk : 0 < k) {v w : ℝ} (hv : IsGreatest (bigL a (k + 2) '' S) v)
    (hw : IsGreatest (bigL a k '' S) w) :
    band (bandUpper (Real.exp w)) ⊂ band (bandUpper (Real.exp v)) := by
  have hvw : v < w := bigL_max_lt ha hS k hv hw
  obtain ⟨u, huS, hu⟩ := hv.1
  have hvneg : v < 0 := hu ▸ bigL_neg ha (hS huS) (by omega)
  have hev : (0 : ℝ) < Real.exp v := Real.exp_pos v
  have hew : (0 : ℝ) < Real.exp w := Real.exp_pos w
  have hv1 : Real.exp v < 1 := by simpa using Real.exp_lt_one_iff.mpr hvneg
  exact band_ssubset (half_lt_bandUpper (by linarith) hv1)
    (bandUpper_lt_bandUpper (by linarith) (Real.exp_lt_exp.mpr hvw))

/-- The hypotheses of `q_band_ssubset` are simultaneously satisfiable, so its conclusion is
not vacuous: on the singleton `{0}`, which lies in the parameter range whenever `a > 0`,
both maxima exist. -/
theorem q_band_ssubset_nonvacuous {a : ℝ} (ha : 0 < a) {k : ℕ} (hk : 0 < k) :
    band (bandUpper (Real.exp (bigL a k 0)))
      ⊂ band (bandUpper (Real.exp (bigL a (k + 2) 0))) := by
  have hmem : (0 : ℝ) ∈ uDomain a := ⟨by linarith, by linarith⟩
  refine q_band_ssubset ha (S := {0}) (Set.singleton_subset_iff.mpr hmem) hk ?_ ?_ <;>
    · rw [Set.image_singleton]
      exact isGreatest_singleton

/-! ### Strict concavity of `L_k` and uniqueness of the maximizer -/

/-- Strict concavity is preserved by precomposition with a translation. -/
theorem strictConcaveOn_comp_const_add {D : Set ℝ} {f : ℝ → ℝ}
    (hf : StrictConcaveOn ℝ D f) (c : ℝ) {D' : Set ℝ} (hD' : Convex ℝ D')
    (hmap : ∀ u ∈ D', c + u ∈ D) : StrictConcaveOn ℝ D' (fun u => f (c + u)) := by
  refine ⟨hD', fun x hx y hy hxy p q hp hq hpq => ?_⟩
  have key := hf.2 (hmap x hx) (hmap y hy) (by simpa using hxy) hp hq hpq
  have hc : p • (c + x) + q • (c + y) = c + (p • x + q • y) := by
    simp only [smul_eq_mul]; linear_combination c * hpq
  rwa [hc] at key

/-- Each summand `u ↦ ℓ(A_m + u)` of the forward block is strictly concave on the
parameter range. -/
theorem strictConcaveOn_ell_nodeA {a : ℝ} (ha : 0 < a) (m : ℕ) :
    StrictConcaveOn ℝ (uDomain a) (fun u => ell (nodeA a m + u)) :=
  strictConcaveOn_comp_const_add ell_strictConcaveOn (nodeA a m) (convex_uDomain a)
    fun _u hu => mem_Ioi.mpr (nodeA_add_pos ha hu m)

/-- The forward block of `L_k` is strictly concave on the parameter range for `k ≥ 1`.
Unconditional: no summability enters. -/
theorem strictConcaveOn_block {a : ℝ} (ha : 0 < a) :
    ∀ {k : ℕ}, 0 < k →
      StrictConcaveOn ℝ (uDomain a) (fun u => ∑ m ∈ Finset.range k, ell (nodeA a m + u)) := by
  intro k
  induction k with
  | zero => exact fun h => absurd h (lt_irrefl 0)
  | succ n ih =>
    intro _
    rcases Nat.eq_zero_or_pos n with hn | hn
    · subst hn
      simpa using strictConcaveOn_ell_nodeA ha 0
    · simp only [Finset.sum_range_succ]
      exact (ih hn).add (strictConcaveOn_ell_nodeA ha n)

/-- Each summand `u ↦ ℓ(A_m - u)` of the reflected tail is concave on the parameter
range. -/
theorem concaveOn_ell_nodeA_sub {a : ℝ} (ha : 0 < a) (m : ℕ) :
    ConcaveOn ℝ (uDomain a) (fun u => ell (nodeA a m - u)) := by
  refine ⟨convex_uDomain a, fun x hx y hy p q hp hq hpq => ?_⟩
  have key := ell_strictConcaveOn.concaveOn.2 (mem_Ioi.mpr (nodeA_sub_pos ha hx m))
    (mem_Ioi.mpr (nodeA_sub_pos ha hy m)) hp hq hpq
  have hc : p • (nodeA a m - x) + q • (nodeA a m - y) = nodeA a m - (p • x + q • y) := by
    simp only [smul_eq_mul]; linear_combination nodeA a m * hpq
  rwa [hc] at key

/-- A pointwise-summable family of concave functions has concave sum. -/
theorem concaveOn_tsum {D : Set ℝ} (hD : Convex ℝ D) {f : ℕ → ℝ → ℝ}
    (hf : ∀ m, ConcaveOn ℝ D (f m)) (hs : ∀ u ∈ D, Summable fun m => f m u) :
    ConcaveOn ℝ D fun u => ∑' m : ℕ, f m u := by
  refine ⟨hD, fun x hx y hy p q hp hq hpq => ?_⟩
  have hz : p • x + q • y ∈ D := hD hx hy hp hq hpq
  have hsx := (hs x hx).mul_left p
  have hsy := (hs y hy).mul_left q
  have hstep : ∑' m : ℕ, (p * f m x + q * f m y) ≤ ∑' m : ℕ, f m (p • x + q • y) :=
    (hsx.add hsy).tsum_le_tsum (fun m => (hf m).2 hx hy hp hq hpq) (hs _ hz)
  calc p • (∑' m : ℕ, f m x) + q • (∑' m : ℕ, f m y)
      = ∑' m : ℕ, (p * f m x + q * f m y) := by
        rw [Summable.tsum_add hsx hsy, tsum_mul_left, tsum_mul_left]; simp [smul_eq_mul]
    _ ≤ _ := hstep

/-- `e^{-(A_n - u)} = e^{u - a/2} q^n` for `q = e^{-a}`: the reflected tail decays
geometrically in the node index. -/
theorem exp_neg_nodeA_sub (a u : ℝ) (n : ℕ) :
    Real.exp (-(nodeA a n - u)) = Real.exp (u - a / 2) * Real.exp (-a) ^ n := by
  rw [← Real.exp_nat_mul, ← Real.exp_add]
  congr 1
  simp only [nodeA]
  ring

/-- The reflected tail converges.  The terms are eventually dominated by
`3 e^{u - a/2} q^n`, a geometric series, by `abs_ell_le`.  No constraint on `u` beyond
`a > 0` is needed: summability is insensitive to the finitely many indices with
`A_m ≤ u`, where the summand carries no meaning. -/
theorem summable_tail {a : ℝ} (ha : 0 < a) (u : ℝ) :
    Summable fun m : ℕ => ell (nodeA a m - u) := by
  have hr0 : (0 : ℝ) ≤ Real.exp (-a) := (Real.exp_pos _).le
  have hr1 : Real.exp (-a) < 1 := by
    rw [Real.exp_lt_one_iff]; linarith
  have hgs : Summable fun m : ℕ => 3 * (Real.exp (u - a / 2) * Real.exp (-a) ^ m) :=
    (((summable_geometric_of_lt_one hr0 hr1).mul_left _).mul_left 3)
  refine Summable.of_norm_bounded_eventually_nat hgs ?_
  have htend : Filter.Tendsto (fun m : ℕ => Real.exp (u - a / 2) * Real.exp (-a) ^ m)
      Filter.atTop (nhds 0) := by
    simpa using
      (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).const_mul (Real.exp (u - a / 2))
  filter_upwards [htend.eventually_lt_const (show (0 : ℝ) < 1 / 2 by norm_num)] with m hm
  have hexp := exp_neg_nodeA_sub a u m
  have hb := abs_ell_le (x := nodeA a m - u) (by rw [hexp]; linarith)
  rw [hexp] at hb
  rw [Real.norm_eq_abs]
  linarith

/-- The reflected tail of `L_k` is concave on the parameter range. -/
theorem concaveOn_tail {a : ℝ} (ha : 0 < a) :
    ConcaveOn ℝ (uDomain a) fun u => ∑' m : ℕ, ell (nodeA a m - u) :=
  concaveOn_tsum (convex_uDomain a) (concaveOn_ell_nodeA_sub ha)
    fun u _ => summable_tail ha u

/-- `L_k` is strictly concave on the parameter range for `k ≥ 1`: the forward block is
strictly concave and the reflected tail is concave. -/
theorem bigL_strictConcaveOn {a : ℝ} (ha : 0 < a) {k : ℕ} (hk : 0 < k) :
    StrictConcaveOn ℝ (uDomain a) (bigL a k) :=
  (strictConcaveOn_block ha hk).add_concaveOn (concaveOn_tail ha)

/-- A strictly concave function has at most one maximizer: the `u_k` of the proof of
`thm:q-rank-order` is unique. -/
theorem bigL_isMaxOn_unique {a : ℝ} (ha : 0 < a) {k : ℕ} (hk : 0 < k)
    {x y : ℝ} (hx : x ∈ uDomain a) (hy : y ∈ uDomain a)
    (hxm : IsMaxOn (bigL a k) (uDomain a) x) (hym : IsMaxOn (bigL a k) (uDomain a) y) :
    x = y :=
  (bigL_strictConcaveOn ha hk).eq_of_isMaxOn hxm hym hx hy

/-! ### The closed form of `ℓ` at a node -/

/-- `e^{-A_m} = q^{m+1/2}` for `q = e^{-a}`. -/
theorem exp_neg_nodeA (a : ℝ) (m : ℕ) :
    Real.exp (-(nodeA a m)) = Real.exp (-a) ^ ((m : ℝ) + 1 / 2) := by
  rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp, nodeA]
  congr 1
  ring

/-- `ℓ(A_m) = log((1 - q^{m+1/2})/(1 + q^{m+1/2}))` for `q = e^{-a}`, the identity used to
evaluate the omitted tail `eq:q-tail-closed`. -/
theorem ell_nodeA (a : ℝ) (m : ℕ) :
    ell (nodeA a m)
      = Real.log ((1 - Real.exp (-a) ^ ((m : ℝ) + 1 / 2))
                    / (1 + Real.exp (-a) ^ ((m : ℝ) + 1 / 2))) := by
  rw [ell_eq_log, exp_neg_nodeA]

/-! ### Self-duality of the symbol -/

/-- The `N`-factor truncation `∏_{m<N}(1+q^m z)/(1-q^m z)` of `D_q`. -/
noncomputable def qDTrunc (q : ℝ) (N : ℕ) (z : ℝ) : ℝ :=
  ∏ m ∈ Finset.range N, (1 + q ^ m * z) / (1 - q ^ m * z)

/-- The Edrei dual `D^∨(z) = 1/D(-z)` of `sec:duality`. -/
noncomputable def edreiDual (D : ℝ → ℝ) (z : ℝ) : ℝ := (D (-z))⁻¹

/-- `D_q(-z) = 1/D_q(z)` for the truncation, factor by factor.  No nonvanishing
hypothesis is needed: `(x/y)⁻¹ = y/x` and `(∏ f)⁻¹ = ∏ f⁻¹` hold in a field even where
the entries vanish. -/
theorem qDTrunc_neg (q : ℝ) (N : ℕ) (z : ℝ) :
    qDTrunc q N (-z) = (qDTrunc q N z)⁻¹ := by
  simp only [qDTrunc, ← Finset.prod_inv_distrib]
  refine Finset.prod_congr rfl fun m _ => ?_
  rw [inv_div]
  congr 1 <;> ring

/-- `D_q^∨ = D_q`: the truncated geometric symbol is self-dual, which is why the bands
`I_k` of `thm:q-rank-order` are symmetric about `1/2` (`cor:self-dual`). -/
theorem qDTrunc_selfDual (q : ℝ) (N : ℕ) : edreiDual (qDTrunc q N) = qDTrunc q N := by
  funext z
  rw [edreiDual, qDTrunc_neg, inv_inv]

/-! ### The Euler coefficients at `q = 1/2` -/

/-- `(q;q)_n = ∏_{i<n}(1 - q^{i+1})`. -/
def qPochSelf (q : ℚ) (n : ℕ) : ℚ := ∏ i ∈ Finset.range n, (1 - q ^ (i + 1))

/-- `d_N = ∑_{j+ℓ=N} q^{j(j-1)/2}/((q;q)_j (q;q)_ℓ)`, the Euler coefficients of `D_q`.
The exponent is written with natural division, which is exact because `j(j-1)` is even. -/
def eulerCoeff (q : ℚ) (N : ℕ) : ℚ :=
  ∑ j ∈ Finset.range (N + 1), q ^ (j * (j - 1) / 2) / (qPochSelf q j * qPochSelf q (N - j))

theorem eulerCoeff_half_one : eulerCoeff (1 / 2) 1 = 4 := by
  norm_num [eulerCoeff, qPochSelf, Finset.sum_range_succ, Finset.prod_range_succ]

theorem eulerCoeff_half_two : eulerCoeff (1 / 2) 2 = 8 := by
  norm_num [eulerCoeff, qPochSelf, Finset.sum_range_succ, Finset.prod_range_succ]

theorem eulerCoeff_half_three : eulerCoeff (1 / 2) 3 = 80 / 7 := by
  norm_num [eulerCoeff, qPochSelf, Finset.sum_range_succ, Finset.prod_range_succ]

theorem eulerCoeff_half_four : eulerCoeff (1 / 2) 4 = 96 / 7 := by
  norm_num [eulerCoeff, qPochSelf, Finset.sum_range_succ, Finset.prod_range_succ]

theorem eulerCoeff_half_five : eulerCoeff (1 / 2) 5 = 3264 / 217 := by
  norm_num [eulerCoeff, qPochSelf, Finset.sum_range_succ, Finset.prod_range_succ]

end EdreiClass.QModel
