import Mathlib.Analysis.Calculus.LogDeriv
import Shields.Analysis.Complex.PickFunction
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Data.Finsupp.Multiset
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Quantized Pick characterization

Formalizes `shields-2026-zero-reconstruction-edrei.tex`, §4.2 «Quantized Pick
characterization» (`subsec:scalar-pick`, `thm:spectral-image`, `cor:tau-duality`).

A *finite Schoenberg--Edrei datum* is a triple `(γ, {αᵢ}, {βⱼ})` with `γ ≥ 0`, all
`αᵢ, βⱼ > 0` and `γ + Σαᵢ + Σβⱼ = 1`; it carries the normalized symbol
`f(u) = e^{-γu} ∏(1-αᵢu) / ∏(1+βⱼu)`, the kernel `K = -f'/f` and the Pick germ
`R(u) = uK(u)`.  The `αᵢ` and `βⱼ` are `Multiset ℝ`, so their multiplicities are
`Multiset.count`, which is exactly the integer the quantization clause produces.
The parameter measure `τ` of `eq:tau-Edrei` is a `Finsupp ℝ ℝ`, defined literally as
`γδ₀ + Σ αᵢδ_{αᵢ} + Σ βⱼδ_{-βⱼ}`.

What is proved, all in the finite (rational-symbol, finitely-supported-`τ`) stratum:

* `eq:tau-Edrei` and `eq:parameter-measure`: `τ` is nonnegative, quantized
  (`τ({s}) = n|s|` with `n ∈ ℕ` for `s ≠ 0`), supported in `[-1,1]`, and of total
  mass `1`;
* `thm:spectral-image`(1) ⟹ (3): `-f'/f = ∫dτ(s)/(1-su)` off the zeros of the
  factors (`neg_logDeriv_symbol`, `kernelK_eq_kernelOf`);
* `thm:spectral-image`(3) ⟹ (2): `Im R > 0` on the upper half-plane
  (`im_pickOf_pos`), the residue `lim_{u→1/s}(u-1/s)R(u) = -τ({s})/s²`
  (`residue_pickOf`), and `eq:residue-quantization` (`residue_div_abs_pole`);
* `thm:spectral-image`(3) ⟹ (1): every quantized probability measure with finite
  support is the parameter measure of a finite Schoenberg--Edrei symbol
  (`exists_finiteEdrei`), with `τ` recovered exactly;
* `R'(0) = K(0) = 1` (`hasDerivAt_pick_zero`);
* `cor:tau-duality`: `τ_{f^∨} = (-s)_# τ_f` (`tau_reflect`) and the symmetry
  equivalence (`tau_reflect_eq_iff`);
* `thm:spectral-image`(2) ⟹ (3) as a named reduction (`three_of_two`): the
  Herglotz--Nevanlinna canonical representation and Donoghue's reflection lemma
  are explicit hypotheses, since Mathlib carries neither; everything downstream of
  them — the substitution `s = 1/λ`, the mass `c_λ/λ²`, the transport of
  quantization, the normalization from `R'(0) = 1`, and the identification of `R`
  with the germ of the resulting measure — is proved.  The associated
  integrability comparison `Σ c_λ/λ² ≤ (1+δ^{-2}) Σ c_λ/(λ²+1)` is proved for an
  arbitrary index type (`summable_mass_of_summable_herglotz`).

The `μ`-level content of `thm:spectral-image` (the Hausdorff-moment measure `μ`, the
germs `Ξ_μ`, `η_μ`, and `μ_{f_μ} = μ`) is not formalized here: this module is the
symbol ↔ parameter-measure half of the correspondence.

Sorry-free.
-/

namespace EdreiRecon

open Complex Filter Topology

noncomputable section

/-! ### Logarithmic derivatives of finite multiset products -/

private lemma differentiableAt_multisetProd {x : ℂ} (g : ℝ → ℂ → ℂ)
    (hd : ∀ a, DifferentiableAt ℂ (g a) x) (m : Multiset ℝ) :
    DifferentiableAt ℂ (fun u => (m.map fun a => g a u).prod) x := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons a m ih =>
      simp only [Multiset.map_cons, Multiset.prod_cons]
      exact (hd a).mul ih

private lemma logDeriv_multisetProd {x : ℂ} (g : ℝ → ℂ → ℂ)
    (hd : ∀ a, DifferentiableAt ℂ (g a) x) (m : Multiset ℝ) (hne : ∀ a ∈ m, g a x ≠ 0) :
    logDeriv (fun u => (m.map fun a => g a u).prod) x
      = (m.map fun a => logDeriv (g a) x).sum := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons a m ih =>
      have hmem : ∀ b ∈ m, g b x ≠ 0 := fun b hb => hne b (Multiset.mem_cons_of_mem hb)
      have hprod : (m.map fun b => g b x).prod ≠ 0 := by
        rw [Ne, Multiset.prod_eq_zero_iff]
        simp only [Multiset.mem_map, not_exists]
        rintro b ⟨hb, hb0⟩
        exact hmem b hb hb0
      simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.sum_cons]
      rw [logDeriv_fun_mul x (hne a (Multiset.mem_cons_self a m)) hprod (hd a)
        (differentiableAt_multisetProd g hd m), ih hmem]

private lemma logDeriv_one_sub (a : ℝ) (x : ℂ) :
    logDeriv (fun u : ℂ => 1 - (a : ℂ) * u) x = -((a : ℂ) / (1 - (a : ℂ) * x)) := by
  have h : HasDerivAt (fun u : ℂ => 1 - (a : ℂ) * u) (-(a : ℂ)) x := by
    simpa using (((hasDerivAt_id x).const_mul (a : ℂ)).const_sub 1)
  rw [logDeriv_apply, h.deriv, neg_div]

private lemma logDeriv_one_add (b : ℝ) (x : ℂ) :
    logDeriv (fun u : ℂ => 1 + (b : ℂ) * u) x = (b : ℂ) / (1 + (b : ℂ) * x) := by
  have h : HasDerivAt (fun u : ℂ => 1 + (b : ℂ) * u) (b : ℂ) x := by
    simpa using (((hasDerivAt_id x).const_mul (b : ℂ)).const_add 1)
  rw [logDeriv_apply, h.deriv]

private lemma logDeriv_cexp_mul (c x : ℂ) :
    logDeriv (fun u : ℂ => Complex.exp (c * u)) x = c := by
  have h : HasDerivAt (fun u : ℂ => Complex.exp (c * u)) (Complex.exp (c * x) * c) x := by
    simpa using (((hasDerivAt_id x).const_mul c).cexp)
  rw [logDeriv_apply, h.deriv, mul_comm, mul_div_assoc, div_self (Complex.exp_ne_zero _), mul_one]

/-! ### Finite Schoenberg--Edrei data -/

/-- Finite Schoenberg--Edrei data: the exponential rate `γ`, the numerator parameters
`α_i`, and the denominator parameters `β_j`, subject to the normalization
`γ + Σᵢ αᵢ + Σⱼ βⱼ = 1` of `thm:spectral-image`(1).  The parameters are carried as
multisets, so a repeated parameter is a repeated factor of the symbol. -/
structure FiniteEdrei where
  gamma : ℝ
  alpha : Multiset ℝ
  beta : Multiset ℝ
  gamma_nonneg : 0 ≤ gamma
  alpha_pos : ∀ a ∈ alpha, 0 < a
  beta_pos : ∀ b ∈ beta, 0 < b
  normalized : gamma + alpha.sum + beta.sum = 1

namespace FiniteEdrei

variable (E : FiniteEdrei)

/-- The symbol `f(u) = e^{-γu} ∏ᵢ(1-αᵢu) / ∏ⱼ(1+βⱼu)`. -/
def symbol (u : ℂ) : ℂ :=
  Complex.exp (-(E.gamma : ℂ) * u) *
    ((E.alpha.map fun a : ℝ => 1 - (a : ℂ) * u).prod /
      (E.beta.map fun b : ℝ => 1 + (b : ℂ) * u).prod)

/-- The partial-fraction expansion `γ + Σᵢ αᵢ/(1-αᵢu) + Σⱼ βⱼ/(1+βⱼu)` of the paper's
`K_μ = -f'/f`. -/
def kernelK (u : ℂ) : ℂ :=
  (E.gamma : ℂ) + (E.alpha.map fun a : ℝ => (a : ℂ) / (1 - (a : ℂ) * u)).sum
    + (E.beta.map fun b : ℝ => (b : ℂ) / (1 + (b : ℂ) * u)).sum

/-- The Pick germ `R_μ(u) = u K_μ(u)` of `eq:K-R-mu`. -/
def pickR (u : ℂ) : ℂ := u * E.kernelK u

@[simp] theorem symbol_zero : E.symbol 0 = 1 := by
  simp [symbol]

@[simp] theorem kernelK_zero : E.kernelK 0 = 1 := by
  have h : ∀ (m : Multiset ℝ), (m.map fun a : ℝ => (a : ℂ) / (1 - (a : ℂ) * 0)).sum
      = ((m.sum : ℝ) : ℂ) := by
    intro m
    induction m using Multiset.induction_on with
    | empty => simp
    | cons a m ih => simp only [Multiset.map_cons, Multiset.sum_cons, ih]; push_cast; ring
  have h' : ∀ (m : Multiset ℝ), (m.map fun b : ℝ => (b : ℂ) / (1 + (b : ℂ) * 0)).sum
      = ((m.sum : ℝ) : ℂ) := by
    intro m
    induction m using Multiset.induction_on with
    | empty => simp
    | cons a m ih => simp only [Multiset.map_cons, Multiset.sum_cons, ih]; push_cast; ring
  rw [kernelK, h, h']
  rw [show ((E.gamma : ℂ) + ((E.alpha.sum : ℝ) : ℂ) + ((E.beta.sum : ℝ) : ℂ))
      = ((E.gamma + E.alpha.sum + E.beta.sum : ℝ) : ℂ) by push_cast; ring, E.normalized]
  norm_num

/-- The paper's logarithmic-derivative computation for a finite Schoenberg--Edrei symbol:
`-f'(u)/f(u) = γ + Σᵢ αᵢ/(1-αᵢu) + Σⱼ βⱼ/(1+βⱼu)`. -/
theorem neg_logDeriv_symbol {u : ℂ}
    (ha : ∀ a ∈ E.alpha, 1 - (a : ℂ) * u ≠ 0) (hb : ∀ b ∈ E.beta, 1 + (b : ℂ) * u ≠ 0) :
    -logDeriv E.symbol u = E.kernelK u := by
  set A : ℂ → ℂ := fun u => Complex.exp (-(E.gamma : ℂ) * u) with hA
  set B : ℂ → ℂ := fun u => (E.alpha.map fun a : ℝ => 1 - (a : ℂ) * u).prod with hB
  set C : ℂ → ℂ := fun u => (E.beta.map fun b : ℝ => 1 + (b : ℂ) * u).prod with hC
  have hdA : DifferentiableAt ℂ A u := DifferentiableAt.cexp (by fun_prop)
  have hdB : DifferentiableAt ℂ B u :=
    differentiableAt_multisetProd (fun a u => 1 - (a : ℂ) * u) (fun a => by fun_prop) _
  have hdC : DifferentiableAt ℂ C u :=
    differentiableAt_multisetProd (fun b u => 1 + (b : ℂ) * u) (fun b => by fun_prop) _
  have hA0 : A u ≠ 0 := Complex.exp_ne_zero _
  have hB0 : B u ≠ 0 := by
    rw [hB, Ne, Multiset.prod_eq_zero_iff]
    simp only [Multiset.mem_map, not_exists]
    rintro a ⟨haa, ha0⟩
    exact ha a haa ha0
  have hC0 : C u ≠ 0 := by
    rw [hC, Ne, Multiset.prod_eq_zero_iff]
    simp only [Multiset.mem_map, not_exists]
    rintro b ⟨hbb, hb0⟩
    exact hb b hbb hb0
  have hBC0 : B u / C u ≠ 0 := div_ne_zero hB0 hC0
  have hsym : E.symbol = fun u => A u * (B u / C u) := rfl
  have h1 : logDeriv (fun z => A z * (B z / C z)) u
      = logDeriv A u + logDeriv (fun z => B z / C z) u :=
    logDeriv_mul u hA0 hBC0 hdA (hdB.div hdC hC0)
  have h2 : logDeriv (fun z => B z / C z) u = logDeriv B u - logDeriv C u :=
    logDeriv_div u hB0 hC0 hdB hdC
  rw [hsym, h1, h2]
  rw [hA, logDeriv_cexp_mul]
  rw [hB, logDeriv_multisetProd (fun a u => 1 - (a : ℂ) * u) (fun a => by fun_prop) _ ha]
  rw [hC, logDeriv_multisetProd (fun b u => 1 + (b : ℂ) * u) (fun b => by fun_prop) _ hb]
  simp only [logDeriv_one_sub, logDeriv_one_add, Multiset.sum_map_neg]
  rw [kernelK]
  ring

/-! ### The parameter measure -/

/-- The parameter measure `τ = γδ₀ + Σᵢ αᵢδ_{αᵢ} + Σⱼ βⱼδ_{-βⱼ}` of `eq:tau-Edrei`, carried as
a finitely supported mass function on `ℝ`: the atom at a numerator parameter `αᵢ` has mass
`αᵢ`, the atom at `-βⱼ` has mass `βⱼ`, and the atom at the origin has mass `γ`. -/
def tau : ℝ →₀ ℝ :=
  Finsupp.single 0 E.gamma
    + (E.alpha.map fun a : ℝ => Finsupp.single a a).sum
    + (E.beta.map fun b : ℝ => Finsupp.single (-b) b).sum

private lemma multiset_single_sum_apply (m : Multiset ℝ) (F : ℝ → ℝ) (s : ℝ) :
    ((m.map fun a : ℝ => Finsupp.single a (F a)).sum) s = (m.count s : ℝ) * F s := by
  classical
  induction m using Multiset.induction_on with
  | empty => simp
  | cons a m ih =>
      by_cases h : a = s
      · subst h
        simp only [Multiset.map_cons, Multiset.sum_cons, Finsupp.coe_add, Pi.add_apply, ih,
          Finsupp.single_eq_same, Multiset.count_cons_self]
        push_cast
        ring
      · simp only [Multiset.map_cons, Multiset.sum_cons, Finsupp.coe_add, Pi.add_apply, ih,
          Finsupp.single_apply, ite_eq_right h, Multiset.count_cons_of_ne (Ne.symm h), zero_add]

private lemma beta_map_eq :
    (E.beta.map fun b : ℝ => Finsupp.single (-b) b)
      = (E.beta.map Neg.neg).map fun s : ℝ => Finsupp.single s (-s) := by
  rw [Multiset.map_map]
  exact Multiset.map_congr rfl (by intro b _; simp)

/-- Pointwise mass of `eq:tau-Edrei`: the mass at `s` is
`(#{i : αᵢ = s}) s + (#{j : βⱼ = -s}) (-s)`, which at `s = 0` is `γ` and elsewhere is a
natural multiple of `|s|`. -/
theorem tau_apply (s : ℝ) :
    E.tau s = (if s = 0 then E.gamma else 0)
      + (E.alpha.count s : ℝ) * s + (E.beta.count (-s) : ℝ) * (-s) := by
  classical
  rw [tau, E.beta_map_eq]
  simp only [Finsupp.coe_add, Pi.add_apply, multiset_single_sum_apply, Finsupp.single_apply]
  have hc : Multiset.count s (E.beta.map Neg.neg) = Multiset.count (-s) E.beta := by
    have h := Multiset.count_map_eq_count' (Neg.neg : ℝ → ℝ) E.beta neg_injective (-s)
    rwa [neg_neg] at h
  rw [hc]
  simp [eq_comm]

@[simp] theorem tau_apply_zero : E.tau 0 = E.gamma := by simp [tau_apply]

/-- `eq:parameter-measure`, quantization clause: away from the origin the mass at `s` is the
natural number `#{i : αᵢ = s} + #{j : βⱼ = -s}` times `|s|`. -/
theorem tau_apply_of_ne_zero {s : ℝ} (hs : s ≠ 0) :
    E.tau s = ((E.alpha.count s + E.beta.count (-s) : ℕ) : ℝ) * |s| := by
  rcases lt_trichotomy s 0 with h | h | h
  · have hα : E.alpha.count s = 0 :=
      Multiset.count_eq_zero_of_notMem fun hm => absurd (E.alpha_pos s hm) (not_lt.2 h.le)
    rw [tau_apply, ite_eq_right hs, hα, abs_of_neg h]
    push_cast
    ring
  · exact absurd h hs
  · have hβ : E.beta.count (-s) = 0 :=
      Multiset.count_eq_zero_of_notMem fun hm =>
        absurd (E.beta_pos _ hm) (not_lt.2 (neg_nonpos.2 h.le))
    rw [tau_apply, ite_eq_right hs, hβ, abs_of_pos h]
    push_cast
    ring

theorem tau_nonneg (s : ℝ) : 0 ≤ E.tau s := by
  rcases eq_or_ne s 0 with rfl | hs
  · simpa using E.gamma_nonneg
  · rw [E.tau_apply_of_ne_zero hs]
    positivity

/-- Testing `τ` against a functional additive in the mass splits it into its three groups of
atoms, which is `eq:tau-Edrei` in evaluated form. -/
theorem tau_sum {M : Type*} [AddCommMonoid M] (g : ℝ → ℝ → M)
    (h0 : ∀ s, g s 0 = 0) (hadd : ∀ s m₁ m₂, g s (m₁ + m₂) = g s m₁ + g s m₂) :
    E.tau.sum g = g 0 E.gamma + (E.alpha.map fun a : ℝ => g a a).sum
      + (E.beta.map fun b : ℝ => g (-b) b).sum := by
  have hs : ∀ (m : Multiset ℝ) (F : ℝ → ℝ),
      ((m.map fun a : ℝ => Finsupp.single a (F a)).sum).sum g
        = (m.map fun a : ℝ => g a (F a)).sum := by
    intro m F
    rw [Finsupp.multiset_sum_sum_index _ _ h0 hadd, Multiset.map_map]
    exact congrArg Multiset.sum (Multiset.map_congr rfl fun a _ => Finsupp.sum_single_index (h0 a))
  rw [tau, Finsupp.sum_add_index' h0 hadd, Finsupp.sum_add_index' h0 hadd,
    Finsupp.sum_single_index (h0 0), E.beta_map_eq, hs, hs, Multiset.map_map]
  refine congrArg (fun t => _ + _ + t) (congrArg Multiset.sum (Multiset.map_congr rfl ?_))
  intro b _
  simp

/-- `τ` is a probability measure: its total mass is `γ + Σᵢ αᵢ + Σⱼ βⱼ = 1`. -/
theorem tau_total : E.tau.sum (fun _ m => m) = 1 := by
  rw [E.tau_sum (fun _ m => m) (fun _ => rfl) (fun _ _ _ => rfl)]
  simpa using E.normalized

/-- The atoms of `τ` lie in `[-1,1]`: this is `eq:parameter-measure` read off the normalization. -/
theorem tau_support_subset_Icc : (E.tau.support : Set ℝ) ⊆ Set.Icc (-1) 1 := by
  intro s hs
  simp only [Finset.mem_coe, Finsupp.mem_support_iff] at hs
  have habs : |s| ≤ 1 := by
    rcases lt_trichotomy s 0 with h | h | h
    · have hm : -s ∈ E.beta := by
        by_contra hm
        rw [E.tau_apply, ite_eq_right h.ne, Multiset.count_eq_zero_of_notMem hm,
          Multiset.count_eq_zero_of_notMem
            (fun hs' => absurd (E.alpha_pos s hs') (not_lt.2 h.le))] at hs
        simp at hs
      have h1 : -s ≤ E.beta.sum := Multiset.single_le_sum (fun x hx => (E.beta_pos x hx).le) _ hm
      have h2 : (0:ℝ) ≤ E.alpha.sum := Multiset.sum_nonneg (fun x hx => (E.alpha_pos x hx).le)
      rw [abs_of_neg h]
      linarith [E.normalized, E.gamma_nonneg]
    · simp [h]
    · have hm : s ∈ E.alpha := by
        by_contra hm
        rw [E.tau_apply, ite_eq_right h.ne', Multiset.count_eq_zero_of_notMem hm,
          Multiset.count_eq_zero_of_notMem
            (fun hs' => absurd (E.beta_pos _ hs') (not_lt.2 (neg_nonpos.2 h.le)))] at hs
        simp at hs
      have h1 : s ≤ E.alpha.sum := Multiset.single_le_sum (fun x hx => (E.alpha_pos x hx).le) _ hm
      have h2 : (0:ℝ) ≤ E.beta.sum := Multiset.sum_nonneg (fun x hx => (E.beta_pos x hx).le)
      rw [abs_of_pos h]
      linarith [E.normalized, E.gamma_nonneg]
  exact abs_le.1 habs |>.imp id id

end FiniteEdrei

/-! ### The germ attached to a parameter measure -/

/-- `K(u) = ∫ dτ(s)/(1-su)` of `eq:parameter-measure`, for a finitely supported mass function. -/
def kernelOf (τ : ℝ →₀ ℝ) (u : ℂ) : ℂ := τ.sum fun s m => (m : ℂ) / (1 - (s : ℂ) * u)

/-- The Pick germ `R(u) = u K(u)` of `eq:K-R-mu`. -/
def pickOf (τ : ℝ →₀ ℝ) (u : ℂ) : ℂ := u * kernelOf τ u

theorem kernelOf_zero (τ : ℝ →₀ ℝ) : kernelOf τ 0 = ((τ.sum fun _ m => m : ℝ) : ℂ) := by
  simp only [kernelOf, mul_zero, sub_zero, div_one, Finsupp.sum]
  push_cast
  rfl

@[simp] theorem pickOf_zero (τ : ℝ →₀ ℝ) : pickOf τ 0 = 0 := by simp [pickOf]

/-- The finite Schoenberg--Edrei symbol realizes its parameter measure: `-f'/f = ∫dτ/(1-su)`,
which is `eq:parameter-measure` together with `eq:tau-Edrei`. -/
theorem FiniteEdrei.kernelK_eq_kernelOf (E : FiniteEdrei) (u : ℂ) :
    E.kernelK u = kernelOf E.tau u := by
  rw [kernelOf, E.tau_sum (fun s m => (m : ℂ) / (1 - (s : ℂ) * u)) (fun _ => by simp)
    (fun _ _ _ => by push_cast; rw [add_div])]
  simp only [Complex.ofReal_neg, neg_mul, sub_neg_eq_add, Complex.ofReal_zero, zero_mul, sub_zero,
    div_one]
  rw [kernelK]

/-- `f'` of the symbol against the Pick germ: `R(u) = uK(u)` for the finite data. -/
theorem FiniteEdrei.pickR_eq_pickOf (E : FiniteEdrei) (u : ℂ) : E.pickR u = pickOf E.tau u := by
  rw [pickR, pickOf, E.kernelK_eq_kernelOf]

/-! ### The Pick property -/

/-- For real `s` the denominator `1 - su` does not vanish on the upper half-plane. -/
theorem one_sub_ne_zero_of_im_pos (s : ℝ) {u : ℂ} (hu : 0 < u.im) : 1 - (s : ℂ) * u ≠ 0 := by
  intro h
  have hsu : (s : ℂ) * u = 1 := by linear_combination -h
  have him : ((s : ℂ) * u).im = 0 := by rw [hsu]; simp
  rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero] at him
  rcases mul_eq_zero.1 him with h1 | h1
  · rw [show ((s : ℂ)) = ((0 : ℝ) : ℂ) by rw [h1]] at hsu
    simp at hsu
  · exact absurd h1 hu.ne'

/-- The partial-fraction split of `eq:parameter-measure`'s summand used in the paper:
`u/(1-su) = s^{-2}/(s^{-1}-u) - 1/s` for `s ≠ 0`. -/
theorem term_partial_fraction {s : ℝ} (hs : s ≠ 0) {u : ℂ} (hu : 1 - (s : ℂ) * u ≠ 0) :
    u / (1 - (s : ℂ) * u) = (1 / (s : ℂ) ^ 2) * (1 / ((s : ℂ)⁻¹ - u)) - 1 / (s : ℂ) := by
  have hs' : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hs
  have hu2 : (1 : ℂ) - u * (s : ℂ) ≠ 0 := by rwa [mul_comm]
  have hd : (s : ℂ)⁻¹ - u ≠ 0 := by
    intro h
    apply hu
    have huu : u = (s : ℂ)⁻¹ := by linear_combination -h
    rw [huu, mul_inv_cancel₀ hs', sub_self]
  field_simp
  ring

/-- The imaginary part of a summand of `R`: for real `s`, `Im(u/(1-su)) = Im u / |1-su|²`.
This is the paper's `s^{-2}|s^{-1}-u|^{-2} Im u` in the form that also covers `s = 0`. -/
theorem im_div_one_sub (s : ℝ) (u : ℂ) :
    (u / (1 - (s : ℂ) * u)).im = u.im / Complex.normSq (1 - (s : ℂ) * u) := by
  rw [Complex.div_im, div_sub_div_same]
  congr 1
  simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, Complex.mul_re,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
  ring

/-- The paper's displayed form of the same imaginary part, valid for `s ≠ 0`. -/
theorem im_div_one_sub_paper {s : ℝ} (hs : s ≠ 0) (u : ℂ) :
    (u / (1 - (s : ℂ) * u)).im
      = (s ^ 2 * Complex.normSq ((s : ℂ)⁻¹ - u))⁻¹ * u.im := by
  have hs' : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hs
  have hfac : (1 : ℂ) - (s : ℂ) * u = (s : ℂ) * ((s : ℂ)⁻¹ - u) := by field_simp
  rw [im_div_one_sub, hfac, map_mul, Complex.normSq_ofReal]
  ring

/-- `Im R(u) > 0` on the upper half-plane for a nonzero nonnegative finitely supported `τ`:
the Pick property of `thm:spectral-image`(2). -/
theorem im_pickOf_pos {τ : ℝ →₀ ℝ} (hpos : ∀ s, 0 ≤ τ s) (hne : τ ≠ 0) {u : ℂ}
    (hu : 0 < u.im) : 0 < (pickOf τ u).im := by
  have hexp : (pickOf τ u).im
      = ∑ s ∈ τ.support, τ s * (u.im / Complex.normSq (1 - (s : ℂ) * u)) := by
    rw [pickOf, kernelOf, Finsupp.sum, Finset.mul_sum, Complex.im_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [show u * ((τ s : ℂ) / (1 - (s : ℂ) * u)) = ((τ s : ℝ) : ℂ) * (u / (1 - (s : ℂ) * u)) by
        ring, Complex.im_ofReal_mul, im_div_one_sub]
  rw [hexp]
  have hsupp : τ.support.Nonempty := Finsupp.support_nonempty_iff.2 hne
  refine Finset.sum_pos' (fun s _ => ?_) ?_
  · have h1 : 0 < Complex.normSq (1 - (s : ℂ) * u) :=
      Complex.normSq_pos.2 (one_sub_ne_zero_of_im_pos s hu)
    exact mul_nonneg (hpos s) (div_pos hu h1).le
  · obtain ⟨s, hs⟩ := hsupp
    refine ⟨s, hs, ?_⟩
    have h1 : 0 < Complex.normSq (1 - (s : ℂ) * u) :=
      Complex.normSq_pos.2 (one_sub_ne_zero_of_im_pos s hu)
    have h2 : 0 < τ s := lt_of_le_of_ne (hpos s) (Ne.symm (Finsupp.mem_support_iff.1 hs))
    exact mul_pos h2 (div_pos hu h1)

/-! ### Residues at the poles -/

/-- The residue computation of `thm:spectral-image`, in the limit formulation:
`lim_{u→1/s}(u-1/s)R(u) = -τ({s})/s²` for `s ≠ 0`.  No hypothesis is placed on `τ({s})`; when it
vanishes the germ is regular at `1/s` and the limit is `0`. -/
theorem residue_pickOf {τ : ℝ →₀ ℝ} {s : ℝ} (hs : s ≠ 0) :
    Tendsto (fun u : ℂ => (u - (s : ℂ)⁻¹) * pickOf τ u) (𝓝[≠] ((s : ℂ)⁻¹))
      (𝓝 (-(τ s : ℂ) / (s : ℂ) ^ 2)) := by
  have hs' : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hs
  set T : Finset ℝ := insert s τ.support with hT
  have hmem : s ∈ T := Finset.mem_insert_self _ _
  have hpick : ∀ u : ℂ, pickOf τ u = ∑ t ∈ T, u * ((τ t : ℂ) / (1 - (t : ℂ) * u)) := by
    intro u
    rw [pickOf, kernelOf, Finsupp.sum, Finset.mul_sum]
    refine Finset.sum_subset (Finset.subset_insert _ _) ?_
    intro x _ hx
    rw [Finsupp.notMem_support_iff.1 hx]
    simp
  have hdenom : ∀ t ∈ T.erase s, (1 : ℂ) - (t : ℂ) * (s : ℂ)⁻¹ ≠ 0 := by
    intro t ht h
    have hts : t ≠ s := Finset.ne_of_mem_erase ht
    have h2 : (t : ℂ) * (s : ℂ)⁻¹ = 1 := by linear_combination -h
    have h3 : (t : ℂ) = (s : ℂ) := by
      have h4 := congrArg (fun z : ℂ => z * (s : ℂ)) h2
      simpa [mul_assoc, inv_mul_cancel₀ hs'] using h4
    exact hts (Complex.ofReal_injective h3)
  have hcont : ContinuousAt (fun u : ℂ => ∑ t ∈ T.erase s, u * ((τ t : ℂ) / (1 - (t : ℂ) * u)))
      ((s : ℂ)⁻¹) := by
    refine tendsto_finsetSum _ fun t ht => ?_
    have h1 : ContinuousAt (fun u : ℂ => u * ((τ t : ℂ) / (1 - (t : ℂ) * u))) ((s : ℂ)⁻¹) := by
      refine continuousAt_id.mul (ContinuousAt.div continuousAt_const ?_ (hdenom t ht))
      fun_prop
    exact h1
  have key : (fun u : ℂ => (u - (s : ℂ)⁻¹) * pickOf τ u)
      =ᶠ[𝓝[≠] ((s : ℂ)⁻¹)]
      fun u : ℂ => u * (τ s : ℂ) / (-(s : ℂ))
        + (u - (s : ℂ)⁻¹) * ∑ t ∈ T.erase s, u * ((τ t : ℂ) / (1 - (t : ℂ) * u)) := by
    filter_upwards [self_mem_nhdsWithin] with u hu
    have hu' : u - (s : ℂ)⁻¹ ≠ 0 := sub_ne_zero.2 hu
    rw [hpick u, ← Finset.add_sum_erase T _ hmem, mul_add]
    congr 1
    have hfac : (1 : ℂ) - (s : ℂ) * u = -(s : ℂ) * (u - (s : ℂ)⁻¹) := by
      linear_combination -mul_inv_cancel₀ hs'
    have hne : (1 : ℂ) - (s : ℂ) * u ≠ 0 := by
      rw [hfac]; exact mul_ne_zero (neg_ne_zero.2 hs') hu'
    rw [show (u - (s : ℂ)⁻¹) * (u * ((τ s : ℂ) / (1 - (s : ℂ) * u)))
        = (u - (s : ℂ)⁻¹) * u * (τ s : ℂ) / (1 - (s : ℂ) * u) by ring,
      div_eq_div_iff hne (neg_ne_zero.2 hs')]
    linear_combination (u * (τ s : ℂ)) * mul_inv_cancel₀ hs'
  refine Tendsto.congr' key.symm ?_
  have hval1 : (s : ℂ)⁻¹ * (τ s : ℂ) / (-(s : ℂ)) = -(τ s : ℂ) / (s : ℂ) ^ 2 := by
    field_simp
  have hlim1 : Tendsto (fun u : ℂ => u * (τ s : ℂ) / (-(s : ℂ))) (𝓝 ((s : ℂ)⁻¹))
      (𝓝 (-(τ s : ℂ) / (s : ℂ) ^ 2)) := by
    rw [← hval1]
    exact ContinuousAt.tendsto (by fun_prop)
  have hlim2 : Tendsto (fun u : ℂ => (u - (s : ℂ)⁻¹) *
      ∑ t ∈ T.erase s, u * ((τ t : ℂ) / (1 - (t : ℂ) * u))) (𝓝 ((s : ℂ)⁻¹)) (𝓝 0) := by
    have hc : Tendsto (fun u : ℂ => u - (s : ℂ)⁻¹) (𝓝 ((s : ℂ)⁻¹)) (𝓝 0) := by
      have h2 : Tendsto (fun u : ℂ => u - (s : ℂ)⁻¹) (𝓝 ((s : ℂ)⁻¹))
          (𝓝 ((s : ℂ)⁻¹ - (s : ℂ)⁻¹)) := Tendsto.sub tendsto_id tendsto_const_nhds
      rwa [sub_self] at h2
    have h : Tendsto (fun u : ℂ => (u - (s : ℂ)⁻¹) *
        ∑ t ∈ T.erase s, u * ((τ t : ℂ) / (1 - (t : ℂ) * u))) (𝓝 ((s : ℂ)⁻¹))
        (𝓝 (0 * ∑ t ∈ T.erase s, (s : ℂ)⁻¹ * ((τ t : ℂ) / (1 - (t : ℂ) * (s : ℂ)⁻¹)))) :=
      hc.mul hcont
    rwa [zero_mul] at h
  have hsum := hlim1.add hlim2
  rw [add_zero] at hsum
  exact hsum.mono_left nhdsWithin_le_nhds

/-- **The Pick property alone forces the masses nonnegative.**  This is the step the paper
takes from `Donoghue1974`, Ch.~II: the residue of a Pick function at a real point is real and
nonpositive.  `Shields.residue_im_eq_zero_and_re_nonpos` proves it locally, from the
half-plane bound and the existence of the limit, with no canonical representation and no
analyticity; `residue_pickOf` supplies the limit, which is `-τ(s)/s²` at the pole `1/s`.

So in `thm:spectral-image` the sign clause of `eq:parameter-measure` is not an extra
assumption on `τ` -- it is a consequence of `R_μ` being a Pick function.  What is still
assumed in `three_of_two` is the *atomic form* itself, which is where the canonical
representation and the reflection lemma enter. -/
theorem nonneg_of_im_pickOf_nonneg {τ : ℝ →₀ ℝ}
    (hpick : ∀ w : ℂ, 0 < w.im → 0 ≤ (pickOf τ w).im) {s : ℝ} (hs : s ≠ 0) :
    0 ≤ τ s := by
  have hs2 : (0 : ℝ) < s ^ 2 := by positivity
  have hpt : ((s : ℂ))⁻¹ = (((1 / s : ℝ) : ℝ) : ℂ) := by
    rw [Complex.ofReal_div, Complex.ofReal_one]
    exact (one_div _).symm
  have hlim := residue_pickOf (τ := τ) hs
  rw [hpt] at hlim
  obtain ⟨-, hre⟩ := Shields.residue_im_eq_zero_and_re_nonpos hpick hlim
  have hval : (-(τ s : ℂ) / (s : ℂ) ^ 2).re = -(τ s) / s ^ 2 := by
    rw [show ((s : ℂ)) ^ 2 = (((s ^ 2 : ℝ)) : ℂ) by push_cast; ring,
      show (-(τ s : ℂ)) = (((-(τ s) : ℝ)) : ℂ) by push_cast; ring,
      ← Complex.ofReal_div, Complex.ofReal_re]
  rw [hval, div_nonpos_iff] at hre
  rcases hre with ⟨-, h2⟩ | ⟨h1, -⟩
  · linarith
  · linarith

/-- `eq:residue-quantization` is the mass quantization of `eq:parameter-measure`: at the pole
`λ = 1/s` the residue is `-τ({s})/s²`, and `-Res/|λ| = τ({s})/|s|`. -/
theorem residue_div_abs_pole {τ : ℝ →₀ ℝ} {s : ℝ} (hs : s ≠ 0) :
    τ s / s ^ 2 / |1 / s| = τ s / |s| := by
  have hs0 : (0 : ℝ) < |s| := abs_pos.2 hs
  have h : |1 / s| = 1 / |s| := by rw [abs_div, abs_one]
  have hsq : s ^ 2 = |s| ^ 2 := (sq_abs s).symm
  rw [h, hsq]
  field_simp

/-! ### The parameter measure of `thm:spectral-image`(3) -/

/-- A parameter measure in the sense of `eq:parameter-measure`: a finitely supported nonnegative
mass function on `ℝ` of total mass one whose nonzero atoms carry mass an integral multiple of the
distance to the origin.  Finite support is the narrowing of the paper's "purely atomic": a
purely atomic measure may have countably many atoms. -/
structure ParamMeasure where
  /-- The atom masses `τ({s})`. -/
  mass : ℝ →₀ ℝ
  /-- `τ ≥ 0`. -/
  nonneg : ∀ s, 0 ≤ mass s
  /-- `τ({s})/|s| ∈ ℕ` for `s ≠ 0`. -/
  quantized : ∀ s, s ≠ 0 → ∃ n : ℕ, mass s = n * |s|
  /-- `τ` is a probability measure. -/
  total : mass.sum (fun _ m => m) = 1

namespace ParamMeasure

variable (P : ParamMeasure)

/-- Total mass one bounds every atom. -/
theorem mass_le_one (s : ℝ) : P.mass s ≤ 1 := by
  by_cases hs : s ∈ P.mass.support
  · rw [← P.total, Finsupp.sum]
    exact Finset.single_le_sum (fun i _ => P.nonneg i) hs
  · rw [Finsupp.notMem_support_iff.1 hs]; norm_num

/-- Total mass one confines the atoms to `[-1,1]`: a nonzero atom carries mass `n|s|` with
`n ≥ 1`, so `|s| ≤ 1`.  This is the paper's "total mass one forces `|s| ≤ 1`". -/
theorem support_subset_Icc : (P.mass.support : Set ℝ) ⊆ Set.Icc (-1) 1 := by
  intro s hs
  by_cases hs0 : s = 0
  · simp [hs0]
  obtain ⟨n, hn⟩ := P.quantized s hs0
  have hpos : 0 < P.mass s :=
    lt_of_le_of_ne (P.nonneg s) (Ne.symm (Finsupp.mem_support_iff.1 hs))
  have habs : 0 < |s| := abs_pos.2 hs0
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · rw [h0] at hn
      simp only [CharP.cast_eq_zero, zero_mul] at hn
      exact absurd hn hpos.ne'
    · exact_mod_cast h0
  have : |s| ≤ P.mass s := by
    rw [hn]
    nlinarith
  have := this.trans (P.mass_le_one s)
  rw [Set.mem_Icc]
  constructor <;> [linarith [neg_abs_le s]; linarith [le_abs_self s]]

end ParamMeasure

/-- The parameter measure `eq:tau-Edrei` of finite Schoenberg--Edrei data is a quantized
probability measure: `thm:spectral-image`(1) ⟹ (3). -/
def FiniteEdrei.toParamMeasure (E : FiniteEdrei) : ParamMeasure where
  mass := E.tau
  nonneg := E.tau_nonneg
  quantized := fun s hs => ⟨E.alpha.count s + E.beta.count (-s), E.tau_apply_of_ne_zero hs⟩
  total := E.tau_total

/-! ### `R'(0) = K(0) = 1` -/

theorem differentiableAt_kernelOf (τ : ℝ →₀ ℝ) {u : ℂ}
    (h : ∀ s ∈ τ.support, 1 - (s : ℂ) * u ≠ 0) : DifferentiableAt ℂ (kernelOf τ) u := by
  have he : kernelOf τ = fun v : ℂ => ∑ s ∈ τ.support, (τ s : ℂ) / (1 - (s : ℂ) * v) := by
    funext v; rw [kernelOf, Finsupp.sum]
  rw [he]
  refine DifferentiableAt.fun_sum fun t ht => ?_
  have hnum : DifferentiableAt ℂ (fun _ : ℂ => (τ t : ℂ)) u := differentiableAt_const _
  have hden : DifferentiableAt ℂ (fun v : ℂ => 1 - (t : ℂ) * v) u := by fun_prop
  exact hnum.div hden (h t ht)

/-- `R'(0) = K(0) = ∫dτ`: the derivative of the Pick germ at the origin is the total mass. -/
theorem hasDerivAt_pickOf_zero (τ : ℝ →₀ ℝ) :
    HasDerivAt (pickOf τ) ((τ.sum fun _ m => m : ℝ) : ℂ) 0 := by
  have hd : DifferentiableAt ℂ (kernelOf τ) 0 :=
    differentiableAt_kernelOf τ (fun s _ => by simp)
  have h : HasDerivAt (fun y : ℂ => y * kernelOf τ y)
      (1 * kernelOf τ 0 + 0 * deriv (kernelOf τ) 0) 0 :=
    (hasDerivAt_id (0 : ℂ)).mul hd.hasDerivAt
  have hval : (1 : ℂ) * kernelOf τ 0 + 0 * deriv (kernelOf τ) 0
      = ((τ.sum fun _ m => m : ℝ) : ℂ) := by
    rw [kernelOf_zero]; ring
  rw [hval] at h
  exact h

/-- For a parameter measure the germ has unit derivative at the origin, which is the paper's
`γ + Σ_{s≠0} τ({s}) = R'(0) = K(0) = 1`. -/
theorem ParamMeasure.hasDerivAt_pick_zero (P : ParamMeasure) :
    HasDerivAt (pickOf P.mass) 1 0 := by
  have h := hasDerivAt_pickOf_zero P.mass
  rwa [P.total, Complex.ofReal_one] at h

/-! ### `thm:spectral-image`(3) ⟹ (1): reconstruction of the symbol -/

private lemma multiset_sum_finset_sum {ι : Type*} (F : Finset ι) (m : ι → Multiset ℝ) :
    (∑ t ∈ F, m t).sum = ∑ t ∈ F, (m t).sum := by
  classical
  induction F using Finset.cons_induction with
  | empty => simp
  | cons a F ha ih => rw [Finset.sum_cons, Finset.sum_cons, Multiset.sum_add, ih]

namespace ParamMeasure

variable (P : ParamMeasure)

/-- The multiplicity `τ({s})/|s| ∈ ℕ` of a nonzero atom, the integer of `eq:parameter-measure`. -/
def mult (s : ℝ) : ℕ := if h : s = 0 then 0 else (P.quantized s h).choose

theorem mass_eq_mult {s : ℝ} (hs : s ≠ 0) : P.mass s = P.mult s * |s| := by
  rw [mult, dite_eq_right hs]
  exact (P.quantized s hs).choose_spec

/-- The numerator parameters of the reconstructed symbol: each positive atom `s`, repeated
`τ({s})/s` times. -/
def alphaOf : Multiset ℝ :=
  ∑ s ∈ P.mass.support.filter fun s => 0 < s, Multiset.replicate (P.mult s) s

/-- The denominator parameters of the reconstructed symbol: each negative atom `s` contributes
the parameter `-s`, repeated `τ({s})/|s|` times. -/
def betaOf : Multiset ℝ :=
  ∑ s ∈ P.mass.support.filter fun s => s < 0, Multiset.replicate (P.mult s) (-s)

theorem mem_alphaOf_pos {a : ℝ} (h : a ∈ P.alphaOf) : 0 < a := by
  rw [alphaOf, Multiset.mem_sum] at h
  obtain ⟨s, hs, ha⟩ := h
  rw [Multiset.eq_of_mem_replicate ha]
  exact (Finset.mem_filter.1 hs).2

theorem mem_betaOf_pos {b : ℝ} (h : b ∈ P.betaOf) : 0 < b := by
  rw [betaOf, Multiset.mem_sum] at h
  obtain ⟨s, hs, hb⟩ := h
  rw [Multiset.eq_of_mem_replicate hb]
  exact neg_pos.2 (Finset.mem_filter.1 hs).2

theorem alphaOf_sum :
    P.alphaOf.sum = ∑ s ∈ P.mass.support.filter fun s => 0 < s, P.mass s := by
  rw [alphaOf, multiset_sum_finset_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  have hpos : 0 < s := (Finset.mem_filter.1 hs).2
  rw [Multiset.sum_replicate, nsmul_eq_mul, P.mass_eq_mult hpos.ne', abs_of_pos hpos]

theorem betaOf_sum :
    P.betaOf.sum = ∑ s ∈ P.mass.support.filter fun s => s < 0, P.mass s := by
  rw [betaOf, multiset_sum_finset_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  have hneg : s < 0 := (Finset.mem_filter.1 hs).2
  rw [Multiset.sum_replicate, nsmul_eq_mul, P.mass_eq_mult hneg.ne, abs_of_neg hneg]

theorem count_alphaOf {s : ℝ} (hs : 0 < s) : P.alphaOf.count s = P.mult s := by
  classical
  rw [alphaOf, Multiset.count_sum']
  simp only [Multiset.count_replicate]
  rw [Finset.sum_ite_eq' _ s fun t => P.mult t]
  by_cases h : s ∈ P.mass.support.filter fun t => 0 < t
  · rw [ite_eq_left h]
  · rw [ite_eq_right h]
    have h0 : P.mass s = 0 := by
      by_contra hcon
      exact h (Finset.mem_filter.2 ⟨Finsupp.mem_support_iff.2 hcon, hs⟩)
    have hz : (P.mult s : ℝ) * |s| = 0 := by rw [← P.mass_eq_mult hs.ne', h0]
    have hm : (P.mult s : ℝ) = 0 := by
      rcases mul_eq_zero.1 hz with h1 | h1
      · exact h1
      · exact absurd h1 (abs_ne_zero.2 hs.ne')
    exact (show P.mult s = 0 by exact_mod_cast hm).symm

theorem count_betaOf {s : ℝ} (hs : s < 0) : P.betaOf.count (-s) = P.mult s := by
  classical
  rw [betaOf, Multiset.count_sum']
  simp only [Multiset.count_replicate, neg_inj]
  rw [Finset.sum_ite_eq' _ s fun t => P.mult t]
  by_cases h : s ∈ P.mass.support.filter fun t => t < 0
  · rw [ite_eq_left h]
  · rw [ite_eq_right h]
    have h0 : P.mass s = 0 := by
      by_contra hcon
      exact h (Finset.mem_filter.2 ⟨Finsupp.mem_support_iff.2 hcon, hs⟩)
    have hz : (P.mult s : ℝ) * |s| = 0 := by rw [← P.mass_eq_mult hs.ne, h0]
    have hm : (P.mult s : ℝ) = 0 := by
      rcases mul_eq_zero.1 hz with h1 | h1
      · exact h1
      · exact absurd h1 (abs_ne_zero.2 hs.ne)
    exact (show P.mult s = 0 by exact_mod_cast hm).symm

theorem total_split :
    P.mass 0 + (∑ s ∈ P.mass.support.filter fun s => 0 < s, P.mass s)
      + (∑ s ∈ P.mass.support.filter fun s => s < 0, P.mass s) = 1 := by
  classical
  set S := P.mass.support with hS
  have h1 : ∑ s ∈ S, P.mass s = 1 := by rw [hS, ← P.total, Finsupp.sum]
  have h2 : ∑ s ∈ S, P.mass s
      = (∑ s ∈ S.filter fun s => 0 < s, P.mass s)
        + ∑ s ∈ S.filter fun s => ¬ (0 < s), P.mass s :=
    (Finset.sum_filter_add_sum_filter_not S _ _).symm
  have h3 : ∑ s ∈ S.filter fun s => ¬ (0 < s), P.mass s
      = (∑ s ∈ (S.filter fun s => ¬ (0 < s)).filter fun s => s < 0, P.mass s)
        + ∑ s ∈ (S.filter fun s => ¬ (0 < s)).filter fun s => ¬ (s < 0), P.mass s :=
    (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  have h4 : (S.filter fun s => ¬ (0 < s)).filter (fun s => s < 0) = S.filter fun s => s < 0 := by
    ext x
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨⟨hx, -⟩, hlt⟩; exact ⟨hx, hlt⟩
    · rintro ⟨hx, hlt⟩; exact ⟨⟨hx, not_lt.2 hlt.le⟩, hlt⟩
  have h5 : ∑ s ∈ (S.filter fun s => ¬ (0 < s)).filter fun s => ¬ (s < 0), P.mass s
      = P.mass 0 := by
    have hset : (S.filter fun s => ¬ (0 < s)).filter (fun s => ¬ (s < 0))
        = S.filter fun s => s = 0 := by
      ext x
      simp only [Finset.mem_filter, not_lt]
      constructor
      · rintro ⟨⟨hx, hle⟩, hge⟩; exact ⟨hx, le_antisymm hle hge⟩
      · rintro ⟨hx, rfl⟩; exact ⟨⟨hx, le_refl 0⟩, le_refl 0⟩
    rw [hset]
    by_cases h0 : (0 : ℝ) ∈ S
    · have hsing : S.filter (fun s => s = 0) = {0} := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_singleton]
        exact ⟨fun h => h.2, fun h => ⟨h ▸ h0, h⟩⟩
      rw [hsing, Finset.sum_singleton]
    · have hemp : S.filter (fun s => s = 0) = ∅ := by
        ext x
        simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
        rintro hx rfl
        exact h0 hx
      rw [hemp, Finset.sum_empty, hS] at *
      exact (Finsupp.notMem_support_iff.1 h0).symm
  rw [h2, h3, h4, h5] at h1
  linarith

/-- The finite Schoenberg--Edrei data reconstructed from a parameter measure. -/
def toFiniteEdrei : FiniteEdrei where
  gamma := P.mass 0
  alpha := P.alphaOf
  beta := P.betaOf
  gamma_nonneg := P.nonneg 0
  alpha_pos := fun _ ha => P.mem_alphaOf_pos ha
  beta_pos := fun _ hb => P.mem_betaOf_pos hb
  normalized := by rw [P.alphaOf_sum, P.betaOf_sum]; exact P.total_split

/-- The reconstruction is exact: the parameter measure of the reconstructed symbol is the measure
one started from.  This is `eq:tau-Edrei` read backwards. -/
theorem tau_toFiniteEdrei : P.toFiniteEdrei.tau = P.mass := by
  ext x
  rcases lt_trichotomy x 0 with hx | hx | hx
  · have ha : P.toFiniteEdrei.alpha.count x = 0 :=
      Multiset.count_eq_zero_of_notMem fun h => absurd (P.mem_alphaOf_pos h) (not_lt.2 hx.le)
    have hb : P.toFiniteEdrei.beta.count (-x) = P.mult x := P.count_betaOf hx
    rw [FiniteEdrei.tau_apply, ite_eq_right hx.ne, ha, hb, P.mass_eq_mult hx.ne, abs_of_neg hx]
    push_cast
    ring
  · subst hx
    exact P.toFiniteEdrei.tau_apply_zero
  · have ha : P.toFiniteEdrei.alpha.count x = P.mult x := P.count_alphaOf hx
    have hb : P.toFiniteEdrei.beta.count (-x) = 0 :=
      Multiset.count_eq_zero_of_notMem fun h =>
        absurd (P.mem_betaOf_pos h) (not_lt.2 (neg_nonpos.2 hx.le))
    rw [FiniteEdrei.tau_apply, ite_eq_right hx.ne', ha, hb, P.mass_eq_mult hx.ne', abs_of_pos hx]
    push_cast
    ring

end ParamMeasure

/-- `thm:spectral-image`(3) ⟹ (1) for a finitely supported parameter measure: `τ` is realized by
a normalized Schoenberg--Edrei symbol `f`, with `f(0) = 1`, with `τ` recovered from `f` by
`eq:tau-Edrei`, and with `-f'/f = ∫dτ(s)/(1-su)` wherever the factors do not vanish. -/
theorem exists_finiteEdrei (P : ParamMeasure) :
    ∃ E : FiniteEdrei, E.tau = P.mass ∧ E.symbol 0 = 1 ∧
      ∀ u : ℂ, (∀ a ∈ E.alpha, 1 - (a : ℂ) * u ≠ 0) → (∀ b ∈ E.beta, 1 + (b : ℂ) * u ≠ 0) →
        -logDeriv E.symbol u = kernelOf P.mass u :=
  ⟨P.toFiniteEdrei, P.tau_toFiniteEdrei, P.toFiniteEdrei.symbol_zero, fun u ha hb => by
    rw [P.toFiniteEdrei.neg_logDeriv_symbol ha hb, FiniteEdrei.kernelK_eq_kernelOf,
      P.tau_toFiniteEdrei]⟩

/-! ### `cor:tau-duality`: Edrei reflection -/

namespace FiniteEdrei

/-- Edrei reflection `eq:reflection` on the finite data: it interchanges `{αᵢ}` with `{βⱼ}` and
fixes `γ`.  The normalization `γ + Σαᵢ + Σβⱼ = 1` is symmetric in the two families, so the
reflected data is again a normalized Schoenberg--Edrei datum. -/
def reflect (E : FiniteEdrei) : FiniteEdrei where
  gamma := E.gamma
  alpha := E.beta
  beta := E.alpha
  gamma_nonneg := E.gamma_nonneg
  alpha_pos := E.beta_pos
  beta_pos := E.alpha_pos
  normalized := by linarith [E.normalized]

@[simp] theorem reflect_gamma (E : FiniteEdrei) : E.reflect.gamma = E.gamma := rfl

@[simp] theorem reflect_alpha (E : FiniteEdrei) : E.reflect.alpha = E.beta := rfl

@[simp] theorem reflect_beta (E : FiniteEdrei) : E.reflect.beta = E.alpha := rfl

@[simp] theorem reflect_reflect (E : FiniteEdrei) : E.reflect.reflect = E := rfl

theorem count_alpha_eq_zero (E : FiniteEdrei) {s : ℝ} (hs : s ≤ 0) : E.alpha.count s = 0 :=
  Multiset.count_eq_zero_of_notMem fun h => absurd (E.alpha_pos s h) (not_lt.2 hs)

theorem count_beta_eq_zero (E : FiniteEdrei) {s : ℝ} (hs : s ≤ 0) : E.beta.count s = 0 :=
  Multiset.count_eq_zero_of_notMem fun h => absurd (E.beta_pos s h) (not_lt.2 hs)

/-- On the positive axis only the numerator parameters contribute to `eq:tau-Edrei`. -/
theorem tau_apply_of_pos (E : FiniteEdrei) {s : ℝ} (hs : 0 < s) :
    E.tau s = (E.alpha.count s : ℝ) * s := by
  rw [tau_apply, ite_eq_right hs.ne', E.count_beta_eq_zero (neg_nonpos.2 hs.le)]
  push_cast
  ring

/-- Pointwise form of `cor:tau-duality`: reflecting the data reflects the parameter measure. -/
theorem tau_reflect_apply (E : FiniteEdrei) (s : ℝ) : E.reflect.tau s = E.tau (-s) := by
  rw [tau_apply, tau_apply]
  simp only [reflect_gamma, reflect_alpha, reflect_beta, neg_neg, neg_eq_zero]
  ring

/-- `cor:tau-duality`: `τ_{f^∨} = (-s)_# τ_f`. -/
theorem tau_reflect (E : FiniteEdrei) :
    E.reflect.tau = Finsupp.mapDomain (fun s : ℝ => -s) E.tau := by
  ext s
  have h := Finsupp.mapDomain_apply_of_injective (f := fun s : ℝ => -s)
    (fun a b hab => by simpa using hab) E.tau (-s)
  rw [neg_neg] at h
  rw [tau_reflect_apply]
  exact h.symm

/-- The symmetry clause of `cor:tau-duality`, at the level of the finite data: `τ_f` is symmetric
about the origin exactly when the two parameter families coincide. -/
theorem tau_reflect_eq_iff (E : FiniteEdrei) : E.reflect.tau = E.tau ↔ E.alpha = E.beta := by
  constructor
  · intro h
    refine Multiset.ext.2 fun a => ?_
    rcases le_or_gt a 0 with ha | ha
    · rw [E.count_alpha_eq_zero ha, E.count_beta_eq_zero ha]
    · have h1 : E.reflect.tau a = E.tau a := by rw [h]
      rw [E.reflect.tau_apply_of_pos ha, E.tau_apply_of_pos ha, reflect_alpha] at h1
      exact_mod_cast (mul_right_cancel₀ ha.ne' h1).symm
  · intro h
    ext s
    rw [tau_apply, tau_apply]
    simp only [reflect_gamma, reflect_alpha, reflect_beta, h]

/-- The symmetry clause in pushforward form. -/
theorem mapDomain_neg_tau_eq_iff (E : FiniteEdrei) :
    Finsupp.mapDomain (fun s : ℝ => -s) E.tau = E.tau ↔ E.alpha = E.beta := by
  rw [← tau_reflect, tau_reflect_eq_iff]

end FiniteEdrei

/-! ### `thm:spectral-image`(2) ⟹ (3): the reduction from a canonical representation -/

/-- Poles bounded away from the origin turn the Herglotz integrability condition
`Σ c_λ/(λ²+1) < ∞` into summability of the parameter masses `c_λ/λ²`, with the explicit bound
`Σ c_λ/λ² ≤ (1 + δ^{-2}) Σ c_λ/(λ²+1)`. -/
theorem summable_mass_of_summable_herglotz {ι : Type*} {c lam : ι → ℝ} {delta : ℝ}
    (hdelta : 0 < delta) (hc : ∀ i, 0 ≤ c i) (hlam : ∀ i, delta ≤ |lam i|)
    (h : Summable fun i => c i / (lam i ^ 2 + 1)) :
    Summable (fun i => c i / lam i ^ 2) ∧
      ∑' i, c i / lam i ^ 2 ≤ (1 + (delta ^ 2)⁻¹) * ∑' i, c i / (lam i ^ 2 + 1) := by
  have hd2 : (0 : ℝ) < delta ^ 2 := by positivity
  have hl2 : ∀ i, delta ^ 2 ≤ lam i ^ 2 := by
    intro i
    have h1 := hlam i
    have h2 := abs_nonneg (lam i)
    nlinarith [sq_abs (lam i)]
  have hbound : ∀ i, c i / lam i ^ 2 ≤ (1 + (delta ^ 2)⁻¹) * (c i / (lam i ^ 2 + 1)) := by
    intro i
    have hlpos : (0 : ℝ) < lam i ^ 2 := lt_of_lt_of_le hd2 (hl2 i)
    have hlne : lam i ≠ 0 := fun hz => by simp [hz] at hlpos
    have h1 : (0 : ℝ) < lam i ^ 2 + 1 := by linarith
    rw [← sub_nonneg]
    have heq : (1 + (delta ^ 2)⁻¹) * (c i / (lam i ^ 2 + 1)) - c i / lam i ^ 2
        = c i * (lam i ^ 2 - delta ^ 2) / (delta ^ 2 * ((lam i ^ 2 + 1) * lam i ^ 2)) := by
      field_simp
      ring
    rw [heq]
    exact div_nonneg (mul_nonneg (hc i) (by linarith [hl2 i])) (by positivity)
  have hsum : Summable fun i => c i / lam i ^ 2 :=
    Summable.of_nonneg_of_le (fun i => div_nonneg (hc i) (sq_nonneg _)) hbound (h.mul_left _)
  refine ⟨hsum, ?_⟩
  calc ∑' i, c i / lam i ^ 2
      ≤ ∑' i, (1 + (delta ^ 2)⁻¹) * (c i / (lam i ^ 2 + 1)) :=
        hsum.tsum_le_tsum hbound (h.mul_left _)
    _ = (1 + (delta ^ 2)⁻¹) * ∑' i, c i / (lam i ^ 2 + 1) := tsum_mul_left

/-- Kernel regularization.  With a pole `λ ≠ 0` and `s = 1/λ`, the regularized Herglotz kernel
`1/(λ-u) - 1/λ` weighted by `c` is exactly `u` times the `eq:parameter-measure` kernel
`(c/λ²)/(1-su)`; the atom sits at `s = 1/λ` and carries mass `c/λ²`. -/
theorem herglotz_kernel_eq {lam : ℝ} (hlam : lam ≠ 0) (c : ℝ) {u : ℂ}
    (hu : (lam : ℂ) - u ≠ 0) :
    (c : ℂ) * (1 / ((lam : ℂ) - u) - 1 / (lam : ℂ))
      = u * (((c / lam ^ 2 : ℝ) : ℂ) / (1 - ((1 / lam : ℝ) : ℂ) * u)) := by
  have hl : (lam : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hlam
  have hden : (1 : ℂ) - ((1 / lam : ℝ) : ℂ) * u = ((lam : ℂ) - u) / (lam : ℂ) := by
    push_cast
    field_simp
  rw [hden]
  push_cast
  field_simp
  ring

/-- `R(0) = 0` removes the additive constant from the regularized representation. -/
theorem herglotz_const_eq_zero {ι : Type*} [Fintype ι] {R : ℂ → ℂ} {kappa gam : ℂ} {c lam : ι → ℝ}
    (hrep : ∀ u : ℂ, (∀ i, (lam i : ℂ) ≠ u) →
      R u = kappa + gam * u + ∑ i, (c i : ℂ) * (1 / ((lam i : ℂ) - u) - 1 / (lam i : ℂ)))
    (hlam : ∀ i, lam i ≠ 0) (hR0 : R 0 = 0) : kappa = 0 := by
  have h := hrep 0 fun i => Complex.ofReal_ne_zero.2 (hlam i)
  rw [hR0] at h
  simpa using h.symm

/-- The parameter measure assembled from finitely many poles: mass `γ` at the origin, and mass
`c_λ/λ²` at `s = 1/λ`.  This is the substitution `s = 1/λ` of `eq:parameter-measure`. -/
def massOfPoles {ι : Type*} [Fintype ι] (gam : ℝ) (c lam : ι → ℝ) : ℝ →₀ ℝ :=
  Finsupp.single 0 gam + ∑ i, Finsupp.single (1 / lam i) (c i / lam i ^ 2)

section Poles

variable {ι : Type*} [Fintype ι] {gam : ℝ} {c lam : ι → ℝ}

theorem massOfPoles_apply (s : ℝ) :
    massOfPoles gam c lam s
      = (if (0 : ℝ) = s then gam else 0) + ∑ i, if 1 / lam i = s then c i / lam i ^ 2 else 0 := by
  classical
  simp [massOfPoles, Finsupp.single_apply]

theorem massOfPoles_zero (hlam : ∀ i, lam i ≠ 0) : massOfPoles gam c lam 0 = gam := by
  rw [massOfPoles_apply, ite_eq_left rfl, Finset.sum_eq_zero, add_zero]
  exact fun i _ => ite_eq_right (one_div_ne_zero (hlam i))

theorem massOfPoles_pole (hlam : ∀ i, lam i ≠ 0) (hinj : Function.Injective lam) (j : ι) :
    massOfPoles gam c lam (1 / lam j) = c j / lam j ^ 2 := by
  classical
  rw [massOfPoles_apply, ite_eq_right (fun h => one_div_ne_zero (hlam j) h.symm), zero_add,
    Finset.sum_eq_single j (fun i _ hij => ite_eq_right fun h => ?_)
      (fun h => absurd (Finset.mem_univ j) h),
    ite_eq_left rfl]
  exact hij (hinj (inv_injective (by simpa only [one_div] using h)))

theorem massOfPoles_nonneg (hgam : 0 ≤ gam) (hc : ∀ i, 0 ≤ c i) (s : ℝ) :
    0 ≤ massOfPoles gam c lam s := by
  rw [massOfPoles_apply]
  refine add_nonneg ?_ (Finset.sum_nonneg fun i _ => ?_)
  · split_ifs
    · exact hgam
    · exact le_rfl
  · split_ifs
    · exact div_nonneg (hc i) (sq_nonneg _)
    · exact le_rfl

/-- Quantization transports through `s = 1/λ`: `eq:residue-quantization` says `c_λ = n|λ|`, and
then the mass `c_λ/λ² = n/|λ| = n|s|`. -/
theorem massOfPoles_quantized (hlam : ∀ i, lam i ≠ 0) (hinj : Function.Injective lam)
    (hquant : ∀ i, ∃ n : ℕ, c i = n * |lam i|) (s : ℝ) (hs : s ≠ 0) :
    ∃ n : ℕ, massOfPoles gam c lam s = n * |s| := by
  classical
  by_cases hex : ∃ j, s = 1 / lam j
  · obtain ⟨j, rfl⟩ := hex
    obtain ⟨n, hn⟩ := hquant j
    refine ⟨n, ?_⟩
    have hab : |lam j| ≠ 0 := abs_ne_zero.2 (hlam j)
    rw [massOfPoles_pole hlam hinj j, hn, abs_div, abs_one, ← sq_abs (lam j)]
    field_simp
  · simp only [not_exists] at hex
    refine ⟨0, ?_⟩
    rw [massOfPoles_apply, ite_eq_right (fun h => hs h.symm), zero_add,
      Finset.sum_eq_zero fun i _ => ite_eq_right fun h => hex i h.symm, Nat.cast_zero, zero_mul]

theorem massOfPoles_total :
    (massOfPoles gam c lam).sum (fun _ m => m) = gam + ∑ i, c i / lam i ^ 2 := by
  rw [massOfPoles, Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
    Finsupp.sum_single_index rfl, ← Finsupp.sum_finsetSum_index (fun _ => rfl) (fun _ _ _ => rfl)]
  exact congrArg _ (Finset.sum_congr rfl fun i _ => Finsupp.sum_single_index rfl)

theorem kernelOf_massOfPoles (u : ℂ) :
    kernelOf (massOfPoles gam c lam) u
      = (gam : ℂ) + ∑ i, ((c i / lam i ^ 2 : ℝ) : ℂ) / (1 - ((1 / lam i : ℝ) : ℂ) * u) := by
  have h0 : ∀ s : ℝ, ((0 : ℝ) : ℂ) / (1 - (s : ℂ) * u) = 0 := by intro s; simp
  have hadd : ∀ s m₁ m₂ : ℝ, ((m₁ + m₂ : ℝ) : ℂ) / (1 - (s : ℂ) * u)
      = ((m₁ : ℝ) : ℂ) / (1 - (s : ℂ) * u) + ((m₂ : ℝ) : ℂ) / (1 - (s : ℂ) * u) := by
    intro s m₁ m₂
    push_cast
    ring
  rw [kernelOf, massOfPoles, Finsupp.sum_add_index' h0 hadd, Finsupp.sum_single_index (h0 0),
    ← Finsupp.sum_finsetSum_index h0 hadd]
  congr 1
  · simp
  · exact Finset.sum_congr rfl fun i _ => Finsupp.sum_single_index (h0 _)

/-- The germ of `massOfPoles` is exactly the regularized Herglotz sum: this is the substitution
`s = 1/λ` carried through `eq:parameter-measure`. -/
theorem pickOf_massOfPoles_eq (hlam : ∀ i, lam i ≠ 0) {u : ℂ} (hu : ∀ i, (lam i : ℂ) ≠ u) :
    pickOf (massOfPoles gam c lam) u
      = (gam : ℂ) * u + ∑ i, (c i : ℂ) * (1 / ((lam i : ℂ) - u) - 1 / (lam i : ℂ)) := by
  rw [pickOf, kernelOf_massOfPoles, mul_add, Finset.mul_sum]
  congr 1
  · exact mul_comm _ _
  · exact Finset.sum_congr rfl fun i _ =>
      (herglotz_kernel_eq (hlam i) (c i) (sub_ne_zero.2 (hu i))).symm

/-- `R'(0) = γ + Σ c_λ/λ²`: the regularized kernel `1/(λ-u) - 1/λ` vanishes at `u = 0` and has
derivative `1/λ²` there. -/
theorem hasDerivAt_herglotz_zero {R : ℂ → ℂ} (hlam : ∀ i, lam i ≠ 0)
    (hrep : ∀ u : ℂ, (∀ i, (lam i : ℂ) ≠ u) →
      R u = (gam : ℂ) * u + ∑ i, (c i : ℂ) * (1 / ((lam i : ℂ) - u) - 1 / (lam i : ℂ))) :
    HasDerivAt R ((gam : ℂ) + ∑ i, ((c i / lam i ^ 2 : ℝ) : ℂ)) 0 := by
  have hopen : IsOpen (Set.range fun i => ((lam i : ℝ) : ℂ))ᶜ :=
    (Set.finite_range _).isClosed.isOpen_compl
  have hmem : (0 : ℂ) ∈ (Set.range fun i => ((lam i : ℝ) : ℂ))ᶜ := by
    simp only [Set.mem_compl_iff, Set.mem_range, not_exists]
    exact fun i h => hlam i (by exact_mod_cast h)
  have heq : R =ᶠ[𝓝 (0 : ℂ)]
      fun u : ℂ => (gam : ℂ) * u + ∑ i, (c i : ℂ) * (1 / ((lam i : ℂ) - u) - 1 / (lam i : ℂ)) := by
    filter_upwards [hopen.mem_nhds hmem] with u hu
    exact hrep u fun i h => hu ⟨i, h⟩
  have h1 : HasDerivAt (fun u : ℂ => (gam : ℂ) * u) (gam : ℂ) 0 := by
    simpa using (hasDerivAt_id (0 : ℂ)).const_mul ((gam : ℝ) : ℂ)
  have h2 : ∀ i : ι, HasDerivAt
      (fun u : ℂ => (c i : ℂ) * (1 / ((lam i : ℂ) - u) - 1 / (lam i : ℂ)))
      (((c i / lam i ^ 2 : ℝ) : ℂ)) 0 := by
    intro i
    have hl : ((lam i : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (hlam i)
    have hsub : HasDerivAt (fun u : ℂ => ((lam i : ℝ) : ℂ) - u) (-1) 0 :=
      HasDerivAt.const_sub _ (hasDerivAt_id' (x := (0 : ℂ)))
    have hinv : HasDerivAt (fun u : ℂ => (((lam i : ℝ) : ℂ) - u)⁻¹)
        (1 / ((lam i : ℝ) : ℂ) ^ 2) 0 := by
      have h := hsub.fun_inv (by simpa using hl)
      simpa using h
    have hbase : HasDerivAt
        (fun u : ℂ => ((c i : ℝ) : ℂ) * ((((lam i : ℝ) : ℂ) - u)⁻¹ - (((lam i : ℝ) : ℂ))⁻¹))
        (((c i : ℝ) : ℂ) * (1 / ((lam i : ℝ) : ℂ) ^ 2)) 0 :=
      (hinv.sub_const _).const_mul _
    rw [show ((c i / lam i ^ 2 : ℝ) : ℂ) = ((c i : ℝ) : ℂ) * (1 / ((lam i : ℝ) : ℂ) ^ 2) by
      push_cast; ring]
    simpa only [one_div] using hbase
  exact (h1.add (HasDerivAt.fun_sum fun i _ => h2 i)).congr_of_eventuallyEq heq

end Poles

/-- `thm:spectral-image`(2) ⟹ (3), for finitely many poles.

Two classical inputs are hypotheses rather than proofs, because Mathlib carries neither: the
canonical (Herglotz--Nevanlinna) representation of a Pick function, and the reflection lemma that
forces the representing measure of a Pick function with meromorphic continuation to be purely
atomic and carried by the poles.  Both enter through `hrep`, which asserts the already-regularized
representation with poles `λ_i`, residues `-c_i` and constant term removed by `R(0) = 0`.

Everything downstream of them is proved: the poles are transported to atoms at `s = 1/λ` carrying
mass `c_λ/λ²`; `eq:residue-quantization` at `λ` becomes quantization at `s`; `R'(0) = 1` becomes
the normalization `γ + Σ c_λ/λ² = 1`; and `R` agrees with the `eq:parameter-measure` germ of the
resulting parameter measure off the poles.

`hrep` is discharged rather than assumed downstream: `HerglotzReduction.three_of_two_of_pick`
proves it from clause (2) as the paper states it, and `HerglotzInfinite` does the same at
countably many poles, where the parameter measure is an honest `Measure ℝ` rather than a
finitely supported mass function. -/
theorem three_of_two {ι : Type*} [Fintype ι] {R : ℂ → ℂ} {gam delta : ℝ} {c lam : ι → ℝ}
    (hgam : 0 ≤ gam) (hdelta : 0 < delta) (hc : ∀ i, 0 < c i) (hlam : ∀ i, delta ≤ |lam i|)
    (hinj : Function.Injective lam) (hquant : ∀ i, ∃ n : ℕ, c i = n * |lam i|)
    (hrep : ∀ u : ℂ, (∀ i, (lam i : ℂ) ≠ u) →
      R u = (gam : ℂ) * u + ∑ i, (c i : ℂ) * (1 / ((lam i : ℂ) - u) - 1 / (lam i : ℂ)))
    (hR1 : HasDerivAt R 1 0) :
    ∃ P : ParamMeasure, P.mass 0 = gam ∧ (∀ i, P.mass (1 / lam i) = c i / lam i ^ 2) ∧
      gam + ∑ i, c i / lam i ^ 2 = 1 ∧
      ∀ u : ℂ, (∀ i, (lam i : ℂ) ≠ u) → R u = pickOf P.mass u := by
  have hl0 : ∀ i, lam i ≠ 0 := fun i hz => by
    have h := hlam i
    rw [hz, abs_zero] at h
    linarith
  have htot := (hasDerivAt_herglotz_zero hl0 hrep).unique hR1
  have htotal : gam + ∑ i, c i / lam i ^ 2 = 1 := by
    have hcast : (((gam + ∑ i, c i / lam i ^ 2 : ℝ)) : ℂ) = ((1 : ℝ) : ℂ) := by
      push_cast
      push_cast at htot
      exact htot
    exact_mod_cast hcast
  refine ⟨⟨massOfPoles gam c lam, massOfPoles_nonneg hgam fun i => (hc i).le,
    fun s hs => massOfPoles_quantized hl0 hinj hquant s hs,
    by rw [massOfPoles_total]; exact htotal⟩,
    massOfPoles_zero hl0, fun i => massOfPoles_pole hl0 hinj i, htotal, fun u hu => ?_⟩
  rw [pickOf_massOfPoles_eq hl0 hu]
  exact hrep u hu

/-- The hypothesis bundle of `three_of_two` is satisfiable.  The symbol `f(u) = e^{-u/2}(1-u/2)`
has germ `R(u) = u/2 + 2/(2-u) - 1`, whose only pole is `λ = 2` with residue `-2`; `three_of_two`
applied to it returns the parameter measure `½δ₀ + ½δ_{1/2}`. -/
theorem three_of_two_witness :
    ∃ P : ParamMeasure, P.mass 0 = 1 / 2 ∧ P.mass (1 / 2) = 1 / 2 := by
  have habs : |(2 : ℝ)| = 2 := abs_of_nonneg (by norm_num)
  have hderiv : HasDerivAt (fun u : ℂ => u / 2 + 2 / (2 - u) - 1) 1 0 := by
    have h1 : HasDerivAt (fun u : ℂ => u / 2) (1 / 2) 0 :=
      (hasDerivAt_id' (x := (0 : ℂ))).div_const 2
    have hs : HasDerivAt (fun u : ℂ => (2 : ℂ) - u) (-1) 0 :=
      HasDerivAt.const_sub _ (hasDerivAt_id' (x := (0 : ℂ)))
    have hi : HasDerivAt (fun u : ℂ => ((2 : ℂ) - u)⁻¹) (1 / 4) 0 := by
      exact (hs.fun_inv (by norm_num)).congr_deriv (by norm_num)
    have h2 : HasDerivAt (fun u : ℂ => (2 : ℂ) / (2 - u)) (1 / 2) 0 := by
      have he : (fun u : ℂ => (2 : ℂ) / (2 - u)) = fun u : ℂ => (2 : ℂ) * ((2 - u)⁻¹) := by
        funext u
        rw [div_eq_mul_inv]
      rw [he]
      exact (hi.const_mul (2 : ℂ)).congr_deriv (by norm_num)
    exact ((h1.add h2).sub_const (1 : ℂ)).congr_deriv (by norm_num)
  have hrep : ∀ u : ℂ, (∀ _ : Unit, ((2 : ℝ) : ℂ) ≠ u) →
      (fun u : ℂ => u / 2 + 2 / (2 - u) - 1) u = ((1 / 2 : ℝ) : ℂ) * u
        + ∑ _i : Unit, ((2 : ℝ) : ℂ) * (1 / (((2 : ℝ) : ℂ) - u) - 1 / ((2 : ℝ) : ℂ)) := by
    intro u hu
    have h2 : (2 : ℂ) - u ≠ 0 := sub_ne_zero.2 (by simpa using hu ())
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_unit, one_smul]
    push_cast
    field_simp
    ring
  obtain ⟨P, h0, hp, -, -⟩ := three_of_two (ι := Unit)
    (R := fun u : ℂ => u / 2 + 2 / (2 - u) - 1) (gam := 1 / 2) (delta := 2)
    (c := fun _ => 2) (lam := fun _ => 2) (by norm_num) (by norm_num)
    (fun _ => by norm_num) (fun _ => habs.ge)
    (fun a b _ => Subsingleton.elim a b) (fun _ => ⟨1, by rw [habs]; norm_num⟩) hrep hderiv
  exact ⟨P, h0, by rw [hp ()]; norm_num⟩

end

end EdreiRecon
