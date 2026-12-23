/-
# Schoenberg--Edrei symbols with finitely many parameters

Formalizes `shields-2026-edrei-spectral-classification.tex`, §2 «Schoenberg--Edrei
symbols, pencils, and principal results» (`sec:setup-main`, `subsec:setup-symbols`),
together with the involution of §4 `subsec:dual-symbol` (`eq:dual-def`).

The symbol `eq:SE-symbol` is built from a rate `γ` and two *lists* of parameters,
so the products `∏(1+α_i z)` and `∏(1-β_j z)` are finite and no convergence
question arises; the exponential factor is the formal `PowerSeries.exp`, which
needs a `ℚ`-algebra and is carried in its own section.  What is proved:

* `SESymbol.constantCoeff_series` — `d_0 = 1` (`eq:SE-symbol`).
* `SESymbol.coeff_one_series` — `d_1 = γ + ∑ α_i + ∑ β_j`, the value used after
  `eq:hchi`.
* `hSeries_eq_one_sub_evalNegHom` — the reflected symbol `f(t) = D(-t)` of
  `eq:fAC` has `[t^n]f = (-1)^n d_n`, and `1 - f` is exactly the series `hSeries`
  of `Base/PencilRecurrence.lean`.  The reflection is an involution.
* `SESymbol.evalNegHom_series_mul_denomC` — `f = A/C` in the form `f C = A` with
  `A`, `C` the finite products of `eq:fAC`.
* `fp_mul_hpSeries_iff` and `pencilInv_mul_hpSeries` — `eq:Hp`: the two
  descriptions of the pencil, `F_p(1 - p(1-f)) = 1` and `F_p H_p = C` with
  `H_p = (1-p)C + pA`, are equivalent, and the pencil of `Base/PencilRecurrence`
  satisfies the second.
* `SESymbol.dual_series_mul_evalNegHom_series` — `eq:dual-def`: the symbol built
  from `(γ, β, α)` is `1/D(-z)`.  `SESymbol.dual_dual` is involutivity and
  `SESymbol.coeff_one_dual_series` is the preservation of `d_1`.
* `SymbolOrder.isNonrational_iff_forall_hookPos` — the order-theoretic half of
  `cor:hierarchy-retention`: nonrationality is exactly the assertion that the
  hook condition of `thm:classification`(1) holds at every `n, k ≥ 1`.  The hook
  criterion itself is not formalized.

Sorry-free.
-/
import EdreiClass.Base

open scoped BigOperators
open PowerSeries

namespace EdreiClass

/-! ### A coefficient helper -/

section Helpers

variable {R : Type*} [CommRing R]

/-- The `t^1` coefficient of a product. -/
theorem coeff_one_mul_eq (f g : PowerSeries R) :
    coeff 1 (f * g)
      = constantCoeff f * coeff 1 g + coeff 1 f * constantCoeff g := by
  rw [PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun a b => coeff a f * coeff b g) 1,
    Finset.sum_range_succ, Finset.sum_range_one]
  simp [PowerSeries.coeff_zero_eq_constantCoeff_apply]

/-- A list of series each with constant coefficient `1` has product with constant
coefficient `1`. -/
theorem constantCoeff_listProd_one (L : List (PowerSeries R))
    (h : ∀ f ∈ L, constantCoeff f = 1) : constantCoeff L.prod = 1 := by
  induction L with
  | nil => simp
  | cons g t ih =>
      rw [List.prod_cons, map_mul, h g (by simp),
        ih fun f hf => h f (by simp [hf]), one_mul]

/-- For such a list the `t^1` coefficient of the product is the sum of the `t^1`
coefficients. -/
theorem coeff_one_listProd (L : List (PowerSeries R))
    (h : ∀ f ∈ L, constantCoeff f = 1) :
    coeff 1 L.prod = (L.map fun f => coeff 1 f).sum := by
  induction L with
  | nil => simp
  | cons g t ih =>
      have ht : ∀ f ∈ t, constantCoeff f = 1 := fun f hf => h f (by simp [hf])
      rw [List.prod_cons, coeff_one_mul_eq, h g (by simp), ih ht,
        constantCoeff_listProd_one t ht, List.map_cons, List.sum_cons]
      ring

private theorem sum_map_neg (l : List R) : (l.map fun a => -a).sum = -l.sum := by
  induction l with
  | nil => simp
  | cons a t ih => rw [List.map_cons, List.sum_cons, List.sum_cons, ih, neg_add]

/-- The reflection `f(z) ↦ f(-z)` fixes constants. -/
theorem evalNegHom_C (a : R) :
    evalNegHom (PowerSeries.C a) = PowerSeries.C a := by
  ext n
  rw [evalNegHom, coeff_rescale, PowerSeries.coeff_C]
  split_ifs with h
  · rw [h, pow_zero, one_mul]
  · rw [mul_zero]

/-- The reflection `f(z) ↦ f(-z)` is an involution. -/
theorem evalNegHom_evalNegHom (f : PowerSeries R) :
    evalNegHom (evalNegHom f) = f := by
  rw [evalNegHom, rescale_rescale, neg_mul_neg, one_mul, rescale_one,
    RingHom.id_apply]

/-- Paper `eq:fAC` at the level of coefficients: `[t^n]D(-t) = (-1)^n d_n`. -/
theorem coeff_evalNegHom (f : PowerSeries R) (n : ℕ) :
    coeff n (evalNegHom f) = (-1) ^ n * coeff n f := by
  rw [evalNegHom, coeff_rescale]

end Helpers

/-! ### The finite linear products of `eq:SE-symbol` and `eq:fAC` -/

section LinProd

variable {R : Type*} [CommRing R]

/-- `∏_i (1 + a_i X)`. -/
noncomputable def linProd (l : List R) : PowerSeries R :=
  (l.map fun a => 1 + PowerSeries.C a * (X : PowerSeries R)).prod

/-- `∏_i (1 - a_i X)`. -/
noncomputable def linProdNeg (l : List R) : PowerSeries R :=
  (l.map fun a => 1 - PowerSeries.C a * (X : PowerSeries R)).prod

private theorem constantCoeff_lin (a : R) :
    constantCoeff (1 + PowerSeries.C a * (X : PowerSeries R)) = 1 := by simp

private theorem constantCoeff_linNeg (a : R) :
    constantCoeff (1 - PowerSeries.C a * (X : PowerSeries R)) = 1 := by simp

private theorem coeff_one_lin (a : R) :
    coeff 1 (1 + PowerSeries.C a * (X : PowerSeries R)) = a := by
  simp

private theorem coeff_one_linNeg (a : R) :
    coeff 1 (1 - PowerSeries.C a * (X : PowerSeries R)) = -a := by
  simp

@[simp] theorem constantCoeff_linProd (l : List R) :
    constantCoeff (linProd l) = 1 := by
  refine constantCoeff_listProd_one _ fun f hf => ?_
  obtain ⟨a, _, rfl⟩ := List.mem_map.mp hf
  exact constantCoeff_lin a

@[simp] theorem constantCoeff_linProdNeg (l : List R) :
    constantCoeff (linProdNeg l) = 1 := by
  refine constantCoeff_listProd_one _ fun f hf => ?_
  obtain ⟨a, _, rfl⟩ := List.mem_map.mp hf
  exact constantCoeff_linNeg a

theorem coeff_one_linProd (l : List R) : coeff 1 (linProd l) = l.sum := by
  rw [linProd, coeff_one_listProd _ (by
      intro f hf
      obtain ⟨a, _, rfl⟩ := List.mem_map.mp hf
      exact constantCoeff_lin a), List.map_map]
  have : ((fun f => coeff 1 f) ∘ fun a : R => 1 + PowerSeries.C a * (X : PowerSeries R))
      = fun a : R => a := by
    funext a; exact coeff_one_lin a
  rw [this]
  simp

theorem coeff_one_linProdNeg (l : List R) : coeff 1 (linProdNeg l) = -l.sum := by
  rw [linProdNeg, coeff_one_listProd _ (by
      intro f hf
      obtain ⟨a, _, rfl⟩ := List.mem_map.mp hf
      exact constantCoeff_linNeg a), List.map_map]
  have : ((fun f => coeff 1 f) ∘ fun a : R => 1 - PowerSeries.C a * (X : PowerSeries R))
      = fun a : R => -a := by
    funext a; exact coeff_one_linNeg a
  rw [this, sum_map_neg]

/-- Reflecting `∏(1 + a_i X)` gives `∏(1 - a_i X)`. -/
theorem evalNegHom_linProd (l : List R) :
    evalNegHom (linProd l) = linProdNeg l := by
  rw [linProd, linProdNeg, map_list_prod, List.map_map]
  refine congrArg List.prod (List.map_congr_left fun a _ => ?_)
  rw [Function.comp_apply, map_add, map_one, map_mul, evalNegHom_C, evalNegHom_X,
    mul_neg, ← sub_eq_add_neg]

/-- Reflecting `∏(1 - a_i X)` gives `∏(1 + a_i X)`. -/
theorem evalNegHom_linProdNeg (l : List R) :
    evalNegHom (linProdNeg l) = linProd l := by
  rw [← evalNegHom_linProd, evalNegHom_evalNegHom]

end LinProd

/-! ### The exponential factor -/

section Exp

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- The factor `e^{γz}` of `eq:SE-symbol`. -/
noncomputable def expSeries (γ : R) : PowerSeries R :=
  rescale γ (PowerSeries.exp R)

@[simp] theorem constantCoeff_expSeries (γ : R) :
    constantCoeff (expSeries γ) = 1 := by
  rw [expSeries, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_rescale,
    pow_zero, one_mul, PowerSeries.coeff_zero_eq_constantCoeff_apply,
    constantCoeff_exp]

@[simp] theorem coeff_one_expSeries (γ : R) : coeff 1 (expSeries γ) = γ := by
  rw [expSeries, coeff_rescale, coeff_exp, pow_one]
  norm_num

/-- `e^{γz} e^{-γz} = 1`. -/
theorem expSeries_mul_neg (γ : R) : expSeries γ * expSeries (-γ) = 1 := by
  rw [expSeries, expSeries, exp_mul_exp_eq_exp_add, add_neg_cancel,
    rescale_zero_apply, constantCoeff_exp, map_one]

/-- Reflecting `e^{γz}` gives `e^{-γz}`. -/
theorem evalNegHom_expSeries (γ : R) :
    evalNegHom (expSeries γ) = expSeries (-γ) := by
  rw [expSeries, expSeries, evalNegHom, rescale_rescale, mul_neg, mul_one]

end Exp

/-! ### The symbol -/

/-- Paper `eq:SE-symbol` — the datum of a Schoenberg--Edrei symbol with finitely
many parameters: the exponential rate `γ`, the numerator parameters `α_i`, and
the denominator parameters `β_j`. -/
structure SESymbol (R : Type*) where
  /-- The exponential rate `γ` of `eq:SE-symbol`. -/
  gamma : R
  /-- The numerator parameters `α_i` of `eq:SE-symbol`. -/
  alpha : List R
  /-- The denominator parameters `β_j` of `eq:SE-symbol`. -/
  beta : List R

namespace SESymbol

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- `A_+(z) = ∏_i (1 + α_i z)` of `eq:SE-symbol`. -/
noncomputable def numerPlus (s : SESymbol R) : PowerSeries R := linProd s.alpha

/-- `C_+(z) = ∏_j (1 - β_j z)` of `eq:SE-symbol`. -/
noncomputable def denomPlus (s : SESymbol R) : PowerSeries R := linProdNeg s.beta

/-- The formal inverse of `C_+`, which is a unit since `C_+(0) = 1`. -/
noncomputable def denomPlusInv (s : SESymbol R) : PowerSeries R :=
  PowerSeries.invOfUnit s.denomPlus 1

omit [Algebra ℚ R] in
theorem denomPlus_mul_inv (s : SESymbol R) : s.denomPlus * s.denomPlusInv = 1 :=
  PowerSeries.mul_invOfUnit _ 1 (by rw [denomPlus, constantCoeff_linProdNeg]; rfl)

/-- Paper `eq:SE-symbol` — the symbol `D(z) = e^{γz} A_+(z)/C_+(z)`. -/
noncomputable def series (s : SESymbol R) : PowerSeries R :=
  expSeries s.gamma * s.numerPlus * s.denomPlusInv

omit [Algebra ℚ R] in
@[simp] theorem constantCoeff_denomPlusInv (s : SESymbol R) :
    constantCoeff s.denomPlusInv = 1 := by
  have h := congrArg constantCoeff s.denomPlus_mul_inv
  rw [map_mul, map_one, denomPlus, constantCoeff_linProdNeg, one_mul] at h
  exact h

omit [Algebra ℚ R] in
theorem coeff_one_denomPlusInv (s : SESymbol R) :
    coeff 1 s.denomPlusInv = s.beta.sum := by
  have h := congrArg (coeff 1) s.denomPlus_mul_inv
  rw [coeff_one_mul_eq, denomPlus, constantCoeff_linProdNeg,
    coeff_one_linProdNeg, constantCoeff_denomPlusInv, PowerSeries.coeff_one,
    ite_eq_right (by omega : ¬ (1 : ℕ) = 0)] at h
  linear_combination h

/-- **Paper `eq:SE-symbol`.**  `d_0 = 1`. -/
@[simp] theorem constantCoeff_series (s : SESymbol R) :
    constantCoeff s.series = 1 := by
  rw [series, map_mul, map_mul, constantCoeff_expSeries, numerPlus,
    constantCoeff_linProd, constantCoeff_denomPlusInv, one_mul, one_mul]

/-- **Paper §2, after `eq:hchi`.**  `d_1 = γ + ∑_i α_i + ∑_j β_j`.  The value is
manifestly symmetric in the two parameter lists, which is the preservation of
`d_1 = -f'(0)` asserted after `eq:dual-def`. -/
theorem coeff_one_series (s : SESymbol R) :
    coeff 1 s.series = s.gamma + s.alpha.sum + s.beta.sum := by
  have hprod : coeff 1 (expSeries s.gamma * s.numerPlus)
      = s.gamma + s.alpha.sum := by
    rw [coeff_one_mul_eq, constantCoeff_expSeries, coeff_one_expSeries, numerPlus,
      constantCoeff_linProd, coeff_one_linProd, one_mul, mul_one]
    ring
  have hc : constantCoeff (expSeries s.gamma * s.numerPlus) = 1 := by
    rw [map_mul, constantCoeff_expSeries, numerPlus, constantCoeff_linProd, one_mul]
  rw [series, coeff_one_mul_eq, hprod, hc, constantCoeff_denomPlusInv,
    coeff_one_denomPlusInv, one_mul, mul_one]
  ring

/-! ### The reflected symbol `f(t) = D(-t)` of `eq:fAC` -/

/-- `A(t) = e^{-γt} ∏_i (1 - α_i t)` of `eq:fAC`. -/
noncomputable def numerA (s : SESymbol R) : PowerSeries R :=
  expSeries (-s.gamma) * linProdNeg s.alpha

/-- `C(t) = ∏_j (1 + β_j t)` of `eq:fAC`. -/
noncomputable def denomC (s : SESymbol R) : PowerSeries R := linProd s.beta

omit [Algebra ℚ R] in
@[simp] theorem constantCoeff_denomC (s : SESymbol R) :
    constantCoeff s.denomC = 1 := by
  rw [denomC, constantCoeff_linProd]

/-- **Paper `eq:fAC`.**  The reflected symbol `f(t) = D(-t)` satisfies `f C = A`
with `A`, `C` the finite products above; this is `f = A/C`, stated so that no
inverse is taken. -/
theorem evalNegHom_series_mul_denomC (s : SESymbol R) :
    evalNegHom s.series * s.denomC = s.numerA := by
  have hden : evalNegHom s.denomPlus = s.denomC := by
    rw [denomPlus, denomC, evalNegHom_linProdNeg]
  have hinv : s.denomC * evalNegHom s.denomPlusInv = 1 := by
    rw [← hden, ← map_mul, s.denomPlus_mul_inv, map_one]
  rw [series, map_mul, map_mul, evalNegHom_expSeries, numerPlus,
    evalNegHom_linProd, numerA]
  calc expSeries (-s.gamma) * linProdNeg s.alpha * evalNegHom s.denomPlusInv * s.denomC
      = expSeries (-s.gamma) * linProdNeg s.alpha
          * (s.denomC * evalNegHom s.denomPlusInv) := by ring
    _ = expSeries (-s.gamma) * linProdNeg s.alpha := by rw [hinv, mul_one]

end SESymbol

/-! ### Agreement with the `hSeries` convention of `Base/PencilRecurrence.lean` -/

section HSeries

variable {R : Type*} [CommRing R]

/-- **Paper `eq:fAC` and `eq:hchi`.**  For a symbol `D` normalized by `d_0 = 1`,
the series `hSeries d` of `Base/PencilRecurrence.lean` — with
`[t^j]h = (-1)^{j+1} d_j` for `j ≥ 1` — is exactly `h = 1 - f` with
`f(t) = D(-t)`.  The two reflection conventions therefore agree. -/
theorem hSeries_eq_one_sub_evalNegHom (F : PowerSeries R)
    (hF : constantCoeff F = 1) :
    hSeries (fun n => coeff n F) = 1 - evalNegHom F := by
  ext j
  rw [coeff_hSeries, map_sub, PowerSeries.coeff_one, coeff_evalNegHom]
  rcases eq_or_ne j 0 with rfl | hj
  · rw [ite_eq_left rfl, ite_eq_left rfl, pow_zero, one_mul,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, hF, sub_self]
  · rw [ite_eq_right hj, ite_eq_right hj, zero_sub, pow_succ]
    ring

end HSeries

/-! ### The pencil identity `eq:Hp` -/

section Hp

variable {R : Type*} [CommRing R]

/-- Paper `eq:Hp` — `H_p(t) = (1-p)C(t) + pA(t)`. -/
noncomputable def hpSeries (p : R) (Cs As : PowerSeries R) : PowerSeries R :=
  (1 - PowerSeries.C p) * Cs + PowerSeries.C p * As

/-- With `f C = A` the pencil denominator factors through `C`:
`H_p = (1 - p(1-f)) C`. -/
theorem hpSeries_eq_mul (p : R) (f Cs As : PowerSeries R) (hfC : f * Cs = As) :
    hpSeries p Cs As = (1 - PowerSeries.C p * (1 - f)) * Cs := by
  rw [hpSeries, ← hfC]; ring

/-- **Paper `eq:Hp`.**  Given `f C = A` and `C(0) = 1`, the two descriptions of
the reciprocal pencil are equivalent: `F_p` inverts `1 - p(1-f)` if and only if
`F_p H_p = C`. -/
theorem fp_mul_hpSeries_iff (p : R) (f Cs As Fs : PowerSeries R)
    (hC : constantCoeff Cs = 1) (hfC : f * Cs = As) :
    Fs * (1 - PowerSeries.C p * (1 - f)) = 1 ↔ Fs * hpSeries p Cs As = Cs := by
  have hCu : Cs * PowerSeries.invOfUnit Cs 1 = 1 :=
    PowerSeries.mul_invOfUnit Cs 1 (by rw [hC]; rfl)
  rw [hpSeries_eq_mul p f Cs As hfC]
  constructor
  · intro h
    rw [← mul_assoc, h, one_mul]
  · intro h
    have h' : Fs * (1 - PowerSeries.C p * (1 - f)) * Cs = 1 * Cs := by
      rw [mul_assoc, h, one_mul]
    calc Fs * (1 - PowerSeries.C p * (1 - f))
        = Fs * (1 - PowerSeries.C p * (1 - f)) * Cs
            * PowerSeries.invOfUnit Cs 1 := by rw [mul_assoc, hCu, mul_one]
      _ = 1 * Cs * PowerSeries.invOfUnit Cs 1 := by rw [h']
      _ = 1 := by rw [one_mul, hCu]

/-- **Paper `eq:Hp`.**  The pencil of `Base/PencilRecurrence.lean` satisfies
`F_p H_p = C`, so the poles of `f` are removable zeros of `F_p`. -/
theorem pencilInv_mul_hpSeries (p : R) (d : ℕ → R) (f Cs As : PowerSeries R)
    (hh : hSeries d = 1 - f) (hC : constantCoeff Cs = 1) (hfC : f * Cs = As) :
    pencilInv p d * hpSeries p Cs As = Cs := by
  refine (fp_mul_hpSeries_iff p f Cs As _ hC hfC).mp ?_
  have hden : pencilDenom p d = 1 - PowerSeries.C p * (1 - f) := by
    rw [pencilDenom, hh]
  rw [← hden, mul_comm]
  exact pencilDenom_mul_pencilInv p d

end Hp

/-- **Paper `eq:Hp`, for the symbol of `eq:SE-symbol`.**  Instantiated at the
finite-parameter symbol: `F_p H_p = C` with `A`, `C` the products of `eq:fAC`. -/
theorem SESymbol.pencilInv_mul_hpSeries {R : Type*} [CommRing R] [Algebra ℚ R]
    (s : SESymbol R) (p : R) :
    pencilInv p (fun n => coeff n s.series) * hpSeries p s.denomC s.numerA
      = s.denomC :=
  EdreiClass.pencilInv_mul_hpSeries p _ (evalNegHom s.series) _ _
    (hSeries_eq_one_sub_evalNegHom s.series s.constantCoeff_series)
    s.constantCoeff_denomC s.evalNegHom_series_mul_denomC

/-! ### The duality involution `eq:dual-def` -/

namespace SESymbol

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- Paper `eq:dual-def` — the dual datum, exchanging the numerator and
denominator parameters and preserving the exponential rate. -/
def dual (s : SESymbol R) : SESymbol R := ⟨s.gamma, s.beta, s.alpha⟩

omit [CommRing R] [Algebra ℚ R] in
/-- **Paper `eq:dual-def`.**  The involution is involutive on parameter data. -/
@[simp] theorem dual_dual (s : SESymbol R) : s.dual.dual = s := rfl

/-- **Paper `eq:dual-def`.**  `D^∨(z) = 1/D(-z)`: the symbol built from
`(γ, β, α)` is the inverse of the reflected symbol built from `(γ, α, β)`.  This
is the statement that the involution exchanges `(α_i)` and `(β_j)` and preserves
`γ`. -/
theorem dual_series_mul_evalNegHom_series (s : SESymbol R) :
    s.dual.series * evalNegHom s.series = 1 := by
  have hb : linProd s.beta * evalNegHom s.denomPlusInv = 1 := by
    have hden : evalNegHom s.denomPlus = linProd s.beta := by
      rw [denomPlus, evalNegHom_linProdNeg]
    rw [← hden, ← map_mul, s.denomPlus_mul_inv, map_one]
  have ha : linProdNeg s.alpha * s.dual.denomPlusInv = 1 := by
    have : s.dual.denomPlus = linProdNeg s.alpha := rfl
    rw [← this]
    exact s.dual.denomPlus_mul_inv
  have hd : s.dual.series
      = expSeries s.gamma * linProd s.beta * s.dual.denomPlusInv := rfl
  have hs : evalNegHom s.series
      = expSeries (-s.gamma) * linProdNeg s.alpha * evalNegHom s.denomPlusInv := by
    rw [series, map_mul, map_mul, evalNegHom_expSeries, numerPlus,
      evalNegHom_linProd]
  rw [hd, hs]
  calc expSeries s.gamma * linProd s.beta * s.dual.denomPlusInv
        * (expSeries (-s.gamma) * linProdNeg s.alpha * evalNegHom s.denomPlusInv)
      = (expSeries s.gamma * expSeries (-s.gamma))
          * (linProd s.beta * evalNegHom s.denomPlusInv)
          * (linProdNeg s.alpha * s.dual.denomPlusInv) := by ring
    _ = 1 := by rw [expSeries_mul_neg, hb, ha, one_mul, one_mul]

/-- **Paper §4, after `eq:dual-def`.**  The involution preserves `d_1`. -/
theorem coeff_one_dual_series (s : SESymbol R) :
    coeff 1 s.dual.series = coeff 1 s.series := by
  rw [coeff_one_series, coeff_one_series]
  change s.gamma + s.beta.sum + s.alpha.sum = s.gamma + s.alpha.sum + s.beta.sum
  ring

end SESymbol

/-! ### Rationality and the hook condition -/

/-- Paper `subsec:setup-symbols` — the order datum of a symbol: the exponential
rate together with the numbers `a`, `b` of numerator and denominator parameters,
counted with multiplicity and allowed to be infinite. -/
structure SymbolOrder where
  /-- The exponential rate `γ ≥ 0`. -/
  gamma : ℝ
  /-- The number `a` of numerator parameters. -/
  a : ℕ∞
  /-- The number `b` of denominator parameters. -/
  b : ℕ∞
  /-- Schoenberg--Edrei symbols have nonnegative rate. -/
  gamma_nonneg : 0 ≤ gamma

namespace SymbolOrder

/-- Paper `cor:hierarchy-retention` — a symbol is rational exactly when `γ = 0`
and both parameter counts are finite. -/
def IsRational (o : SymbolOrder) : Prop := o.gamma = 0 ∧ o.a ≠ ⊤ ∧ o.b ≠ ⊤

/-- Paper `thm:classification`(2) — nonrationality. -/
def IsNonrational (o : SymbolOrder) : Prop := 0 < o.gamma ∨ o.a = ⊤ ∨ o.b = ⊤

/-- Paper `thm:classification`(1) — the hook condition
`γ > 0` or `k ≤ a` or `n ≤ b`, whose truth is the positivity of `Δ_{n,k}`. -/
def HookPos (o : SymbolOrder) (n k : ℕ) : Prop :=
  0 < o.gamma ∨ (k : ℕ∞) ≤ o.a ∨ (n : ℕ∞) ≤ o.b

theorem not_isRational_iff (o : SymbolOrder) : ¬ o.IsRational ↔ o.IsNonrational := by
  rw [IsRational, IsNonrational]
  constructor
  · intro h
    by_contra hc
    push Not at hc
    obtain ⟨h1, h2, h3⟩ := hc
    exact h ⟨le_antisymm h1 o.gamma_nonneg, h2, h3⟩
  · rintro (h | h | h) ⟨h1, h2, h3⟩
    · exact absurd h1 (ne_of_gt h)
    · exact h2 h
    · exact h3 h

/-- **Paper Figure `fig:hook-region`.**  The complement of the hook is the
quadrant `a < k`, `b < n` of a rational symbol. -/
theorem not_hookPos_iff (o : SymbolOrder) (n k : ℕ) :
    ¬ o.HookPos n k ↔ o.gamma = 0 ∧ o.a < (k : ℕ∞) ∧ o.b < (n : ℕ∞) := by
  rw [HookPos]
  push Not
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨le_antisymm h1 o.gamma_nonneg, h2, h3⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨le_of_eq h1, h2, h3⟩

/-- The hook is a hook: it is downward closed in both indices. -/
theorem hookPos_mono (o : SymbolOrder) {n k n' k' : ℕ} (hn : n' ≤ n) (hk : k' ≤ k)
    (h : o.HookPos n k) : o.HookPos n' k' := by
  rcases h with h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl (le_trans (by exact_mod_cast hk) h))
  · exact Or.inr (Or.inr (le_trans (by exact_mod_cast hn) h))

/-- **Paper `cor:hierarchy-retention`, the order-theoretic half.**  A symbol is
nonrational exactly when the hook condition of `thm:classification`(1) holds at
every `n, k ≥ 1`.  Combined with `thm:hook` — that the hook condition is
equivalent to `Δ_{n,k} > 0`, which is not formalized here — this is the
equivalence of (1) and (2) of the corollary. -/
theorem isNonrational_iff_forall_hookPos (o : SymbolOrder) :
    o.IsNonrational ↔ ∀ n k : ℕ, 1 ≤ n → 1 ≤ k → o.HookPos n k := by
  constructor
  · rintro (h | h | h) n k _ _
    · exact Or.inl h
    · exact Or.inr (Or.inl (by rw [h]; exact le_top))
    · exact Or.inr (Or.inr (by rw [h]; exact le_top))
  · intro h
    by_contra hc
    rw [← not_isRational_iff, not_not] at hc
    obtain ⟨hg, ha, hb⟩ := hc
    obtain ⟨a₀, ha₀⟩ := WithTop.ne_top_iff_exists.mp ha
    obtain ⟨b₀, hb₀⟩ := WithTop.ne_top_iff_exists.mp hb
    have hfail := (o.not_hookPos_iff (b₀ + 1) (a₀ + 1)).mpr
      ⟨hg, by rw [← ha₀]; exact ENat.natCast_lt_natCast.mpr (by omega),
        by rw [← hb₀]; exact ENat.natCast_lt_natCast.mpr (by omega)⟩
    exact hfail (h (b₀ + 1) (a₀ + 1) (by omega) (by omega))

/-- A rational symbol fails the hook condition somewhere: the quadrant
`k > a`, `n > b` is nonempty.  This is the direction of
`cor:hierarchy-retention` in which a rational `F_p = C/H_p` has bounded
recurrence order. -/
theorem exists_not_hookPos_of_isRational (o : SymbolOrder) (h : o.IsRational) :
    ∃ n k : ℕ, 1 ≤ n ∧ 1 ≤ k ∧ ¬ o.HookPos n k := by
  obtain ⟨hg, ha, hb⟩ := h
  obtain ⟨a₀, ha₀⟩ := WithTop.ne_top_iff_exists.mp ha
  obtain ⟨b₀, hb₀⟩ := WithTop.ne_top_iff_exists.mp hb
  refine ⟨b₀ + 1, a₀ + 1, by omega, by omega,
    (o.not_hookPos_iff (b₀ + 1) (a₀ + 1)).mpr ⟨hg, ?_, ?_⟩⟩
  · rw [← ha₀]; exact ENat.natCast_lt_natCast.mpr (by omega)
  · rw [← hb₀]; exact ENat.natCast_lt_natCast.mpr (by omega)

end SymbolOrder

end EdreiClass
