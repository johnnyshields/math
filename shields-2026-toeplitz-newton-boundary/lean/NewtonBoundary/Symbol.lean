import NewtonBoundary.QuadraticPacket
import NewtonBoundary.RoucheAnalytic
import Mathlib.RingTheory.PowerSeries.Exp
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Analysis.Normed.Module.MultipliableUniformlyOn
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-!
# The Schoenberg--Edrei symbol and its pencil denominator

Formalizes `shields-2026-toeplitz-newton-boundary.tex`, §2 «Symbols, pencils, and inherited
facts» (`eq:SE-symbol`, `eq:fAC`, `eq:Hp`), and supplies §4 `lem:mobius-quadratic-packet` with
the pencil as an actual object: `eq:mobius-residual-first-order`, `eq:mobius-H-quadratic` and
`eq:mobius-raw-normal-form` are proved here for `H_p` itself rather than for a model.

The symbol algebra is **copied from the sibling development `edrei-spectral-classification`**
(same toolchain, same Mathlib revision), from three of its files:

* `lean/EdreiClass/Symbol.lean` — the formal power series of `eq:SE-symbol` and `eq:Hp`;
* `lean/EdreiClass/Deformation.lean` — `pencilFun`, the pencil as a function of its two
  symbols, which is what `eq:Hp` needs once `A` is not a polynomial;
* `lean/EdreiClass/Approximants.lean` — `linTProd`, `edreiA`, `edreiC`, `edreiH`, the symbol
  built from *infinite* products.

Every copied declaration or contiguous block is marked `-- [COPIED]` with its source file and
closed with `-- [COPIED] end`; everything else is marked `-- [NEW]`.  One rename: the source's
`expSeries` is `expPowerSeries` here, `expSeries` being taken in the ambient namespace.  The
polynomial pencil `hpPoly` of `EdreiClass/AndreiefRep.lean` is deliberately **not** used: it
takes `A C : Polynomial ℂ`, and `A(t) = e^{-γt}∏(1-α_it)` is not a polynomial when `γ > 0`,
which is the generic point of the slice `eq:normalized-slice`.

**Sign convention: the two papers agree, and nothing is remapped.**  Checked against both
sources rather than assumed — this paper's `eq:Hp` (line 222) and the sibling's are the same
string.  Both set `D(z) = e^{γz}∏(1+α_i z)/∏(1-β_j z)`, `f(t) = D(-t) = A(t)/C(t)` with
`A(t) = e^{-γt}∏(1-α_i t)` and `C(t) = ∏(1+β_j t)`, and `H_p(t) = (1-p)C(t) + pA(t)`.  So the
numerator parameters `α_i` enter `A` with a **minus** sign and the denominator parameters `β_j`
enter `C` with a **plus** sign; `linProd` is the `1 + a t` product and `linProdNeg` the
`1 - a t` product, and `numerA = expPowerSeries (-γ) * linProdNeg α`, `denomC = linProd β`,
exactly as in the source.  `pencilFun A C z t = (1-z)C t + zA t` carries the same orientation,
and so does `QuadraticPacket`.  There is no swap of the roles of `A` and `C` anywhere.

Proved here:

* `SESymbol`, `numerA`, `denomC`, `hpSeries`, `fp_mul_hpSeries_iff` — `eq:SE-symbol`,
  `eq:fAC`, `eq:Hp` at the formal level, with `constantCoeff_series` (`d_0 = 1`) and
  `coeff_one_series` (`d_1 = γ + ∑α_i + ∑β_j`, the quantity `eq:normalized-slice` sets to `1`).
* `pencilAt` — `H_p` as a function `ℂ → ℂ` for a symbol with finitely many parameters, with
  `pencilAt_zero_eq_one`, `differentiable_pencilAt`, `pencilAt_eq_pencilFun`, and the two
  bridge identities `pencilAt_zero_eq_constantCoeff_hpSeries`,
  `deriv_pencilAt_zero_eq_coeff_one_hpSeries`: the analytic pencil's Taylor coefficients in
  degrees `0` and `1` are the formal pencil's.
* `deriv_pencilAt_zero_eq_p0_sub` — the exactness `eq:mobius-H-quadratic` flags, for the actual
  `H_p`: on the slice `eq:normalized-slice` the linear Taylor coefficient of `H_p` is exactly
  `p₀ - p`.  It is `QuadraticPacket.mobius_linear_coeff` applied to the pencil, not a second
  proof of it.
* `norm_pencilFun_sub_quadratic_le` — **`eq:mobius-H-quadratic` at the level of the two
  symbols.**  The quadratic normal form depends on the residual factors only through the two
  first-order estimates `eq:mobius-residual-first-order`, so one theorem covers the finite and
  the infinite symbol.  `norm_sub_model_le_of_quadratic` is the same abstraction for the
  passage to `eq:mobius-raw-normal-form`, the pencil entering only through the quadratic bound,
  and `norm_sub_model_le_sqrt_of_model` for the `O(E^{1/2})` packaging: on the packet scale
  `r ≥ c√E` and for `‖σ‖ ≤ M` the error is at most `((15M²c + 12M³)/c³)√E`, written multiplied
  through by `c³` to stay division-free.
* `norm_linProdNegAt_sub_linear_le`, `norm_exp_mul_sub_linear_le` and their `linTProd`
  counterparts `norm_linTProd_sub_linear_le`, `norm_linTProdNeg_sub_linear_le` —
  `eq:mobius-residual-first-order` at complex `t`, for a finite product and for an infinite
  one.  The infinite case is the finite bound passed to the limit: the bound depends on the
  parameters only through their sum, and the partial sums increase to `∑' `.
* `norm_pencilAt_sub_quadratic_le`, `norm_pencilAt_sub_model_le`,
  `norm_pencilAt_sub_model_le_sqrt` — `eq:mobius-H-quadratic` and `eq:mobius-raw-normal-form`
  at `j = ℓ = 0` for the finite-parameter pencil; the last collects the error into `K√E` with
  `K` explicit.
* `norm_edreiH_sub_quadratic_le`, `norm_edreiH_sub_model_le`, `norm_edreiH_sub_model_le_sqrt` —
  the same three statements for the **infinite-parameter** pencil `edreiH`, which is the object
  `lem:mobius-quadratic-packet` actually quantifies over: there `E_A = γ + ∑_{i≥2}α_i` is a
  genuine tail.
* `zeroCount_model_eq_two`, `zeroCount_eq_two_of_close`, `zeroCount_pencilAt_eq_two`,
  `zeroCount_edreiH_eq_two` — the Rouché count of the proof: the model has exactly two zeros
  in `|σ| < 2`, and so does `H_p(σ/r)`, for either symbol, once the normal-form error is below
  the boundary bound `1` of `QuadraticPacket.model_norm_boundary`.  The change of variable
  `t = s/r` and of field from a real `t` to complex `s` on `‖s‖ = 2` is carried by
  `norm_pencilAt_sub_model_le` and `norm_edreiH_sub_model_le`.
* `zeroCount_pencilAt_eq_two_of_small`, `zeroCount_edreiH_eq_two_of_small` — **the count from
  the symbol data alone.**  The closeness hypothesis is discharged from
  `eq:mobius-raw-normal-form`: on the packet scale `r ≥ c√E`, once
  `(60c + 96)√E < c³`, the pencil `H_{p₀+2ry}(s/r)` has exactly two zeros in `|s| < 2` for
  every `|y| ≤ 1`.  The constant is the `√E` packaging at `M = 2`, the circle the count runs
  on.  The hypotheses are jointly satisfiable — witnessed by `γ = 5·10⁻¹¹`,
  `α₁ = β₁ ≈ 1/2`, tails `α_i, β_j ∝ 2^{-i}` of mass `10⁻¹⁰`, `c = 2/5`, where
  `r ≈ 6.1·10⁻⁶` and the boundary gap is `5.2·10⁻⁵`.

**Scope.**  Two parameter shapes are carried: finite *lists* (`SESymbol`, slice `OnSlice`) and
summable families indexed by `ℕ` (`edreiA`/`edreiC`/`edreiH`, slice `OnSliceN`).  The second is
the general one — a finite list is a summable family with zero tail — and the two share every
estimate through `norm_pencilFun_sub_quadratic_le` and `norm_sub_model_le_of_quadratic`; they
are not proved to be instances of one another.  The paper takes `α₁`, `β₁` to be the *largest*
parameters; nothing below uses that ordering, only the slice identity and nonnegativity, so
`alphaOne`/`betaOne` are the list head and `α 0`/`β 0` the first term.  The formal and analytic
pencils are related through their degree `0` and `1` Taylor coefficients, which is what the
paper's expansion consumes; no statement that the analytic `H_p` sums the formal `hpSeries` is
proved, and the degree-`0`/`1` bridge is stated for the finite symbol only.  The derivative
bounds `j ≥ 1` or `ℓ ≥ 1` of `eq:mobius-raw-normal-form` are absent — they need the Cauchy
estimates on `|s| ≤ 2M`, not a new object.  `eq:mobius-edge-expansion` and
`eq:mobius-symmetric-bounds` remain as recorded in `QuadraticPacket`, as does the switching-set
identification, whose closing deduction is proved there and whose remaining inputs are the three
rigidity lemmas and the continuity of the ordered zero moduli.

Sorry-free.
-/

set_option linter.style.longFile 2000

namespace NewtonBoundary

section FormalSymbol

open scoped BigOperators
open PowerSeries

/-! ### A coefficient helper -/

-- [COPIED] EdreiClass/Symbol.lean, section `Helpers`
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
-- [COPIED] end

/-! ### The finite linear products of `eq:SE-symbol` and `eq:fAC` -/

-- [COPIED] EdreiClass/Symbol.lean, section `LinProd`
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
-- [COPIED] end

/-! ### The exponential factor -/

-- [COPIED] EdreiClass/Symbol.lean, section `Exp`.  The source's `expSeries` is renamed
-- `expPowerSeries`; the statements are unchanged.
section Exp

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- The factor `e^{γz}` of `eq:SE-symbol`. -/
noncomputable def expPowerSeries (γ : R) : PowerSeries R :=
  rescale γ (PowerSeries.exp R)

@[simp] theorem constantCoeff_expPowerSeries (γ : R) :
    constantCoeff (expPowerSeries γ) = 1 := by
  rw [expPowerSeries, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_rescale,
    pow_zero, one_mul, PowerSeries.coeff_zero_eq_constantCoeff_apply,
    constantCoeff_exp]

@[simp] theorem coeff_one_expPowerSeries (γ : R) : coeff 1 (expPowerSeries γ) = γ := by
  rw [expPowerSeries, coeff_rescale, coeff_exp, pow_one]
  norm_num

/-- `e^{γz} e^{-γz} = 1`. -/
theorem expPowerSeries_mul_neg (γ : R) : expPowerSeries γ * expPowerSeries (-γ) = 1 := by
  rw [expPowerSeries, expPowerSeries, exp_mul_exp_eq_exp_add, add_neg_cancel,
    rescale_zero_apply, constantCoeff_exp, map_one]

/-- Reflecting `e^{γz}` gives `e^{-γz}`. -/
theorem evalNegHom_expPowerSeries (γ : R) :
    evalNegHom (expPowerSeries γ) = expPowerSeries (-γ) := by
  rw [expPowerSeries, expPowerSeries, evalNegHom, rescale_rescale, mul_neg, mul_one]

end Exp
-- [COPIED] end

/-! ### The symbol -/

-- [COPIED] EdreiClass/Symbol.lean, structure `SESymbol` and namespace `SESymbol` through
-- `evalNegHom_series_mul_denomC`.  `expSeries` reads `expPowerSeries`.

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
  expPowerSeries s.gamma * s.numerPlus * s.denomPlusInv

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
  rw [series, map_mul, map_mul, constantCoeff_expPowerSeries, numerPlus,
    constantCoeff_linProd, constantCoeff_denomPlusInv, one_mul, one_mul]

/-- **Paper §2, and `eq:normalized-slice`.**  `d_1 = γ + ∑_i α_i + ∑_j β_j`; the slice
`eq:normalized-slice` is the normalization `d_1 = 1`. -/
theorem coeff_one_series (s : SESymbol R) :
    coeff 1 s.series = s.gamma + s.alpha.sum + s.beta.sum := by
  have hprod : coeff 1 (expPowerSeries s.gamma * s.numerPlus)
      = s.gamma + s.alpha.sum := by
    rw [coeff_one_mul_eq, constantCoeff_expPowerSeries, coeff_one_expPowerSeries, numerPlus,
      constantCoeff_linProd, coeff_one_linProd, one_mul, mul_one]
    ring
  have hc : constantCoeff (expPowerSeries s.gamma * s.numerPlus) = 1 := by
    rw [map_mul, constantCoeff_expPowerSeries, numerPlus, constantCoeff_linProd, one_mul]
  rw [series, coeff_one_mul_eq, hprod, hc, constantCoeff_denomPlusInv,
    coeff_one_denomPlusInv, one_mul, mul_one]
  ring

/-! ### The reflected symbol `f(t) = D(-t)` of `eq:fAC` -/

/-- `A(t) = e^{-γt} ∏_i (1 - α_i t)` of `eq:fAC`. -/
noncomputable def numerA (s : SESymbol R) : PowerSeries R :=
  expPowerSeries (-s.gamma) * linProdNeg s.alpha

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
  rw [series, map_mul, map_mul, evalNegHom_expPowerSeries, numerPlus,
    evalNegHom_linProd, numerA]
  calc expPowerSeries (-s.gamma) * linProdNeg s.alpha * evalNegHom s.denomPlusInv * s.denomC
      = expPowerSeries (-s.gamma) * linProdNeg s.alpha
          * (s.denomC * evalNegHom s.denomPlusInv) := by ring
    _ = expPowerSeries (-s.gamma) * linProdNeg s.alpha := by rw [hinv, mul_one]

end SESymbol
-- [COPIED] end

/-! ### The pencil identity `eq:Hp` -/

-- [COPIED] EdreiClass/Symbol.lean, section `Hp`, less `pencilInv_mul_hpSeries` (which needs
-- the pencil recurrence of that development's `Base`).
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

end Hp
-- [COPIED] end

/-! ### The degree `0` and `1` coefficients of the pencil -/

-- [NEW]
namespace SESymbol

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- `A(0) = 1`. -/
@[simp] theorem constantCoeff_numerA (s : SESymbol R) : constantCoeff s.numerA = 1 := by
  rw [numerA, map_mul, constantCoeff_expPowerSeries, constantCoeff_linProdNeg, one_mul]

/-- `[t^1]A = -(γ + ∑_i α_i)` from `eq:fAC`. -/
theorem coeff_one_numerA (s : SESymbol R) :
    coeff 1 s.numerA = -(s.gamma + s.alpha.sum) := by
  rw [numerA, coeff_one_mul_eq, constantCoeff_expPowerSeries, coeff_one_expPowerSeries,
    constantCoeff_linProdNeg, coeff_one_linProdNeg]
  ring

omit [Algebra ℚ R] in
/-- `[t^1]C = ∑_j β_j` from `eq:fAC`. -/
theorem coeff_one_denomC (s : SESymbol R) : coeff 1 s.denomC = s.beta.sum := by
  rw [denomC, coeff_one_linProd]

/-- `H_p(0) = 1` for the formal pencil of `eq:Hp`. -/
@[simp] theorem constantCoeff_hpSeries (s : SESymbol R) (p : R) :
    constantCoeff (hpSeries p s.denomC s.numerA) = 1 := by
  rw [hpSeries, map_add, map_mul, map_mul, map_sub, map_one, constantCoeff_C,
    constantCoeff_denomC, constantCoeff_numerA]
  ring

/-- **`eq:mobius-H-quadratic`, linear coefficient.**  The `t^1` coefficient of the formal
pencil `eq:Hp` is `(1-p)∑β_j - p(γ + ∑α_i)`. -/
theorem coeff_one_hpSeries (s : SESymbol R) (p : R) :
    coeff 1 (hpSeries p s.denomC s.numerA)
      = (1 - p) * s.beta.sum - p * (s.gamma + s.alpha.sum) := by
  have hC : coeff 1 (PowerSeries.C p : PowerSeries R) = 0 := by
    rw [PowerSeries.coeff_C, ite_eq_right (by omega : ¬ (1 : ℕ) = 0)]
  have h1 : coeff 1 ((1 : PowerSeries R) - PowerSeries.C p) = 0 := by
    rw [map_sub, PowerSeries.coeff_one, ite_eq_right (by omega : ¬ (1 : ℕ) = 0), hC, sub_zero]
  have hc1 : constantCoeff ((1 : PowerSeries R) - PowerSeries.C p) = 1 - p := by
    rw [map_sub, map_one, constantCoeff_C]
  rw [hpSeries, map_add, coeff_one_mul_eq, coeff_one_mul_eq, hC, h1, hc1,
    constantCoeff_C, constantCoeff_denomC, constantCoeff_numerA, coeff_one_denomC,
    coeff_one_numerA]
  ring

end SESymbol

/-! ### `eq:fAC` and `eq:Hp` as functions of a complex variable

The formal series above pin the algebra; `lem:mobius-quadratic-packet` needs `H_p` as an
analytic function, evaluated at `t = s/r`.  The parameters are real, the variable is complex.
-/

-- [NEW]
section Analytic

open scoped Real

/-- `∏_i (1 + a_i t)` at a complex `t`. -/
noncomputable def linProdAt (l : List ℝ) (t : ℂ) : ℂ :=
  (l.map fun a => 1 + (a : ℂ) * t).prod

/-- `∏_i (1 - a_i t)` at a complex `t`. -/
noncomputable def linProdNegAt (l : List ℝ) (t : ℂ) : ℂ :=
  (l.map fun a => 1 - (a : ℂ) * t).prod

theorem linProdAt_nil (t : ℂ) : linProdAt [] t = 1 := by simp [linProdAt]

theorem linProdAt_cons (a : ℝ) (l : List ℝ) (t : ℂ) :
    linProdAt (a :: l) t = (1 + (a : ℂ) * t) * linProdAt l t := by
  simp [linProdAt]

theorem linProdNegAt_eq_linProdAt_neg (l : List ℝ) (t : ℂ) :
    linProdNegAt l t = linProdAt l (-t) := by
  simp [linProdNegAt, linProdAt, sub_eq_add_neg, mul_neg]

@[simp] theorem linProdAt_zero (l : List ℝ) : linProdAt l 0 = 1 := by
  induction l with
  | nil => simp [linProdAt]
  | cons a m ih => rw [linProdAt_cons, ih]; ring

@[simp] theorem linProdNegAt_zero (l : List ℝ) : linProdNegAt l 0 = 1 := by
  rw [linProdNegAt_eq_linProdAt_neg, neg_zero, linProdAt_zero]

theorem differentiable_linProdAt (l : List ℝ) : Differentiable ℂ (linProdAt l) := by
  induction l with
  | nil =>
      have h : linProdAt ([] : List ℝ) = fun _ : ℂ => (1 : ℂ) := funext linProdAt_nil
      rw [h]; exact differentiable_const 1
  | cons a m ih =>
      have h : linProdAt (a :: m) = fun t : ℂ => (1 + (a : ℂ) * t) * linProdAt m t :=
        funext fun t => linProdAt_cons a m t
      rw [h]
      exact Differentiable.mul (by fun_prop) ih

theorem differentiable_linProdNegAt (l : List ℝ) : Differentiable ℂ (linProdNegAt l) := by
  have h : linProdNegAt l = fun t : ℂ => linProdAt l (-t) :=
    funext fun t => linProdNegAt_eq_linProdAt_neg l t
  rw [h]
  exact (differentiable_linProdAt l).comp differentiable_neg

theorem hasDerivAt_linProdAt_zero (l : List ℝ) :
    HasDerivAt (linProdAt l) ((l.sum : ℝ) : ℂ) 0 := by
  induction l with
  | nil =>
      have h : linProdAt ([] : List ℝ) = fun _ : ℂ => (1 : ℂ) := funext linProdAt_nil
      rw [h]
      simpa using hasDerivAt_const (0 : ℂ) (1 : ℂ)
  | cons a m ih =>
      have h : linProdAt (a :: m) = fun t : ℂ => (1 + (a : ℂ) * t) * linProdAt m t :=
        funext fun t => linProdAt_cons a m t
      rw [h]
      have h1 : HasDerivAt (fun t : ℂ => 1 + (a : ℂ) * t) ((a : ℂ)) 0 := by
        simpa using ((hasDerivAt_id (0 : ℂ)).const_mul (a : ℂ)).const_add (1 : ℂ)
      have h2 := (h1.mul ih)
      refine h2.congr_deriv ?_
      rw [linProdAt_zero]
      push_cast [List.sum_cons]
      ring

theorem hasDerivAt_linProdNegAt_zero (l : List ℝ) :
    HasDerivAt (linProdNegAt l) (-((l.sum : ℝ) : ℂ)) 0 := by
  have hbase : HasDerivAt (linProdAt l) ((l.sum : ℝ) : ℂ) (-(0 : ℂ)) := by
    rw [neg_zero]; exact hasDerivAt_linProdAt_zero l
  have hcomp := hbase.comp (0 : ℂ) (hasDerivAt_neg' (0 : ℂ))
  have hfun : (linProdAt l ∘ fun t : ℂ => -t) = linProdNegAt l :=
    funext fun t => (linProdNegAt_eq_linProdAt_neg l t).symm
  rw [hfun] at hcomp
  refine hcomp.congr_deriv ?_
  ring

/-- The head-and-tail split `A = (1 - α₁t)\tilde A` of the proof of
`lem:mobius-quadratic-packet`, valid for the empty list too. -/
theorem linProdNegAt_eq_headI_mul (l : List ℝ) (t : ℂ) :
    linProdNegAt l t = (1 - ((l.headI : ℝ) : ℂ) * t) * linProdNegAt l.tail t := by
  cases l with
  | nil => simp [linProdNegAt, show (default : ℝ) = 0 from rfl]
  | cons a m => simp [linProdNegAt]

/-- The head-and-tail split `C = (1 + β₁t)\tilde C`. -/
theorem linProdAt_eq_headI_mul (l : List ℝ) (t : ℂ) :
    linProdAt l t = (1 + ((l.headI : ℝ) : ℂ) * t) * linProdAt l.tail t := by
  cases l with
  | nil => simp [linProdAt, show (default : ℝ) = 0 from rfl]
  | cons a m => simp [linProdAt]

namespace SESymbol

/-- `A(t) = e^{-γt}∏_i(1 - α_i t)` of `eq:fAC`, at a complex `t`. -/
noncomputable def numerAt (s : SESymbol ℝ) (t : ℂ) : ℂ :=
  Complex.exp (-((s.gamma : ℂ) * t)) * linProdNegAt s.alpha t

/-- `C(t) = ∏_j(1 + β_j t)` of `eq:fAC`, at a complex `t`. -/
noncomputable def denomCAt (s : SESymbol ℝ) (t : ℂ) : ℂ := linProdAt s.beta t

/-- **Paper `eq:Hp`.**  `H_p(t) = (1-p)C(t) + pA(t)` at a complex `t`. -/
noncomputable def pencilAt (s : SESymbol ℝ) (p : ℝ) (t : ℂ) : ℂ :=
  (1 - (p : ℂ)) * s.denomCAt t + (p : ℂ) * s.numerAt t

@[simp] theorem numerAt_zero (s : SESymbol ℝ) : s.numerAt 0 = 1 := by
  simp [numerAt]

@[simp] theorem denomCAt_zero (s : SESymbol ℝ) : s.denomCAt 0 = 1 := by
  simp [denomCAt]

/-- `H_p(0) = 1`. -/
@[simp] theorem pencilAt_zero_eq_one (s : SESymbol ℝ) (p : ℝ) : s.pencilAt p 0 = 1 := by
  rw [pencilAt, numerAt_zero, denomCAt_zero]
  ring

theorem differentiable_numerAt (s : SESymbol ℝ) : Differentiable ℂ s.numerAt := by
  have h : s.numerAt = fun t : ℂ => Complex.exp (-((s.gamma : ℂ) * t)) * linProdNegAt s.alpha t :=
    rfl
  rw [h]
  exact Differentiable.mul (by fun_prop) (differentiable_linProdNegAt s.alpha)

theorem differentiable_denomCAt (s : SESymbol ℝ) : Differentiable ℂ s.denomCAt :=
  differentiable_linProdAt s.beta

theorem differentiable_pencilAt (s : SESymbol ℝ) (p : ℝ) : Differentiable ℂ (s.pencilAt p) := by
  have h : s.pencilAt p = fun t : ℂ => (1 - (p : ℂ)) * s.denomCAt t + (p : ℂ) * s.numerAt t := rfl
  rw [h]
  exact ((differentiable_const _).mul s.differentiable_denomCAt).add
    ((differentiable_const _).mul s.differentiable_numerAt)

theorem hasDerivAt_numerAt_zero (s : SESymbol ℝ) :
    HasDerivAt s.numerAt (-((s.gamma + s.alpha.sum : ℝ) : ℂ)) 0 := by
  have h : s.numerAt = fun t : ℂ => Complex.exp (-((s.gamma : ℂ) * t)) * linProdNegAt s.alpha t :=
    rfl
  rw [h]
  have hin : HasDerivAt (fun t : ℂ => -((s.gamma : ℂ) * t)) (-(s.gamma : ℂ)) 0 :=
    (((hasDerivAt_id (0 : ℂ)).const_mul (s.gamma : ℂ)).neg).congr_deriv (by ring)
  have h1 : HasDerivAt (fun t : ℂ => Complex.exp (-((s.gamma : ℂ) * t)))
      (-(s.gamma : ℂ)) 0 := by
    have hcomp := (Complex.hasDerivAt_exp (-((s.gamma : ℂ) * 0))).comp (0 : ℂ) hin
    have hfun : (Complex.exp ∘ fun t : ℂ => -((s.gamma : ℂ) * t))
        = fun t : ℂ => Complex.exp (-((s.gamma : ℂ) * t)) := rfl
    rw [hfun] at hcomp
    refine hcomp.congr_deriv ?_
    simp only [mul_zero, neg_zero, Complex.exp_zero]
    ring
  have h2 := h1.mul (hasDerivAt_linProdNegAt_zero s.alpha)
  refine h2.congr_deriv ?_
  simp only [linProdNegAt_zero, mul_zero, neg_zero, Complex.exp_zero]
  push_cast
  ring

theorem hasDerivAt_denomCAt_zero (s : SESymbol ℝ) :
    HasDerivAt s.denomCAt ((s.beta.sum : ℝ) : ℂ) 0 :=
  hasDerivAt_linProdAt_zero s.beta

theorem hasDerivAt_pencilAt_zero (s : SESymbol ℝ) (p : ℝ) :
    HasDerivAt (s.pencilAt p)
      (((1 - p) * s.beta.sum - p * (s.gamma + s.alpha.sum) : ℝ) : ℂ) 0 := by
  have h : s.pencilAt p = fun t : ℂ => (1 - (p : ℂ)) * s.denomCAt t + (p : ℂ) * s.numerAt t := rfl
  rw [h]
  have h1 := (s.hasDerivAt_denomCAt_zero).const_mul (1 - (p : ℂ))
  have h2 := (s.hasDerivAt_numerAt_zero).const_mul ((p : ℂ))
  refine (h1.add h2).congr_deriv ?_
  push_cast
  ring

theorem deriv_pencilAt_zero (s : SESymbol ℝ) (p : ℝ) :
    deriv (s.pencilAt p) 0 = (((1 - p) * s.beta.sum - p * (s.gamma + s.alpha.sum) : ℝ) : ℂ) :=
  (s.hasDerivAt_pencilAt_zero p).deriv

/-! #### The bridge to the formal pencil -/

/-- The analytic pencil agrees with the formal pencil of `eq:Hp` in degree `0`. -/
theorem pencilAt_zero_eq_constantCoeff_hpSeries (s : SESymbol ℝ) (p : ℝ) :
    s.pencilAt p 0
      = ((PowerSeries.constantCoeff (hpSeries p s.denomC s.numerA) : ℝ) : ℂ) := by
  rw [pencilAt_zero_eq_one, s.constantCoeff_hpSeries p, Complex.ofReal_one]

/-- The analytic pencil agrees with the formal pencil of `eq:Hp` in degree `1`: the derivative
at the origin is the `t^1` coefficient of `hpSeries`.  This is what identifies `pencilAt` as
`eq:Hp` rather than as a second definition. -/
theorem deriv_pencilAt_zero_eq_coeff_one_hpSeries (s : SESymbol ℝ) (p : ℝ) :
    deriv (s.pencilAt p) 0
      = ((PowerSeries.coeff 1 (hpSeries p s.denomC s.numerA) : ℝ) : ℂ) := by
  rw [deriv_pencilAt_zero, s.coeff_one_hpSeries p]

end SESymbol

end Analytic

/-! ### The normalized slice `eq:normalized-slice` and the packet data of `eq:mobius-p0-r` -/

-- [NEW]
namespace SESymbol

/-- `eq:normalized-slice` together with the Schoenberg--Edrei positivity of the parameters:
`γ ≥ 0`, every `α_i ≥ 0`, every `β_j ≥ 0`, and `d_1 = γ + ∑α_i + ∑β_j = 1`. -/
structure OnSlice (s : SESymbol ℝ) : Prop where
  /-- The exponential rate is nonnegative. -/
  gamma_nonneg : 0 ≤ s.gamma
  /-- Every numerator parameter is nonnegative. -/
  alpha_nonneg : ∀ a ∈ s.alpha, 0 ≤ a
  /-- Every denominator parameter is nonnegative. -/
  beta_nonneg : ∀ b ∈ s.beta, 0 ≤ b
  /-- `eq:normalized-slice`: `d_1 = 1`. -/
  sum_eq_one : s.gamma + s.alpha.sum + s.beta.sum = 1

/-- The dominant numerator parameter `α₁`.  The paper takes it to be the largest; nothing
below uses the ordering. -/
def alphaOne (s : SESymbol ℝ) : ℝ := s.alpha.headI

/-- The dominant denominator parameter `β₁`. -/
def betaOne (s : SESymbol ℝ) : ℝ := s.beta.headI

/-- `E_A = γ + ∑_{i≥2} α_i` of `lem:mobius-quadratic-packet`. -/
def resA (s : SESymbol ℝ) : ℝ := s.gamma + s.alpha.tail.sum

/-- `E_C = ∑_{j≥2} β_j` of `lem:mobius-quadratic-packet`. -/
def resC (s : SESymbol ℝ) : ℝ := s.beta.tail.sum

/-- `E = E_A + E_C` of `eq:residual-mass`. -/
def resMass (s : SESymbol ℝ) : ℝ := s.resA + s.resC

/-- `p₀ = β₁ + E_C` of `eq:mobius-p0-r`. -/
def p0 (s : SESymbol ℝ) : ℝ := s.betaOne + s.resC

/-- `r² = α₁β₁E + (1-E)E_AE_C` of `eq:mobius-p0-r`. -/
def radiusSq (s : SESymbol ℝ) : ℝ :=
  s.alphaOne * s.betaOne * s.resMass + (1 - s.resMass) * s.resA * s.resC

private theorem headI_add_tail_sum (l : List ℝ) : l.headI + l.tail.sum = l.sum := by
  cases l with
  | nil => simp [show (default : ℝ) = 0 from rfl]
  | cons a m => simp

theorem alphaOne_add_resA (s : SESymbol ℝ) : s.alphaOne + s.resA = s.gamma + s.alpha.sum := by
  rw [alphaOne, resA, ← headI_add_tail_sum s.alpha]; ring

theorem betaOne_add_resC (s : SESymbol ℝ) : s.betaOne + s.resC = s.beta.sum := by
  rw [betaOne, resC, headI_add_tail_sum]

variable {s : SESymbol ℝ}

theorem OnSlice.alphaOne_nonneg (hs : s.OnSlice) : 0 ≤ s.alphaOne := by
  cases h : s.alpha with
  | nil => rw [alphaOne, h]; simp [show (default : ℝ) = 0 from rfl]
  | cons a m => rw [alphaOne, h]; exact hs.alpha_nonneg a (by rw [h]; exact List.mem_cons_self ..)

theorem OnSlice.betaOne_nonneg (hs : s.OnSlice) : 0 ≤ s.betaOne := by
  cases h : s.beta with
  | nil => rw [betaOne, h]; simp [show (default : ℝ) = 0 from rfl]
  | cons b m => rw [betaOne, h]; exact hs.beta_nonneg b (by rw [h]; exact List.mem_cons_self ..)

theorem OnSlice.alpha_tail_nonneg (hs : s.OnSlice) : ∀ a ∈ s.alpha.tail, 0 ≤ a :=
  fun a ha => hs.alpha_nonneg a (List.mem_of_mem_tail ha)

theorem OnSlice.beta_tail_nonneg (hs : s.OnSlice) : ∀ b ∈ s.beta.tail, 0 ≤ b :=
  fun b hb => hs.beta_nonneg b (List.mem_of_mem_tail hb)

theorem OnSlice.resA_nonneg (hs : s.OnSlice) : 0 ≤ s.resA :=
  add_nonneg hs.gamma_nonneg (List.sum_nonneg hs.alpha_tail_nonneg)

theorem OnSlice.resC_nonneg (hs : s.OnSlice) : 0 ≤ s.resC :=
  List.sum_nonneg hs.beta_tail_nonneg

theorem OnSlice.resMass_nonneg (hs : s.OnSlice) : 0 ≤ s.resMass :=
  add_nonneg hs.resA_nonneg hs.resC_nonneg

/-- **`eq:normalized-slice` in the packet variables.**  `α₁ + β₁ + E_A + E_C = 1`, which is the
paper's `α₁ + β₁ = 1 - E`. -/
theorem OnSlice.packet_sum (hs : s.OnSlice) :
    s.alphaOne + s.betaOne + s.resA + s.resC = 1 := by
  have h := hs.sum_eq_one
  rw [← s.alphaOne_add_resA, ← s.betaOne_add_resC] at h
  linarith

theorem OnSlice.alphaOne_add_betaOne (hs : s.OnSlice) :
    s.alphaOne + s.betaOne = 1 - s.resMass := by
  have := hs.packet_sum
  rw [resMass]; linarith

theorem OnSlice.alphaOne_le_one (hs : s.OnSlice) : s.alphaOne ≤ 1 := by
  have := hs.packet_sum
  have := hs.betaOne_nonneg
  have := hs.resA_nonneg
  have := hs.resC_nonneg
  linarith

theorem OnSlice.betaOne_le_one (hs : s.OnSlice) : s.betaOne ≤ 1 := by
  have := hs.packet_sum
  have := hs.alphaOne_nonneg
  have := hs.resA_nonneg
  have := hs.resC_nonneg
  linarith

theorem OnSlice.resA_le_resMass (hs : s.OnSlice) : s.resA ≤ s.resMass := by
  have := hs.resC_nonneg; rw [resMass]; linarith

theorem OnSlice.resC_le_resMass (hs : s.OnSlice) : s.resC ≤ s.resMass := by
  have := hs.resA_nonneg; rw [resMass]; linarith

theorem OnSlice.resMass_le_one (hs : s.OnSlice) : s.resMass ≤ 1 := by
  have := hs.packet_sum
  have := hs.alphaOne_nonneg
  have := hs.betaOne_nonneg
  rw [resMass]; linarith

/-- **The exactness `eq:mobius-H-quadratic` flags, for the pencil itself.**  On the slice
`eq:normalized-slice` the linear Taylor coefficient of `H_p` is exactly `p₀ - p`, with no error
term.  The algebra is `QuadraticPacket.mobius_linear_coeff`; what is new is that it is applied
to `pencilAt`. -/
theorem deriv_pencilAt_zero_eq_p0_sub (hs : s.OnSlice) (p : ℝ) :
    deriv (s.pencilAt p) 0 = ((s.p0 - p : ℝ) : ℂ) := by
  rw [deriv_pencilAt_zero]
  norm_cast
  rw [← s.betaOne_add_resC, ← s.alphaOne_add_resA, p0]
  exact mobius_linear_coeff hs.packet_sum

end SESymbol

/-! ### `eq:mobius-residual-first-order` at a complex argument

`QuadraticPacket` proves the finite-product estimate for a real argument.  The pencil is
evaluated at `t = s/r` with `s` complex, so the same induction is run over `ℂ`. -/

-- [NEW].  Adapted from `QuadraticPacket.abs_prod_one_sub_mul_sub_linear_le_aux`: the same
-- induction, over a list rather than a `Finset` and with `‖·‖` on `ℂ` in place of `|·|` on `ℝ`.
section ResidualEstimates

private theorem norm_one_sub_mul_le {a : ℝ} (ha : 0 ≤ a) (t : ℂ) :
    ‖1 - (a : ℂ) * t‖ ≤ 1 + a * ‖t‖ := by
  calc ‖1 - (a : ℂ) * t‖ ≤ ‖(1 : ℂ)‖ + ‖(a : ℂ) * t‖ := norm_sub_le _ _
    _ = 1 + a * ‖t‖ := by
        rw [norm_one, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ha]

private theorem norm_one_add_mul_le {a : ℝ} (ha : 0 ≤ a) (t : ℂ) :
    ‖1 + (a : ℂ) * t‖ ≤ 1 + a * ‖t‖ := by
  calc ‖1 + (a : ℂ) * t‖ ≤ ‖(1 : ℂ)‖ + ‖(a : ℂ) * t‖ := norm_add_le _ _
    _ = 1 + a * ‖t‖ := by
        rw [norm_one, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ha]

/-- `eq:mobius-residual-first-order` for `∏(1 - a_i t)` at a complex `t`: on
`‖t‖ ∑a_i ≤ 1/2` the product agrees with its linearization to within `(∑a_i)²‖t‖²`. -/
theorem norm_linProdNegAt_sub_linear_le (l : List ℝ) (hl : ∀ a ∈ l, 0 ≤ a) {t : ℂ}
    (ht : ‖t‖ * l.sum ≤ 1 / 2) :
    ‖linProdNegAt l t - (1 - ((l.sum : ℝ) : ℂ) * t)‖ ≤ l.sum ^ 2 * ‖t‖ ^ 2 := by
  induction l with
  | nil => simp [linProdNegAt]
  | cons a m ih =>
      have hb : 0 ≤ a := hl a (List.mem_cons_self ..)
      have hl' : ∀ b ∈ m, 0 ≤ b := fun b hb' => hl b (List.mem_cons_of_mem a hb')
      have hS0 : 0 ≤ m.sum := List.sum_nonneg hl'
      have hu : (0 : ℝ) ≤ ‖t‖ := norm_nonneg t
      rw [List.sum_cons] at ht ⊢
      rw [linProdNegAt_eq_linProdAt_neg, linProdAt_cons, ← linProdNegAt_eq_linProdAt_neg]
      set S : ℝ := m.sum with hSdef
      set P : ℂ := linProdNegAt m t with hPdef
      have hSt' : ‖t‖ * S ≤ 1 / 2 := by nlinarith
      have hIH : ‖P - (1 - (S : ℂ) * t)‖ ≤ S ^ 2 * ‖t‖ ^ 2 := ih hl' hSt'
      have hfac : ‖1 - (a : ℂ) * t‖ ≤ 1 + a * ‖t‖ := norm_one_sub_mul_le hb t
      have hid : (1 + ((a : ℂ)) * -t) * P - (1 - ((a + S : ℝ) : ℂ) * t)
          = (1 - (a : ℂ) * t) * (P - (1 - (S : ℂ) * t)) + (a : ℂ) * (S : ℂ) * t ^ 2 := by
        push_cast; ring
      rw [hid]
      have h1 : ‖(1 - (a : ℂ) * t) * (P - (1 - (S : ℂ) * t))‖
          ≤ (1 + a * ‖t‖) * (S ^ 2 * ‖t‖ ^ 2) := by
        rw [norm_mul]
        exact mul_le_mul hfac hIH (norm_nonneg _) (by positivity)
      have h2 : ‖(a : ℂ) * (S : ℂ) * t ^ 2‖ = a * S * ‖t‖ ^ 2 := by
        rw [norm_mul, norm_mul, norm_pow, Complex.norm_real, Complex.norm_real,
          Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hb, abs_of_nonneg hS0]
      have hstep : ‖(1 - (a : ℂ) * t) * (P - (1 - (S : ℂ) * t)) + (a : ℂ) * (S : ℂ) * t ^ 2‖
          ≤ (1 + a * ‖t‖) * (S ^ 2 * ‖t‖ ^ 2) + a * S * ‖t‖ ^ 2 := by
        refine (norm_add_le _ _).trans ?_
        rw [h2]; linarith
      refine hstep.trans ?_
      have hkey : ‖t‖ * S ^ 2 ≤ S / 2 := by nlinarith [mul_le_mul_of_nonneg_right hSt' hS0]
      nlinarith [mul_nonneg (mul_nonneg (sq_nonneg ‖t‖) hb)
        (by linarith : (0 : ℝ) ≤ a + S - ‖t‖ * S ^ 2)]

/-- `eq:mobius-residual-first-order` for `∏(1 + a_i t)` at a complex `t`, the previous statement
at `-t`. -/
theorem norm_linProdAt_sub_linear_le (l : List ℝ) (hl : ∀ a ∈ l, 0 ≤ a) {t : ℂ}
    (ht : ‖t‖ * l.sum ≤ 1 / 2) :
    ‖linProdAt l t - (1 + ((l.sum : ℝ) : ℂ) * t)‖ ≤ l.sum ^ 2 * ‖t‖ ^ 2 := by
  have h := norm_linProdNegAt_sub_linear_le l hl (t := -t) (by rwa [norm_neg])
  rw [linProdNegAt_eq_linProdAt_neg, neg_neg] at h
  simpa [mul_neg, sub_neg_eq_add] using h

/-- `eq:mobius-residual-first-order` for the full numerator residual
`\tilde A(t) = e^{-γt}P(t)`, with total residual mass `T = γ + S` and constant `2`, stated
against an abstract product `P` obeying the linear estimate.  The finite and the infinite
product both instantiate it, so the exponential factor is handled once. -/
theorem norm_exp_mul_sub_linear_le {γ S : ℝ} (hγ : 0 ≤ γ) (hS0 : 0 ≤ S) {P t : ℂ}
    (ht : ‖t‖ * (γ + S) ≤ 1 / 2) (hP : ‖P - (1 - (S : ℂ) * t)‖ ≤ S ^ 2 * ‖t‖ ^ 2) :
    ‖Complex.exp (-((γ : ℂ) * t)) * P - (1 - ((γ + S : ℝ) : ℂ) * t)‖
      ≤ 2 * (γ + S) ^ 2 * ‖t‖ ^ 2 := by
  have hu : (0 : ℝ) ≤ ‖t‖ := norm_nonneg t
  have hSt : ‖t‖ * S ≤ 1 / 2 := by nlinarith
  have hγt : ‖t‖ * γ ≤ 1 / 2 := by nlinarith
  have hznorm : ‖-((γ : ℂ) * t)‖ = γ * ‖t‖ := by
    rw [norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hγ]
  have hxabs : ‖-((γ : ℂ) * t)‖ ≤ 1 := by rw [hznorm]; nlinarith
  have hexp := Complex.norm_exp_sub_one_sub_id_le hxabs
  rw [hznorm] at hexp
  have hexp' : ‖Complex.exp (-((γ : ℂ) * t)) - (1 - (γ : ℂ) * t)‖ ≤ γ ^ 2 * ‖t‖ ^ 2 := by
    have h : Complex.exp (-((γ : ℂ) * t)) - (1 - (γ : ℂ) * t)
        = Complex.exp (-((γ : ℂ) * t)) - 1 - -((γ : ℂ) * t) := by ring
    rw [h]
    refine hexp.trans (le_of_eq ?_)
    ring
  have hGle : ‖Complex.exp (-((γ : ℂ) * t))‖ ≤ 7 / 4 := by
    have h1 : ‖Complex.exp (-((γ : ℂ) * t))‖
        ≤ ‖Complex.exp (-((γ : ℂ) * t)) - 1 - -((γ : ℂ) * t)‖ + ‖(1 : ℂ)‖
          + ‖-((γ : ℂ) * t)‖ := by
      have hid : Complex.exp (-((γ : ℂ) * t))
          = (Complex.exp (-((γ : ℂ) * t)) - 1 - -((γ : ℂ) * t)) + 1 + -((γ : ℂ) * t) := by ring
      calc ‖Complex.exp (-((γ : ℂ) * t))‖
          = ‖(Complex.exp (-((γ : ℂ) * t)) - 1 - -((γ : ℂ) * t)) + 1 + -((γ : ℂ) * t)‖ := by
            rw [← hid]
        _ ≤ ‖(Complex.exp (-((γ : ℂ) * t)) - 1 - -((γ : ℂ) * t)) + 1‖ + ‖-((γ : ℂ) * t)‖ :=
            norm_add_le _ _
        _ ≤ ‖Complex.exp (-((γ : ℂ) * t)) - 1 - -((γ : ℂ) * t)‖ + ‖(1 : ℂ)‖
              + ‖-((γ : ℂ) * t)‖ := by
            have := norm_add_le (Complex.exp (-((γ : ℂ) * t)) - 1 - -((γ : ℂ) * t)) (1 : ℂ)
            linarith
    rw [norm_one, hznorm] at h1
    have hgt : γ * ‖t‖ ≤ 1 / 2 := by rw [mul_comm]; exact hγt
    have hgt0 : (0 : ℝ) ≤ γ * ‖t‖ := mul_nonneg hγ hu
    have hsq : (γ * ‖t‖) ^ 2 ≤ 1 / 4 := by nlinarith
    linarith
  have hGnn : (0 : ℝ) ≤ ‖Complex.exp (-((γ : ℂ) * t))‖ := norm_nonneg _
  have hq : ‖1 - (S : ℂ) * t‖ ≤ 3 / 2 := by
    have := norm_one_sub_mul_le hS0 t
    nlinarith
  have hid : Complex.exp (-((γ : ℂ) * t)) * P - (1 - ((γ + S : ℝ) : ℂ) * t)
      = Complex.exp (-((γ : ℂ) * t)) * (P - (1 - (S : ℂ) * t))
        + (1 - (S : ℂ) * t) * (Complex.exp (-((γ : ℂ) * t)) - (1 - (γ : ℂ) * t))
        + (γ : ℂ) * (S : ℂ) * t ^ 2 := by
    push_cast; ring
  rw [hid]
  have b1 : ‖Complex.exp (-((γ : ℂ) * t)) * (P - (1 - (S : ℂ) * t))‖
      ≤ 7 / 4 * (S ^ 2 * ‖t‖ ^ 2) := by
    rw [norm_mul]
    exact mul_le_mul hGle hP (norm_nonneg _) (by norm_num)
  have b2 : ‖(1 - (S : ℂ) * t) * (Complex.exp (-((γ : ℂ) * t)) - (1 - (γ : ℂ) * t))‖
      ≤ 3 / 2 * (γ ^ 2 * ‖t‖ ^ 2) := by
    rw [norm_mul]
    exact mul_le_mul hq hexp' (norm_nonneg _) (by norm_num)
  have b3 : ‖(γ : ℂ) * (S : ℂ) * t ^ 2‖ = γ * S * ‖t‖ ^ 2 := by
    rw [norm_mul, norm_mul, norm_pow, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hγ, abs_of_nonneg hS0]
  calc ‖Complex.exp (-((γ : ℂ) * t)) * (P - (1 - (S : ℂ) * t))
          + (1 - (S : ℂ) * t) * (Complex.exp (-((γ : ℂ) * t)) - (1 - (γ : ℂ) * t))
          + (γ : ℂ) * (S : ℂ) * t ^ 2‖
      ≤ ‖Complex.exp (-((γ : ℂ) * t)) * (P - (1 - (S : ℂ) * t))
          + (1 - (S : ℂ) * t) * (Complex.exp (-((γ : ℂ) * t)) - (1 - (γ : ℂ) * t))‖
        + ‖(γ : ℂ) * (S : ℂ) * t ^ 2‖ := norm_add_le _ _
    _ ≤ (‖Complex.exp (-((γ : ℂ) * t)) * (P - (1 - (S : ℂ) * t))‖
          + ‖(1 - (S : ℂ) * t) * (Complex.exp (-((γ : ℂ) * t)) - (1 - (γ : ℂ) * t))‖)
        + ‖(γ : ℂ) * (S : ℂ) * t ^ 2‖ := by
          gcongr
          exact norm_add_le _ _
    _ ≤ 2 * (γ + S) ^ 2 * ‖t‖ ^ 2 := by
          rw [b3]
          nlinarith [mul_nonneg (mul_nonneg hγ hγ) (sq_nonneg ‖t‖),
            mul_nonneg (mul_nonneg hγ hS0) (sq_nonneg ‖t‖),
            mul_nonneg (mul_nonneg hS0 hS0) (sq_nonneg ‖t‖)]

/-- `eq:mobius-residual-first-order` for `e^{-γt}∏(1 - a_i t)` over a finite list. -/
theorem norm_exp_mul_linProdNegAt_sub_linear_le {γ : ℝ} (hγ : 0 ≤ γ) (l : List ℝ)
    (hl : ∀ a ∈ l, 0 ≤ a) {t : ℂ} (ht : ‖t‖ * (γ + l.sum) ≤ 1 / 2) :
    ‖Complex.exp (-((γ : ℂ) * t)) * linProdNegAt l t - (1 - ((γ + l.sum : ℝ) : ℂ) * t)‖
      ≤ 2 * (γ + l.sum) ^ 2 * ‖t‖ ^ 2 := by
  have hS0 : 0 ≤ l.sum := List.sum_nonneg hl
  have hSt : ‖t‖ * l.sum ≤ 1 / 2 := by nlinarith [norm_nonneg t]
  exact norm_exp_mul_sub_linear_le hγ hS0 ht (norm_linProdNegAt_sub_linear_le l hl hSt)

end ResidualEstimates

/-! ### The pencil as a function of its two symbols

`eq:Hp` does not care how `A` and `C` are built, and the paper's symbols are *not* polynomials —
`A(t) = e^{-γt}∏(1-α_it)` is transcendental whenever `γ > 0`, which is the generic point of the
slice `eq:normalized-slice`.  So the pencil is taken as a function of the two symbols, and the
quadratic normal form is proved at that level: it depends only on the residual estimates, so the
finite-parameter and the infinite-parameter symbol instantiate one theorem. -/

-- [COPIED] EdreiClass/Deformation.lean, the `pencilFun` block.  `pencilQuotFun` and the
-- `hpPoly` bridges are not copied: `hpPoly` takes polynomial arguments and does not cover
-- `γ > 0`.
section PencilFun

/-- `H_z(t) = (1-z)C(t) + zA(t)` of `eq:Hp`. -/
noncomputable def pencilFun (A C : ℂ → ℂ) (z t : ℂ) : ℂ := (1 - z) * C t + z * A t

/-- The origin is never a zero of `H_z`.  The Schoenberg--Edrei factors are normalized by
`A(0) = C(0) = 1`, so `H_z(0) = 1` whatever `z` is. -/
@[simp] theorem pencilFun_zero {A C : ℂ → ℂ} (hA : A 0 = 1) (hC : C 0 = 1) (z : ℂ) :
    pencilFun A C z 0 = 1 := by simp [pencilFun, hA, hC]

theorem continuous_pencilFun_uncurry {A C : ℂ → ℂ} (hA : Continuous A) (hC : Continuous C) :
    Continuous fun q : ℂ × ℂ => pencilFun A C q.1 q.2 :=
  ((continuous_const.sub continuous_fst).mul (hC.comp continuous_snd)).add
    (continuous_fst.mul (hA.comp continuous_snd))

theorem differentiable_pencilFun {A C : ℂ → ℂ} (hA : Differentiable ℂ A)
    (hC : Differentiable ℂ C) (z : ℂ) : Differentiable ℂ (pencilFun A C z) :=
  fun t => ((hC t).const_mul _).add ((hA t).const_mul _)

/-- Replacing the symbols moves the pencil by at most the two symbol discrepancies, weighted by
`|1 - z|` and `|z|`. -/
theorem norm_pencilFun_sub_le (A C A' C' : ℂ → ℂ) (z t : ℂ) :
    ‖pencilFun A' C' z t - pencilFun A C z t‖
      ≤ (1 + ‖z‖) * ‖C' t - C t‖ + ‖z‖ * ‖A' t - A t‖ := by
  have hrw : pencilFun A' C' z t - pencilFun A C z t
      = (1 - z) * (C' t - C t) + z * (A' t - A t) := by
    simp only [pencilFun]; ring
  calc ‖pencilFun A' C' z t - pencilFun A C z t‖
      ≤ ‖(1 - z) * (C' t - C t)‖ + ‖z * (A' t - A t)‖ := by rw [hrw]; exact norm_add_le _ _
    _ = ‖1 - z‖ * ‖C' t - C t‖ + ‖z‖ * ‖A' t - A t‖ := by rw [norm_mul, norm_mul]
    _ ≤ (1 + ‖z‖) * ‖C' t - C t‖ + ‖z‖ * ‖A' t - A t‖ := by
        gcongr
        exact (norm_sub_le _ _).trans_eq (by rw [norm_one])

/-- On a compact set of parameters one disc serves them all: `H_z(0) = 1` and `H` is jointly
continuous in `(z,t)`, so `|H_z|` stays above `1/2` on a disc whose radius does not depend on
`z ∈ U`. -/
theorem exists_radius_norm_pencilFun_ge {A C : ℂ → ℂ} (hA : Continuous A) (hC : Continuous C)
    (hA0 : A 0 = 1) (hC0 : C 0 = 1) {U : Set ℂ} (hU : IsCompact U) :
    ∃ r₀ > (0 : ℝ), ∀ z ∈ U, ∀ t : ℂ, ‖t‖ ≤ r₀ → 2⁻¹ ≤ ‖pencilFun A C z t‖ := by
  have hcont : Continuous fun q : ℂ × ℂ => ‖pencilFun A C q.1 q.2‖ :=
    (continuous_pencilFun_uncurry hA hC).norm
  set V : Set (ℂ × ℂ) := (fun q : ℂ × ℂ => ‖pencilFun A C q.1 q.2‖) ⁻¹' Set.Ioi 2⁻¹ with hVdef
  have hmemV : ∀ z t : ℂ, (z, t) ∈ V ↔ 2⁻¹ < ‖pencilFun A C z t‖ := fun _ _ => Iff.rfl
  have hVopen : IsOpen V := hcont.isOpen_preimage _ isOpen_Ioi
  have hsub : U ×ˢ ({0} : Set ℂ) ⊆ V := by
    rintro ⟨z, t⟩ ⟨-, ht⟩
    rw [Set.mem_singleton_iff] at ht
    subst ht
    rw [hmemV, pencilFun_zero hA0 hC0, norm_one]
    norm_num
  obtain ⟨u, v, -, hvopen, hUu, hv0, huv⟩ :=
    generalized_tube_lemma hU isCompact_singleton hVopen hsub
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hvopen 0 (hv0 rfl)
  refine ⟨ε / 2, by positivity, fun z hz t ht => ?_⟩
  have htv : t ∈ v := hball (by
    rw [Metric.mem_ball, dist_zero_right]
    exact ht.trans_lt (by linarith))
  have hmem : (z, t) ∈ V := huv (Set.mk_mem_prod (hUu hz) htv)
  exact le_of_lt ((hmemV z t).mp hmem)

end PencilFun
-- [COPIED] end

/-! ### `eq:mobius-H-quadratic` at the level of the two symbols -/

-- [NEW]
section AbstractQuadratic

/-- The complex counterpart of `QuadraticPacket.mobius_pencil_quadratic`: with the residual
factors replaced by their linearizations, the pencil is exactly
`1 + (p₀-p)t + ((1-p)β₁E_C + pα₁E_A)t²` on the slice `eq:normalized-slice`. -/
theorem pencilFun_quadratic_model {a1 b1 EA EC p : ℝ} (hslice : a1 + b1 + EA + EC = 1) (t : ℂ) :
    pencilFun (fun u => (1 - (a1 : ℂ) * u) * (1 - (EA : ℂ) * u))
        (fun u => (1 + (b1 : ℂ) * u) * (1 + (EC : ℂ) * u)) (p : ℂ) t
      = 1 + ((b1 + EC - p : ℝ) : ℂ) * t
        + (((1 - p) * b1 * EC + p * a1 * EA : ℝ) : ℂ) * t ^ 2 := by
  have hsl : (a1 : ℂ) + (b1 : ℂ) + (EA : ℂ) + (EC : ℂ) = 1 := by
    exact_mod_cast congrArg (fun x : ℝ => (x : ℂ)) hslice
  rw [pencilFun]
  push_cast
  linear_combination (-((p : ℂ) * t)) * hsl

/-- **`eq:mobius-H-quadratic`, at the level of the two symbols.**  The quadratic normal form
depends on the residual factors only through the two first-order estimates
`eq:mobius-residual-first-order`, so this one statement covers a symbol with finitely many
parameters and one with infinitely many.  `a1`, `b1`, `EA`, `EC` are the paper's `α₁`, `β₁`,
`E_A`, `E_C`, and the hypothesis is the slice `eq:normalized-slice`. -/
theorem norm_pencilFun_sub_quadratic_le {Ares Cres : ℂ → ℂ} {a1 b1 EA EC p : ℝ} {t : ℂ}
    (ha1 : 0 ≤ a1) (hb1 : 0 ≤ b1) (hEA : 0 ≤ EA) (hEC : 0 ≤ EC)
    (hslice : a1 + b1 + EA + EC = 1)
    (hRA : ‖Ares t - (1 - (EA : ℂ) * t)‖ ≤ 2 * EA ^ 2 * ‖t‖ ^ 2)
    (hRC : ‖Cres t - (1 + (EC : ℂ) * t)‖ ≤ EC ^ 2 * ‖t‖ ^ 2) :
    ‖pencilFun (fun u => (1 - (a1 : ℂ) * u) * Ares u)
          (fun u => (1 + (b1 : ℂ) * u) * Cres u) (p : ℂ) t
        - (1 + ((b1 + EC - p : ℝ) : ℂ) * t
            + (((1 - p) * b1 * EC + p * a1 * EA : ℝ) : ℂ) * t ^ 2)‖
      ≤ (|1 - p| + 2 * |p|) * (1 + ‖t‖) * (EA + EC) ^ 2 * ‖t‖ ^ 2 := by
  have hu : (0 : ℝ) ≤ ‖t‖ := norm_nonneg t
  have hE0 : 0 ≤ EA + EC := by linarith
  have ha1' : a1 ≤ 1 := by linarith
  have hb1' : b1 ≤ 1 := by linarith
  -- the head factors
  have hfa : ‖1 - (a1 : ℂ) * t‖ ≤ 1 + ‖t‖ := by
    have h := norm_one_sub_mul_le ha1 t
    nlinarith
  have hfc : ‖1 + (b1 : ℂ) * t‖ ≤ 1 + ‖t‖ := by
    have h := norm_one_add_mul_le hb1 t
    nlinarith
  -- the decomposition
  have hid : pencilFun (fun u => (1 - (a1 : ℂ) * u) * Ares u)
        (fun u => (1 + (b1 : ℂ) * u) * Cres u) (p : ℂ) t
      - (1 + ((b1 + EC - p : ℝ) : ℂ) * t
          + (((1 - p) * b1 * EC + p * a1 * EA : ℝ) : ℂ) * t ^ 2)
      = (1 - (p : ℂ)) * ((1 + (b1 : ℂ) * t) * (Cres t - (1 + (EC : ℂ) * t)))
        + (p : ℂ) * ((1 - (a1 : ℂ) * t) * (Ares t - (1 - (EA : ℂ) * t))) := by
    rw [← pencilFun_quadratic_model hslice t, pencilFun, pencilFun]
    ring
  rw [hid]
  have hb1n : ‖(1 - (p : ℂ)) * ((1 + (b1 : ℂ) * t) * (Cres t - (1 + (EC : ℂ) * t)))‖
      ≤ |1 - p| * ((1 + ‖t‖) * ((EA + EC) ^ 2 * ‖t‖ ^ 2)) := by
    rw [norm_mul, norm_mul]
    have h1 : ‖(1 : ℂ) - (p : ℂ)‖ = |1 - p| := by
      rw [show (1 : ℂ) - (p : ℂ) = ((1 - p : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
        Real.norm_eq_abs]
    rw [h1]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    refine mul_le_mul hfc (hRC.trans ?_) (norm_nonneg _) (by positivity)
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg ‖t‖)
    nlinarith
  have hb2n : ‖(p : ℂ) * ((1 - (a1 : ℂ) * t) * (Ares t - (1 - (EA : ℂ) * t)))‖
      ≤ |p| * ((1 + ‖t‖) * (2 * (EA + EC) ^ 2 * ‖t‖ ^ 2)) := by
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    refine mul_le_mul hfa (hRA.trans ?_) (norm_nonneg _) (by positivity)
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg ‖t‖)
    nlinarith
  refine (norm_add_le _ _).trans ?_
  nlinarith [abs_nonneg (1 - p), abs_nonneg p, sq_nonneg ‖t‖,
    mul_nonneg (mul_nonneg hE0 hE0) (sq_nonneg ‖t‖)]

/-- **The passage from `eq:mobius-H-quadratic` to `eq:mobius-raw-normal-form`.**  Given any bound
`B` on the quadratic normal form at `p = p₀ + 2ry` and `t = σ/r`, the model `1 - 2yσ + σ²` is
reached at the cost of the `O(E^{3/2})` excess of
`QuadraticPacket.mobius_quadratic_error_bound`, rescaled by `(‖σ‖/r)²`.  The pencil enters only
through `hbase`, so the finite and the infinite symbol share this step. -/
theorem norm_sub_model_le_of_quadratic {H : ℂ → ℂ} {a1 b1 EA EC r y B : ℝ} {σ : ℂ}
    (ha1 : 0 ≤ a1) (hb1 : 0 ≤ b1) (hEA : 0 ≤ EA) (hEC : 0 ≤ EC)
    (hslice : a1 + b1 + EA + EC = 1) (hr : 0 < r)
    (hr2 : r ^ 2 = a1 * b1 * (EA + EC) + (1 - (EA + EC)) * EA * EC) (hy : |y| ≤ 3 / 2)
    (hbase : ‖H (σ / r)
        - (1 + ((b1 + EC - (b1 + EC + 2 * r * y) : ℝ) : ℂ) * (σ / r)
            + (((1 - (b1 + EC + 2 * r * y)) * b1 * EC
                + (b1 + EC + 2 * r * y) * a1 * EA : ℝ) : ℂ) * (σ / r) ^ 2)‖ ≤ B) :
    ‖H (σ / r) - (1 - 2 * (y : ℂ) * σ + σ ^ 2)‖
      ≤ B + 3 * (EA + EC) * Real.sqrt (EA + EC) * (‖σ‖ / r) ^ 2 := by
  have hrne : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have hab : a1 + b1 = 1 - (EA + EC) := by linarith
  have hnorm : ‖σ / r‖ = ‖σ‖ / r := by
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
  set p : ℝ := b1 + EC + 2 * r * y with hpdef
  set R2 : ℝ := a1 * b1 * (EA + EC) + (1 - (EA + EC)) * EA * EC with hR2def
  set q : ℝ := (1 - p) * b1 * EC + p * a1 * EA with hqdef
  have hcoeff : q - R2 = 2 * r * y * (a1 * EA - b1 * EC) := by
    rw [hqdef, hpdef, hR2def]
    exact mobius_quadratic_coeff_sub_radius_sq rfl hab
  have herr : |2 * r * y * (a1 * EA - b1 * EC)|
      ≤ 3 * (EA + EC) * Real.sqrt (EA + EC) :=
    mobius_quadratic_error_bound rfl hab ha1 hb1 hEA hEC hr.le hr2 hy
  have hmodel : (1 : ℂ) + ((b1 + EC - p : ℝ) : ℂ) * (σ / r) + ((q : ℝ) : ℂ) * (σ / r) ^ 2
      = (1 - 2 * (y : ℂ) * σ + σ ^ 2) + ((q - R2 : ℝ) : ℂ) * (σ / r) ^ 2 := by
    have hlin : ((b1 + EC - p : ℝ) : ℂ) * (σ / r) = -(2 * (y : ℂ) * σ) := by
      have hc : ((b1 + EC - p : ℝ) : ℂ) = -(2 * (r : ℂ) * (y : ℂ)) := by
        rw [hpdef]; push_cast; ring
      rw [hc]
      field_simp
    have hquad : ((R2 : ℝ) : ℂ) * (σ / r) ^ 2 = σ ^ 2 := by
      rw [← hr2]
      push_cast
      field_simp
    have hsub : ((q - R2 : ℝ) : ℂ) * (σ / r) ^ 2
        = ((q : ℝ) : ℂ) * (σ / r) ^ 2 - ((R2 : ℝ) : ℂ) * (σ / r) ^ 2 := by
      push_cast; ring
    rw [hsub, hquad, hlin]
    ring
  have hsplit : H (σ / r) - (1 - 2 * (y : ℂ) * σ + σ ^ 2)
      = (H (σ / r) - (1 + ((b1 + EC - p : ℝ) : ℂ) * (σ / r) + ((q : ℝ) : ℂ) * (σ / r) ^ 2))
        + ((q - R2 : ℝ) : ℂ) * (σ / r) ^ 2 := by
    rw [hmodel]; ring
  rw [hsplit]
  refine (norm_add_le _ _).trans ?_
  have hexcess : ‖((q - R2 : ℝ) : ℂ) * (σ / r) ^ 2‖
      ≤ 3 * (EA + EC) * Real.sqrt (EA + EC) * (‖σ‖ / r) ^ 2 := by
    rw [norm_mul, norm_pow, hnorm, Complex.norm_real, Real.norm_eq_abs, hcoeff]
    exact mul_le_mul_of_nonneg_right herr (by positivity)
  linarith

/-- **`eq:mobius-raw-normal-form` in the paper's `O(E^{1/2})` form, at the level of the two
symbols.**  On the packet scale `r ≥ c\sqrt E` and for `‖σ‖ ≤ M`, the model bound of
`norm_sub_model_le_of_quadratic` collapses to `K\sqrt E` with `K = (15M²c + 12M³)/c³`; the
statement is multiplied through by `c³` to stay division-free.  The pencil again enters only
through `hbase`. -/
theorem norm_sub_model_le_sqrt_of_model {H : ℂ → ℂ} {M c a1 b1 EA EC r y : ℝ} {σ : ℂ}
    (ha1 : 0 ≤ a1) (hb1 : 0 ≤ b1) (hEA : 0 ≤ EA) (hEC : 0 ≤ EC)
    (hslice : a1 + b1 + EA + EC = 1) (hc : 0 < c) (hr : 0 < r)
    (hr2 : r ^ 2 = a1 * b1 * (EA + EC) + (1 - (EA + EC)) * EA * EC)
    (hrc : c * Real.sqrt (EA + EC) ≤ r) (hσ : ‖σ‖ ≤ M) (hy : |y| ≤ 3 / 2)
    (hbase : ‖H (σ / r) - (1 - 2 * (y : ℂ) * σ + σ ^ 2)‖
        ≤ (|1 - (b1 + EC + 2 * r * y)| + 2 * |b1 + EC + 2 * r * y|)
              * (1 + ‖σ‖ / r) * (EA + EC) ^ 2 * (‖σ‖ / r) ^ 2
          + 3 * (EA + EC) * Real.sqrt (EA + EC) * (‖σ‖ / r) ^ 2) :
    c ^ 3 * ‖H (σ / r) - (1 - 2 * (y : ℂ) * σ + σ ^ 2)‖
      ≤ (15 * M ^ 2 * c + 12 * M ^ 3) * Real.sqrt (EA + EC) := by
  have hE0 : (0 : ℝ) ≤ EA + EC := by linarith
  have hE1 : EA + EC ≤ 1 := by linarith
  have hab : a1 + b1 = 1 - (EA + EC) := by linarith
  -- the pencil parameter stays bounded, so the residual coefficient is at most `12`
  have hrsq : r ^ 2 ≤ EA + EC := by
    rw [hr2]; exact mobius_radius_sq_le rfl hab ha1 hb1 hEA hEC
  have hrle : r ≤ 1 := by nlinarith
  have hry : |2 * r * y| ≤ 3 := by
    have h : |2 * r * y| = 2 * r * |y| := by
      rw [abs_mul, abs_mul, abs_of_nonneg hr.le]
      norm_num
    rw [h]; nlinarith [abs_nonneg y]
  have hry1 : -3 ≤ 2 * r * y := by have := neg_abs_le (2 * r * y); linarith
  have hry2 : 2 * r * y ≤ 3 := by have := le_abs_self (2 * r * y); linarith
  have hpb : |b1 + EC + 2 * r * y| ≤ 4 := by rw [abs_le]; constructor <;> linarith
  have hpb2 : |1 - (b1 + EC + 2 * r * y)| ≤ 4 := by rw [abs_le]; constructor <;> linarith
  have hcoef : |1 - (b1 + EC + 2 * r * y)| + 2 * |b1 + EC + 2 * r * y| ≤ 12 := by linarith
  have hb : ‖H (σ / r) - (1 - 2 * (y : ℂ) * σ + σ ^ 2)‖
      ≤ 12 * (1 + ‖σ‖ / r) * (EA + EC) ^ 2 * (‖σ‖ / r) ^ 2
        + 3 * (EA + EC) * Real.sqrt (EA + EC) * (‖σ‖ / r) ^ 2 := by
    refine hbase.trans ?_
    have hnn : (0 : ℝ) ≤ (1 + ‖σ‖ / r) * (EA + EC) ^ 2 * (‖σ‖ / r) ^ 2 := by
      have : (0 : ℝ) ≤ ‖σ‖ / r := div_nonneg (norm_nonneg σ) hr.le
      positivity
    nlinarith [mul_le_mul_of_nonneg_right hcoef hnn]
  -- reduce to polynomial arithmetic in `e = √E`
  set E : ℝ := EA + EC with hEdef
  set e : ℝ := Real.sqrt E with hedef
  set u : ℝ := ‖σ‖ / r with hudef
  have he2 : e ^ 2 = E := by rw [hedef]; exact Real.sq_sqrt hE0
  have he0 : (0 : ℝ) ≤ e := by rw [hedef]; exact Real.sqrt_nonneg E
  have he1 : e ≤ 1 := by nlinarith
  have hu0 : (0 : ℝ) ≤ u := by rw [hudef]; exact div_nonneg (norm_nonneg σ) hr.le
  have hur : u * r = ‖σ‖ := by rw [hudef]; exact div_mul_cancel₀ _ hr.ne'
  have hkey : u * (c * e) ≤ M := by
    have h1 : u * (c * e) ≤ u * r := mul_le_mul_of_nonneg_left hrc hu0
    rw [hur] at h1; linarith
  have hce0 : (0 : ℝ) ≤ u * (c * e) := by positivity
  have h2 : (u * (c * e)) ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ hce0 hkey 2
  have h3 : (u * (c * e)) ^ 3 ≤ M ^ 3 := pow_le_pow_left₀ hce0 hkey 3
  have hcb : c ^ 3 * ‖H (σ / r) - (1 - 2 * (y : ℂ) * σ + σ ^ 2)‖
      ≤ c ^ 3 * (12 * (1 + u) * E ^ 2 * u ^ 2 + 3 * E * e * u ^ 2) :=
    mul_le_mul_of_nonneg_left hb (by positivity)
  refine hcb.trans ?_
  rw [← he2]
  have k1 : 12 * c * e ^ 2 * ((u * (c * e)) ^ 2) ≤ 12 * c * e ^ 2 * M ^ 2 :=
    mul_le_mul_of_nonneg_left h2 (by positivity)
  have k2 : 12 * e * ((u * (c * e)) ^ 3) ≤ 12 * e * M ^ 3 :=
    mul_le_mul_of_nonneg_left h3 (by positivity)
  have k3 : 3 * c * e * ((u * (c * e)) ^ 2) ≤ 3 * c * e * M ^ 2 :=
    mul_le_mul_of_nonneg_left h2 (by positivity)
  have k4 : 12 * c * e ^ 2 * M ^ 2 ≤ 12 * c * e * M ^ 2 := by
    have h := mul_nonneg (mul_nonneg (mul_nonneg hc.le he0) (sq_nonneg M))
      (by linarith only [he1] : (0 : ℝ) ≤ 1 - e)
    linarith only [h]
  have hexp : c ^ 3 * (12 * (1 + u) * (e ^ 2) ^ 2 * u ^ 2 + 3 * e ^ 2 * e * u ^ 2)
      = 12 * c * e ^ 2 * ((u * (c * e)) ^ 2) + 12 * e * ((u * (c * e)) ^ 3)
        + 3 * c * e * ((u * (c * e)) ^ 2) := by ring
  rw [hexp]
  linarith only [k1, k2, k3, k4]

end AbstractQuadratic

/-! ### `eq:mobius-H-quadratic` for the finite-parameter pencil -/

-- [NEW]
namespace SESymbol

/-- `\tilde A(t) = e^{-γt}∏_{i≥2}(1 - α_i t)` of the proof of `lem:mobius-quadratic-packet`. -/
noncomputable def resNumerAt (s : SESymbol ℝ) (t : ℂ) : ℂ :=
  Complex.exp (-((s.gamma : ℂ) * t)) * linProdNegAt s.alpha.tail t

/-- `\tilde C(t) = ∏_{j≥2}(1 + β_j t)` of the proof of `lem:mobius-quadratic-packet`. -/
noncomputable def resDenomAt (s : SESymbol ℝ) (t : ℂ) : ℂ := linProdAt s.beta.tail t

/-- `A(t) = (1 - α₁t)\tilde A(t)`. -/
theorem numerAt_eq_mul (s : SESymbol ℝ) (t : ℂ) :
    s.numerAt t = (1 - ((s.alphaOne : ℝ) : ℂ) * t) * s.resNumerAt t := by
  rw [numerAt, resNumerAt, alphaOne, linProdNegAt_eq_headI_mul s.alpha t]
  ring

/-- `C(t) = (1 + β₁t)\tilde C(t)`. -/
theorem denomCAt_eq_mul (s : SESymbol ℝ) (t : ℂ) :
    s.denomCAt t = (1 + ((s.betaOne : ℝ) : ℂ) * t) * s.resDenomAt t := by
  rw [denomCAt, resDenomAt, betaOne, linProdAt_eq_headI_mul s.beta t]

variable {s : SESymbol ℝ}

/-- **`eq:mobius-residual-first-order`, numerator.**  `\tilde A(t) = 1 - E_At + O(E_A²t²)`. -/
theorem norm_resNumerAt_sub_linear_le (hs : s.OnSlice) {t : ℂ}
    (ht : ‖t‖ * s.resA ≤ 1 / 2) :
    ‖s.resNumerAt t - (1 - ((s.resA : ℝ) : ℂ) * t)‖ ≤ 2 * s.resA ^ 2 * ‖t‖ ^ 2 :=
  norm_exp_mul_linProdNegAt_sub_linear_le hs.gamma_nonneg _ hs.alpha_tail_nonneg ht

/-- **`eq:mobius-residual-first-order`, denominator.**  `\tilde C(t) = 1 + E_Ct + O(E_C²t²)`. -/
theorem norm_resDenomAt_sub_linear_le (hs : s.OnSlice) {t : ℂ}
    (ht : ‖t‖ * s.resC ≤ 1 / 2) :
    ‖s.resDenomAt t - (1 + ((s.resC : ℝ) : ℂ) * t)‖ ≤ s.resC ^ 2 * ‖t‖ ^ 2 :=
  norm_linProdAt_sub_linear_le _ hs.beta_tail_nonneg ht

/-- The finite-parameter pencil is `pencilFun` at its two symbols. -/
theorem pencilAt_eq_pencilFun (s : SESymbol ℝ) (p : ℝ) (t : ℂ) :
    s.pencilAt p t = pencilFun s.numerAt s.denomCAt (p : ℂ) t := rfl

/-- The same, with the dominant zero and pole factored off as in the proof of
`lem:mobius-quadratic-packet`. -/
theorem pencilAt_eq_pencilFun_res (s : SESymbol ℝ) (p : ℝ) (t : ℂ) :
    s.pencilAt p t
      = pencilFun (fun u => (1 - ((s.alphaOne : ℝ) : ℂ) * u) * s.resNumerAt u)
          (fun u => (1 + ((s.betaOne : ℝ) : ℂ) * u) * s.resDenomAt u) (p : ℂ) t := by
  rw [pencilAt, pencilFun, ← s.numerAt_eq_mul t, ← s.denomCAt_eq_mul t]

/-- **`eq:mobius-H-quadratic` for the finite-parameter `H_p`.**  The corollary of
`norm_pencilFun_sub_quadratic_le` at the finite products. -/
theorem norm_pencilAt_sub_quadratic_le (hs : s.OnSlice) (p : ℝ) {t : ℂ}
    (hA : ‖t‖ * s.resA ≤ 1 / 2) (hC : ‖t‖ * s.resC ≤ 1 / 2) :
    ‖s.pencilAt p t
        - (1 + ((s.p0 - p : ℝ) : ℂ) * t
            + (((1 - p) * s.betaOne * s.resC + p * s.alphaOne * s.resA : ℝ) : ℂ) * t ^ 2)‖
      ≤ (|1 - p| + 2 * |p|) * (1 + ‖t‖) * s.resMass ^ 2 * ‖t‖ ^ 2 := by
  rw [pencilAt_eq_pencilFun_res, p0, resMass]
  exact norm_pencilFun_sub_quadratic_le hs.alphaOne_nonneg hs.betaOne_nonneg hs.resA_nonneg
    hs.resC_nonneg hs.packet_sum (norm_resNumerAt_sub_linear_le hs hA)
    (norm_resDenomAt_sub_linear_le hs hC)

end SESymbol

/-! ### `eq:mobius-raw-normal-form` at `j = ℓ = 0` -/

-- [NEW]
namespace SESymbol

variable {s : SESymbol ℝ}

/-- **`eq:mobius-raw-normal-form`, the case `j = ℓ = 0`, for the pencil itself.**  At
`p = p₀ + 2ry` and `t = σ/r` the pencil differs from the model `1 - 2yσ + σ²` by the residual
error of `norm_pencilAt_sub_quadratic_le` together with the `O(E^{3/2})` excess of
`QuadraticPacket.mobius_quadratic_error_bound`, rescaled by `(‖σ‖/r)²`. -/
theorem norm_pencilAt_sub_model_le (hs : s.OnSlice) {r y : ℝ} {σ : ℂ}
    (hr : 0 < r) (hr2 : r ^ 2 = s.radiusSq) (hy : |y| ≤ 3 / 2)
    (hA : ‖σ‖ / r * s.resA ≤ 1 / 2) (hC : ‖σ‖ / r * s.resC ≤ 1 / 2) :
    ‖s.pencilAt (s.p0 + 2 * r * y) (σ / r) - (1 - 2 * (y : ℂ) * σ + σ ^ 2)‖
      ≤ (|1 - (s.p0 + 2 * r * y)| + 2 * |s.p0 + 2 * r * y|)
            * (1 + ‖σ‖ / r) * s.resMass ^ 2 * (‖σ‖ / r) ^ 2
        + 3 * s.resMass * Real.sqrt s.resMass * (‖σ‖ / r) ^ 2 := by
  have hnorm : ‖σ / r‖ = ‖σ‖ / r := by
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
  have hbase := norm_pencilAt_sub_quadratic_le hs (s.p0 + 2 * r * y) (t := σ / r)
    (by rwa [hnorm]) (by rwa [hnorm])
  rw [hnorm, p0, resMass] at hbase
  rw [p0, resMass]
  rw [radiusSq, resMass] at hr2
  exact norm_sub_model_le_of_quadratic hs.alphaOne_nonneg hs.betaOne_nonneg hs.resA_nonneg
    hs.resC_nonneg hs.packet_sum hr hr2 hy hbase

/-- **`eq:mobius-raw-normal-form` in the paper's `O(E^{1/2})` form, at `j = ℓ = 0`.**  On the
packet scale `r ≥ c\sqrt E` and for `‖σ‖ ≤ M` — the paper's `|s| ≤ 2M` with `r ≍ E^{1/2}` — the
error in the normal form is `O(E^{1/2})`, with the constant `(15M²c + 12M³)/c³` explicit.  The
statement is multiplied through by `c³` to stay division-free. -/
theorem norm_pencilAt_sub_model_le_sqrt (hs : s.OnSlice) {M c r y : ℝ} {σ : ℂ}
    (hc : 0 < c) (hr : 0 < r) (hr2 : r ^ 2 = s.radiusSq)
    (hrc : c * Real.sqrt s.resMass ≤ r) (hσ : ‖σ‖ ≤ M) (hy : |y| ≤ 3 / 2)
    (hA : ‖σ‖ / r * s.resA ≤ 1 / 2) (hC : ‖σ‖ / r * s.resC ≤ 1 / 2) :
    c ^ 3 * ‖s.pencilAt (s.p0 + 2 * r * y) (σ / r) - (1 - 2 * (y : ℂ) * σ + σ ^ 2)‖
      ≤ (15 * M ^ 2 * c + 12 * M ^ 3) * Real.sqrt s.resMass := by
  have hbase := norm_pencilAt_sub_model_le hs hr hr2 hy hA hC
  rw [p0, resMass] at hbase ⊢
  rw [radiusSq, resMass] at hr2
  rw [resMass] at hrc
  exact norm_sub_model_le_sqrt_of_model hs.alphaOne_nonneg hs.betaOne_nonneg hs.resA_nonneg
    hs.resC_nonneg hs.packet_sum hc hr hr2 hrc hσ hy hbase

end SESymbol

/-! ### The infinite-parameter symbol

`eq:SE-symbol` allows infinitely many `α_i` and `β_j`, and `lem:mobius-quadratic-packet` runs on
that generality: `E_A = γ + ∑_{i≥2}α_i` is a genuine tail.  The products are then infinite, and
the estimates above transfer to them because the finite bound depends on the parameters only
through their *sum*, which is monotone in the truncation. -/

-- [COPIED] EdreiClass/Approximants.lean, the `linTProd` block and the `edreiA`/`edreiC`
-- definitions.  The polynomial-approximant half (`linTProdApprox` convergence to `linTProd` is
-- kept, since the entirety of `linTProd` rests on it; `edreiAApprox`, `edreiF` and the
-- iterated-derivative statements are not needed here and are not copied).
section TProd

open Filter Topology

private theorem norm_le_of_mem_closedBall {R : ℝ} {t : ℂ}
    (ht : t ∈ Metric.closedBall (0 : ℂ) R) : ‖t‖ ≤ R := by simpa using ht

/-- The infinite product `∏' i, (1 + cᵢ t)`. -/
noncomputable def linTProd (c : ℕ → ℝ) (t : ℂ) : ℂ := ∏' i, (1 + (c i : ℂ) * t)

/-- The truncation of `linTProd` at its first `N` factors. -/
noncomputable def linTProdApprox (c : ℕ → ℝ) (N : ℕ) (t : ℂ) : ℂ :=
  ∏ i ∈ Finset.range N, (1 + (c i : ℂ) * t)

/-- Negating the parameters exhibits the `∏ (1 - αᵢ t)` form of `eq:fAC`. -/
theorem linTProdApprox_neg (c : ℕ → ℝ) (N : ℕ) (t : ℂ) :
    linTProdApprox (fun i ↦ -c i) N t = ∏ i ∈ Finset.range N, (1 - (c i : ℂ) * t) := by
  unfold linTProdApprox
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  push_cast
  ring

theorem differentiable_linTProdApprox (c : ℕ → ℝ) (N : ℕ) :
    Differentiable ℂ (linTProdApprox c N) := by
  induction N with
  | zero =>
      have hzero : linTProdApprox c 0 = fun _ : ℂ ↦ (1 : ℂ) := by
        funext t
        simp [linTProdApprox]
      rw [hzero]
      exact differentiable_const _
  | succ N ih =>
      have hstep : linTProdApprox c (N + 1)
          = fun t ↦ linTProdApprox c N t * (1 + (c N : ℂ) * t) := by
        funext t
        simp [linTProdApprox, Finset.prod_range_succ]
      rw [hstep]
      exact ih.mul ((differentiable_const _).add ((differentiable_const _).mul differentiable_id))

/-- The truncated products converge uniformly on every closed disc. -/
theorem tendstoUniformlyOn_linTProdApprox {c : ℕ → ℝ} (hc : Summable fun i ↦ |c i|) (R : ℝ) :
    TendstoUniformlyOn (linTProdApprox c) (linTProd c) atTop (Metric.closedBall (0 : ℂ) R) := by
  have hu : Summable fun i ↦ |c i| * max R 0 := hc.mul_right _
  have hb : ∀ᶠ n in atTop, ∀ t ∈ Metric.closedBall (0 : ℂ) R,
      ‖(c n : ℂ) * t‖ ≤ |c n| * max R 0 := by
    filter_upwards with n t ht
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have ht' : ‖t‖ ≤ max R 0 := (norm_le_of_mem_closedBall ht).trans (le_max_left _ _)
    gcongr
  have hcts : ∀ n : ℕ, ContinuousOn (fun t : ℂ ↦ (c n : ℂ) * t) (Metric.closedBall (0 : ℂ) R) :=
    fun n ↦ (continuous_const.mul continuous_id).continuousOn
  exact (Summable.hasProdUniformlyOn_nat_one_add (isCompact_closedBall _ _) hu hb
    hcts).tendstoUniformlyOn_finsetRange

/-- Uniform convergence on every closed disc centered at the origin is locally uniform
convergence on the plane. -/
theorem tendstoLocallyUniformly_of_closedBall {F : ℕ → ℂ → ℂ} {f : ℂ → ℂ}
    (h : ∀ R : ℝ, TendstoUniformlyOn F f atTop (Metric.closedBall 0 R)) :
    TendstoLocallyUniformly F f atTop := by
  rw [tendstoLocallyUniformly_iff_forall_isCompact]
  intro K hK
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : ℂ)
  exact (h R).mono hR

theorem tendstoLocallyUniformly_linTProdApprox {c : ℕ → ℝ} (hc : Summable fun i ↦ |c i|) :
    TendstoLocallyUniformly (linTProdApprox c) (linTProd c) atTop :=
  tendstoLocallyUniformly_of_closedBall fun R ↦ tendstoUniformlyOn_linTProdApprox hc R

/-- The limit product is entire. -/
theorem differentiable_linTProd {c : ℕ → ℝ} (hc : Summable fun i ↦ |c i|) :
    Differentiable ℂ (linTProd c) := by
  rw [← differentiableOn_univ]
  refine TendstoLocallyUniformlyOn.differentiableOn (F := fun N ↦ linTProdApprox c N)
    (φ := atTop) ?_ ?_ isOpen_univ
  · rw [tendstoLocallyUniformlyOn_univ]
    exact tendstoLocallyUniformly_linTProdApprox hc
  · filter_upwards with N using (differentiable_linTProdApprox c N).differentiableOn

/-- `A(t) = exp (-γ t) ∏' i, (1 - αᵢ t)` of `eq:fAC`. -/
noncomputable def edreiA (γ : ℝ) (α : ℕ → ℝ) (t : ℂ) : ℂ :=
  Complex.exp (-(γ : ℂ) * t) * linTProd (fun i ↦ -α i) t

/-- `C(t) = ∏' j, (1 + βⱼ t)` of `eq:fAC`. -/
noncomputable def edreiC (β : ℕ → ℝ) : ℂ → ℂ := linTProd β

/-- `H_z(t) = (1 - z) C(t) + z A(t)` of `eq:Hp`. -/
noncomputable def edreiH (γ : ℝ) (α β : ℕ → ℝ) (z t : ℂ) : ℂ :=
  (1 - z) * edreiC β t + z * edreiA γ α t

theorem summable_neg_abs {α : ℕ → ℝ} (hα : Summable fun i ↦ |α i|) :
    Summable fun i ↦ |(fun i ↦ -α i) i| := by simpa using hα

theorem differentiable_edreiA {α : ℕ → ℝ} (hα : Summable fun i ↦ |α i|) (γ : ℝ) :
    Differentiable ℂ (edreiA γ α) := by
  unfold edreiA
  exact (Complex.differentiable_exp.comp
    ((differentiable_const _).mul differentiable_id)).mul
    (differentiable_linTProd (summable_neg_abs hα))

theorem differentiable_edreiC {β : ℕ → ℝ} (hβ : Summable fun j ↦ |β j|) :
    Differentiable ℂ (edreiC β) := differentiable_linTProd hβ

end TProd
-- [COPIED] end

/-! ### `eq:mobius-residual-first-order` for the infinite products -/

-- [NEW]
section TProdEstimates

open Filter Topology

/-- The `N`-th truncation as a list product, so the list estimate applies to it. -/
theorem linProdAt_range (c : ℕ → ℝ) (N : ℕ) (t : ℂ) :
    linProdAt ((List.range N).map c) t = linTProdApprox c N t := by
  induction N with
  | zero => simp [linProdAt, linTProdApprox]
  | succ N ih =>
      have h : linProdAt ((List.range (N + 1)).map c) t
          = linProdAt ((List.range N).map c) t * (1 + (c N : ℂ) * t) := by
        simp [linProdAt, List.range_succ]
      rw [h, ih]
      simp [linTProdApprox, Finset.prod_range_succ]

theorem sum_range_map (c : ℕ → ℝ) (N : ℕ) :
    ((List.range N).map c).sum = ∑ i ∈ Finset.range N, c i := by
  induction N with
  | zero => simp
  | succ N ih => rw [List.range_succ, List.map_append, List.sum_append, ih,
      Finset.sum_range_succ]; simp

theorem multipliable_linTProd {c : ℕ → ℝ} (hc : Summable fun i ↦ |c i|) (t : ℂ) :
    Multipliable fun i => 1 + (c i : ℂ) * t := by
  refine multipliable_one_add_of_summable ?_
  have : (fun i => ‖(c i : ℂ) * t‖) = fun i => |c i| * ‖t‖ := by
    funext i
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  rw [this]
  exact hc.mul_right _

/-- **`eq:mobius-residual-first-order` for `∏'(1 + c_i t)`.**  The finite bound depends on the
parameters only through their sum, and the partial sums increase to `∑' c_i`, so the estimate
passes to the limit unchanged. -/
theorem norm_linTProd_sub_linear_le {c : ℕ → ℝ} (hc0 : ∀ i, 0 ≤ c i) (hc : Summable c) {t : ℂ}
    (ht : ‖t‖ * (∑' i, c i) ≤ 1 / 2) :
    ‖linTProd c t - (1 + ((∑' i, c i : ℝ) : ℂ) * t)‖ ≤ (∑' i, c i) ^ 2 * ‖t‖ ^ 2 := by
  have hu : (0 : ℝ) ≤ ‖t‖ := norm_nonneg t
  have habs : Summable fun i => |c i| := by
    have : (fun i => |c i|) = c := by funext i; exact abs_of_nonneg (hc0 i)
    rw [this]; exact hc
  set S : ℝ := ∑' i, c i with hSdef
  have hS0 : 0 ≤ S := tsum_nonneg hc0
  -- the truncations obey the finite bound, uniformly in `N`
  have hbound : ∀ N : ℕ, ‖linTProdApprox c N t
      - (1 + ((∑ i ∈ Finset.range N, c i : ℝ) : ℂ) * t)‖ ≤ S ^ 2 * ‖t‖ ^ 2 := by
    intro N
    have hSN : ∑ i ∈ Finset.range N, c i ≤ S := hc.sum_le_tsum _ (fun i _ => hc0 i)
    have hSN0 : (0 : ℝ) ≤ ∑ i ∈ Finset.range N, c i := Finset.sum_nonneg fun i _ => hc0 i
    have hmem : ∀ a ∈ (List.range N).map c, 0 ≤ a := by
      intro a ha
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp ha
      exact hc0 i
    have hlist := norm_linProdAt_sub_linear_le ((List.range N).map c) hmem (t := t)
      (by rw [sum_range_map]; nlinarith)
    rw [linProdAt_range, sum_range_map] at hlist
    refine hlist.trans ?_
    have hsq : (∑ i ∈ Finset.range N, c i) ^ 2 ≤ S ^ 2 := by nlinarith
    nlinarith [sq_nonneg ‖t‖]
  -- and both sides converge
  have hPtend : Tendsto (fun N => linTProdApprox c N t) atTop (𝓝 (linTProd c t)) :=
    (multipliable_linTProd habs t).hasProd.tendsto_prod_nat
  have hStend : Tendsto (fun N => ∑ i ∈ Finset.range N, c i) atTop (𝓝 S) :=
    hc.hasSum.tendsto_sum_nat
  have hcast : Tendsto (fun N => (((∑ i ∈ Finset.range N, c i : ℝ)) : ℂ)) atTop
      (𝓝 ((S : ℝ) : ℂ)) := (Complex.continuous_ofReal.tendsto S).comp hStend
  have hlin : Tendsto (fun N => (1 : ℂ) + (((∑ i ∈ Finset.range N, c i : ℝ)) : ℂ) * t) atTop
      (𝓝 (1 + ((S : ℝ) : ℂ) * t)) := (hcast.mul_const t).const_add 1
  exact le_of_tendsto (hPtend.sub hlin).norm (Filter.Eventually.of_forall hbound)

/-- Negating the parameters is reflecting the variable. -/
theorem linTProd_neg_param (c : ℕ → ℝ) (t : ℂ) :
    linTProd (fun i => -c i) t = linTProd c (-t) := by
  unfold linTProd
  refine tprod_congr fun i => ?_
  push_cast
  ring

/-- **`eq:mobius-residual-first-order` for `∏'(1 - c_i t)`**, the previous statement at `-t`. -/
theorem norm_linTProdNeg_sub_linear_le {c : ℕ → ℝ} (hc0 : ∀ i, 0 ≤ c i) (hc : Summable c) {t : ℂ}
    (ht : ‖t‖ * (∑' i, c i) ≤ 1 / 2) :
    ‖linTProd (fun i => -c i) t - (1 - ((∑' i, c i : ℝ) : ℂ) * t)‖
      ≤ (∑' i, c i) ^ 2 * ‖t‖ ^ 2 := by
  have h := norm_linTProd_sub_linear_le hc0 hc (t := -t) (by rwa [norm_neg])
  rw [← linTProd_neg_param, norm_neg] at h
  have heq : (1 : ℂ) + ((∑' i, c i : ℝ) : ℂ) * (-t) = 1 - ((∑' i, c i : ℝ) : ℂ) * t := by ring
  rwa [heq] at h

end TProdEstimates

/-! ### The packet data of `eq:mobius-p0-r` for infinitely many parameters -/

-- [NEW]
section InfinitePacket

variable {γ : ℝ} {α β : ℕ → ℝ}

/-- `eq:normalized-slice` for a symbol with infinitely many parameters: the Schoenberg--Edrei
positivity, summability of the two parameter families, and `d_1 = γ + ∑α_i + ∑β_j = 1`. -/
structure OnSliceN (γ : ℝ) (α β : ℕ → ℝ) : Prop where
  /-- The exponential rate is nonnegative. -/
  gamma_nonneg : 0 ≤ γ
  /-- Every numerator parameter is nonnegative. -/
  alpha_nonneg : ∀ i, 0 ≤ α i
  /-- Every denominator parameter is nonnegative. -/
  beta_nonneg : ∀ j, 0 ≤ β j
  /-- The numerator parameters are summable. -/
  alpha_summable : Summable α
  /-- The denominator parameters are summable. -/
  beta_summable : Summable β
  /-- `eq:normalized-slice`: `d_1 = 1`. -/
  sum_eq_one : γ + (∑' i, α i) + (∑' j, β j) = 1

/-- `E_A = γ + ∑_{i≥2}α_i` of `lem:mobius-quadratic-packet`. -/
noncomputable def resAN (γ : ℝ) (α : ℕ → ℝ) : ℝ := γ + ∑' i, α (i + 1)

/-- `E_C = ∑_{j≥2}β_j` of `lem:mobius-quadratic-packet`. -/
noncomputable def resCN (β : ℕ → ℝ) : ℝ := ∑' j, β (j + 1)

/-- `E = E_A + E_C` of `eq:residual-mass`. -/
noncomputable def resMassN (γ : ℝ) (α β : ℕ → ℝ) : ℝ := resAN γ α + resCN β

/-- `p₀ = β₁ + E_C` of `eq:mobius-p0-r`. -/
noncomputable def p0N (β : ℕ → ℝ) : ℝ := β 0 + resCN β

/-- `r² = α₁β₁E + (1-E)E_AE_C` of `eq:mobius-p0-r`. -/
noncomputable def radiusSqN (γ : ℝ) (α β : ℕ → ℝ) : ℝ :=
  α 0 * β 0 * resMassN γ α β + (1 - resMassN γ α β) * resAN γ α * resCN β

/-- `\tilde A(t) = e^{-γt}∏'_{i≥2}(1 - α_i t)`. -/
noncomputable def resNumerN (γ : ℝ) (α : ℕ → ℝ) (t : ℂ) : ℂ :=
  Complex.exp (-((γ : ℂ) * t)) * linTProd (fun i => -α (i + 1)) t

/-- `\tilde C(t) = ∏'_{j≥2}(1 + β_j t)`. -/
noncomputable def resDenomN (β : ℕ → ℝ) (t : ℂ) : ℂ := linTProd (fun j => β (j + 1)) t

theorem OnSliceN.alpha_abs (h : OnSliceN γ α β) : Summable fun i => |α i| := by
  have hr : (fun i => |α i|) = α := funext fun i => abs_of_nonneg (h.alpha_nonneg i)
  rw [hr]; exact h.alpha_summable

theorem OnSliceN.beta_abs (h : OnSliceN γ α β) : Summable fun j => |β j| := by
  have hr : (fun j => |β j|) = β := funext fun j => abs_of_nonneg (h.beta_nonneg j)
  rw [hr]; exact h.beta_summable

theorem OnSliceN.alphaTail_summable (h : OnSliceN γ α β) : Summable fun i => α (i + 1) :=
  (summable_nat_add_iff 1).2 h.alpha_summable

theorem OnSliceN.betaTail_summable (h : OnSliceN γ α β) : Summable fun j => β (j + 1) :=
  (summable_nat_add_iff 1).2 h.beta_summable

theorem OnSliceN.resAN_nonneg (h : OnSliceN γ α β) : 0 ≤ resAN γ α :=
  add_nonneg h.gamma_nonneg (tsum_nonneg fun _ => h.alpha_nonneg _)

theorem OnSliceN.resCN_nonneg (h : OnSliceN γ α β) : 0 ≤ resCN β :=
  tsum_nonneg fun _ => h.beta_nonneg _

/-- **`eq:normalized-slice` in the packet variables**, for infinitely many parameters. -/
theorem OnSliceN.packet_sum (h : OnSliceN γ α β) :
    α 0 + β 0 + resAN γ α + resCN β = 1 := by
  have hA := h.alpha_summable.tsum_eq_zero_add
  have hB := h.beta_summable.tsum_eq_zero_add
  have hs := h.sum_eq_one
  rw [hA, hB] at hs
  rw [resAN, resCN]
  linarith

/-- `A(t) = (1 - α₁t)\tilde A(t)`, splitting off the dominant zero of the infinite product. -/
theorem edreiA_eq_mul (hα : Summable fun i => |α i|) (γ : ℝ) (t : ℂ) :
    edreiA γ α t = (1 - ((α 0 : ℝ) : ℂ) * t) * resNumerN γ α t := by
  have htail : Summable fun i => |(-α (i + 1))| := by
    simpa using (summable_nat_add_iff 1).2 hα
  have hshift : Multipliable fun i : ℕ => 1 + ((-α (i + 1) : ℝ) : ℂ) * t :=
    multipliable_linTProd (c := fun i => -α (i + 1)) htail t
  have hsplit : linTProd (fun i => -α i) t
      = (1 + ((-α 0 : ℝ) : ℂ) * t) * linTProd (fun i => -α (i + 1)) t := by
    unfold linTProd
    exact tprod_eq_zero_mul' hshift
  rw [edreiA, hsplit, neg_mul, resNumerN]
  push_cast
  ring

/-- `C(t) = (1 + β₁t)\tilde C(t)`. -/
theorem edreiC_eq_mul (hβ : Summable fun j => |β j|) (t : ℂ) :
    edreiC β t = (1 + ((β 0 : ℝ) : ℂ) * t) * resDenomN β t := by
  have htail : Summable fun j => |β (j + 1)| := (summable_nat_add_iff 1).2 hβ
  have hshift : Multipliable fun j : ℕ => 1 + ((β (j + 1) : ℝ) : ℂ) * t :=
    multipliable_linTProd (c := fun j => β (j + 1)) htail t
  rw [edreiC, resDenomN]
  unfold linTProd
  exact tprod_eq_zero_mul' hshift

/-- **`eq:mobius-residual-first-order`, numerator, infinitely many parameters.** -/
theorem norm_resNumerN_sub_linear_le (h : OnSliceN γ α β) {t : ℂ}
    (ht : ‖t‖ * resAN γ α ≤ 1 / 2) :
    ‖resNumerN γ α t - ((1 : ℂ) - ((resAN γ α : ℝ) : ℂ) * t)‖
      ≤ 2 * resAN γ α ^ 2 * ‖t‖ ^ 2 := by
  have hn : ∀ i, 0 ≤ α (i + 1) := fun i => h.alpha_nonneg _
  have hS0 : 0 ≤ ∑' i, α (i + 1) := tsum_nonneg hn
  have ht' : ‖t‖ * (∑' i, α (i + 1)) ≤ 1 / 2 := by
    rw [resAN] at ht; nlinarith [norm_nonneg t, h.gamma_nonneg]
  rw [resNumerN, resAN]
  exact norm_exp_mul_sub_linear_le h.gamma_nonneg hS0 (by rw [← resAN]; exact ht)
    (norm_linTProdNeg_sub_linear_le hn h.alphaTail_summable ht')

/-- **`eq:mobius-residual-first-order`, denominator, infinitely many parameters.** -/
theorem norm_resDenomN_sub_linear_le (h : OnSliceN γ α β) {t : ℂ}
    (ht : ‖t‖ * resCN β ≤ 1 / 2) :
    ‖resDenomN β t - ((1 : ℂ) + ((resCN β : ℝ) : ℂ) * t)‖ ≤ resCN β ^ 2 * ‖t‖ ^ 2 := by
  rw [resDenomN, resCN]
  exact norm_linTProd_sub_linear_le (fun j => h.beta_nonneg _) h.betaTail_summable
    (by rw [← resCN]; exact ht)

/-- The infinite-parameter pencil is `pencilFun` at its two symbols. -/
theorem edreiH_eq_pencilFun (γ : ℝ) (α β : ℕ → ℝ) (z t : ℂ) :
    edreiH γ α β z t = pencilFun (edreiA γ α) (edreiC β) z t := rfl

theorem differentiable_edreiH (h : OnSliceN γ α β) (z : ℂ) :
    Differentiable ℂ (edreiH γ α β z) := by
  have hfun : edreiH γ α β z = pencilFun (edreiA γ α) (edreiC β) z :=
    funext fun t => edreiH_eq_pencilFun γ α β z t
  rw [hfun]
  exact differentiable_pencilFun (differentiable_edreiA h.alpha_abs γ)
    (differentiable_edreiC h.beta_abs) z

/-- **`eq:mobius-H-quadratic` for the infinite-parameter `H_p`.**  The same corollary of
`norm_pencilFun_sub_quadratic_le` as in the finite case, now at the infinite products: this is
the pencil `eq:Hp` of a general Schoenberg--Edrei symbol on the slice, with `E_A` and `E_C` the
genuine parameter tails of `eq:residual-mass`. -/
theorem norm_edreiH_sub_quadratic_le (h : OnSliceN γ α β) (p : ℝ) {t : ℂ}
    (hA : ‖t‖ * resAN γ α ≤ 1 / 2) (hC : ‖t‖ * resCN β ≤ 1 / 2) :
    ‖edreiH γ α β (p : ℂ) t
        - (1 + ((p0N β - p : ℝ) : ℂ) * t
            + (((1 - p) * β 0 * resCN β + p * α 0 * resAN γ α : ℝ) : ℂ) * t ^ 2)‖
      ≤ (|1 - p| + 2 * |p|) * (1 + ‖t‖) * resMassN γ α β ^ 2 * ‖t‖ ^ 2 := by
  have hrw : edreiH γ α β (p : ℂ) t
      = pencilFun (fun u => (1 - ((α 0 : ℝ) : ℂ) * u) * resNumerN γ α u)
          (fun u => (1 + ((β 0 : ℝ) : ℂ) * u) * resDenomN β u) (p : ℂ) t := by
    rw [edreiH, pencilFun]
    rw [← edreiA_eq_mul h.alpha_abs γ t, ← edreiC_eq_mul h.beta_abs t]
  rw [hrw, p0N, resMassN]
  exact norm_pencilFun_sub_quadratic_le (h.alpha_nonneg 0) (h.beta_nonneg 0) h.resAN_nonneg
    h.resCN_nonneg h.packet_sum (norm_resNumerN_sub_linear_le h hA)
    (norm_resDenomN_sub_linear_le h hC)

/-- **`eq:mobius-raw-normal-form` at `j = ℓ = 0`, for the infinite-parameter pencil.** -/
theorem norm_edreiH_sub_model_le (h : OnSliceN γ α β) {r y : ℝ} {σ : ℂ}
    (hr : 0 < r) (hr2 : r ^ 2 = radiusSqN γ α β) (hy : |y| ≤ 3 / 2)
    (hA : ‖σ‖ / r * resAN γ α ≤ 1 / 2) (hC : ‖σ‖ / r * resCN β ≤ 1 / 2) :
    ‖edreiH γ α β ((p0N β + 2 * r * y : ℝ) : ℂ) (σ / r) - (1 - 2 * (y : ℂ) * σ + σ ^ 2)‖
      ≤ (|1 - (p0N β + 2 * r * y)| + 2 * |p0N β + 2 * r * y|)
            * (1 + ‖σ‖ / r) * resMassN γ α β ^ 2 * (‖σ‖ / r) ^ 2
        + 3 * resMassN γ α β * Real.sqrt (resMassN γ α β) * (‖σ‖ / r) ^ 2 := by
  have hnorm : ‖σ / r‖ = ‖σ‖ / r := by
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
  have hbase := norm_edreiH_sub_quadratic_le h (p0N β + 2 * r * y) (t := σ / r)
    (by rwa [hnorm]) (by rwa [hnorm])
  rw [hnorm, p0N, resMassN] at hbase
  rw [p0N, resMassN]
  rw [radiusSqN, resMassN] at hr2
  exact norm_sub_model_le_of_quadratic (h.alpha_nonneg 0) (h.beta_nonneg 0) h.resAN_nonneg
    h.resCN_nonneg h.packet_sum hr hr2 hy hbase

/-- **`eq:mobius-raw-normal-form` in the paper's `O(E^{1/2})` form, for the infinite-parameter
pencil.** -/
theorem norm_edreiH_sub_model_le_sqrt (h : OnSliceN γ α β) {M c r y : ℝ} {σ : ℂ}
    (hc : 0 < c) (hr : 0 < r) (hr2 : r ^ 2 = radiusSqN γ α β)
    (hrc : c * Real.sqrt (resMassN γ α β) ≤ r) (hσ : ‖σ‖ ≤ M) (hy : |y| ≤ 3 / 2)
    (hA : ‖σ‖ / r * resAN γ α ≤ 1 / 2) (hC : ‖σ‖ / r * resCN β ≤ 1 / 2) :
    c ^ 3 * ‖edreiH γ α β ((p0N β + 2 * r * y : ℝ) : ℂ) (σ / r)
        - (1 - 2 * (y : ℂ) * σ + σ ^ 2)‖
      ≤ (15 * M ^ 2 * c + 12 * M ^ 3) * Real.sqrt (resMassN γ α β) := by
  have hbase := norm_edreiH_sub_model_le h hr hr2 hy hA hC
  rw [p0N, resMassN] at hbase ⊢
  rw [radiusSqN, resMassN] at hr2
  rw [resMassN] at hrc
  exact norm_sub_model_le_sqrt_of_model (h.alpha_nonneg 0) (h.beta_nonneg 0) h.resAN_nonneg
    h.resCN_nonneg h.packet_sum hc hr hr2 hrc hσ hy hbase

end InfinitePacket

/-! ### The Rouché count of `lem:mobius-quadratic-packet` -/

-- [NEW]
section RoucheCount

open Metric

/-- The model `1 - 2xσ + σ²` has exactly two zeros in `‖σ‖ < 2`, counted with multiplicity, for
every `x ∈ [-1,1]`: they are the conjugate pair on the unit circle.  This is the count
`lem:mobius-quadratic-packet` transports through Rouché. -/
theorem zeroCount_model_eq_two {x : ℝ} (hx : |x| ≤ 1) :
    zeroCount (fun σ : ℂ => 1 - 2 * (x : ℂ) * σ + σ ^ 2) 0 2 = 2 := by
  have hx1 : x ^ 2 ≤ 1 := by nlinarith [abs_nonneg x, le_abs_self x, neg_abs_le x]
  set c : ℝ := Real.sqrt (1 - x ^ 2) with hcdef
  have hc2 : c ^ 2 = 1 - x ^ 2 := Real.sq_sqrt (by linarith)
  set w : ℂ := (x : ℂ) + (c : ℂ) * Complex.I with hwdef
  set v : ℂ := (x : ℂ) - (c : ℂ) * Complex.I with hvdef
  have hc2C : (c : ℂ) ^ 2 = 1 - (x : ℂ) ^ 2 := by exact_mod_cast congrArg (Complex.ofReal) hc2
  have hnorm : ∀ d : ℝ, d ^ 2 = 1 - x ^ 2 → ‖(x : ℂ) + (d : ℂ) * Complex.I‖ = 1 := by
    intro d hd
    have hsq : ‖(x : ℂ) + (d : ℂ) * Complex.I‖ ^ 2 = 1 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_add_mul_I]
      linarith
    nlinarith [norm_nonneg ((x : ℂ) + (d : ℂ) * Complex.I)]
  have hw : ‖w‖ = 1 := hnorm c hc2
  have hv : ‖v‖ = 1 := by
    have h : v = (x : ℂ) + ((-c : ℝ) : ℂ) * Complex.I := by push_cast [hvdef]; ring
    rw [h]
    exact hnorm (-c) (by rw [neg_pow]; simpa using hc2)
  have hfac : ∀ z : ℂ,
      1 - 2 * (x : ℂ) * z + z ^ 2 = zeroFactor {w, v} z * (fun _ : ℂ => (1 : ℂ)) z := by
    intro z
    have h : zeroFactor {w, v} z = (z - w) * (z - v) := by
      rw [show ({w, v} : Multiset ℂ) = w ::ₘ v ::ₘ 0 by rfl, zeroFactor_cons, zeroFactor_cons,
        zeroFactor_zero, mul_one]
    rw [h, hwdef, hvdef]
    simp only []
    linear_combination ((c : ℂ) ^ 2) * Complex.I_sq - hc2C
  have hsmem : ∀ u ∈ ({w, v} : Multiset ℂ), u ∈ ball (0 : ℂ) 2 := by
    intro u hu
    have : u = w ∨ u = v := by
      simpa using hu
    rcases this with rfl | rfl
    · rw [mem_ball_zero_iff, hw]; norm_num
    · rw [mem_ball_zero_iff, hv]; norm_num
  have hg : AnalyticOnNhd ℂ (fun _ : ℂ => (1 : ℂ)) (closedBall (0 : ℂ) 2) :=
    fun z _ => analyticAt_const
  have hgne : ∀ z ∈ closedBall (0 : ℂ) 2, (fun _ : ℂ => (1 : ℂ)) z ≠ 0 := fun z _ => one_ne_zero
  have := zeroCount_eq_card hsmem hg hgne hfac
  rw [this]
  rfl

/-- **The Rouché count of the proof of `lem:mobius-quadratic-packet`.**  Once the normal-form
error is strictly below the boundary bound `1` of `QuadraticPacket.model_norm_boundary`, an
entire `H` has exactly two zeros in `‖σ‖ < 2`, counted with multiplicity.  Stated for an
arbitrary entire `H` so that the rescaled pencil `H_p(σ/r)` of either symbol instantiates it. -/
theorem zeroCount_eq_two_of_close {H : ℂ → ℂ} (hH : Differentiable ℂ H) {x : ℝ} (hx : |x| ≤ 1)
    (hlt : ∀ σ ∈ sphere (0 : ℂ) 2, ‖H σ - (1 - 2 * (x : ℂ) * σ + σ ^ 2)‖ < 1) :
    zeroCount H 0 2 = 2 := by
  set F : ℂ → ℂ := fun σ : ℂ => 1 - 2 * (x : ℂ) * σ + σ ^ 2 with hFdef
  set G : ℂ → ℂ := fun σ : ℂ => H σ - F σ with hGdef
  have hFdiff : Differentiable ℂ F := by
    rw [hFdef]; fun_prop
  have hFa : AnalyticOnNhd ℂ F (closedBall (0 : ℂ) 2) :=
    fun z _ => (hFdiff.differentiableOn (s := Set.univ)).analyticAt Filter.univ_mem
  have hGa : AnalyticOnNhd ℂ G (closedBall (0 : ℂ) 2) := by
    have hGdiff : Differentiable ℂ G := hH.sub hFdiff
    exact fun z _ => (hGdiff.differentiableOn (s := Set.univ)).analyticAt Filter.univ_mem
  have hbnd : ∀ z ∈ sphere (0 : ℂ) 2, ‖G z‖ < ‖F z‖ := by
    intro z hz
    have hznorm : ‖z‖ = 2 := by simpa using mem_sphere_zero_iff_norm.mp hz
    have h1 : (1 : ℝ) ≤ ‖F z‖ := model_norm_boundary hx hznorm
    exact lt_of_lt_of_le (hlt z hz) h1
  have hsum : H = F + G := by funext σ; simp [hGdef]
  rw [hsum, zeroCount_add_eq (by norm_num) hFa hGa hbnd]
  exact zeroCount_model_eq_two hx

/-- The count for the finite-parameter pencil. -/
theorem zeroCount_pencilAt_eq_two (s : SESymbol ℝ) (p r : ℝ) {x : ℝ} (hx : |x| ≤ 1)
    (hlt : ∀ σ ∈ sphere (0 : ℂ) 2,
      ‖s.pencilAt p (σ / r) - (1 - 2 * (x : ℂ) * σ + σ ^ 2)‖ < 1) :
    zeroCount (fun σ : ℂ => s.pencilAt p (σ / r)) 0 2 = 2 :=
  zeroCount_eq_two_of_close
    ((s.differentiable_pencilAt p).comp (differentiable_id.div_const (r : ℂ))) hx hlt

/-- **The count for the infinite-parameter pencil**, which is the one
`lem:mobius-quadratic-packet` needs: two zeros of `H_{m+hx}(s/r)` in `|s| < 2`, for the actual
Schoenberg--Edrei pencil `eq:Hp` with infinitely many parameters. -/
theorem zeroCount_edreiH_eq_two {γ : ℝ} {α β : ℕ → ℝ} (h : OnSliceN γ α β) (p r : ℝ) {x : ℝ}
    (hx : |x| ≤ 1)
    (hlt : ∀ σ ∈ sphere (0 : ℂ) 2,
      ‖edreiH γ α β (p : ℂ) (σ / r) - (1 - 2 * (x : ℂ) * σ + σ ^ 2)‖ < 1) :
    zeroCount (fun σ : ℂ => edreiH γ α β (p : ℂ) (σ / r)) 0 2 = 2 :=
  zeroCount_eq_two_of_close
    ((differentiable_edreiH h (p : ℂ)).comp (differentiable_id.div_const (r : ℂ))) hx hlt

/-- **The Rouché count from the symbol data alone, finite parameters.**  Discharging the
closeness hypothesis of `zeroCount_eq_two_of_close` from `eq:mobius-raw-normal-form`: on the
packet scale `r ≥ c√E`, and once `E` is small enough that `(60c + 96)√E < c³`, the rescaled
pencil `H_{p₀+2ry}(σ/r)` has exactly two zeros in `‖σ‖ < 2`.  The constant is
`norm_pencilAt_sub_model_le_sqrt` at `M = 2`, which is the circle the count runs on. -/
theorem zeroCount_pencilAt_eq_two_of_small (s : SESymbol ℝ) (hs : s.OnSlice) {c r y : ℝ}
    (hc : 0 < c) (hr : 0 < r) (hr2 : r ^ 2 = s.radiusSq)
    (hrc : c * Real.sqrt s.resMass ≤ r) (hy : |y| ≤ 1)
    (hsmall : (60 * c + 96) * Real.sqrt s.resMass < c ^ 3)
    (hA : 2 / r * s.resA ≤ 1 / 2) (hC : 2 / r * s.resC ≤ 1 / 2) :
    zeroCount (fun σ : ℂ => s.pencilAt (s.p0 + 2 * r * y) (σ / r)) 0 2 = 2 := by
  have hy' : |y| ≤ 3 / 2 := by linarith
  refine zeroCount_pencilAt_eq_two s (s.p0 + 2 * r * y) r hy ?_
  intro σ hσ
  have hn : ‖σ‖ = 2 := by simpa using mem_sphere_zero_iff_norm.mp hσ
  have hsq := SESymbol.norm_pencilAt_sub_model_le_sqrt hs (M := 2) hc hr hr2 hrc (le_of_eq hn) hy'
    (by rw [hn]; exact hA) (by rw [hn]; exact hC)
  have hconst : (15 : ℝ) * 2 ^ 2 * c + 12 * 2 ^ 3 = 60 * c + 96 := by norm_num
  rw [hconst] at hsq
  have hc3 : (0 : ℝ) < c ^ 3 := by positivity
  have hlt : c ^ 3 * ‖s.pencilAt (s.p0 + 2 * r * y) (σ / r)
      - (1 - 2 * (y : ℂ) * σ + σ ^ 2)‖ < c ^ 3 * 1 := by
    rw [mul_one]; linarith
  exact lt_of_mul_lt_mul_left hlt hc3.le

/-- **The Rouché count from the symbol data alone, infinitely many parameters.**  This is the
count of `lem:mobius-quadratic-packet` for the pencil `eq:Hp` of a general Schoenberg--Edrei
symbol on the slice `eq:normalized-slice`: exactly two zeros of `H_{p₀+2ry}(s/r)` in `|s| < 2`,
counted with multiplicity, with no hypothesis beyond the packet scale and the smallness of the
residual mass `E` of `eq:residual-mass`. -/
theorem zeroCount_edreiH_eq_two_of_small {γ : ℝ} {α β : ℕ → ℝ} (h : OnSliceN γ α β) {c r y : ℝ}
    (hc : 0 < c) (hr : 0 < r) (hr2 : r ^ 2 = radiusSqN γ α β)
    (hrc : c * Real.sqrt (resMassN γ α β) ≤ r) (hy : |y| ≤ 1)
    (hsmall : (60 * c + 96) * Real.sqrt (resMassN γ α β) < c ^ 3)
    (hA : 2 / r * resAN γ α ≤ 1 / 2) (hC : 2 / r * resCN β ≤ 1 / 2) :
    zeroCount (fun σ : ℂ => edreiH γ α β ((p0N β + 2 * r * y : ℝ) : ℂ) (σ / r)) 0 2 = 2 := by
  have hy' : |y| ≤ 3 / 2 := by linarith
  refine zeroCount_edreiH_eq_two h (p0N β + 2 * r * y) r hy ?_
  intro σ hσ
  have hn : ‖σ‖ = 2 := by simpa using mem_sphere_zero_iff_norm.mp hσ
  have hsq := norm_edreiH_sub_model_le_sqrt h (M := 2) hc hr hr2 hrc (le_of_eq hn) hy'
    (by rw [hn]; exact hA) (by rw [hn]; exact hC)
  have hconst : (15 : ℝ) * 2 ^ 2 * c + 12 * 2 ^ 3 = 60 * c + 96 := by norm_num
  rw [hconst] at hsq
  have hc3 : (0 : ℝ) < c ^ 3 := by positivity
  have hlt : c ^ 3 * ‖edreiH γ α β ((p0N β + 2 * r * y : ℝ) : ℂ) (σ / r)
      - (1 - 2 * (y : ℂ) * σ + σ ^ 2)‖ < c ^ 3 * 1 := by
    rw [mul_one]; linarith
  exact lt_of_mul_lt_mul_left hlt hc3.le

end RoucheCount

end FormalSymbol

end NewtonBoundary
