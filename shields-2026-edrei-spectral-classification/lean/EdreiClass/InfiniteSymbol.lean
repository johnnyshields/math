/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
-/
import EdreiClass.CanonicalProduct

/-!
# The infinite-parameter Schoenberg--Edrei numerator

`SESymbol` models `eq:SE-symbol` with `List` parameters, so its products are finite and its
`A₊` is a polynomial.  The Schoenberg--Edrei class itself allows infinitely many parameters,
subject only to `∑ αᵢ < ∞`, and there `A₊(z) = ∏(1 + αᵢ z)` is an entire function with
infinitely many zeros rather than a polynomial.  That object is what `lem:no-escape` at `γ = 0`
and the selection half of the modulus-minimal packet are stated about, and it is built here.

Nothing new is proved analytically: `∏(1 + αᵢ z)` is `canonicalProduct` at `aᵢ = -1/αᵢ`, since
`1 - z/(-1/αᵢ) = 1 + αᵢ z`, and `‖-1/αᵢ‖⁻¹ = αᵢ`, so summability of the parameters *is* the
summable-reciprocal hypothesis.  Everything follows by transport:

* `differentiable_numerInf` — `A₊` is entire.
* `exists_bound_numerInf_minimalType` — of minimal exponential type.
* `numerInf_eq_zero_iff` — its zeros are exactly the `-1/αᵢ`, so they are real and negative.
* `finite_setOf_numerInf_zero_mem_ball` — finitely many in each ball.
* `exists_selection` — hence the `k` smallest moduli exist: a `k`-element index set every one of
  whose members is at most every index outside it.  This is what the selection half consumes.
* `denomInf` and its transports — `C₊(z) = ∏(1 - βⱼz)`, entire, of minimal type, vanishing
  exactly on the *positive* reals `1/βⱼ`.
* `symbolInf` — `D(z) = e^{γz}A₊/C₊` itself, holomorphic off its poles
  (`differentiableOn_symbolInf`), vanishing exactly on the zeros of `A₊`
  (`symbolInf_eq_zero_iff`), and normalized by `D(0) = 1`.

Sorry-free.
-/

open Filter Metric Set Topology

namespace EdreiClass

variable {α : ℕ → ℝ}

/-- `A₊(z) = ∏(1 + αᵢ z)` of `eq:SE-symbol`, with infinitely many parameters. -/
noncomputable def numerInf (α : ℕ → ℝ) (z : ℂ) : ℂ := ∏' i, (1 + (α i : ℂ) * z)

/-- The root of the `i`-th factor. -/
noncomputable def numerRoot (α : ℕ → ℝ) (i : ℕ) : ℂ := -1 / (α i : ℂ)

theorem numerRoot_ne_zero (hα : ∀ i, 0 < α i) (i : ℕ) : numerRoot α i ≠ 0 := by
  rw [numerRoot, div_ne_zero_iff]
  refine ⟨by norm_num, ?_⟩
  exact_mod_cast (hα i).ne'

/-- The reciprocal moduli of the roots are the parameters themselves. -/
theorem norm_numerRoot_inv (hα : ∀ i, 0 < α i) (i : ℕ) : ‖numerRoot α i‖⁻¹ = α i := by
  rw [numerRoot, norm_div, norm_neg, norm_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (hα i), one_div, inv_inv]

/-- Summability of the parameters is the summable-reciprocal hypothesis. -/
theorem summable_norm_numerRoot_inv (hα : ∀ i, 0 < α i) (hsum : Summable α) :
    Summable fun i => ‖numerRoot α i‖⁻¹ := by
  refine hsum.congr fun i => ?_
  rw [norm_numerRoot_inv hα]

/-- Each factor of `A₊` is a factor of the canonical product at `-1/αᵢ`. -/
theorem one_add_eq (hα : ∀ i, 0 < α i) (z : ℂ) (i : ℕ) :
    1 + (α i : ℂ) * z = 1 - z / numerRoot α i := by
  have hne : (α i : ℂ) ≠ 0 := by exact_mod_cast (hα i).ne'
  rw [numerRoot]
  field_simp
  ring

/-- `A₊` is the canonical product over the roots `-1/αᵢ`. -/
theorem numerInf_eq (hα : ∀ i, 0 < α i) (z : ℂ) :
    numerInf α z = canonicalProduct (numerRoot α) z := by
  rw [numerInf, canonicalProduct]
  exact tprod_congr fun i => one_add_eq hα z i

/-! ### Transport -/

/-- **`A₊` is entire.** -/
theorem differentiable_numerInf (hα : ∀ i, 0 < α i) (hsum : Summable α) :
    Differentiable ℂ (numerInf α) := by
  have heq : numerInf α = canonicalProduct (numerRoot α) := funext (numerInf_eq hα)
  rw [heq]
  exact differentiable_canonicalProduct (summable_norm_numerRoot_inv hα hsum)

/-- **`A₊` has minimal exponential type**, in the form `NoEscape.exists_poly_of_minimalType`
consumes. -/
theorem exists_bound_numerInf_minimalType (hα : ∀ i, 0 < α i) (hsum : Summable α)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ M : ℝ, 0 < M ∧ ∀ z, ‖numerInf α z‖ ≤ M * Real.exp (ε * ‖z‖) := by
  obtain ⟨M, hM, hbd⟩ := exists_bound_of_minimalType (numerRoot_ne_zero hα)
    (summable_norm_numerRoot_inv hα hsum) hε
  exact ⟨M, hM, fun z => by rw [numerInf_eq hα z]; exact hbd z⟩

/-- **The zeros of `A₊` are exactly the `-1/αᵢ`.** -/
theorem numerInf_eq_zero_iff (hα : ∀ i, 0 < α i) (hsum : Summable α) (z : ℂ) :
    numerInf α z = 0 ↔ ∃ i, numerRoot α i = z := by
  rw [numerInf_eq hα z]
  exact canonicalProduct_eq_zero_iff (numerRoot_ne_zero hα)
    (summable_norm_numerRoot_inv hα hsum) z

/-- Every zero of `A₊` is real and negative, which is the Schoenberg--Edrei sign condition. -/
theorem numerRoot_neg (hα : ∀ i, 0 < α i) (i : ℕ) :
    (numerRoot α i).im = 0 ∧ (numerRoot α i).re < 0 := by
  have hne : (α i : ℝ) ≠ 0 := (hα i).ne'
  constructor
  · simp [numerRoot, Complex.div_im]
  · rw [numerRoot]
    rw [show ((-1 : ℂ) / (α i : ℂ)) = ((-1 / α i : ℝ) : ℂ) by push_cast; ring]
    simpa using div_neg_of_neg_of_pos (by norm_num : (-1 : ℝ) < 0) (hα i)

/-- **The zero set meets each ball finitely**, so the `k` smallest moduli exist. -/
theorem finite_setOf_numerInf_zero_mem_ball (hα : ∀ i, 0 < α i) (hsum : Summable α) (R : ℝ) :
    {i | numerRoot α i ∈ ball (0 : ℂ) R}.Finite :=
  finite_setOf_mem_ball (numerRoot_ne_zero hα) (summable_norm_numerRoot_inv hα hsum) R

/-! ### Selection

The selection half needs "the `k` smallest moduli" of the zero set to exist.  Discreteness gives
that: outside any finite set of indices the modulus attains a minimum, because the competitors
below any fixed value form a finite set, and iterating that greedy step `k` times produces a
`k`-element index set every one of whose members is at most every index outside it. -/

/-- **The greedy step.**  Outside any finite set of indices the modulus attains a minimum. -/
theorem exists_min_norm_compl (hα : ∀ i, 0 < α i) (hsum : Summable α) (T : Finset ℕ) :
    ∃ i, i ∉ T ∧ ∀ j, j ∉ T → ‖numerRoot α i‖ ≤ ‖numerRoot α j‖ := by
  -- some index lies outside `T`, since `ℕ` is infinite
  obtain ⟨i₀, hi₀'⟩ := Infinite.exists_notMem_finset T
  -- the competitors: outside `T`, of modulus at most `‖root i₀‖`
  have hfin : {j | ‖numerRoot α j‖ < ‖numerRoot α i₀‖ + 1}.Finite := by
    refine Set.Finite.subset
      (finite_setOf_numerInf_zero_mem_ball hα hsum (‖numerRoot α i₀‖ + 1)) fun j hj => ?_
    simpa [mem_ball, dist_zero_right] using hj
  classical
  set A : Finset ℕ := hfin.toFinset.filter (fun j => j ∉ T) with hA
  have hi₀A : i₀ ∈ A := by
    simp only [hA, Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
    exact ⟨by linarith, hi₀'⟩
  obtain ⟨i, hiA, hmin⟩ := A.exists_min_image (fun j => ‖numerRoot α j‖) ⟨i₀, hi₀A⟩
  have hiT : i ∉ T := by
    simp only [hA, Finset.mem_filter] at hiA
    exact hiA.2
  refine ⟨i, hiT, fun j hj => ?_⟩
  by_cases hjA : j ∈ A
  · exact hmin j hjA
  · -- `j` is outside `T`, so it fails the modulus condition, and `i` is below `‖root i₀‖`
    have hjbig : ‖numerRoot α i₀‖ + 1 ≤ ‖numerRoot α j‖ := by
      by_contra hcon
      exact hjA (by
        simp only [hA, Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
        exact ⟨not_le.mp hcon, hj⟩)
    have hile : ‖numerRoot α i‖ ≤ ‖numerRoot α i₀‖ := hmin i₀ hi₀A
    linarith

/-- **The `k` smallest moduli exist.**  There is a `k`-element index set every one of whose
members has modulus at most that of every index outside it. -/
theorem exists_selection (hα : ∀ i, 0 < α i) (hsum : Summable α) (k : ℕ) :
    ∃ S : Finset ℕ, S.card = k ∧
      ∀ i ∈ S, ∀ j, j ∉ S → ‖numerRoot α i‖ ≤ ‖numerRoot α j‖ := by
  classical
  induction k with
  | zero => exact ⟨∅, rfl, by simp⟩
  | succ k ih =>
    obtain ⟨S, hcard, hS⟩ := ih
    obtain ⟨i, hiS, hmin⟩ := exists_min_norm_compl hα hsum S
    refine ⟨insert i S, by rw [Finset.card_insert_of_notMem hiS, hcard], ?_⟩
    intro p hp j hj
    have hjS : j ∉ S := fun h => hj (Finset.mem_insert_of_mem h)
    rcases Finset.mem_insert.mp hp with rfl | hpS
    · exact hmin j hjS
    · exact hS p hpS j hjS

/-! ### The denominator

`C₊(z) = ∏(1 - βⱼ z)` is the same construction at `bⱼ = 1/βⱼ`, since `1 - z/(1/βⱼ) = 1 - βⱼ z`
and `‖1/βⱼ‖⁻¹ = βⱼ`.  Its zeros are the *positive* reals `1/βⱼ`, where the numerator's are the
negative reals `-1/αᵢ`; that opposite sign is `eq:SE-symbol`'s, and it is what keeps the two
zero sets disjoint so the quotient's poles are exactly the `1/βⱼ`. -/

/-- `C₊(z) = ∏(1 - βⱼ z)` of `eq:SE-symbol`, with infinitely many parameters. -/
noncomputable def denomInf (β : ℕ → ℝ) (z : ℂ) : ℂ := ∏' j, (1 - (β j : ℂ) * z)

/-- The root of the `j`-th factor. -/
noncomputable def denomRoot (β : ℕ → ℝ) (j : ℕ) : ℂ := 1 / (β j : ℂ)

theorem denomRoot_ne_zero {β : ℕ → ℝ} (hβ : ∀ j, 0 < β j) (j : ℕ) : denomRoot β j ≠ 0 := by
  rw [denomRoot, div_ne_zero_iff]
  refine ⟨one_ne_zero, ?_⟩
  exact_mod_cast (hβ j).ne'

theorem norm_denomRoot_inv {β : ℕ → ℝ} (hβ : ∀ j, 0 < β j) (j : ℕ) :
    ‖denomRoot β j‖⁻¹ = β j := by
  rw [denomRoot, norm_div, norm_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hβ j),
    one_div, inv_inv]

theorem summable_norm_denomRoot_inv {β : ℕ → ℝ} (hβ : ∀ j, 0 < β j) (hsum : Summable β) :
    Summable fun j => ‖denomRoot β j‖⁻¹ := by
  refine hsum.congr fun j => ?_
  rw [norm_denomRoot_inv hβ]

theorem one_sub_eq {β : ℕ → ℝ} (hβ : ∀ j, 0 < β j) (z : ℂ) (j : ℕ) :
    1 - (β j : ℂ) * z = 1 - z / denomRoot β j := by
  have hne : (β j : ℂ) ≠ 0 := by exact_mod_cast (hβ j).ne'
  rw [denomRoot]
  field_simp

/-- `C₊` is the canonical product over the roots `1/βⱼ`. -/
theorem denomInf_eq {β : ℕ → ℝ} (hβ : ∀ j, 0 < β j) (z : ℂ) :
    denomInf β z = canonicalProduct (denomRoot β) z := by
  rw [denomInf, canonicalProduct]
  exact tprod_congr fun j => one_sub_eq hβ z j

/-- **`C₊` is entire.** -/
theorem differentiable_denomInf {β : ℕ → ℝ} (hβ : ∀ j, 0 < β j) (hsum : Summable β) :
    Differentiable ℂ (denomInf β) := by
  have heq : denomInf β = canonicalProduct (denomRoot β) := funext (denomInf_eq hβ)
  rw [heq]
  exact differentiable_canonicalProduct (summable_norm_denomRoot_inv hβ hsum)

/-- **`C₊` has minimal exponential type.** -/
theorem exists_bound_denomInf_minimalType {β : ℕ → ℝ} (hβ : ∀ j, 0 < β j) (hsum : Summable β)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ M : ℝ, 0 < M ∧ ∀ z, ‖denomInf β z‖ ≤ M * Real.exp (ε * ‖z‖) := by
  obtain ⟨M, hM, hbd⟩ := exists_bound_of_minimalType (denomRoot_ne_zero hβ)
    (summable_norm_denomRoot_inv hβ hsum) hε
  exact ⟨M, hM, fun z => by rw [denomInf_eq hβ z]; exact hbd z⟩

/-- **The zeros of `C₊` are exactly the `1/βⱼ`**, so the poles of the symbol are those points. -/
theorem denomInf_eq_zero_iff {β : ℕ → ℝ} (hβ : ∀ j, 0 < β j) (hsum : Summable β) (z : ℂ) :
    denomInf β z = 0 ↔ ∃ j, denomRoot β j = z := by
  rw [denomInf_eq hβ z]
  exact canonicalProduct_eq_zero_iff (denomRoot_ne_zero hβ)
    (summable_norm_denomRoot_inv hβ hsum) z

/-- Every zero of `C₊` is real and positive. -/
theorem denomRoot_pos {β : ℕ → ℝ} (hβ : ∀ j, 0 < β j) (j : ℕ) :
    (denomRoot β j).im = 0 ∧ 0 < (denomRoot β j).re := by
  refine ⟨by simp [denomRoot], ?_⟩
  rw [denomRoot, show ((1 : ℂ) / (β j : ℂ)) = ((1 / β j : ℝ) : ℂ) by push_cast; ring]
  simpa using one_div_pos.mpr (hβ j)

/-- **The two zero sets are disjoint**: the numerator vanishes only on the negative reals and the
denominator only on the positive reals.  This is what makes the poles of `e^{γz}A₊/C₊` exactly
the `1/βⱼ`. -/
theorem numerRoot_ne_denomRoot (hα : ∀ i, 0 < α i) {β : ℕ → ℝ} (hβ : ∀ j, 0 < β j) (i j : ℕ) :
    numerRoot α i ≠ denomRoot β j := by
  intro h
  have h1 := (numerRoot_neg hα i).2
  have h2 := (denomRoot_pos hβ j).2
  rw [h] at h1
  linarith

/-! ### The symbol

`D(z) = e^{γz} A₊(z)/C₊(z)` of `eq:SE-symbol`, now as an analytic object on the complement of
its poles rather than as a formal power series.  `SESymbol.series` is the finite-parameter
formal model; this is the meromorphic function the Schoenberg--Edrei class actually consists of.
-/

/-- The pole set of the symbol: the zeros `1/βⱼ` of `C₊`. -/
def poleSet (β : ℕ → ℝ) : Set ℂ := Set.range (denomRoot β)

/-- `D(z) = e^{γz} A₊(z)/C₊(z)` of `eq:SE-symbol`, with infinitely many parameters. -/
noncomputable def symbolInf (γ : ℝ) (α β : ℕ → ℝ) (z : ℂ) : ℂ :=
  Complex.exp ((γ : ℂ) * z) * numerInf α z / denomInf β z

/-- Off the pole set the denominator does not vanish. -/
theorem denomInf_ne_zero_of_not_mem {β : ℕ → ℝ} (hβ : ∀ j, 0 < β j) (hsum : Summable β) {z : ℂ}
    (hz : z ∉ poleSet β) : denomInf β z ≠ 0 := by
  intro h
  rw [denomInf_eq_zero_iff hβ hsum] at h
  obtain ⟨j, hj⟩ := h
  exact hz ⟨j, hj⟩

/-- **The symbol is holomorphic off its poles.** -/
theorem differentiableOn_symbolInf {γ : ℝ} (hα : ∀ i, 0 < α i) (hsumα : Summable α)
    {β : ℕ → ℝ} (hβ : ∀ j, 0 < β j) (hsumβ : Summable β) :
    DifferentiableOn ℂ (symbolInf γ α β) (poleSet β)ᶜ := by
  intro z hz
  refine DifferentiableAt.differentiableWithinAt ?_
  refine DifferentiableAt.div ?_ ((differentiable_denomInf hβ hsumβ) z)
    (denomInf_ne_zero_of_not_mem hβ hsumβ hz)
  have hexp : Differentiable ℂ fun w : ℂ => Complex.exp ((γ : ℂ) * w) := by fun_prop
  exact (hexp.mul (differentiable_numerInf hα hsumα)) z

/-- **The symbol vanishes exactly on the zeros of `A₊`**, off the poles: `e^{γz}` never vanishes
and `C₊` is finite and nonzero there. -/
theorem symbolInf_eq_zero_iff {γ : ℝ} (hα : ∀ i, 0 < α i) (hsumα : Summable α)
    {β : ℕ → ℝ} (hβ : ∀ j, 0 < β j) (hsumβ : Summable β) {z : ℂ} (hz : z ∉ poleSet β) :
    symbolInf γ α β z = 0 ↔ ∃ i, numerRoot α i = z := by
  rw [symbolInf, div_eq_zero_iff]
  constructor
  · rintro (h | h)
    · rcases mul_eq_zero.mp h with h1 | h2
      · exact absurd h1 (Complex.exp_ne_zero _)
      · exact (numerInf_eq_zero_iff hα hsumα z).mp h2
    · exact absurd h (denomInf_ne_zero_of_not_mem hβ hsumβ hz)
  · intro h
    left
    rw [(numerInf_eq_zero_iff hα hsumα z).mpr h, mul_zero]

/-- The symbol is normalized: `D(0) = 1`, which is `eq:SE-symbol`'s `d₀ = 1`. -/
theorem symbolInf_zero (γ : ℝ) (α β : ℕ → ℝ) : symbolInf γ α β 0 = 1 := by
  have hnum : numerInf α 0 = 1 := by simp [numerInf]
  have hden : denomInf β 0 = 1 := by simp [denomInf]
  rw [symbolInf, hnum, hden]
  simp

/-! ### Non-vacuity

The class is inhabited by an infinite family: `αᵢ = 2⁻ⁱ` is positive and summable, so `A₊` is a
genuine entire function with infinitely many zeros rather than a polynomial in disguise. -/

theorem summable_geom_half : Summable fun i : ℕ => ((2 : ℝ)⁻¹) ^ i :=
  summable_geometric_of_lt_one (by norm_num) (by norm_num)

theorem pos_geom_half (i : ℕ) : (0 : ℝ) < ((2 : ℝ)⁻¹) ^ i := by positivity

/-- Distinct parameters give distinct roots. -/
theorem numerRoot_injective (hα : ∀ i, 0 < α i) (hinj : Function.Injective α) :
    Function.Injective (numerRoot α) := by
  intro i j hij
  refine hinj ?_
  have hne : ∀ k, ((α k : ℂ)) ≠ 0 := fun k => by exact_mod_cast (hα k).ne'
  rw [numerRoot, numerRoot, div_eq_div_iff (hne i) (hne j)] at hij
  have hc : (α i : ℂ) = (α j : ℂ) := by linear_combination hij
  exact_mod_cast hc

theorem injective_geom_half : Function.Injective fun i : ℕ => ((2 : ℝ)⁻¹) ^ i :=
  (pow_right_strictAnti₀ (by norm_num) (by norm_num)).injective

/-- An infinite-parameter symbol numerator that is entire, of minimal type, and has infinitely
many distinct zeros -- so the object is not a polynomial in disguise. -/
theorem exists_numerInf_infinite_zeros :
    ∃ α : ℕ → ℝ, (∀ i, 0 < α i) ∧ Summable α ∧ Differentiable ℂ (numerInf α) ∧
      Function.Injective (numerRoot α) :=
  ⟨fun i => ((2 : ℝ)⁻¹) ^ i, pos_geom_half, summable_geom_half,
    differentiable_numerInf pos_geom_half summable_geom_half,
    numerRoot_injective pos_geom_half injective_geom_half⟩

/-! ### Axiom footprint -/

/-- info: 'EdreiClass.differentiable_numerInf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms differentiable_numerInf

/-- info: 'EdreiClass.exists_bound_numerInf_minimalType' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms exists_bound_numerInf_minimalType

/-- info: 'EdreiClass.numerInf_eq_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms numerInf_eq_zero_iff

/-- info: 'EdreiClass.finite_setOf_numerInf_zero_mem_ball' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms finite_setOf_numerInf_zero_mem_ball

/-- info: 'EdreiClass.exists_selection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms exists_selection

/-- info: 'EdreiClass.exists_numerInf_infinite_zeros' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms exists_numerInf_infinite_zeros

/-- info: 'EdreiClass.differentiable_denomInf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms differentiable_denomInf

/-- info: 'EdreiClass.denomInf_eq_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms denomInf_eq_zero_iff

/-- info: 'EdreiClass.numerRoot_ne_denomRoot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms numerRoot_ne_denomRoot

/-- info: 'EdreiClass.differentiableOn_symbolInf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms differentiableOn_symbolInf

/-- info: 'EdreiClass.symbolInf_eq_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms symbolInf_eq_zero_iff

/-- info: 'EdreiClass.symbolInf_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms symbolInf_zero

end EdreiClass
