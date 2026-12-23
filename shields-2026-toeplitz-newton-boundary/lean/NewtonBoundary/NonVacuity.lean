/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johnny Shields
-/
import NewtonBoundary.PacketExpansion
import NewtonBoundary.StrataExhaustive
import NewtonBoundary.EffectiveRankGeneric
import NewtonBoundary.RepeatedFactor
import NewtonBoundary.PacketConstruction
import NewtonBoundary.OpeningAsymptotics
import NewtonBoundary.Symbol
import NewtonBoundary.PencilPacket
import NewtonBoundary.MonomialStratum

/-!
# The appendix's hypothesis bundles are inhabited

Formalizes nothing new about `shields-2026-toeplitz-newton-boundary.tex`; it checks that what is
already formalized says something.

Appendix A is stated over hypothesis bundles — `hyp:appNF-packet` is `PacketData`, the order
strata of `eq:appNF-adapted-orders` are `AdaptedStratum`, the scaling-invariant family of
`lem:appNF-effective-rank` is `ExposedFamily` — and a theorem quantified over an **empty** bundle
is vacuously true.  A green build does not notice: the guards pass, `#print axioms` is clean, and
the coverage table reads "proven".  So each bundle needs a witness, and this file supplies the
smallest honest one for each.

This is not a formality.  The same check on `MLZeroData` (`MLZeroTwo`) found that bundle *was*
empty — its index alignment was off by one and unsatisfiable at every `m` — so the whole
`thm:ML-spectrum` chain had been vacuous.  Nothing here is a substitute for the paper's own
constructions; these are smallest instances, deliberately, and their only job is to rule out
emptiness.

* `PacketData`, `packetDataTwoNodes` — two *distinct* nodes and an entire numerator `\exp`, so `F`
  is a genuine ratio rather than a constant.
* `AdaptedStratum`, `adaptedStratumConst` — the orders are attained, not vacuous: `ord_c` and
  `ord_b` are limits actually taken.
* `ExposedFamily`, `exposedFamilyLinear` — the weighted scaling **acts**, `λ ↦ cλ` moving the root
  of `X - λ`, rather than the identity on a point.
* `IsFaceRoots`, `isFaceRoots_rootsOfUnity` — the `m` distinct `m`-th roots of unity, the face
  `z^m - 1`.

Sorry-free.
-/

open Complex Metric Polynomial

namespace NewtonBoundary

/-! ### `hyp:appNF-packet` -/

/-- The shared geometry of the two packet witnesses: the disc `|t - 2| ≤ 1/2` sits strictly
between the contours `|t| = 1` and `|t| = 4`, which is clause (iii) of `hyp:appNF-packet`. -/
theorem packetAnnulus :
    closedBall (2 : ℂ) (1 / 2) ⊆ ball (0 : ℂ) 4 \ closedBall (0 : ℂ) 1 := by
  intro z hz
  rw [mem_closedBall, Complex.dist_eq] at hz
  have h2 : ‖(2 : ℂ)‖ = 2 := by norm_num
  have hup : ‖z‖ ≤ 2 + 1 / 2 := by
    have := norm_add_le (z - 2) (2 : ℂ)
    simp only [sub_add_cancel] at this
    rw [h2] at this
    linarith
  have hlow : (2 : ℝ) - 1 / 2 ≤ ‖z‖ := by
    have := norm_sub_norm_le (2 : ℂ) z
    rw [h2] at this
    have hsymm : ‖(2 : ℂ) - z‖ = ‖z - 2‖ := norm_sub_rev _ _
    rw [hsymm] at this
    linarith
  refine ⟨?_, ?_⟩
  · rw [mem_ball, Complex.dist_eq, sub_zero]
    linarith
  · rw [mem_closedBall, Complex.dist_eq, sub_zero]
    simp only [not_le]
    linarith

/-- A packet of two distinct simple poles at `2 ± 1/4`, inside the disc `|t - 2| ≤ 1/2`, which
sits strictly between the contours `|t| = 1` and `|t| = 4`; the numerator is `\exp`. -/
noncomputable def packetDataTwoNodes : PacketData where
  A := Set.univ
  τ := 2
  r := 2
  ρ := 1
  R := 4
  rV := 1 / 2
  a := fun i => if i = 0 then 2 + 1 / 4 else 2 - 1 / 4
  B := Complex.exp
  hA := isOpen_univ
  hρ := by norm_num
  hρR := by norm_num
  hrV := by norm_num
  hB := Complex.differentiable_exp.differentiableOn.analyticOnNhd isOpen_univ
  hAsub := Set.subset_univ _
  hnode := by
    intro i
    rw [mem_ball, Complex.dist_eq]
    by_cases h : i = 0 <;> · simp [h]; norm_num
  hsmall := packetAnnulus

/-! ### `eq:appNF-adapted-orders` -/

/-- The constant family: every coefficient is `1` at `j = 0` and `0` above, so every order is `0`
and every leading value is the coefficient itself.  The orders are *attained* — `ord_c` and
`ord_b` are limits actually taken — which is what stops the bundle being satisfiable only
vacuously. -/
noncomputable def adaptedStratumConst : AdaptedStratum where
  r := 0
  nu := 0
  J := 0
  hJ := by norm_num
  c := fun _ j => if j = 0 then 1 else 0
  b := fun _ j => if j = 0 then 1 else 0
  rho := fun _ => 0
  sigma := fun _ => 0
  gam := fun j => if j = 0 then 1 else 0
  bet := fun j => if j = 0 then 1 else 0
  ord_c := by
    intro j _
    rw [HasOrder]
    refine tendsto_const_nhds.congr fun n => ?_
    rw [nPow, Real.rpow_zero]
    push_cast
    ring
  ge_c := by intro j _; simp
  ord_b := by
    intro j _
    rw [HasOrder]
    refine tendsto_const_nhds.congr fun n => ?_
    rw [nPow, Real.rpow_zero]
    push_cast
    ring
  ge_b := by intro j _; simp
  Cb := 1
  R0 := 1
  Cb_nonneg := by norm_num
  R0_pos := by norm_num
  bound_b := by
    intro n j
    rw [one_pow, div_one]
    by_cases h : j = 0 <;> simp [h]
  summable_b := by
    intro n z
    refine summable_of_hasFiniteSupport ?_
    refine Set.Finite.subset (Set.finite_singleton 0) ?_
    intro j hj
    by_contra hne
    exact hj (by simp [Set.mem_singleton_iff.not.mp hne])

/-! ### `lem:appNF-effective-rank` -/

/-- The pencil `P_λ = X - λ`, `H_λ = 1` over `Λ = ℂ`, with the weighted scaling `λ ↦ cλ`.  The
scaling genuinely **acts** — it moves the root — so `actP` is a real constraint rather than a
tautology on a one-point parameter space. -/
noncomputable def exposedFamilyLinear : ExposedFamily ℂ where
  P := fun l => X - C l
  H := fun _ => 1
  r := 1
  ν := 0
  degP := fun l => natDegree_X_sub_C l
  degH := fun _ => natDegree_one
  P_ne := fun l => X_sub_C_ne_zero l
  H_ne := fun _ => one_ne_zero
  contP := by
    intro i
    simp only [coeff_sub, coeff_X, coeff_C]
    by_cases h : i = 0
    · subst h
      have hc : Continuous fun l : ℂ => (0 : ℂ) - l := continuous_const.sub continuous_id
      simpa using hc
    · simp only [ite_eq_right h, sub_zero]
      exact continuous_const
  contH := by
    intro _
    exact continuous_const
  act := fun c l => c * l
  actP := by
    intro c hc l z
    simp only [eval_sub, eval_X, eval_C, pow_one]
    field_simp
  actH := by
    intro c hc l z
    simp

/-! ### The face roots of `thm:repeated-factor` -/

/-- The `m`-th roots of unity are `m` distinct roots of `z^m - 1`, so `IsFaceRoots m (-1)` is
inhabited whenever `m ≠ 0`.  Without this every lemma taking an `IsFaceRoots` says nothing. -/
theorem isFaceRoots_rootsOfUnity {m : ℕ} (hm : m ≠ 0) :
    IsFaceRoots m (-1) (fun i : Fin m => Complex.exp (2 * Real.pi * Complex.I * (i : ℕ) / m)) := by
  have hprim := Complex.isPrimitiveRoot_exp m hm
  have hpow : ∀ k : ℕ,
      Complex.exp (2 * Real.pi * Complex.I * (k : ℕ) / m)
        = (Complex.exp (2 * Real.pi * Complex.I / m)) ^ k := by
    intro k
    rw [← Complex.exp_nat_mul]
    congr 1
    ring
  constructor
  · intro i
    show Complex.exp (2 * Real.pi * Complex.I * ((i : ℕ) : ℂ) / m) ^ m = - -1
    rw [hpow (i : ℕ), ← pow_mul, show (i : ℕ) * m = m * (i : ℕ) from Nat.mul_comm _ _,
      pow_mul, hprim.pow_eq_one, one_pow]
    norm_num
  · intro i j hij
    simp only at hij
    rw [hpow (i : ℕ), hpow (j : ℕ)] at hij
    exact Fin.ext (hprim.pow_inj i.isLt j.isLt hij)

/-! ### The parametrized packet of `PacketConstruction` -/

/-- A single simple pole at `2` with numerator `\exp`, over the one-point parameter space:
`PacketFamily` is inhabited, hence so is `PacketHypothesis` through `toHypothesis`. -/
noncomputable def packetFamilyOnePole : PacketFamily Unit where
  A := Set.univ
  τ := 2
  r := 1
  ρ := 1
  R := 4
  rV := 1 / 2
  N := fun _ => Complex.exp
  Q := fun _ z => z - 2
  hA := isOpen_univ
  hρ := by norm_num
  hρR := by norm_num
  hrV := by norm_num
  hN := fun _ => Complex.differentiable_exp.differentiableOn.analyticOnNhd isOpen_univ
  hQ := fun _ => (differentiable_id.sub_const 2).differentiableOn.analyticOnNhd isOpen_univ
  hAsub := Set.subset_univ _
  hsmall := packetAnnulus
  hcount := by
    intro _
    refine Eq.trans (Shields.zeroCount_eq_card (s := {2}) (g := fun _ => 1) ?_ ?_ ?_ ?_) ?_
    · intro u hu
      rw [Multiset.mem_singleton.mp hu]
      exact mem_ball_self (by norm_num)
    · exact analyticOnNhd_const
    · intro z _
      exact one_ne_zero
    · intro z
      simp [Shields.zeroFactor]
    · simp
  houter := by
    intro _ z _ hz
    refine sub_ne_zero.mpr fun h => hz ?_
    rw [h]
    exact mem_ball_self (by norm_num)
  hlog := by
    have hne : ∀ θ : ℝ, circleMap (2 : ℂ) (1 / 2) θ - 2 ≠ 0 := fun θ =>
      sub_ne_zero.mpr (circleMap_ne_center (by norm_num))
    have hcont : Continuous fun p : Unit × ℝ => circleMap (2 : ℂ) (1 / 2) p.2 - 2 :=
      ((continuous_circleMap _ _).comp continuous_snd).sub continuous_const
    simp only [deriv_sub_const, deriv_id'']
    exact continuous_const.div hcont fun p => hne p.2

/-- `PacketHypothesis`, the one-parameter form, is inhabited through `toHypothesis`. -/
noncomputable def packetHypothesisOnePole : PacketHypothesis :=
  packetFamilyOnePole.toHypothesis ()

/-! ### The normalized slice, and the opening regime -/

/-- A symbol on the normalized slice `eq:normalized-slice`, with all three parts nonzero so that
none of `OnSlice`'s clauses is satisfied vacuously. -/
noncomputable def sliceSymbol : SESymbol ℝ := ⟨1 / 2, [1 / 4], [1 / 4]⟩

theorem onSlice_sliceSymbol : sliceSymbol.OnSlice where
  gamma_nonneg := by norm_num [sliceSymbol]
  alpha_nonneg := by
    intro a ha
    simp only [sliceSymbol, List.mem_singleton] at ha
    norm_num [ha]
  beta_nonneg := by
    intro b hb
    simp only [sliceSymbol, List.mem_singleton] at hb
    norm_num [hb]
  sum_eq_one := by norm_num [sliceSymbol]

/-- The same on the summable-sequence form. -/
theorem onSliceN_indicator :
    OnSliceN (1 / 2) (fun i : ℕ => if i = 0 then 1 / 4 else 0)
      (fun j : ℕ => if j = 0 then 1 / 4 else 0) where
  gamma_nonneg := by norm_num
  alpha_nonneg := by intro i; by_cases h : i = 0 <;> simp [h]
  beta_nonneg := by intro j; by_cases h : j = 0 <;> simp [h]
  alpha_summable := summable_of_hasFiniteSupport
    ((Set.finite_singleton 0).subset fun i hi => by
      by_contra hne
      have hi0 : i ≠ 0 := fun h => hne (by simp [h])
      exact hi (by simp [hi0]))
  beta_summable := summable_of_hasFiniteSupport
    ((Set.finite_singleton 0).subset fun j hj => by
      by_contra hne
      have hj0 : j ≠ 0 := fun h => hne (by simp [h])
      exact hj (by simp [hj0]))
  sum_eq_one := by
    have h1 : (∑' i : ℕ, if i = 0 then (1 / 4 : ℝ) else 0) = 1 / 4 := by
      rw [tsum_eq_single 0 fun b hb => by simp [hb]]
      simp
    simp only [h1]
    norm_num

/-- The opening regime of `sec:mobius-opening`, with a residual mass that really goes to zero. -/
theorem openingRegime_oneDivSucc :
    OpeningRegime Filter.atTop (fun n : ℕ => 1 / ((n : ℝ) + 1)) (fun _ => 1) (fun _ => 1) 1 1 where
  E_pos := Filter.Eventually.of_forall fun n => by positivity
  E_tendsto := tendsto_one_div_add_atTop_nhds_zero_nat
  α_tendsto := tendsto_const_nhds
  β_tendsto := tendsto_const_nhds
  αs_pos := one_pos
  βs_pos := one_pos

/-! ### The pencil packet of `lem:mobius-quadratic-packet` -/

/-- A symbol with a **small but nonzero** residual mass.  Zero residual mass will not do:
`eq:mobius-p0-r` reads `radiusSq = α₁β₁E + (1-E)E_AE_C`, which vanishes with `E`, and `r_pos`
then fails.  So the two tails carry `1/1024` each, small enough that the contour conditions
`resA_small` and `resC_small` hold and large enough that `r > 0`. -/
noncomputable def packetSymbol : SESymbol ℝ :=
  ⟨0, [511 / 1024, 1 / 1024], [511 / 1024, 1 / 1024]⟩

theorem packetSymbol_resA : packetSymbol.resA = 1 / 1024 := by
  simp [SESymbol.resA, packetSymbol]

theorem packetSymbol_resC : packetSymbol.resC = 1 / 1024 := by
  simp [SESymbol.resC, packetSymbol]

theorem packetSymbol_resMass : packetSymbol.resMass = 1 / 512 := by
  rw [SESymbol.resMass, packetSymbol_resA, packetSymbol_resC]
  norm_num

theorem packetSymbol_radiusSq : packetSymbol.radiusSq = 511 / 1048576 := by
  rw [SESymbol.radiusSq, packetSymbol_resMass, packetSymbol_resA, packetSymbol_resC]
  simp [SESymbol.alphaOne, SESymbol.betaOne, packetSymbol]
  norm_num

theorem onSlice_packetSymbol : packetSymbol.OnSlice where
  gamma_nonneg := by norm_num [packetSymbol]
  alpha_nonneg := by
    intro a ha
    simp only [packetSymbol, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with h | h <;> norm_num [h]
  beta_nonneg := by
    intro b hb
    simp only [packetSymbol, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with h | h <;> norm_num [h]
  sum_eq_one := by norm_num [packetSymbol]

private theorem sqrt_radiusSq_pos : 0 < Real.sqrt (511 / 1048576 : ℝ) :=
  Real.sqrt_pos.mpr (by norm_num)

private theorem one_div_128_le_sqrt : (1 / 128 : ℝ) ≤ Real.sqrt (511 / 1048576) := by
  rw [show (1 / 128 : ℝ) = Real.sqrt (1 / 16384) from by
    rw [show (1 / 16384 : ℝ) = (1 / 128) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  exact Real.sqrt_le_sqrt (by norm_num)

/-- **`PacketHyp` is inhabited**, so `lem:mobius-quadratic-packet` and the edge expansions built
on it are not vacuous. -/
theorem packetHyp_witness :
    packetSymbol.PacketHyp (1 / 4) (Real.sqrt (511 / 1048576)) where
  slice := onSlice_packetSymbol
  c_pos := by norm_num
  r_pos := sqrt_radiusSq_pos
  r_sq := by
    rw [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 511 / 1048576), packetSymbol_radiusSq]
  r_ge := by
    rw [packetSymbol_resMass,
      show (1 / 4 : ℝ) = Real.sqrt (1 / 16) from by
        rw [show (1 / 16 : ℝ) = (1 / 4) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)],
      ← Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 1 / 16)]
    exact Real.sqrt_le_sqrt (by norm_num)
  resA_small := by
    rw [packetSymbol_resA, div_mul_eq_mul_div, div_le_iff₀ sqrt_radiusSq_pos]
    linarith [one_div_128_le_sqrt]
  resC_small := by
    rw [packetSymbol_resC, div_mul_eq_mul_div, div_le_iff₀ sqrt_radiusSq_pos]
    linarith [one_div_128_le_sqrt]

/-! ### The monomial-scaling input of `lem:appNF-order-strata` -/

/-- The order along a monomial scaling is nonnegative: the weights are, and the empty case takes
the junk value `0`.  This is what `MonomialStratum`'s two scale inequalities reduce to at
`r = 0`. -/
theorem paramOrder_nonneg {d : ℕ} {μ : Fin d → ℝ} (hμ : ∀ ℓ, 0 < μ ℓ) (a : (Fin d → ℕ) → ℂ) :
    0 ≤ paramOrder μ a := by
  rw [paramOrder]
  by_cases h : ∃ κ, a κ ≠ 0
  · obtain ⟨κ₀, hκ₀⟩ := h
    refine le_csInf ⟨paramWeight μ κ₀, ⟨κ₀, rfl, hκ₀⟩⟩ ?_
    rintro w ⟨κ, rfl, -⟩
    exact paramWeight_nonneg hμ κ
  · push Not at h
    have hempty : {w : ℝ | ∃ κ, paramWeight μ κ = w ∧ a κ ≠ 0} = ∅ := by
      ext w
      simp [h]
    rw [hempty, Real.sInf_empty]

/-- A one-parameter monomial scaling with a constant denominator coefficient and a vanishing
numerator, so that `MonomialStratum` — and through `toAdaptedStratum` the whole order-strata
bundle — is inhabited. -/
noncomputable def monomialStratumConst : MonomialStratum 1 where
  r := 0
  nu := 0
  J := 0
  hJ := by norm_num
  mu := fun _ => 1
  mu_pos := fun _ => one_pos
  lam := fun _ => 0
  R := 1
  M := 1
  R_pos := one_pos
  lam_lt := by intro _; simp
  ac := fun _ κ => if κ = 0 then 1 else 0
  ab := fun _ _ => 0
  bound_ac := by
    intro j κ
    rw [one_pow, div_one]
    split_ifs <;> simp
  bound_ab := by
    intro j κ
    rw [one_pow, div_one]
    simp
  ge_c := by
    intro j hj
    have := paramOrder_nonneg (μ := fun _ : Fin 1 => (1 : ℝ)) (fun _ => one_pos)
      (fun κ => if κ = 0 then (1 : ℂ) else 0)
    simp only [Nat.cast_zero, Nat.le_zero.mp hj]
    linarith
  ge_b := by
    intro j hj
    have := paramOrder_nonneg (μ := fun _ : Fin 1 => (1 : ℝ)) (fun _ => one_pos)
      (fun _ : Fin 1 → ℕ => (0 : ℂ))
    simp only [Nat.cast_zero, Nat.le_zero.mp hj]
    linarith
  Cb := 1
  R0 := 1
  Cb_nonneg := zero_le_one
  R0_pos := one_pos
  bound_b := by
    intro n j
    simp [scaledCoeff]
  summable_b := by
    intro n z
    simp [scaledCoeff]

end NewtonBoundary
