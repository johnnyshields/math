-- TODO-COPIED: skew-area-induction/lean/SkewMarkedFactor/OrdinaryProbe.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-marked-factor/lean/SkewMarkedFactor/OrdinaryProbe.lean
/-
Copyright (c) 2026 John Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: John Shields
-/
import SkewMarkedFactor.FactorRecovery
import SkewMarkedFactor.Covariance
import SkewMarkedFactor.TwoRowFormulas

/-!
# Ordinary probes at a common period

«Discrete interiors at a common period» (`prop:ordinary-probe`, `sec:discrete`) of
`shields-2026-skew-marked-factor.tex`, with the covariance of `lem:covariance`
(`eq:ordinary-covariance`) and the recovery of `thm:extraction`
(`eq:terminal`, `eq:penultimate`, `eq:last`, `eq:ratio`, `eq:character`).

For a proper ordinary chart `χ` with a legal mark, and a partition `λ` of `|D| - m` written as an
exponent vector `dl`, the normalizer-cleared identity
`C f * ξ^m * δ_{pλ} P = T * Φ(δ_λ Q)`
is proved from the actual covariance and the actual normalization, `Φ = readoutMap χ.ω`,
`Q = adjustedOuter χ`, `P = cellSchur χ.parent`, `p = χ.period.toNat`, `T` the terminal
derivative, `ξ = xi χ.ω`, and `f` the tableau count.  Expanding `δ_λ Q` in power sums gives
the mode-two and mode-three numerator identities, with every denominator cleared in the
polynomial ring and then divided out in the fraction field.

The decoder data `probeInner`, `probeXi`, `probeQ`, `probeZ2`, `probeJ2`, `probeZ3`, `probeJ3`
read only the parent polynomial `P` and the period `p`; the equality of two charts on a matching
parent and period is then a statement about the same decoder value.
-/

noncomputable section
namespace SkewMarkedFactor
open SkewGluing SkewGluing.Plan MvPolynomial
open scoped BigOperators

/-! ### Power-coordinate coefficients of a Hall word -/

/-- The coefficient of a Hall word, in power coordinates, with the `z`-weights cleared. -/
theorem probe_coeff_coordinateWord (l : List ℕ+) :
    ∀ (f : Lambda) (d : powerExponent),
      powerZ d * (coordinateWord l f).coeff d =
        powerZ (d + wordExponent l) * f.coeff (d + wordExponent l) := by
  induction l with
  | nil => intro f d; simp [coordinateWord]
  | cons k l ih =>
    intro f d
    have e : d + (wordExponent l + Finsupp.single k 1) =
        d + wordExponent l + Finsupp.single k 1 := (add_assoc _ _ _).symm
    rw [coordinateWord_cons, ih, coeff_coordinateDeriv, wordExponent_cons, e,
      powerZ_add_single]
    ring

/-- The character coefficient of a partial Hall derivative is the character coefficient
at the union of the two partitions. -/
theorem probe_characterCoefficient_pDerivWord (f : Lambda) (dl dn : powerExponent) :
    characterCoefficient (pDerivWord (exponentWord dl) f) dn =
      characterCoefficient f (dn + dl) := by
  have h1 : pDerivWord (exponentWord dl) f =
      powerSumEquiv (coordinateWord (positiveWord dl) (powerSumEquiv.symm f)) := by
    have h := pDerivWord_powerSumEquiv (positiveWord dl) (powerSumEquiv.symm f)
    rw [powerSumEquiv.apply_symm_apply] at h
    exact h
  unfold characterCoefficient
  rw [h1, powerSumEquiv.symm_apply_apply, probe_coeff_coordinateWord,
    wordExponent_positiveWord]

/-! ### Newton identities in low degree -/

theorem probe_pPoly_one : pPoly 1 = hPos 1 := by
  change pPoly (0 + 1) = hPos 1
  rw [pPoly]
  simp

theorem probe_pPoly_two : pPoly 2 = 2 * hPos 2 - hPos 1 ^ 2 := by
  change pPoly (1 + 1) = _
  rw [pPoly]
  first
    | (simp [probe_pPoly_one]; done)
    | (simp [probe_pPoly_one]; ring)

theorem probe_pPoly_three : pPoly 3 = 3 * hPos 3 - 3 * (hPos 1 * hPos 2) + hPos 1 ^ 3 := by
  change pPoly (2 + 1) = _
  rw [pPoly]
  first
    | (simp [Fin.sum_univ_two, probe_pPoly_one, probe_pPoly_two]; done)
    | (simp [Fin.sum_univ_two, probe_pPoly_one, probe_pPoly_two]; ring)

/-- `2 h₂ = p₁² + p₂`. -/
theorem probe_two_hPos_two : 2 * hPos 2 = pPoly 1 ^ 2 + pPoly 2 := by
  rw [probe_pPoly_one, probe_pPoly_two]; ring

/-- `3 s_{(2,1)} = p₁³ - p₃`, with `s_{(2,1)} = h₁ h₂ - h₃`. -/
theorem probe_three_hook : 3 * (hPos 1 * hPos 2 - hPos 3) = pPoly 1 ^ 3 - pPoly 3 := by
  rw [probe_pPoly_one, probe_pPoly_three]; ring

theorem probe_pnat_val_one : ((1 : ℕ+) : ℕ) = 1 := rfl
theorem probe_pnat_val_two : ((2 : ℕ+) : ℕ) = 2 := rfl
theorem probe_pnat_val_three : ((3 : ℕ+) : ℕ) = 3 := rfl

/-! ### Exponent vectors and `z`-weights in low degree -/

/-- The word of a one-part exponent vector. -/
theorem probe_exponentWord_single (k : ℕ+) :
    exponentWord (Finsupp.single k 1 : powerExponent) = [(k : ℕ)] := by
  classical
  have h : exponentWord (Finsupp.single k 1 : powerExponent) = List.replicate 1 (k : ℕ) := by
    apply List.eq_replicate_iff.mpr
    constructor
    · simp [exponentWord, positiveWord, Finsupp.toMultiset_single]
    · intro j hj
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hj
      have hi' : i ∈ (Finsupp.single k 1 : powerExponent).support := by
        simpa [positiveWord] using hi
      have hik : i = k := Finset.mem_singleton.mp (Finsupp.support_single_subset hi')
      simp [hik]
  simpa using h

theorem probe_powerZ_single_one (k : ℕ+) :
    powerZ (Finsupp.single k 1 : powerExponent) = (k : ℚ) := by
  classical
  rw [powerZ_eq_prod (s := {k}) Finsupp.support_single_subset]
  simp

theorem probe_powerZ_oneExponent_two : powerZ (oneExponent 2) = 2 := by
  rw [powerZ_oneExponent]; norm_num [Nat.factorial]

theorem probe_powerZ_oneExponent_three : powerZ (oneExponent 3) = 6 := by
  rw [powerZ_oneExponent]; norm_num [Nat.factorial]

theorem probe_powerZ_single_two :
    powerZ (Finsupp.single (2 : ℕ+) 1 : powerExponent) = 2 := by
  rw [probe_powerZ_single_one]; norm_num

theorem probe_powerZ_single_three :
    powerZ (Finsupp.single (3 : ℕ+) 1 : powerExponent) = 3 := by
  rw [probe_powerZ_single_one]; norm_num

theorem probe_weight_single_add (k : ℕ+) (d : powerExponent) :
    Finsupp.weight degWeight (Finsupp.single k 1 + d) =
      (k : ℕ) + Finsupp.weight degWeight d := by
  rw [map_add, Finsupp.weight_single]
  simp [degWeight]

theorem probe_weight_oneExponent_add (n : ℕ) (d : powerExponent) :
    Finsupp.weight degWeight (oneExponent n + d) = n + Finsupp.weight degWeight d := by
  rw [map_add, oneExponent_weight]

/-- The partitions of two. -/
theorem probe_weight_two_cases (d : powerExponent) (hd : Finsupp.weight degWeight d = 2) :
    d = oneExponent 2 ∨ d = Finsupp.single (2 : ℕ+) 1 := by
  classical
  have hsup : d.support ⊆ ({1, 2} : Finset ℕ+) := by
    intro k hk
    have hne : d k ≠ 0 := Finsupp.mem_support_iff.mp hk
    have ht := Finsupp.le_weight_of_ne_zero' degWeight hne
    simp only [degWeight, hd] at ht
    have hk1 : 0 < (k : ℕ) := k.pos
    have hcases : (k : ℕ) = 1 ∨ (k : ℕ) = 2 := by omega
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rcases hcases with h | h
    · exact Or.inl (PNat.coe_injective (by simpa using h))
    · exact Or.inr (PNat.coe_injective (by simpa using h))
  have h1 := Finsupp.sum_of_support_subset d hsup Finsupp.single
    (fun i _ => Finsupp.single_zero i)
  rw [Finsupp.sum_single,
    Finset.sum_insert (show (1 : ℕ+) ∉ ({2} : Finset ℕ+) by decide),
    Finset.sum_singleton] at h1
  have hw : Finsupp.weight degWeight d = Finsupp.weight degWeight
      (Finsupp.single (1 : ℕ+) (d 1) + Finsupp.single (2 : ℕ+) (d 2)) := by
    rw [← h1]
  rw [hd] at hw
  simp [Finsupp.weight_single, degWeight] at hw
  have hcases : (d 1 = 2 ∧ d 2 = 0) ∨ (d 1 = 0 ∧ d 2 = 1) := by omega
  rcases hcases with ⟨a, b⟩ | ⟨a, b⟩
  · left
    rw [h1, a, b]
    simp [oneExponent]
  · right
    rw [h1, a, b]
    simp

/-- The partitions of three. -/
theorem probe_weight_three_cases (d : powerExponent) (hd : Finsupp.weight degWeight d = 3) :
    d = oneExponent 3 ∨
      d = Finsupp.single (1 : ℕ+) 1 + Finsupp.single (2 : ℕ+) 1 ∨
      d = Finsupp.single (3 : ℕ+) 1 := by
  classical
  have hsup : d.support ⊆ ({1, 2, 3} : Finset ℕ+) := by
    intro k hk
    have hne : d k ≠ 0 := Finsupp.mem_support_iff.mp hk
    have ht := Finsupp.le_weight_of_ne_zero' degWeight hne
    simp only [degWeight, hd] at ht
    have hk1 : 0 < (k : ℕ) := k.pos
    have hcases : (k : ℕ) = 1 ∨ (k : ℕ) = 2 ∨ (k : ℕ) = 3 := by omega
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rcases hcases with h | h | h
    · exact Or.inl (PNat.coe_injective (by simpa using h))
    · exact Or.inr (Or.inl (PNat.coe_injective (by simpa using h)))
    · exact Or.inr (Or.inr (PNat.coe_injective (by simpa using h)))
  have h1 := Finsupp.sum_of_support_subset d hsup Finsupp.single
    (fun i _ => Finsupp.single_zero i)
  rw [Finsupp.sum_single,
    Finset.sum_insert (show (1 : ℕ+) ∉ ({2, 3} : Finset ℕ+) by decide),
    Finset.sum_insert (show (2 : ℕ+) ∉ ({3} : Finset ℕ+) by decide),
    Finset.sum_singleton] at h1
  have hw : Finsupp.weight degWeight d = Finsupp.weight degWeight
      (Finsupp.single (1 : ℕ+) (d 1) +
        (Finsupp.single (2 : ℕ+) (d 2) + Finsupp.single (3 : ℕ+) (d 3))) := by
    rw [← h1]
  rw [hd] at hw
  simp [Finsupp.weight_single, degWeight] at hw
  have hcases : (d 1 = 3 ∧ d 2 = 0 ∧ d 3 = 0) ∨ (d 1 = 1 ∧ d 2 = 1 ∧ d 3 = 0) ∨
      (d 1 = 0 ∧ d 2 = 0 ∧ d 3 = 1) := by omega
  rcases hcases with ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩
  · left
    rw [h1, a, b, c]
    simp [oneExponent]
  · right; left
    rw [h1, a, b, c]
    simp
  · right; right
    rw [h1, a, b, c]
    simp

theorem probe_two_ne : oneExponent 2 ≠ (Finsupp.single (2 : ℕ+) 1 : powerExponent) := by
  intro h
  have h1 := congrArg (fun f : powerExponent => f 1) h
  simp [oneExponent] at h1

theorem probe_three_ne : oneExponent 3 ≠ (Finsupp.single (3 : ℕ+) 1 : powerExponent) := by
  intro h
  have h1 := congrArg (fun f : powerExponent => f 1) h
  simp [oneExponent] at h1

/-! ### Scalars in the polynomial ring and its fraction field -/

theorem probe_C_div_two (q : ℚ) : (C (q / 2) : Lambda) * 2 = C q := by
  have h : (2 : Lambda) = C (2 : ℚ) := (map_ofNat C 2).symm
  rw [h, ← C_mul, div_mul_cancel₀ _ (two_ne_zero : (2 : ℚ) ≠ 0)]

theorem probe_C_div_three (q : ℚ) : (C (q / 3) : Lambda) * 3 = C q := by
  have h : (3 : Lambda) = C (3 : ℚ) := (map_ofNat C 3).symm
  rw [h, ← C_mul, div_mul_cancel₀ _ (by norm_num : (3 : ℚ) ≠ 0)]

theorem probe_C_div_six (q : ℚ) : (C (q / 6) : Lambda) * 6 = C q := by
  have h : (6 : Lambda) = C (6 : ℚ) := (map_ofNat C 6).symm
  rw [h, ← C_mul, div_mul_cancel₀ _ (by norm_num : (6 : ℚ) ≠ 0)]

theorem probe_algebraMap_C (q : ℚ) :
    algebraMap Lambda ReadoutField (C q) = algebraMap ℚ ReadoutField q := by
  rw [← MvPolynomial.algebraMap_eq]
  exact (IsScalarTower.algebraMap_apply ℚ Lambda ReadoutField q).symm

theorem probe_algebraMap_ne_zero {x : Lambda} (hx : x ≠ 0) :
    algebraMap Lambda ReadoutField x ≠ 0 := by
  intro h
  exact hx (IsFractionRing.injective Lambda ReadoutField (by simpa using h))

/-- Mode two, solved in a field: `r (t z) = 2 x - b (t w)` gives `z = (2/r)(x/t - (b/2) w)`. -/
theorem probe_field_two {K : Type*} [Field K] [CharZero K] {r t z x b w : K}
    (hr : r ≠ 0) (ht : t ≠ 0) (h : r * (t * z) = 2 * x - b * (t * w)) :
    z = 2 / r * (x / t - b / 2 * w) := by
  have e : 2 / r * (x / t - b / 2 * w) = (2 * x - b * (t * w)) / (r * t) := by
    field_simp
  rw [e, ← h, show r * (t * z) = (r * t) * z by ring]
  exact (mul_div_cancel_left₀ z (mul_ne_zero hr ht)).symm

/-- Mode three, solved in a field: `2 r (t z) = 6 x - b (t w)` gives
`z = (3/r)(x/t - (b/6) w)`. -/
theorem probe_field_three {K : Type*} [Field K] [CharZero K] {r t z x b w : K}
    (hr : r ≠ 0) (ht : t ≠ 0) (h : 2 * (r * (t * z)) = 6 * x - b * (t * w)) :
    z = 3 / r * (x / t - b / 6 * w) := by
  have e : 3 / r * (x / t - b / 6 * w) = (6 * x - b * (t * w)) / (2 * (r * t)) := by
    field_simp
    ring
  rw [e, ← h, show 2 * (r * (t * z)) = (2 * (r * t)) * z by ring]
  exact (mul_div_cancel_left₀ z (mul_ne_zero two_ne_zero (mul_ne_zero hr ht))).symm

/-! ### The read-outer map on the low-degree generators -/

theorem probe_readoutMap_C (η : MarkedInner) (q : ℚ) : readoutMap η (C q) = C q := by
  rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes]

/-- `Φ(h₁) = s_E`, in both ordinary conventions. -/
theorem probe_readoutMap_hPos_one (η : MarkedInner) :
    readoutMap η (hPos 1) = cellSchur η.E := by
  have hc : compositionMap η (hPos 1) = cellSchur η.E := by
    rw [compositionMap_hPos η (n := 1) le_rfl]
    have e : rowCells 0 ((1 : ℕ) : ℤ) = {((0 : ℤ), (0 : ℤ))} := by
      ext ⟨a, b⟩
      simp [rowCells]
      omega
    rw [e, cellSchur_compose_single]
    simp
  unfold readoutMap
  by_cases hb : η.case = .b
  · simp only [hb, ite_true, AlgHom.comp_apply]
    rw [schurInvolution_hPos, elem_one, ← hPos_one]
    exact hc
  · simp only [hb, ite_false]
    exact hc

theorem probe_readoutMap_pPoly_one (η : MarkedInner) :
    readoutMap η (pPoly 1) = cellSchur η.E := by
  rw [probe_pPoly_one, probe_readoutMap_hPos_one]

theorem probe_readout_pProd_one (η : MarkedInner) (n : ℕ) :
    readoutMap η (pProd (exponentWord (oneExponent n))) = cellSchur η.E ^ n := by
  rw [exponentWord_oneExponent]
  unfold pProd
  rw [List.map_replicate, List.prod_replicate, map_pow, probe_readoutMap_pPoly_one]

theorem probe_readout_pProd_single (η : MarkedInner) (k : ℕ+) :
    readoutMap η (pProd (exponentWord (Finsupp.single k 1 : powerExponent))) =
      readoutMap η (pPoly k) := by
  rw [probe_exponentWord_single]
  simp [pProd]

theorem probe_readout_pProd_two (η : MarkedInner) :
    readoutMap η (pProd (exponentWord (Finsupp.single (2 : ℕ+) 1 : powerExponent))) =
      readoutMap η (pPoly 2) := by
  exact probe_readout_pProd_single η 2

theorem probe_readout_pProd_three (η : MarkedInner) :
    readoutMap η (pProd (exponentWord (Finsupp.single (3 : ℕ+) 1 : powerExponent))) =
      readoutMap η (pPoly 3) := by
  exact probe_readout_pProd_single η 3

/-- Case (a): `Φ(h₂) = A s_{Row₂ ∘ E}`. -/
theorem probe_readoutMap_hPos_two_a {η : MarkedInner} (hc : η.case = .a) :
    readoutMap η (hPos 2) =
      normalizerRow η * cellSchur (η.compose (rowCells 0 ((2 : ℕ) : ℤ))) := by
  have hb : ¬ η.case = .b := by simp [hc]
  unfold readoutMap
  simp only [hb, ite_false]
  rw [compositionMap_hPos η (n := 2) (by norm_num)]
  simp

/-- Case (b): `Φ(h₂) = Ψ(s_{Col₂})`, with `Col₂ = Row₂ᵗ`, through the full normalization. -/
theorem probe_readoutMap_hPos_two_b {η : MarkedInner} (hη : η.IsLegal) (hb : η.case = .b) :
    readoutMap η (hPos 2) =
      fullNormalizer η (antitranspose (rowCells 0 ((2 : ℕ) : ℤ))) *
        cellSchur (η.compose (antitranspose (rowCells 0 ((2 : ℕ) : ℤ)))) := by
  have hD : IsConnectedSkew (antitranspose (rowCells 0 ((2 : ℕ) : ℤ))) :=
    isConnectedSkew_antitranspose (isConnectedSkew_rowCells (by norm_num))
  have e : schurInvolution (hPos 2) =
      cellSchur (antitranspose (rowCells 0 ((2 : ℕ) : ℤ))) := by
    rw [cellSchur_antitranspose, cellSchur_rowCells, hh_natCast]
  unfold readoutMap
  simp only [hb, ite_true, AlgHom.comp_apply]
  rw [e]
  exact compositionMap_cellSchur hη hD

/-! ### Iterated covariance against a Hall word -/

theorem probe_pDeriv_pow_killed {n : ℕ} {a : Lambda} (h : pDeriv n a = 0) (m : ℕ) :
    pDeriv n (a ^ m) = 0 := by
  rw [Derivation.leibniz_pow, h]; simp

/-- A scalar killed by every letter of a Hall word passes through the word. -/
theorem probe_word_mul_killed {c : Lambda} {l : List ℕ} (hc : ∀ a ∈ l, pDeriv a c = 0)
    (f : Lambda) : pDerivWord l (c * f) = c * pDerivWord l f := by
  induction l generalizing f with
  | nil => rfl
  | cons a l ih =>
    rw [SkewGluing.Plan.KernelAux.pDerivWord_cons, SkewGluing.Plan.KernelAux.pDerivWord_cons,
      Derivation.leibniz, hc a (by simp), smul_zero, add_zero, smul_eq_mul,
      ih (fun b hb => hc b (List.mem_cons_of_mem _ hb))]

/-- Iterating `lem:covariance`: a period-scaled Hall word acts on `Φ(f)` through `ξ^{|ν|}`. -/
theorem probe_readout_word_covariance {η : MarkedInner} (hl : η.IsLegal) (ho : η.IsOrdinary)
    {l : List ℕ} (hl0 : ∀ m ∈ l, 0 < m) (f : Lambda) :
    pDerivWord (l.map (fun m => m * η.period.toNat)) (readoutMap η f) =
      xi η ^ l.sum * readoutMap η (pDerivWord l f) := by
  induction l generalizing f with
  | nil => simp [pDerivWord]
  | cons m l ih =>
    have hm : 0 < m := hl0 m List.mem_cons_self
    have ht : ∀ k ∈ l, 0 < k := fun k hk => hl0 k (List.mem_cons_of_mem m hk)
    have hkill : ∀ n ∈ l.map (fun m => m * η.period.toNat), pDeriv n (xi η ^ m) = 0 := by
      intro n hn
      obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hn
      exact probe_pDeriv_pow_killed (xi_killed hl.readoutLegal ho (ht k hk)) m
    rw [List.map_cons, SkewGluing.Plan.KernelAux.pDerivWord_cons,
      SkewGluing.Plan.KernelAux.pDerivWord_cons, readout_hall_covariance hl ho hm f,
      probe_word_mul_killed hkill, ih ht, List.sum_cons, pow_add]
    ring

/-! ### The cleared identity for a partial period word -/

/-- The rational character quotient `q_ν = χ^D(ν) / f^D` of the adjusted outer. -/
def qScalar (χ : Chart) (d : powerExponent) : ℚ :=
  characterCoefficient (adjustedOuter χ) d / (standardTableauCount χ.D : ℚ)

theorem probe_characterCoefficient_eq_mul_qScalar (χ : Chart) (d : powerExponent) :
    characterCoefficient (adjustedOuter χ) d =
      (standardTableauCount χ.D : ℚ) * qScalar χ d := by
  unfold qScalar
  rw [mul_comm]
  exact (div_mul_cancel₀ _ (tableau_scalar_ne_zero χ.D)).symm

theorem probe_terminal_eq {χ : Chart} (hχ : χ.IsProperOrdinary) :
    terminalDerivative (cellSchur χ.parent) χ.period.toNat =
      deltaAt χ.period.toNat χ.D.card (cellSchur χ.parent) := by
  simp only [terminalDerivative, factor_recovery_order hχ]

/-- `Φ(Q) = 𝓝_η(D) s_{D ∘_η E}` for the read-outer convention, with the actual normalizer. -/
theorem probe_readout_parent {χ : Chart} (hχ : χ.IsProperOrdinary) (hl : χ.ω.IsLegal) :
    readoutMap χ.ω (adjustedOuter χ) =
      normalizationFactor χ.ω χ.D * cellSchur χ.parent := by
  have h := readoutMap_outer hl hχ.1.1
  rw [fullNormalizer, signExponent_ordinary hχ.2, pow_zero, one_mul] at h
  exact h

/-- Pure multiply-cancel algebra behind the cleared identity. -/
theorem probe_cleared_alg {R : Type*} [CommRing R] (N T S X Cf ξ : R) (a w : ℕ) (hw : w ≤ a)
    (hNS : N * S = ξ ^ w * X) (hNT : N * T = ξ ^ a * Cf) :
    N * (Cf * ξ ^ (a - w) * S) = N * (T * X) := by
  have hpow : ξ ^ a = ξ ^ (a - w) * ξ ^ w := by rw [← pow_add, Nat.sub_add_cancel hw]
  calc N * (Cf * ξ ^ (a - w) * S) = Cf * ξ ^ (a - w) * (N * S) := by ring
    _ = Cf * ξ ^ (a - w) * (ξ ^ w * X) := by rw [hNS]
    _ = ξ ^ a * Cf * X := by rw [hpow]; ring
    _ = N * T * X := by rw [hNT]
    _ = N * (T * X) := by ring

/-- **Cleared partial identity.**  For every partition `d` with `|d| ≤ |D|`,
`f^D ξ^{|D|-|d|} δ_{pd} P = T Φ(δ_d Q)`. -/
theorem probe_cleared {χ : Chart} (hχ : χ.IsProperOrdinary) (hl : χ.ω.IsLegal)
    {d : powerExponent} (hd : Finsupp.weight degWeight d ≤ χ.D.card) :
    C (standardTableauCount χ.D : ℚ) *
        xi χ.ω ^ (χ.D.card - Finsupp.weight degWeight d) *
        characterDerivative (cellSchur χ.parent) χ.period.toNat d =
      terminalDerivative (cellSchur χ.parent) χ.period.toNat *
        readoutMap χ.ω (pDerivWord (exponentWord d) (adjustedOuter χ)) := by
  have hN : normalizationFactor χ.ω χ.D ≠ 0 := normalization_ne_zero hχ.1.2.2.2 χ.D
  apply mul_left_cancel₀ hN
  have hkill : ∀ n ∈ periodWord χ.period.toNat d,
      pDeriv n (normalizationFactor χ.ω χ.D) = 0 := by
    intro n hn
    have hn' : n ∈ (exponentWord d).map (fun k => k * χ.period.toNat) := hn
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hn'
    exact normalization_killed hχ.1.2.2.2 χ.D (exponentWord_positive d k hk)
  have hNS : normalizationFactor χ.ω χ.D *
      characterDerivative (cellSchur χ.parent) χ.period.toNat d =
      xi χ.ω ^ Finsupp.weight degWeight d *
        readoutMap χ.ω (pDerivWord (exponentWord d) (adjustedOuter χ)) := by
    unfold characterDerivative
    rw [← probe_word_mul_killed hkill, ← probe_readout_parent hχ hl]
    have h := probe_readout_word_covariance hl hχ.2 (exponentWord_positive d)
      (adjustedOuter χ)
    rw [exponentWord_sum] at h
    exact h
  have hNT : normalizationFactor χ.ω χ.D *
      terminalDerivative (cellSchur χ.parent) χ.period.toNat =
      xi χ.ω ^ χ.D.card * C (standardTableauCount χ.D : ℚ) := by
    rw [probe_terminal_eq hχ]
    exact normalized_terminal hχ
  exact probe_cleared_alg _ _ _ _ _ _ _ _ hd hNS hNT

/-- Expansion of `Φ(δ_λ Q)` in the power-sum products, with the actual characters. -/
theorem probe_partial_char_expansion {χ : Chart} (hχ : χ.IsProperOrdinary)
    {dl : powerExponent} {m : ℕ} (hw : Finsupp.weight degWeight dl + m = χ.D.card) :
    readoutMap χ.ω (pDerivWord (exponentWord dl) (adjustedOuter χ)) =
      ∑ dn ∈ partitionExponents m,
        C (characterCoefficient (adjustedOuter χ) (dn + dl) / powerZ dn) *
          readoutMap χ.ω (pProd (exponentWord dn)) := by
  have hhom : IsWeightedHomogeneous degWeight
      (pDerivWord (exponentWord dl) (adjustedOuter χ)) m := by
    have h := homogeneous_deltaWord (adjustedOuter_homogeneous hχ) (positiveWord dl)
    have e1 : ((positiveWord dl).map fun k : ℕ+ => (k : ℕ)).sum =
        Finsupp.weight degWeight dl := exponentWord_sum dl
    rw [e1, show χ.D.card - Finsupp.weight degWeight dl = m by omega] at h
    exact h
  have h := congrArg (readoutMap χ.ω) (character_expansion hhom)
  rw [map_sum] at h
  rw [h]
  apply Finset.sum_congr rfl
  intro dn _
  rw [map_mul, probe_readoutMap_C, probe_characterCoefficient_pDerivWord]

/-- **Partial expansion.**  For `λ ⊢ |D| - m`,
`ξ^m δ_{pλ} P = T ∑_{ν ⊢ m} (q_{λ ∪ ν} / z_ν) ∏ Φ(p_{ν_i})`, cleared of every quotient. -/
theorem probe_partial_expansion {χ : Chart} (hχ : χ.IsProperOrdinary) (hl : χ.ω.IsLegal)
    {dl : powerExponent} {m : ℕ} (hw : Finsupp.weight degWeight dl + m = χ.D.card) :
    xi χ.ω ^ m * characterDerivative (cellSchur χ.parent) χ.period.toNat dl =
      terminalDerivative (cellSchur χ.parent) χ.period.toNat *
        ∑ dn ∈ partitionExponents m,
          C (qScalar χ (dn + dl) / powerZ dn) * readoutMap χ.ω (pProd (exponentWord dn)) := by
  have hf : C (standardTableauCount χ.D : ℚ) ≠ (0 : Lambda) := by
    simpa using tableau_scalar_ne_zero χ.D
  have hle : Finsupp.weight degWeight dl ≤ χ.D.card := by omega
  have hc := probe_cleared hχ hl hle
  have hm : χ.D.card - Finsupp.weight degWeight dl = m := by omega
  rw [hm] at hc
  rw [probe_partial_char_expansion hχ hw] at hc
  have hsum : ∑ dn ∈ partitionExponents m,
      C (characterCoefficient (adjustedOuter χ) (dn + dl) / powerZ dn) *
        readoutMap χ.ω (pProd (exponentWord dn)) =
      C (standardTableauCount χ.D : ℚ) * ∑ dn ∈ partitionExponents m,
        C (qScalar χ (dn + dl) / powerZ dn) * readoutMap χ.ω (pProd (exponentWord dn)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro dn _
    rw [probe_characterCoefficient_eq_mul_qScalar χ (dn + dl), mul_div_assoc, C_mul]
    ring
  rw [hsum] at hc
  apply mul_left_cancel₀ hf
  linear_combination hc

/-! ### Mode two and mode three, cleared in the polynomial ring -/

/-- **Mode two, numerator identity.**  For `λ ⊢ |D| - 2`,
`q_{λ∪(2)} T Φ(p₂) = 2 ξ² δ_{pλ} P - q_{λ∪(1,1)} T s_E²`. -/
theorem probe_mode_two_cleared {χ : Chart} (hχ : χ.IsProperOrdinary) (hl : χ.ω.IsLegal)
    {dl : powerExponent} (hw : Finsupp.weight degWeight dl + 2 = χ.D.card) :
    C (qScalar χ (Finsupp.single (2 : ℕ+) 1 + dl)) *
        (terminalDerivative (cellSchur χ.parent) χ.period.toNat *
          readoutMap χ.ω (pPoly 2)) =
      2 * (xi χ.ω ^ 2 * characterDerivative (cellSchur χ.parent) χ.period.toNat dl) -
        C (qScalar χ (oneExponent 2 + dl)) *
          (terminalDerivative (cellSchur χ.parent) χ.period.toNat * cellSchur χ.ω.E ^ 2) := by
  classical
  have H := probe_partial_expansion hχ hl hw
  have hmain : ∑ dn ∈ partitionExponents 2,
      C (qScalar χ (dn + dl) / powerZ dn) * readoutMap χ.ω (pProd (exponentWord dn)) =
      C (qScalar χ (oneExponent 2 + dl) / powerZ (oneExponent 2)) *
          readoutMap χ.ω (pProd (exponentWord (oneExponent 2))) +
        C (qScalar χ (Finsupp.single (2 : ℕ+) 1 + dl) /
            powerZ (Finsupp.single (2 : ℕ+) 1 : powerExponent)) *
          readoutMap χ.ω (pProd (exponentWord (Finsupp.single (2 : ℕ+) 1 : powerExponent))) := by
    refine Finset.sum_eq_add (oneExponent 2) (Finsupp.single (2 : ℕ+) 1) probe_two_ne ?_ ?_ ?_
    · intro c hc hne
      exfalso
      rcases probe_weight_two_cases c ((mem_partitionExponents 2 c).mp hc) with h | h
      · exact hne.1 h
      · exact hne.2 h
    · intro h
      exact absurd ((mem_partitionExponents 2 (oneExponent 2)).mpr (oneExponent_weight 2)) h
    · intro h
      exact absurd ((mem_partitionExponents 2 (Finsupp.single (2 : ℕ+) 1)).mpr
        (by simp [Finsupp.weight_single, degWeight])) h
  have hsum : ∑ dn ∈ partitionExponents 2,
      C (qScalar χ (dn + dl) / powerZ dn) * readoutMap χ.ω (pProd (exponentWord dn)) =
      C (qScalar χ (oneExponent 2 + dl) / 2) * cellSchur χ.ω.E ^ 2 +
        C (qScalar χ (Finsupp.single (2 : ℕ+) 1 + dl) / 2) * readoutMap χ.ω (pPoly 2) := by
    rw [hmain, probe_powerZ_oneExponent_two, probe_powerZ_single_two,
      probe_readout_pProd_one, probe_readout_pProd_two]
  rw [hsum] at H
  have ha := probe_C_div_two (qScalar χ (oneExponent 2 + dl))
  have hb := probe_C_div_two (qScalar χ (Finsupp.single (2 : ℕ+) 1 + dl))
  linear_combination (-2 : Lambda) * H
    - (terminalDerivative (cellSchur χ.parent) χ.period.toNat * readoutMap χ.ω (pPoly 2)) * hb
    - (terminalDerivative (cellSchur χ.parent) χ.period.toNat * cellSchur χ.ω.E ^ 2) * ha

/-- **Mode three, numerator identity** (the `(2,1)` character vanishes).  For `λ ⊢ |D| - 3`
with `q_{λ∪(2,1)} = 0`,
`2 q_{λ∪(3)} T Φ(p₃) = 6 ξ³ δ_{pλ} P - q_{λ∪(1,1,1)} T s_E³`. -/
theorem probe_mode_three_cleared {χ : Chart} (hχ : χ.IsProperOrdinary) (hl : χ.ω.IsLegal)
    {dl : powerExponent} (hw : Finsupp.weight degWeight dl + 3 = χ.D.card)
    (h21 : qScalar χ (Finsupp.single (1 : ℕ+) 1 + Finsupp.single (2 : ℕ+) 1 + dl) = 0) :
    2 * (C (qScalar χ (Finsupp.single (3 : ℕ+) 1 + dl)) *
        (terminalDerivative (cellSchur χ.parent) χ.period.toNat *
          readoutMap χ.ω (pPoly 3))) =
      6 * (xi χ.ω ^ 3 * characterDerivative (cellSchur χ.parent) χ.period.toNat dl) -
        C (qScalar χ (oneExponent 3 + dl)) *
          (terminalDerivative (cellSchur χ.parent) χ.period.toNat * cellSchur χ.ω.E ^ 3) := by
  classical
  have H := probe_partial_expansion hχ hl hw
  have hmain : ∑ dn ∈ partitionExponents 3,
      C (qScalar χ (dn + dl) / powerZ dn) * readoutMap χ.ω (pProd (exponentWord dn)) =
      C (qScalar χ (oneExponent 3 + dl) / powerZ (oneExponent 3)) *
          readoutMap χ.ω (pProd (exponentWord (oneExponent 3))) +
        C (qScalar χ (Finsupp.single (3 : ℕ+) 1 + dl) /
            powerZ (Finsupp.single (3 : ℕ+) 1 : powerExponent)) *
          readoutMap χ.ω (pProd (exponentWord (Finsupp.single (3 : ℕ+) 1 : powerExponent))) := by
    refine Finset.sum_eq_add (oneExponent 3) (Finsupp.single (3 : ℕ+) 1) probe_three_ne ?_ ?_ ?_
    · intro c hc hne
      rcases probe_weight_three_cases c ((mem_partitionExponents 3 c).mp hc) with h | h | h
      · exact absurd h hne.1
      · subst h
        simp [h21]
      · exact absurd h hne.2
    · intro h
      exact absurd ((mem_partitionExponents 3 (oneExponent 3)).mpr (oneExponent_weight 3)) h
    · intro h
      exact absurd ((mem_partitionExponents 3 (Finsupp.single (3 : ℕ+) 1)).mpr
        (by simp [Finsupp.weight_single, degWeight])) h
  have hsum : ∑ dn ∈ partitionExponents 3,
      C (qScalar χ (dn + dl) / powerZ dn) * readoutMap χ.ω (pProd (exponentWord dn)) =
      C (qScalar χ (oneExponent 3 + dl) / 6) * cellSchur χ.ω.E ^ 3 +
        C (qScalar χ (Finsupp.single (3 : ℕ+) 1 + dl) / 3) * readoutMap χ.ω (pPoly 3) := by
    rw [hmain, probe_powerZ_oneExponent_three, probe_powerZ_single_three,
      probe_readout_pProd_one, probe_readout_pProd_three]
  rw [hsum] at H
  have ha := probe_C_div_six (qScalar χ (oneExponent 3 + dl))
  have hc := probe_C_div_three (qScalar χ (Finsupp.single (3 : ℕ+) 1 + dl))
  linear_combination (-6 : Lambda) * H
    - (2 * (terminalDerivative (cellSchur χ.parent) χ.period.toNat *
        readoutMap χ.ω (pPoly 3))) * hc
    - (terminalDerivative (cellSchur χ.parent) χ.period.toNat * cellSchur χ.ω.E ^ 3) * ha

/-! ### Mode activity, in terms of the actual characters -/

/-- Mode two is active: some `λ ⊢ |D| - 2` has `q_{λ∪(2)} ≠ 0`. -/
def ModeTwoActive (χ : Chart) : Prop :=
  ∃ d : powerExponent, Finsupp.weight degWeight d + 2 = χ.D.card ∧
    qScalar χ (Finsupp.single (2 : ℕ+) 1 + d) ≠ 0

/-- If mode two is inactive, the `(2,1)` character vanishes at every `λ ⊢ |D| - 3`. -/
theorem probe_q21_eq_zero {χ : Chart} (h : ¬ ModeTwoActive χ) {dl : powerExponent}
    (hw : Finsupp.weight degWeight dl + 3 = χ.D.card) :
    qScalar χ (Finsupp.single (1 : ℕ+) 1 + Finsupp.single (2 : ℕ+) 1 + dl) = 0 := by
  by_contra hne
  apply h
  refine ⟨Finsupp.single (1 : ℕ+) 1 + dl, ?_, ?_⟩
  · rw [probe_weight_single_add, probe_pnat_val_one]
    omega
  · have e : Finsupp.single (2 : ℕ+) 1 + (Finsupp.single (1 : ℕ+) 1 + dl) =
        Finsupp.single (1 : ℕ+) 1 + Finsupp.single (2 : ℕ+) 1 + dl := by abel
    rw [e]
    exact hne

/-! ### Decoder data read from the parent polynomial and the period -/

/-- The recovered inner function, as an element of the fraction field. -/
def probeInner (P : Lambda) (p : ℕ) : ReadoutField :=
  algebraMap Lambda ReadoutField (innerReadout P p)

/-- The recovered multiplier `ξ = T s_E / U`, as an element of the fraction field. -/
def probeXi (P : Lambda) (p : ℕ) : ReadoutField :=
  actualRatio (terminalDerivative P p * innerReadout P p) (penultimateDerivative P p)

/-- The recovered rational `q_ν = δ_{pν} P / T`. -/
def probeQ (P : Lambda) (p : ℕ) (d : powerExponent) : ℚ :=
  scalarReading (characterDerivative P p d) (terminalDerivative P p)

/-- The quotient `ξ^m δ_{pλ} P / T`. -/
def probeLead (P : Lambda) (p m : ℕ) (d : powerExponent) : ReadoutField :=
  probeXi P p ^ m * algebraMap Lambda ReadoutField (characterDerivative P p d) /
    algebraMap Lambda ReadoutField (terminalDerivative P p)

/-- `Z₂ = (2 / q_{λ∪(2)}) (ξ² δ_{pλ} P / T - (q_{λ∪(1,1)} / 2) s_E²)`. -/
def probeZ2 (P : Lambda) (p : ℕ) (dl : powerExponent) : ReadoutField :=
  2 / algebraMap ℚ ReadoutField (probeQ P p (Finsupp.single (2 : ℕ+) 1 + dl)) *
    (probeLead P p 2 dl -
      algebraMap ℚ ReadoutField (probeQ P p (oneExponent 2 + dl)) / 2 * probeInner P p ^ 2)

/-- `J = (s_E² + Z₂) / 2`. -/
def probeJ2 (P : Lambda) (p : ℕ) (dl : powerExponent) : ReadoutField :=
  (probeInner P p ^ 2 + probeZ2 P p dl) / 2

/-- `Z₃ = (3 / q_{λ∪(3)}) (ξ³ δ_{pλ} P / T - (q_{λ∪(1,1,1)} / 6) s_E³)`. -/
def probeZ3 (P : Lambda) (p : ℕ) (dl : powerExponent) : ReadoutField :=
  3 / algebraMap ℚ ReadoutField (probeQ P p (Finsupp.single (3 : ℕ+) 1 + dl)) *
    (probeLead P p 3 dl -
      algebraMap ℚ ReadoutField (probeQ P p (oneExponent 3 + dl)) / 6 * probeInner P p ^ 3)

/-- `J = (s_E³ - Z₃) / 3`. -/
def probeJ3 (P : Lambda) (p : ℕ) (dl : powerExponent) : ReadoutField :=
  (probeInner P p ^ 3 - probeZ3 P p dl) / 3

theorem probe_inner_eq {χ : Chart} (hχ : χ.IsProperOrdinary) :
    probeInner (cellSchur χ.parent) χ.period.toNat =
      algebraMap Lambda ReadoutField (cellSchur χ.ω.E) := by
  unfold probeInner
  rw [factor_recovery_inner hχ]

theorem probe_xi_eq {χ : Chart} (hχ : χ.IsProperOrdinary) :
    probeXi (cellSchur χ.parent) χ.period.toNat =
      algebraMap Lambda ReadoutField (xi χ.ω) := by
  unfold probeXi
  rw [factor_recovery_inner hχ, ← ordinary_cross_ratio hχ]
  unfold actualRatio
  rw [map_mul]
  exact mul_div_cancel_left₀ _ (probe_algebraMap_ne_zero (penultimateDerivative_ne_zero hχ))

theorem probe_q_eq {χ : Chart} (hχ : χ.IsProperOrdinary) {d : powerExponent}
    (hd : Finsupp.weight degWeight d = χ.D.card) :
    probeQ (cellSchur χ.parent) χ.period.toNat d = qScalar χ d := by
  unfold probeQ
  have hd' : d ∈ partitionExponents (terminalOrder (cellSchur χ.parent) χ.period.toNat) := by
    rw [factor_recovery_order hχ]
    exact (mem_partitionExponents _ _).mpr hd
  exact scalarReading_eq (terminalDerivative_ne_zero hχ) (character_derivative_eq_scalar hχ hd')

/-! ### The decoded probes are the actual composition values -/

/-- **Mode two, `Z₂ = Φ(p₂)`** in the fraction field, from the parent and the period alone. -/
theorem probe_Z2_eq {χ : Chart} (hχ : χ.IsProperOrdinary) (hl : χ.ω.IsLegal)
    {dl : powerExponent} (hw : Finsupp.weight degWeight dl + 2 = χ.D.card)
    (hq : qScalar χ (Finsupp.single (2 : ℕ+) 1 + dl) ≠ 0) :
    probeZ2 (cellSchur χ.parent) χ.period.toNat dl =
      algebraMap Lambda ReadoutField (readoutMap χ.ω (pPoly 2)) := by
  have : CharZero ReadoutField :=
    charZero_of_injective_algebraMap (algebraMap ℚ ReadoutField).injective
  have hcl := probe_mode_two_cleared hχ hl hw
  have hc := congrArg (algebraMap Lambda ReadoutField) hcl
  simp only [map_mul, map_sub, map_pow, map_ofNat, probe_algebraMap_C] at hc
  have hT := probe_algebraMap_ne_zero (terminalDerivative_ne_zero hχ)
  have hr : algebraMap ℚ ReadoutField (qScalar χ (Finsupp.single (2 : ℕ+) 1 + dl)) ≠ 0 :=
    (map_ne_zero _).mpr hq
  have hw2 : Finsupp.weight degWeight (Finsupp.single (2 : ℕ+) 1 + dl) = χ.D.card := by
    rw [probe_weight_single_add, probe_pnat_val_two]; omega
  have hw11 : Finsupp.weight degWeight (oneExponent 2 + dl) = χ.D.card := by
    rw [probe_weight_oneExponent_add]; omega
  unfold probeZ2 probeLead
  rw [probe_xi_eq hχ, probe_inner_eq hχ, probe_q_eq hχ hw2, probe_q_eq hχ hw11]
  exact (probe_field_two hr hT hc).symm

/-- **Mode two, `J = Φ(h₂)`** in the fraction field. -/
theorem probe_J2_eq {χ : Chart} (hχ : χ.IsProperOrdinary) (hl : χ.ω.IsLegal)
    {dl : powerExponent} (hw : Finsupp.weight degWeight dl + 2 = χ.D.card)
    (hq : qScalar χ (Finsupp.single (2 : ℕ+) 1 + dl) ≠ 0) :
    probeJ2 (cellSchur χ.parent) χ.period.toNat dl =
      algebraMap Lambda ReadoutField (readoutMap χ.ω (hPos 2)) := by
  have : CharZero ReadoutField :=
    charZero_of_injective_algebraMap (algebraMap ℚ ReadoutField).injective
  have hZ := probe_Z2_eq hχ hl hw hq
  have h2 := congrArg (fun x => algebraMap Lambda ReadoutField (readoutMap χ.ω x))
    probe_two_hPos_two
  simp only [map_mul, map_add, map_pow, map_ofNat, probe_readoutMap_pPoly_one] at h2
  unfold probeJ2
  rw [probe_inner_eq hχ, hZ, ← h2]
  exact mul_div_cancel_left₀ _ two_ne_zero

/-- **Mode three, `Z₃ = Φ(p₃)`** in the fraction field, when the `(2,1)` character vanishes. -/
theorem probe_Z3_eq {χ : Chart} (hχ : χ.IsProperOrdinary) (hl : χ.ω.IsLegal)
    {dl : powerExponent} (hw : Finsupp.weight degWeight dl + 3 = χ.D.card)
    (hq : qScalar χ (Finsupp.single (3 : ℕ+) 1 + dl) ≠ 0)
    (h21 : qScalar χ (Finsupp.single (1 : ℕ+) 1 + Finsupp.single (2 : ℕ+) 1 + dl) = 0) :
    probeZ3 (cellSchur χ.parent) χ.period.toNat dl =
      algebraMap Lambda ReadoutField (readoutMap χ.ω (pPoly 3)) := by
  have : CharZero ReadoutField :=
    charZero_of_injective_algebraMap (algebraMap ℚ ReadoutField).injective
  have hcl := probe_mode_three_cleared hχ hl hw h21
  have hc := congrArg (algebraMap Lambda ReadoutField) hcl
  simp only [map_mul, map_sub, map_pow, map_ofNat, probe_algebraMap_C] at hc
  have hT := probe_algebraMap_ne_zero (terminalDerivative_ne_zero hχ)
  have hr : algebraMap ℚ ReadoutField (qScalar χ (Finsupp.single (3 : ℕ+) 1 + dl)) ≠ 0 :=
    (map_ne_zero _).mpr hq
  have hw3 : Finsupp.weight degWeight (Finsupp.single (3 : ℕ+) 1 + dl) = χ.D.card := by
    rw [probe_weight_single_add, probe_pnat_val_three]; omega
  have hw111 : Finsupp.weight degWeight (oneExponent 3 + dl) = χ.D.card := by
    rw [probe_weight_oneExponent_add]; omega
  unfold probeZ3 probeLead
  rw [probe_xi_eq hχ, probe_inner_eq hχ, probe_q_eq hχ hw3, probe_q_eq hχ hw111]
  exact (probe_field_three hr hT hc).symm

/-- **Mode three, `J = Φ(s_K)`** in the fraction field, with `s_K = h₁ h₂ - h₃`. -/
theorem probe_J3_eq {χ : Chart} (hχ : χ.IsProperOrdinary) (hl : χ.ω.IsLegal)
    {dl : powerExponent} (hw : Finsupp.weight degWeight dl + 3 = χ.D.card)
    (hq : qScalar χ (Finsupp.single (3 : ℕ+) 1 + dl) ≠ 0)
    (h21 : qScalar χ (Finsupp.single (1 : ℕ+) 1 + Finsupp.single (2 : ℕ+) 1 + dl) = 0) :
    probeJ3 (cellSchur χ.parent) χ.period.toNat dl =
      algebraMap Lambda ReadoutField (readoutMap χ.ω (hPos 1 * hPos 2 - hPos 3)) := by
  have : CharZero ReadoutField :=
    charZero_of_injective_algebraMap (algebraMap ℚ ReadoutField).injective
  have hZ := probe_Z3_eq hχ hl hw hq h21
  have h3 : ∀ x : Lambda, 3 * x = pPoly 1 ^ 3 - pPoly 3 →
      3 * algebraMap Lambda ReadoutField (readoutMap χ.ω x) =
        algebraMap Lambda ReadoutField (cellSchur χ.ω.E) ^ 3 -
          algebraMap Lambda ReadoutField (readoutMap χ.ω (pPoly 3)) := by
    intro x hx
    have h := congrArg (fun y => algebraMap Lambda ReadoutField (readoutMap χ.ω y)) hx
    simp only [map_mul, map_sub, map_pow, map_ofNat, probe_readoutMap_pPoly_one] at h
    exact h
  have h3' := h3 _ probe_three_hook
  unfold probeJ3
  rw [probe_inner_eq hχ, hZ, ← h3']
  exact mul_div_cancel_left₀ _ three_ne_zero

/-! ### Geometric readings of the mode-two probe -/

/-- Case (a): `J = A s_{Row₂ ∘ E}`. -/
theorem probe_J2_geometric_a {χ : Chart} (hχ : χ.IsProperOrdinary) (hl : χ.ω.IsLegal)
    (hc : χ.ω.case = .a) {dl : powerExponent}
    (hw : Finsupp.weight degWeight dl + 2 = χ.D.card)
    (hq : qScalar χ (Finsupp.single (2 : ℕ+) 1 + dl) ≠ 0) :
    probeJ2 (cellSchur χ.parent) χ.period.toNat dl =
      algebraMap Lambda ReadoutField
        (normalizerRow χ.ω * cellSchur (χ.ω.compose (rowCells 0 ((2 : ℕ) : ℤ)))) := by
  rw [probe_J2_eq hχ hl hw hq, probe_readoutMap_hPos_two_a hc]

/-- Case (b): `J = 𝓝_η(Col₂) s_{Col₂ ∘ E}`, with `Col₂ = Row₂ᵗ`. -/
theorem probe_J2_geometric_b {χ : Chart} (hχ : χ.IsProperOrdinary) (hl : χ.ω.IsLegal)
    (hb : χ.ω.case = .b) {dl : powerExponent}
    (hw : Finsupp.weight degWeight dl + 2 = χ.D.card)
    (hq : qScalar χ (Finsupp.single (2 : ℕ+) 1 + dl) ≠ 0) :
    probeJ2 (cellSchur χ.parent) χ.period.toNat dl =
      algebraMap Lambda ReadoutField
        (fullNormalizer χ.ω (antitranspose (rowCells 0 ((2 : ℕ) : ℤ))) *
          cellSchur (χ.ω.compose (antitranspose (rowCells 0 ((2 : ℕ) : ℤ))))) := by
  rw [probe_J2_eq hχ hl hw hq, probe_readoutMap_hPos_two_b hl hb]

/-! ### Probe sharing -/

/-- Different admissible `λ` give the same `J` within one chart. -/
theorem probe_J2_indep {χ : Chart} (hχ : χ.IsProperOrdinary) (hl : χ.ω.IsLegal)
    {dl dl' : powerExponent} (hw : Finsupp.weight degWeight dl + 2 = χ.D.card)
    (hw' : Finsupp.weight degWeight dl' + 2 = χ.D.card)
    (hq : qScalar χ (Finsupp.single (2 : ℕ+) 1 + dl) ≠ 0)
    (hq' : qScalar χ (Finsupp.single (2 : ℕ+) 1 + dl') ≠ 0) :
    probeJ2 (cellSchur χ.parent) χ.period.toNat dl =
      probeJ2 (cellSchur χ.parent) χ.period.toNat dl' := by
  rw [probe_J2_eq hχ hl hw hq, probe_J2_eq hχ hl hw' hq']

/-- The recovered characters and the area depend only on the parent polynomial and the period. -/
theorem probe_q_share {χ χ' : Chart} (hχ : χ.IsProperOrdinary) (hχ' : χ'.IsProperOrdinary)
    (hP : cellSchur χ.parent = cellSchur χ'.parent) (hp : χ.period.toNat = χ'.period.toNat)
    {d : powerExponent} (hd : Finsupp.weight degWeight d = χ.D.card) :
    Finsupp.weight degWeight d = χ'.D.card ∧ qScalar χ d = qScalar χ' d := by
  have hcard : χ.D.card = χ'.D.card := by
    rw [← factor_recovery_order hχ, ← factor_recovery_order hχ', hP, hp]
  have hd' : Finsupp.weight degWeight d = χ'.D.card := by rw [← hcard]; exact hd
  refine ⟨hd', ?_⟩
  rw [← probe_q_eq hχ hd, ← probe_q_eq hχ' hd', hP, hp]

/-- Two proper ordinary legal charts with the same parent and period have the same `Φ(h₂)`.
In case (a) this gives equality of the normalized row-two Schur functions. -/
theorem probe_J2_share {χ χ' : Chart} (hχ : χ.IsProperOrdinary) (hχ' : χ'.IsProperOrdinary)
    (hl : χ.ω.IsLegal) (hl' : χ'.ω.IsLegal)
    (hP : cellSchur χ.parent = cellSchur χ'.parent) (hp : χ.period.toNat = χ'.period.toNat)
    {dl : powerExponent} (hw : Finsupp.weight degWeight dl + 2 = χ.D.card)
    (hq : qScalar χ (Finsupp.single (2 : ℕ+) 1 + dl) ≠ 0) :
    readoutMap χ.ω (hPos 2) = readoutMap χ'.ω (hPos 2) := by
  have hw2 : Finsupp.weight degWeight (Finsupp.single (2 : ℕ+) 1 + dl) = χ.D.card := by
    rw [probe_weight_single_add, probe_pnat_val_two]; omega
  obtain ⟨hw2', hqq⟩ := probe_q_share hχ hχ' hP hp hw2
  have hw' : Finsupp.weight degWeight dl + 2 = χ'.D.card := by
    rw [probe_weight_single_add, probe_pnat_val_two] at hw2'; omega
  have hq' : qScalar χ' (Finsupp.single (2 : ℕ+) 1 + dl) ≠ 0 := by
    rw [← hqq]; exact hq
  have h1 := probe_J2_eq hχ hl hw hq
  have h2 := probe_J2_eq hχ' hl' hw' hq'
  have e : probeJ2 (cellSchur χ.parent) χ.period.toNat dl =
      probeJ2 (cellSchur χ'.parent) χ'.period.toNat dl := by rw [hP, hp]
  exact IsFractionRing.injective Lambda ReadoutField (h1.symm.trans (e.trans h2))

/-- **Mode three, probe sharing.**  Two proper ordinary legal charts with the same parent
polynomial and the same period have the same `Φ(s_K)`. -/
theorem probe_J3_share {χ χ' : Chart} (hχ : χ.IsProperOrdinary) (hχ' : χ'.IsProperOrdinary)
    (hl : χ.ω.IsLegal) (hl' : χ'.ω.IsLegal)
    (hP : cellSchur χ.parent = cellSchur χ'.parent) (hp : χ.period.toNat = χ'.period.toNat)
    {dl : powerExponent} (hw : Finsupp.weight degWeight dl + 3 = χ.D.card)
    (hq : qScalar χ (Finsupp.single (3 : ℕ+) 1 + dl) ≠ 0)
    (h21 : qScalar χ (Finsupp.single (1 : ℕ+) 1 + Finsupp.single (2 : ℕ+) 1 + dl) = 0) :
    readoutMap χ.ω (hPos 1 * hPos 2 - hPos 3) = readoutMap χ'.ω (hPos 1 * hPos 2 - hPos 3) := by
  have hw3 : Finsupp.weight degWeight (Finsupp.single (3 : ℕ+) 1 + dl) = χ.D.card := by
    rw [probe_weight_single_add, probe_pnat_val_three]; omega
  obtain ⟨hw3', hqq⟩ := probe_q_share hχ hχ' hP hp hw3
  have hw' : Finsupp.weight degWeight dl + 3 = χ'.D.card := by
    rw [probe_weight_single_add, probe_pnat_val_three] at hw3'; omega
  have hq' : qScalar χ' (Finsupp.single (3 : ℕ+) 1 + dl) ≠ 0 := by
    rw [← hqq]; exact hq
  have hw21 : Finsupp.weight degWeight
      (Finsupp.single (1 : ℕ+) 1 + Finsupp.single (2 : ℕ+) 1 + dl) = χ.D.card := by
    rw [add_assoc, probe_weight_single_add, probe_weight_single_add, probe_pnat_val_one,
      probe_pnat_val_two]
    omega
  obtain ⟨-, hq21⟩ := probe_q_share hχ hχ' hP hp hw21
  have h21' : qScalar χ'
      (Finsupp.single (1 : ℕ+) 1 + Finsupp.single (2 : ℕ+) 1 + dl) = 0 := by
    rw [← hq21]; exact h21
  have h1 := probe_J3_eq hχ hl hw hq h21
  have h2 := probe_J3_eq hχ' hl' hw' hq' h21'
  have e : probeJ3 (cellSchur χ.parent) χ.period.toNat dl =
      probeJ3 (cellSchur χ'.parent) χ'.period.toNat dl := by rw [hP, hp]
  exact IsFractionRing.injective Lambda ReadoutField (h1.symm.trans (e.trans h2))

/-- Case (a) of probe sharing, in geometric terms. -/
theorem probe_row_share_a {χ χ' : Chart} (hχ : χ.IsProperOrdinary) (hχ' : χ'.IsProperOrdinary)
    (hl : χ.ω.IsLegal) (hl' : χ'.ω.IsLegal)
    (hc : χ.ω.case = .a) (hc' : χ'.ω.case = .a)
    (hP : cellSchur χ.parent = cellSchur χ'.parent) (hp : χ.period.toNat = χ'.period.toNat)
    {dl : powerExponent} (hw : Finsupp.weight degWeight dl + 2 = χ.D.card)
    (hq : qScalar χ (Finsupp.single (2 : ℕ+) 1 + dl) ≠ 0) :
    normalizerRow χ.ω * cellSchur (χ.ω.compose (rowCells 0 ((2 : ℕ) : ℤ))) =
      normalizerRow χ'.ω * cellSchur (χ'.ω.compose (rowCells 0 ((2 : ℕ) : ℤ))) := by
  have h := probe_J2_share hχ hχ' hl hl' hP hp hw hq
  rwa [probe_readoutMap_hPos_two_a hc, probe_readoutMap_hPos_two_a hc'] at h

end SkewMarkedFactor
