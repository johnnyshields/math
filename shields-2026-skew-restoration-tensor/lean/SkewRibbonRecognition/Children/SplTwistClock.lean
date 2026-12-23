-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Children/SplTwistClock.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Children/SplTwistClock.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Children/SplTwistClock.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Comparison.LandingMixed5Whole
import SkewRibbonRecognition.Cofaces.MixedHAFromRaw
import SkewRibbonRecognition.Cofaces.MixedCutoff
import SkewRibbonRecognition.Cofaces.ResponseCoface2Reduced

/-!
# The twist map on the clock

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:matrix-powers`: the returned-clock
substitution `R_0 ↦ R(u)` sends the clock coordinate `G'_s = -R_0` of the fine field to
`-R(u)`, and, being a ring homomorphism, sends a monomial `c ϑ^m` with rational `c` to
`c (-R(u))^m` (`twist_clock`, `twist_clock_monomial`).  Here `-R(u)` is
`C(coordElt (fineEmb clockG)) - returnedTail`.

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open PowerSeries

variable {L : LandingData}

attribute [local instance] Classical.propDecidable

/-- **The twist of the clock coordinate.** -/
theorem twist_clock (s : ℕ) :
    mixedTwistMap L s (coordElt (clockG L s)) =
      PowerSeries.C (coordElt (fineEmb L (clockG L s))) - returnedTail L := by
  rw [mixedTwistMap_coordElt]
  unfold mixedCoord
  simp

/-- **The twist of a monomial in the clock**: the amplitude goes to its own image and the clock to
`-R(u)`, for every natural exponent. -/
theorem twist_clock_monomial (s : ℕ) (c : CoordField (FineCoords L)) (m : ℕ) :
    mixedTwistMap L s (c * coordElt (clockG L s) ^ m) =
      mixedTwistMap L s c *
        (PowerSeries.C (coordElt (fineEmb L (clockG L s))) - returnedTail L) ^ m := by
  rw [map_mul, map_pow, twist_clock]

/-- **The first-matrix entries under the clock substitution.**  If the two fine entries are
`a ϑ^m` and `-(a ϑ^m)` with an amplitude `a` that the twist sends to the constant `c`, their
coefficients are `c ρ_n` and `-(c ρ_n)` with `ρ_n = [u^n] (-R(u))^m` (`Q1Entries`).  This is
`HbarIdent` for a natural exponent, given the monomial form of the entries. -/
theorem q1Entries_of_monomial (s : ℕ) (x₀ x₁ a : CoordField (FineCoords L)) (m : ℕ)
    (c : CoordField (LandingCoords L))
    (hx₀ : x₀ = a * coordElt (clockG L s) ^ m) (hx₁ : x₁ = -(a * coordElt (clockG L s) ^ m))
    (ha : mixedTwistMap L s a = PowerSeries.C c) :
    Q1Entries (fun n => PowerSeries.coeff n (mixedTwistMap L s x₀))
      (fun n => PowerSeries.coeff n (mixedTwistMap L s x₁)) c
      (fun n => PowerSeries.coeff n
        ((PowerSeries.C (coordElt (fineEmb L (clockG L s))) - returnedTail L) ^ m)) := by
  subst hx₀ hx₁
  refine ⟨fun n => ?_, fun n => ?_⟩
  · simp only [twist_clock_monomial, ha, PowerSeries.coeff_C_mul]
  · simp only [map_neg, twist_clock_monomial, ha, PowerSeries.coeff_C_mul]

/-- **The index shift of the wave response.**  `F_n = [u^{n+τ'}] Θ_{β'}`, and `0` below. -/
theorem mixedResp_eq_coeff (s t r : ℕ) {k' : ℕ} (B₀ C₀ : Fin k' → ℕ) (σ : Fin k') (β' τ' : ℕ)
    {n : ℤ} (hn : 0 ≤ n + τ') :
    mixedResp L s t r B₀ C₀ σ β' τ' n =
      PowerSeries.coeff (n + τ').toNat (mixedTheta (alphabet (wholeH L s t)) r
        (fun b => (B₀ b : ℤ)) (fun c => (C₀ c : ℤ)) σ (β' : ℤ)) := by
  unfold mixedResp
  rw [if_pos hn]

open MvPolynomial in
theorem aeval_const_coord (s : ℕ) (p : MvPolynomial (FineCoords L) ℚ) :
    aeval (fun c : FineCoords L => (PowerSeries.C (coordElt (fineEmb L c)) :
      PowerSeries (CoordField (LandingCoords L)))) p =
      PowerSeries.C (coordPolyMap (fineEmb L) p) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    rw [MvPolynomial.aeval_C, coordPolyMap, AlgHom.comp_apply, rename_C]
    ext n
    simp [PowerSeries.coeff_C, PowerSeries.algebraMap_apply]
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
  | mul_X p j hp =>
    rw [map_mul, map_mul, map_mul, MvPolynomial.aeval_X, hp]
    simp [coordPolyMap, coordElt]

open MvPolynomial in
theorem aeval_mixedCoord_of_not_mem_vars (s : ℕ) {p : MvPolynomial (FineCoords L) ℚ}
    (hp : clockG L s ∉ p.vars) :
    aeval (mixedCoord L s) p = PowerSeries.C (coordPolyMap (fineEmb L) p) := by
  classical
  rw [← aeval_const_coord (L := L) s p]
  simp only [MvPolynomial.aeval_def]
  refine MvPolynomial.eval₂_congr _ _ _ ?_
  intro i c hi hc
  have hiv : i ∈ p.vars := by
    rw [MvPolynomial.mem_vars_iff_mem_support]
    exact ⟨c, MvPolynomial.mem_support_iff.mpr hc, hi⟩
  have : i ≠ clockG L s := fun h => hp (h ▸ hiv)
  simp [mixedCoord, this]

/-- **Elements killed by the clock derivative are twist-constant.** -/
theorem twist_const_of_partial_clock (s : ℕ) {c : CoordField (FineCoords L)}
    (hc : partialField (clockG L s) c = 0) :
    ∃ c' : CoordField (LandingCoords L), mixedTwistMap L s c = PowerSeries.C c' := by
  classical
  obtain ⟨p, q, hq, hcpq, hv⟩ := exists_reduced_of_partialField_eq_zero ({clockG L s} : Set (FineCoords L))
    (fun k hk => by rw [Set.mem_singleton_iff] at hk; subst hk; exact hc)
  have hp := (hv (clockG L s) rfl).1
  have hqv := (hv (clockG L s) rfl).2
  have hP : mixedTwistMap L s (algebraMap _ _ p) =
      PowerSeries.C (coordPolyMap (fineEmb L) p) := by
    rw [mixedTwistMap, wholeSubst_algebraMap]; exact aeval_mixedCoord_of_not_mem_vars s hp
  have hQ : mixedTwistMap L s (algebraMap _ _ q) =
      PowerSeries.C (coordPolyMap (fineEmb L) q) := by
    rw [mixedTwistMap, wholeSubst_algebraMap]; exact aeval_mixedCoord_of_not_mem_vars s hqv
  have hq0 : coordPolyMap (fineEmb L) q ≠ 0 := fun h =>
    hq (coordPolyMap_injective (fineEmb L) (fineEmb_injective L) (by rw [h, map_zero]))
  have hq1 : (algebraMap (MvPolynomial (FineCoords L) ℚ) (CoordField (FineCoords L)) q) ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hq
  have hmul : c * algebraMap _ _ q = algebraMap _ _ p := by
    rw [hcpq]; exact div_mul_cancel₀ _ hq1
  have := congrArg (mixedTwistMap L s) hmul
  rw [map_mul, hP, hQ] at this
  refine ⟨coordPolyMap (fineEmb L) p / coordPolyMap (fineEmb L) q, ?_⟩
  ext n
  have hn := congrArg (PowerSeries.coeff n) this
  rw [PowerSeries.coeff_mul_C, PowerSeries.coeff_C] at hn
  rw [PowerSeries.coeff_C]
  split_ifs at hn ⊢ with h0
  · field_simp
    exact hn
  · have := hn
    simpa [hq0] using this

/-- **`Q1Entries` from the Euler monomial form with a clock-constant amplitude.**  The entries
`x₀ = a ϑ^m`, `x₁ = -(a ϑ^m)` (natural `m`) with `∂_ϑ a = 0`, as `monomial_of_clock_euler_int`
delivers, have the coefficient form `c ρ_n`, `-c ρ_n`. -/
theorem q1Entries_of_euler (s : ℕ) (x₀ x₁ a : CoordField (FineCoords L)) (m : ℕ)
    (hx₀ : x₀ = a * coordElt (clockG L s) ^ m) (hx₁ : x₁ = -(a * coordElt (clockG L s) ^ m))
    (ha : partialField (clockG L s) a = 0) :
    ∃ c : CoordField (LandingCoords L),
      Q1Entries (fun n => PowerSeries.coeff n (mixedTwistMap L s x₀))
        (fun n => PowerSeries.coeff n (mixedTwistMap L s x₁)) c
        (fun n => PowerSeries.coeff n
          ((PowerSeries.C (coordElt (fineEmb L (clockG L s))) - returnedTail L) ^ m)) := by
  obtain ⟨c, hc⟩ := twist_const_of_partial_clock s ha
  exact ⟨c, q1Entries_of_monomial s x₀ x₁ a m c hx₀ hx₁ hc⟩

/-- **Every non-clock coordinate is twist-constant.** -/
theorem twist_nonclock_const (s : ℕ) {x : FineCoords L} (hx : x ≠ clockG L s) :
    mixedTwistMap L s (coordElt x) = PowerSeries.C (coordElt (fineEmb L x)) := by
  rw [mixedTwistMap_coordElt]
  unfold mixedCoord
  simp [hx]

/-- **`hA` from the monomial form of the entries.**  The three inputs are the monomial forms
`hx₀`, `hx₁` of the two first-matrix entries (`x₀ = a ϑ^m`, `x₁ = -(a ϑ^m)`), the clock-constancy
`ha` of the amplitude, and the nonvanishing of its image; the remaining premises are the two
instances of the `q = 1` identity and `ΔA(M, 0) = 0`. -/
theorem hA_of_monomial_entries (s : ℕ) (M : ℕ) (A : ℕ → ℕ → CoordField (LandingCoords L))
    (x₀ x₁ a : CoordField (FineCoords L)) (m : ℕ)
    (hx₀ : x₀ = a * coordElt (clockG L s) ^ m) (hx₁ : x₁ = -(a * coordElt (clockG L s) ^ m))
    (ha : partialField (clockG L s) a = 0)
    (hc : ∀ c : CoordField (LandingCoords L), mixedTwistMap L s a = PowerSeries.C c → c ≠ 0)
    (hLM : A M 0 = 0) (d : ℕ) (hd1 : 1 ≤ d) (hdM : d ≤ M - 1)
    (h1 : ∀ c : CoordField (LandingCoords L), mixedTwistMap L s a = PowerSeries.C c →
      Q1Raw M A (fun n => PowerSeries.coeff n (mixedTwistMap L s x₀))
        (fun n => PowerSeries.coeff n (mixedTwistMap L s x₁)) (M - d) 1)
    (h2 : ∀ c : CoordField (LandingCoords L), mixedTwistMap L s a = PowerSeries.C c →
      Q1Raw M A (fun n => PowerSeries.coeff n (mixedTwistMap L s x₀))
        (fun n => PowerSeries.coeff n (mixedTwistMap L s x₁)) 0 (M - d + 1)) :
    ∃ rho : ℕ → CoordField (LandingCoords L),
      rho 0 * (A d 0 + A M (M - d)) + ∑ D ∈ Finset.Ioo d M, rho (D - d) * A D 0 = 0 := by
  obtain ⟨c, hcc⟩ := twist_const_of_partial_clock s ha
  refine ⟨fun n => PowerSeries.coeff n
    ((PowerSeries.C (coordElt (fineEmb L (clockG L s))) - returnedTail L) ^ m), ?_⟩
  exact hA_of_raw M A _ _ c (hc c hcc) _ (q1Entries_of_monomial s x₀ x₁ a m c hx₀ hx₁ hcc)
    hLM d hd1 hdM (h1 c hcc) (h2 c hcc)

/-- **`HbarIdent` for a natural exponent from the clock-monomial form of the entry.**  If the
entry is `c ϑ^m` with `∂_ϑ c = 0` (`mixed_b1_monomial`, with the weight relation giving `m`) and
the transposed entry is its negative (skewness of the first matrix), `Q1Entries` holds. -/
theorem hbarIdent_nat (s : ℕ) (x₀ x₁ : CoordField (FineCoords L)) (m : ℕ)
    (hx : ∃ a : CoordField (FineCoords L), partialField (clockG L s) a = 0 ∧
      x₀ = a * coordElt (clockG L s) ^ m)
    (hskew : x₁ = -x₀) :
    ∃ c : CoordField (LandingCoords L),
      Q1Entries (fun n => PowerSeries.coeff n (mixedTwistMap L s x₀))
        (fun n => PowerSeries.coeff n (mixedTwistMap L s x₁)) c
        (fun n => PowerSeries.coeff n
          ((PowerSeries.C (coordElt (fineEmb L (clockG L s))) - returnedTail L) ^ m)) := by
  obtain ⟨a, ha, hx₀⟩ := hx
  exact q1Entries_of_euler s x₀ x₁ a m hx₀ (by rw [hskew, hx₀]) ha

/-- **The twisted amplitude is nonzero when the amplitude is.**  The twist is a ring
homomorphism out of a field, hence injective. -/
theorem twist_const_ne_zero (s : ℕ) {a : CoordField (FineCoords L)} (ha : a ≠ 0)
    {c : CoordField (LandingCoords L)} (hc : mixedTwistMap L s a = PowerSeries.C c) : c ≠ 0 := by
  intro h0
  rw [h0, map_zero] at hc
  exact ha ((mixedTwistMap L s).injective (by rw [hc, map_zero]))

theorem coordElt_ne_zero_gen {ι : Type*} (i : ι) : (coordElt i : CoordField ι) ≠ 0 :=
  (map_ne_zero_iff _ (IsFractionRing.injective (MvPolynomial ι ℚ) (CoordField ι))).mpr
    (MvPolynomial.X_ne_zero i)

/-- **`ρ_0 ≠ 0`.**  The constant term of `(-R(u))^m` is the `m`-th power of the nonzero clock
coordinate. -/
theorem rho0_ne_zero (s : ℕ) (m : ℕ) :
    PowerSeries.coeff 0
      ((PowerSeries.C (coordElt (fineEmb L (clockG L s))) - returnedTail L) ^ m) ≠ 0 := by
  rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_pow, map_sub,
    constantCoeff_returnedTail, PowerSeries.constantCoeff_C, sub_zero]
  exact pow_ne_zero _ (coordElt_ne_zero_gen (ι := LandingCoords L) _)

/-- The coefficients `ρ_n = [u^n] (-R(u))^m` of the clock power. -/
noncomputable def clockPow (L : LandingData) (s m : ℕ) : ℕ → CoordField (LandingCoords L) :=
  fun n => PowerSeries.coeff n
    ((PowerSeries.C (coordElt (fineEmb L (clockG L s))) - returnedTail L) ^ m)

theorem clockPow_zero_ne (s m : ℕ) : clockPow L s m 0 ≠ 0 := rho0_ne_zero s m

/-- **`hA` with the named sequence `ρ = clockPow`.** -/
theorem hA_of_monomial_entries' (s : ℕ) (M : ℕ) (A : ℕ → ℕ → CoordField (LandingCoords L))
    (x₀ x₁ a : CoordField (FineCoords L)) (m : ℕ)
    (hx₀ : x₀ = a * coordElt (clockG L s) ^ m) (hx₁ : x₁ = -(a * coordElt (clockG L s) ^ m))
    (ha : partialField (clockG L s) a = 0) (ha0 : a ≠ 0)
    (hLM : A M 0 = 0) (d : ℕ) (hd1 : 1 ≤ d) (hdM : d ≤ M - 1)
    (h1 : ∀ c : CoordField (LandingCoords L), mixedTwistMap L s a = PowerSeries.C c →
      Q1Raw M A (fun n => PowerSeries.coeff n (mixedTwistMap L s x₀))
        (fun n => PowerSeries.coeff n (mixedTwistMap L s x₁)) (M - d) 1)
    (h2 : ∀ c : CoordField (LandingCoords L), mixedTwistMap L s a = PowerSeries.C c →
      Q1Raw M A (fun n => PowerSeries.coeff n (mixedTwistMap L s x₀))
        (fun n => PowerSeries.coeff n (mixedTwistMap L s x₁)) 0 (M - d + 1)) :
    clockPow L s m 0 * (A d 0 + A M (M - d)) +
      ∑ D ∈ Finset.Ioo d M, clockPow L s m (D - d) * A D 0 = 0 := by
  obtain ⟨c, hcc⟩ := twist_const_of_partial_clock s ha
  exact hA_of_raw M A _ _ c (twist_const_ne_zero s ha0 hcc) _
    (q1Entries_of_monomial s x₀ x₁ a m c hx₀ hx₁ hcc) hLM d hd1 hdM (h1 c hcc) (h2 c hcc)

end SkewRibbonRecognition.Comparison
