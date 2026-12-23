/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.MultipleCoarseChain

/-!
# The coarse-only product of a numerator

Manuscript, `rs:packed-intervals`, "Coarse-only product and an operator on actual inputs".  Let
`Z` be an actual numerator of top `K = m p + w`, `S = t p + w` the span of the selected prime and
`b = K - S`.  For `q < b` the raw `h_{K-q}` lies strictly above `S`, and differentiating gives,
in the residue,
`[z^q] R̄_Z L̄_Z = ∑_j c_j (∂_{y_j} χ̄_Z) [z^{q-(m-j)p}] R̄_j L̄_j`,
over the pivots `j p + w` with `t < j ≤ m`.  Here `(R̄_j, L̄_j)` are the two coframes of the
`j`-row probe.  If each product `R̄_j L̄_j` equals `γ G_j` through degree `j p - 1`, where
`γ = γ_- γ_+` is the common prefix and `G_j` is a coarse-only grid series (flat coefficients, only
multiples of `p`), then `R̄_Z L̄_Z / γ` is a coarse-only grid series modulo `z^b`.

The inputs left as hypotheses are the spectator-flatness of `χ̄_Z` and of its coarse partials, and
the probe quotients `G_j`.
-/

open scoped BigOperators Matrix

namespace SkewRestorationBash

open SkewCornerDescent.Matrix SkewCornerDescent.Matrix.SelectedCoordinate
open MvPolynomial CornerGluing

variable {Y : Diagram} {hY : IsConnectedSkew Y} (c : SelectedCoordinate Y hY)

section Closure

variable {ω : MarkedInner} {hω : ω.IsLegal} {M₀ : ℕ}

theorem SpectatorFlat.zero : SpectatorFlat c ω hω M₀ 0 := by
  intro I _ index hindex weight _
  exact map_zero _

theorem SpectatorFlat.add {a b : OtherField c.top} (ha : SpectatorFlat c ω hω M₀ a)
    (hb : SpectatorFlat c ω hω M₀ b) : SpectatorFlat c ω hω M₀ (a + b) := by
  intro I _ index hindex weight hfix
  rw [map_add, ha index hindex weight hfix, hb index hindex weight hfix, add_zero]

theorem SpectatorFlat.mul {a b : OtherField c.top} (ha : SpectatorFlat c ω hω M₀ a)
    (hb : SpectatorFlat c ω hω M₀ b) : SpectatorFlat c ω hω M₀ (a * b) := by
  intro I _ index hindex weight hfix
  rw [Derivation.leibniz, ha index hindex weight hfix, hb index hindex weight hfix]
  simp

theorem SpectatorFlat.sum {ι : Type*} (s : Finset ι) {f : ι → OtherField c.top}
    (hf : ∀ i ∈ s, SpectatorFlat c ω hω M₀ (f i)) : SpectatorFlat c ω hω M₀ (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact SpectatorFlat.zero c
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact SpectatorFlat.add c (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-- Leading coefficients of row probes are spectator-flat: they are products of low factors. -/
theorem SpectatorFlat.rowProbeLead (hp : ω.period ≤ (c.top : ℤ)) (m M : ℕ+)
    (hM : (M : ℤ) = (m : ℤ) * ω.period + ω.width) :
    SpectatorFlat c ω hω M₀ (rowProbeLead c ω hω m M) := by
  intro I _ index hindex weight _
  rw [protectedResidueSpectator_apply]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [rowProbeLead_derivative_zero c hω hp m M hM _ (hindex i), mul_zero]

end Closure

/-- The product of the two coframes of a numerator has no negative coefficients. -/
theorem numerator_product_coeff_of_neg {k : ℕ} (P : Profile k)
    (hreg : c.residueMap (pderiv P.topVar P.schur) ≠ 0) (z : ℤ) (hz : z < 0) :
    (numeratorForwardCoframe c P hreg * numeratorReflectedCoframe c P hreg).coeff z = 0 := by
  letI := (numerator_beta_isUnit c P hreg).invertible
  unfold numeratorForwardCoframe numeratorReflectedCoframe
  rw [endpointProfile_mul_coeff]
  have ha (i : Fin k) : 0 < P.xi 0 - numeratorRows P i := by
    have := P.xi_strictAnti (Fin.succ_pos i)
    simp only [numeratorRows, Function.comp_apply]
    omega
  have hb (i : Fin k) : 0 < numeratorCols P i - 0 := by
    have := P.zeta_strictAnti (Fin.castSucc_lt_last i)
    rw [P.zeta_last] at this
    simp only [numeratorCols, Function.comp_apply]
    omega
  rw [if_neg (by omega), Finset.sum_eq_zero (fun i _ => if_neg (by have := ha i; omega)),
    Finset.sum_eq_zero (fun i _ => if_neg (by have := hb i; omega)),
    Finset.sum_eq_zero (fun i _ => Finset.sum_eq_zero (fun i' _ =>
      if_neg (by have := ha i; have := hb i'; omega)))]
  simp

/-- **Coarse-only product.**  Let `Z` have top `K = m p + w` at least one period above the selected
span `S = t p + w`, with `χ̄_Z` and its coarse partials `v_j` spectator-flat through `m`.  Let
`G_j` be, for each pivot `j` with `t < j ≤ m`, a coarse-only grid series with
`[z^r] R̄_j L̄_j = [z^r] (γ G_j)` for `r < j p`.  Then `R̄_Z L̄_Z = γ G` modulo `z^b`,
`b = K - S`, with `G` a coarse-only grid series. -/
theorem numerator_coarse_only_product {ω : MarkedInner} (hω : ω.IsLegal)
    (hp : ω.period ≤ (c.top : ℤ)) {k : ℕ} (P : Profile k)
    (hreg : c.residueMap (pderiv P.topVar P.schur) ≠ 0)
    (p t m : ℕ) (hpZ : (p : ℤ) = ω.period) (htop : (c.top : ℤ) = t * ω.period + ω.width)
    (hK : (P.topVar : ℤ) = m * ω.period + ω.width)
    (hband : (c.top : ℤ) + ω.period ≤ P.topVar)
    {n : ℕ} (pivot coarse : Fin n → ℕ+) (hpivot : StrictMono pivot)
    (hpiv : ∀ i, c.top < pivot i)
    (hphase : ∀ i, (pivot i : ℤ) = (coarse i : ℤ) * ω.period + ω.width)
    (hcoarse : ∀ i, (coarse i : ℕ) = t + 1 + i) (hn : t + n = m)
    (hflat : SpectatorFlat c ω hω m (numeratorMonicResponse c P))
    (v : Fin n → OtherField c.top) (hvflat : ∀ i, SpectatorFlat c ω hω m (v i))
    (hv : IsCoarseGradient c ω hω pivot coarse hpiv (numeratorMonicResponse c P) v)
    {kk : Fin n → ℕ} (Q : ∀ i, Profile (kk i))
    (hQ : ∀ i, (Q i).schur = ω.rowSchur hω (coarse i))
    (hQM : ∀ i, ((Q i).topVar : ℤ) = (coarse i : ℤ) * ω.period + ω.width)
    (hQK : ∀ i, (Q i).topVar = pivot i)
    (γ : PowerSeries (OtherField c.top))
    (hAJ : ∀ i, ∃ G : PowerSeries (OtherField c.top),
      (∀ r, SpectatorFlat c ω hω m (PowerSeries.coeff r G)) ∧
      (∀ r, ¬ p ∣ r → PowerSeries.coeff r G = 0) ∧
      ∀ r : ℕ, r < (coarse i : ℕ) * p →
        (numeratorForwardCoframe c (Q i) (native_probe_cofactor_regular c hω hp (coarse i) (Q i)
            (hQ i) (hQM i)) *
          numeratorReflectedCoframe c (Q i) (native_probe_cofactor_regular c hω hp (coarse i)
            (Q i) (hQ i) (hQM i))).coeff (r : ℤ) = PowerSeries.coeff r (γ * G)) :
    ∃ G : PowerSeries (OtherField c.top),
      (∀ r, SpectatorFlat c ω hω m (PowerSeries.coeff r G)) ∧
      (∀ r, ¬ p ∣ r → PowerSeries.coeff r G = 0) ∧
      ∀ q : ℕ, q < (P.topVar : ℕ) - (c.top : ℕ) →
        (numeratorForwardCoframe c P hreg * numeratorReflectedCoframe c P hreg).coeff (q : ℤ) =
          PowerSeries.coeff q (γ * G) := by
  classical
  have hp0 : (0 : ℤ) < ω.period := by
    have := hω.2.2.1.2
    have : (0 : ℤ) ≤ ω.width := by positivity
    omega
  choose Gs hGflat hGgrid hGeq using hAJ
  let lead : Fin n → OtherField c.top := fun i => rowProbeLead c ω hω (coarse i) (pivot i)
  have hleadflat : ∀ i, SpectatorFlat c ω hω m (lead i) := fun i =>
    SpectatorFlat.rowProbeLead c hp (coarse i) (pivot i) (hphase i)
  -- the shift of the `i`-th probe series
  let sh : Fin n → ℕ := fun i => (m - (coarse i : ℕ)) * p
  have hsh : ∀ i, sh i + (coarse i : ℕ) * p = m * p := by
    intro i
    have : (coarse i : ℕ) ≤ m := by rw [hcoarse i]; omega
    simp only [sh]
    rw [← Nat.add_mul, Nat.sub_add_cancel this]
  refine ⟨∑ i, PowerSeries.C (v i * lead i) * PowerSeries.X ^ (sh i) * Gs i, ?_, ?_, ?_⟩
  · intro r
    rw [map_sum]
    refine SpectatorFlat.sum c _ fun i _ => ?_
    rw [mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul']
    split_ifs
    · exact SpectatorFlat.mul c (SpectatorFlat.mul c (hvflat i) (hleadflat i)) (hGflat i _)
    · rw [mul_zero]; exact SpectatorFlat.zero c
  · intro r hr
    rw [map_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul']
    split_ifs with h
    · have : ¬ p ∣ r - sh i := by
        intro hd
        apply hr
        have h1 : p ∣ sh i := Dvd.intro_left _ rfl
        have := Nat.dvd_add hd h1
        rwa [Nat.sub_add_cancel h] at this
      rw [hGgrid i _ this, mul_zero]
    · simp
  · intro q hq
    -- the raw `s = K - q` lies strictly above the selected span
    set s : ℕ+ := ⟨(P.topVar : ℕ) - q, by omega⟩ with hsdef
    have hsZ : ((s : ℕ+) : ℤ) = (P.topVar : ℤ) - q := by
      change (((P.topVar : ℕ) - q : ℕ) : ℤ) = _
      rw [Nat.cast_sub (by omega)]
    have hsT : c.top < s := by
      have : (c.top : ℤ) < s := by omega
      exact_mod_cast this
    have hcover : ∀ m' : ℕ+, (m' : ℕ) ≤ m →
        (∃ i, coarse i = m') ∨ (m' : ℤ) * ω.period + ω.width < s := by
      intro m' hm'
      by_cases hle : (m' : ℕ) ≤ t
      · right
        have : (m' : ℤ) ≤ t := by exact_mod_cast hle
        have h1 : (m' : ℤ) * ω.period ≤ t * ω.period := mul_le_mul_of_nonneg_right this hp0.le
        omega
      · left
        refine ⟨⟨(m' : ℕ) - (t + 1), by omega⟩, PNat.eq ?_⟩
        rw [hcoarse]
        simp only
        omega
    have hchain := flat_chain_derivative_all c hω hp pivot coarse hpivot hpiv hphase s hsT hcover
      _ hflat v hv
    have hgrad := numeratorMonicResponse_gradient c P hreg s hsT
    have hxP : P.xi 0 = (P.topVar : ℤ) := P.topVar_coe.symm
    rw [sub_zero, hxP, hsZ, sub_sub_cancel] at hgrad
    rw [← hgrad, hchain]
    -- each probe term
    have hterm : ∀ i : Fin n,
        v i * residueGeneratorDeriv c.top ⟨s, ne_of_gt hsT⟩
          (c.residueMap (ω.modifiedGenerator hω (coarse i))) =
        v i * lead i * (numeratorForwardCoframe c (Q i)
            (native_probe_cofactor_regular c hω hp (coarse i) (Q i) (hQ i) (hQM i)) *
          numeratorReflectedCoframe c (Q i) (native_probe_cofactor_regular c hω hp (coarse i)
            (Q i) (hQ i) (hQM i))).coeff ((pivot i : ℤ) - s) := by
      intro i
      have hreg_i := native_probe_cofactor_regular c hω hp (coarse i) (Q i) (hQ i) (hQM i)
      have hd := native_probe_monic_derivative c hω hp (coarse i) (Q i) (hQ i) (hQM i) s hsT
      have hg_i := numeratorMonicResponse_gradient c (Q i) hreg_i s hsT
      have hxQ : (Q i).xi 0 = (pivot i : ℤ) := by rw [← hQK i]; exact (Q i).topVar_coe.symm
      rw [sub_zero, hxQ] at hg_i
      rw [hg_i, hQK i] at hd
      rw [← hd]
      ring
    rw [Finset.sum_congr rfl fun i _ => hterm i, Finset.mul_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    -- degree bookkeeping: pivot i - s = q - sh i
    have hmc : ((coarse i : ℕ) : ℤ) ≤ m := by
      have : (coarse i : ℕ) ≤ m := by rw [hcoarse i]; omega
      exact_mod_cast this
    have h3 : (sh i : ℤ) = ((m : ℤ) - (coarse i : ℕ)) * p := by
      simp only [sh]
      rw [Nat.cast_mul, Nat.cast_sub (by exact_mod_cast hmc)]
    have hidx : (pivot i : ℤ) - s = (q : ℤ) - sh i := by
      have h1 := hphase i
      rw [h1, hsZ, h3, hK]
      push_cast
      rw [hpZ]
      ring
    have hqb : (q : ℤ) < ((m : ℤ) - t) * p := by
      have : (q : ℤ) < ((P.topVar : ℕ) : ℤ) - (c.top : ℕ) := by
        have hlt : (c.top : ℕ) < (P.topVar : ℕ) := by
          have : (c.top : ℤ) < P.topVar := by omega
          exact_mod_cast this
        have := hq
        omega
      rw [hpZ]
      have e1 : ((P.topVar : ℕ) : ℤ) = m * ω.period + ω.width := hK
      have e2 : ((c.top : ℕ) : ℤ) = t * ω.period + ω.width := htop
      rw [e1, e2] at this
      linarith
    rw [hidx]
    have hrhs : γ * (PowerSeries.C (v i * lead i) * PowerSeries.X ^ (sh i) * Gs i) =
        PowerSeries.C (v i * lead i) * (PowerSeries.X ^ (sh i) * (γ * Gs i)) := by ring
    rw [hrhs, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul']
    by_cases hle : sh i ≤ q
    · rw [if_pos hle]
      have hcast : ((q : ℤ) - sh i) = ((q - sh i : ℕ) : ℤ) := by
        rw [Nat.cast_sub hle]
      rw [hcast, hGeq i (q - sh i) (by
        have : ((q - sh i : ℕ) : ℤ) < ((coarse i : ℕ) : ℤ) * p := by
          rw [← hcast]
          have := hsh i
          have h' : ((sh i : ℕ) : ℤ) + ((coarse i : ℕ) : ℤ) * p = (m : ℤ) * p := by
            exact_mod_cast this
          have hq' : (q : ℤ) < (m : ℤ) * p := by
            have : (0 : ℤ) ≤ (t : ℤ) * p := by positivity
            nlinarith
          linarith
        exact_mod_cast this)]
    · rw [if_neg hle, mul_zero]
      have hneg : ((q : ℤ) - sh i) < 0 := by
        have : q < sh i := not_le.mp hle
        omega
      rw [numerator_product_coeff_of_neg c (Q i) _ _ hneg, mul_zero]

end SkewRestorationBash
