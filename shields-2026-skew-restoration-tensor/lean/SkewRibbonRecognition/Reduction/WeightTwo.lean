-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Reduction/WeightTwo.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Reduction/WeightTwo.lean
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Reduction/WeightTwo.lean (dependency closure of the cell admission)
import SkewMarkedFactor.MixedReadout
import SkewMarkedFactor.WeightedHomogeneity
import SkewMarkedFactor.CharacterExpansion
import SkewRibbonRecognition.Reduction.RibbonCharacter
import SkewRibbonRecognition.Reduction.DominoProbe

/-!
# The weight-two expansion of the covariance operators

Formalizes `shields-2026-skew-ribbon-recognition.tex`, section "Factor readout and the two-copy
reduction", subsection "Why the remaining original outer has two cells" (`sec:reduction`,
`rt:domino-probe`): for a homogeneous `Q` of weight `m = k + 2`,
\[
 (p V_k + \rho \delta_k) Q = \gamma\, p_2 + \lambda\, p_1^2,\qquad
 \gamma = p\,\chi_Q(m) + \tfrac{\rho}{2}\,\chi_Q(k, 2),
\]
where `χ_Q(m)` and `χ_Q(k,2)` are the constants `δ_m Q` and `δ_2 δ_k Q`.

The proof commutes `δ_2` through `V_k`, which gives `[δ_2, V_k] = 2 δ_{k+2}`; the operator `V_k`
annihilates every function of weight at most `k`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewGluing.Plan SkewMarkedFactor MvPolynomial

/-- `V_k` annihilates every monomial of weight at most `k`. -/
theorem wDeriv_monomial_eq_zero {k a : ℕ} (d : ℕ+ →₀ ℕ) (c : ℚ)
    (hd : Finsupp.weight degWeight d = a) (hak : a ≤ k) : wDeriv k (monomial d c) = 0 := by
  classical
  unfold wDeriv
  rw [MvPolynomial.mkDerivation_monomial]
  have hsum : (d.sum fun i m => (monomial (d - Finsupp.single i 1) (m : ℚ)) •
      (C (((i : ℕ) : ℚ) - k) * hh ((i : ℤ) - k) : Lambda)) =
      ∑ i ∈ d.support, (monomial (d - Finsupp.single i 1) ((d i : ℕ) : ℚ) *
        (C (((i : ℕ) : ℚ) - k) * hh ((i : ℤ) - k)) : Lambda) := by
    simp only [Finsupp.sum, smul_eq_mul]
  rw [hsum, Finset.sum_eq_zero, smul_zero]
  intro i hi
  rcases wDeriv_term (k := k) d hd i hi with h | ⟨h1, h2, -⟩
  · exact h
  · omega

/-- `V_k` annihilates every homogeneous function of weight at most `k`. -/
theorem wDeriv_eq_zero_of_weight_le {k a : ℕ} {f : Lambda}
    (hf : IsWeightedHomogeneous degWeight f a) (hak : a ≤ k) : wDeriv k f = 0 := by
  classical
  have hmono : f = ∑ d ∈ f.support, monomial d (f.coeff d) := MvPolynomial.as_sum f
  have hd : ∀ d ∈ f.support, Finsupp.weight degWeight d = a := fun d hd =>
    hf (MvPolynomial.mem_support_iff.mp hd)
  rw [hmono, map_sum]
  exact Finset.sum_eq_zero fun d hdm => wDeriv_monomial_eq_zero d _ (hd d hdm) hak

/-- `[δ_2, V_k] = 2 δ_{k+2}` as derivations of `Λ`. -/
theorem pDeriv_two_wDeriv (k : ℕ) (f : Lambda) :
    pDeriv 2 (wDeriv k f) = wDeriv k (pDeriv 2 f) + C 2 * pDeriv (k + 2) f := by
  have hD : ⁅pDeriv 2, wDeriv k⁆ = (2 : ℚ) • pDeriv (k + 2) := by
    apply MvPolynomial.derivation_ext
    intro m
    have hc : ∀ n : ℤ, pDeriv 2 ((n : ℤ) : Lambda) = 0 := fun n => Derivation.map_intCast _ n
    have e1 : (m : ℤ) - ((k + 2 : ℕ) : ℤ) = (m : ℤ) - k - 2 := by push_cast; ring
    have e2 : (m : ℤ) - ((2 : ℕ) : ℤ) - k = (m : ℤ) - k - 2 := by push_cast; ring
    rw [Derivation.commutator_apply, show (X m : Lambda) = hh (m : ℤ) from (hh_pnat m).symm,
      wDeriv_hh, pDeriv_hh (by norm_num : 0 < 2), Derivation.leibniz, wDeriv_hh]
    simp only [Derivation.smul_apply, pDeriv_hh (by omega : 0 < k + 2), hc, smul_zero, add_zero,
      smul_eq_mul, pDeriv_hh (by norm_num : 0 < 2), e1]
    have e3 : (m : ℤ) - k - ((2 : ℕ) : ℤ) = (m : ℤ) - k - 2 := by push_cast; ring
    rw [e3, e2]
    simp only [mul_zero, add_zero]
    rw [show ((2 : ℚ) • hh ((m : ℤ) - k - 2) : Lambda) = 2 * hh ((m : ℤ) - k - 2) by
      rw [MvPolynomial.smul_eq_C_mul]; congr 1]
    push_cast
    ring
  have := congrArg (fun D : Derivation ℚ Lambda Lambda => D f) hD
  simp only [Derivation.commutator_apply, Derivation.smul_apply] at this
  rw [MvPolynomial.smul_eq_C_mul] at this
  linear_combination this

/-- The partitions of `2`. -/
theorem partition_two {d : powerExponent} (hd : Finsupp.weight degWeight d = 2) :
    d = oneExponent 2 ∨ d = Finsupp.single (2 : ℕ+) 1 := by
  classical
  have hw : ∀ i ∈ d.support, d i * (i : ℕ) ≤ 2 := by
    intro i hi
    have := Finset.single_le_sum (f := fun j => d j * (j : ℕ)) (fun _ _ => Nat.zero_le _) hi
    have hd' : ∑ j ∈ d.support, d j * (j : ℕ) = 2 := by
      rw [Finsupp.weight_apply, Finsupp.sum] at hd
      simpa [degWeight, smul_eq_mul] using hd
    exact this.trans hd'.le
  have hz : ∀ i : ℕ+, 3 ≤ (i : ℕ) → d i = 0 := by
    intro i hi
    by_contra hne
    have := hw i (Finsupp.mem_support_iff.mpr hne)
    have h1 : 1 ≤ d i := Nat.one_le_iff_ne_zero.mpr hne
    nlinarith
  have hdd : d = Finsupp.single 1 (d 1) + Finsupp.single 2 (d 2) := by
    ext i
    simp only [Finsupp.add_apply, Finsupp.single_apply]
    by_cases h1 : i = 1
    · subst h1; simp
    · by_cases h2 : i = 2
      · subst h2; simp
      · have : 3 ≤ (i : ℕ) := by
          have := i.pos
          have h1' : (i : ℕ) ≠ 1 := fun h => h1 (PNat.coe_injective (by simpa using h))
          have h2' : (i : ℕ) ≠ 2 := fun h => h2 (PNat.coe_injective (by simpa using h))
          omega
        simp [hz i this, Ne.symm h1, Ne.symm h2]
  have hsum : d 1 + 2 * d 2 = 2 := by
    rw [hdd, map_add, Finsupp.weight_single, Finsupp.weight_single] at hd
    simp only [degWeight, smul_eq_mul] at hd
    push_cast at hd
    omega
  have hcases : (d 1 = 2 ∧ d 2 = 0) ∨ (d 1 = 0 ∧ d 2 = 1) := by omega
  rcases hcases with ⟨a, b⟩ | ⟨a, b⟩
  · left; rw [hdd, a, b]; simp [oneExponent]
  · right; rw [hdd, a, b]; simp

/-- **The weight-two expansion.**  For a homogeneous `Q` of weight `k + 2`,
`(p V_k + ρ δ_k) Q = γ p₂ + λ p₁²` with `γ = p c₁ + (ρ/2) c₂`, `c₁` the constant `δ_{k+2} Q` and
`c₂` the constant `δ_2 δ_k Q`. -/
theorem mixedOp_weight_two (p ρ : ℚ) {k : ℕ} (hk : 0 < k) {Q : Lambda}
    (hQ : IsWeightedHomogeneous degWeight Q (k + 2)) :
    ∃ b : ℚ, mixedOp p ρ k Q =
      C (p * (pDeriv (k + 2) Q).coeff 0 + ρ / 2 * (pDeriv 2 (pDeriv k Q)).coeff 0) * pPoly 2 +
        C b * pPoly 1 ^ 2 := by
  classical
  have hg := (mixedOp_homogeneous p ρ hk hQ).1
  rw [show k + 2 - k = 2 by omega] at hg
  -- the form of a weight-two function
  have hexp := character_expansion hg
  have hpe : partitionExponents 2 = {oneExponent 2, Finsupp.single (2 : ℕ+) 1} := by
    ext d
    rw [mem_partitionExponents, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · exact partition_two
    · rintro (rfl | rfl) <;> simp [degWeight, Finsupp.weight_single]
  have hne : oneExponent 2 ≠ Finsupp.single (2 : ℕ+) 1 := by
    intro h
    have := congrArg (fun d : powerExponent => d 2) h
    simp [oneExponent, Finsupp.single_apply] at this
  rw [hpe, Finset.sum_pair hne] at hexp
  have e1 : exponentWord (Finsupp.single (2 : ℕ+) 1) = [2] := by
    simp [exponentWord, positiveWord, Finsupp.toMultiset_single]
  rw [exponentWord_oneExponent, e1] at hexp
  simp only [List.replicate, pProd, List.map_cons, List.prod_cons, List.map_nil, List.prod_nil,
    mul_one] at hexp
  set α := characterCoefficient (mixedOp p ρ k Q) (oneExponent 2) / powerZ (oneExponent 2)
  set β := characterCoefficient (mixedOp p ρ k Q) (Finsupp.single (2 : ℕ+) 1) /
    powerZ (Finsupp.single (2 : ℕ+) 1)
  -- `δ_2` of the expansion
  have hδ : pDeriv 2 (mixedOp p ρ k Q) = C (2 * β) := by
    have hC : ∀ a : ℚ, pDeriv 2 (C a : Lambda) = 0 := fun a => by
      rw [← MvPolynomial.algebraMap_eq]; exact Derivation.map_algebraMap _ a
    rw [hexp, map_add]
    simp only [Derivation.leibniz, smul_eq_mul, hC, pDeriv_pPoly (by norm_num : 0 < 2), mul_zero,
      zero_add]
    simp
    have h2 : (C 2 : Lambda) = 2 := map_ofNat C 2
    rw [h2]; ring
  have hC : ∀ a : ℚ, pDeriv 2 (C a : Lambda) = 0 := fun a => by
    rw [← MvPolynomial.algebraMap_eq]; exact Derivation.map_algebraMap _ a
  have h1 : IsWeightedHomogeneous degWeight (pDeriv 2 Q) k := by
    have := homogeneous_pDeriv (k := 2) hQ (by norm_num)
    rwa [show k + 2 - 2 = k by omega] at this
  have h0 : IsWeightedHomogeneous degWeight (pDeriv (k + 2) Q) 0 := by
    have := homogeneous_pDeriv (k := k + 2) hQ (by omega)
    rwa [Nat.sub_self] at this
  have h2 : IsWeightedHomogeneous degWeight (pDeriv 2 (pDeriv k Q)) 0 := by
    have hkq : IsWeightedHomogeneous degWeight (pDeriv k Q) 2 := by
      have := homogeneous_pDeriv (k := k) hQ hk
      rwa [show k + 2 - k = 2 by omega] at this
    have := homogeneous_pDeriv (k := 2) hkq (by norm_num)
    rwa [Nat.sub_self] at this
  have hw0 : wDeriv k (pDeriv 2 Q) = 0 := wDeriv_eq_zero_of_weight_le h1 le_rfl
  have hδ' : pDeriv 2 (mixedOp p ρ k Q) =
      C p * (C 2 * C ((pDeriv (k + 2) Q).coeff 0)) +
        C ρ * C ((pDeriv 2 (pDeriv k Q)).coeff 0) := by
    rw [mixedOp_apply, map_add]
    simp only [Derivation.leibniz, smul_eq_mul, hC, mul_zero, zero_add]
    rw [pDeriv_two_wDeriv, hw0, zero_add]
    rw [← homogeneous_zero_eq_C h0, ← homogeneous_zero_eq_C h2]
    simp only [add_zero]
  have hβ : β = p * (pDeriv (k + 2) Q).coeff 0 + ρ / 2 * (pDeriv 2 (pDeriv k Q)).coeff 0 := by
    have := hδ.symm.trans hδ'
    have hc := congrArg (fun f : Lambda => f.coeff 0) this
    simp only [← MvPolynomial.C_mul, MvPolynomial.coeff_C, if_true, ← MvPolynomial.C_add] at hc
    linarith
  refine ⟨α, ?_⟩
  rw [hexp, ← hβ]
  ring

/-- **The domino coefficient of a ribbon outer is nonzero.**  For a ribbon `D` of `k + 2 ≥ 3`
cells and `|ρ| < p`, `(p V_k + ρ δ_k) s_D = γ p₂ + λ p₁²` with `γ ≠ 0`. -/
theorem mixedOp_ribbon_domino (p ρ : ℚ) (hp : 0 < p) (hρ : |ρ| < p) {k : ℕ} (hk : 0 < k)
    {D : Diagram} (hD : IsRibbon D) (hc : D.card = k + 2) :
    ∃ γ b : ℚ, γ ≠ 0 ∧ mixedOp p ρ k (cellSchur D) = C γ * pPoly 2 + C b * pPoly 1 ^ 2 := by
  have hQ : IsWeightedHomogeneous degWeight (cellSchur D) (k + 2) := by
    rw [← hc]; exact isWeightedHomogeneous_cellSchur hD.1.1
  obtain ⟨b, hb⟩ := mixedOp_weight_two p ρ hk hQ
  refine ⟨p * (pDeriv (k + 2) (cellSchur D)).coeff 0 +
    ρ / 2 * (pDeriv 2 (pDeriv k (cellSchur D))).coeff 0, b, ?_, hb⟩
  have hsk : IsSkew D := hD.1.1
  have e1 : (pDeriv (k + 2) (cellSchur D)).coeff 0 = ribbonCharacter D [k + 2] := by
    have := delta_constant_eq_ribbonCharacter hsk (l := [k + 2]) (by simp)
    simpa [pDerivWord] using this
  have e2 : (pDeriv 2 (pDeriv k (cellSchur D))).coeff 0 = ribbonCharacter D [2, k] := by
    have := delta_constant_eq_ribbonCharacter hsk (l := [2, k]) (by intro m hm; simp at hm; omega)
    have h2 : pDerivWord [2, k] (cellSchur D) = pDeriv k (pDeriv 2 (cellSchur D)) := rfl
    rw [h2] at this
    rw [← this, pDeriv_commute (by norm_num) hk]
  rw [e1, e2]
  have hs1 : ribbonCharacter D [k + 2] = (((-1 : ℤ) ^ (numRows D - 1) : ℤ) : ℚ) := by
    rw [← hc]; exact ribbonCharacter_single hD
  rw [hs1]
  have hb2 := abs_ribbonCharacter_two_le hD hc
  refine domino_gamma_ne_zero hp ?_ ?_ hb2
  · exact hρ
  · rcases neg_one_pow_eq_or ℤ (numRows D - 1) with h | h <;> simp [h]

end SkewRibbonRecognition
