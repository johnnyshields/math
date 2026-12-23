/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonTensor.FirstColumn.ShortenedPrefix
import SkewRibbonTensor.FirstColumn.SampleSpacing
import SkewRibbonTensor.FirstColumn.OrbitMasks
import SkewRibbonTensor.FirstColumn.QuadraticCoefficients
import SkewRibbonTensor.FirstColumn.Lift
import SkewRibbonTensor.FactorConstruction

/-!
# Sample shortening and first columns

The full and shortened sample masks satisfy the corresponding rigidity hypotheses
(`lem:shortening`). The two period conclusions eliminate every shortening witness,
after which the common-factor construction proves `thm:first-column`.
-/

namespace SkewRibbonTensor.FirstColumn

open SkewRibbonTensor SkewRibbonCoarsenings Finset MvPolynomial

section SampleMasks

private def sampleBits (m : ℕ) (P : Finset ℕ) : Fin m → ℤ :=
  fun i => if i.val = 0 then 1 else cutBit P i.val

private theorem intMask_sampleBits (m : ℕ) (P : Finset ℕ) :
    intMask (sampleBits m P) = sampleMask m P := by
  funext i
  simp only [intMask, sampleBits, sampleMask]
  split_ifs <;> simp

private theorem sampleBits_binary (m : ℕ) (P : Finset ℕ) : IsBinaryMask (sampleBits m P) := by
  intro i
  simp only [sampleBits]
  split_ifs
  · exact Or.inr rfl
  · exact cutBit_eq_zero_or_one P i.val

private theorem sampleBits_zero (m : ℕ) (P : Finset ℕ) (hm : 0 < m) :
    sampleBits m P ⟨0, hm⟩ = 1 := by simp [sampleBits]

private theorem sampleBits_pos (m : ℕ) (P : Finset ℕ) (i : Fin m) (hi : 0 < i.val) :
    sampleBits m P i = cutBit P i.val := by simp [sampleBits, hi.ne']

private theorem sampleBits_switchSet (m : ℕ) (P Q : Finset ℕ) :
    switchSet (sampleBits m P) (sampleBits m Q) = SkewRibbonTensor.switchSet m P Q := by
  ext i
  rw [mem_switchSet_iff, SkewRibbonTensor.mem_switchSet]
  constructor
  · rintro ⟨hi0, him, hne⟩
    refine ⟨hi0, him, ?_⟩
    rw [sigma_of_lt him, sampleBits_pos _ _ _ hi0, sampleBits_pos _ _ _ hi0] at hne
    by_cases hP : i ∈ P <;> by_cases hQ : i ∈ Q <;> simp_all [cutBit]
  · rintro ⟨hi0, him, hne⟩
    refine ⟨hi0, him, ?_⟩
    rw [sigma_of_lt him, sampleBits_pos _ _ _ hi0, sampleBits_pos _ _ _ hi0]
    by_cases hP : i ∈ P <;> by_cases hQ : i ∈ Q <;> simp_all [cutBit]

private theorem sampleBits_switchGcd (m : ℕ) (P Q : Finset ℕ) :
    switchGcd m (sampleBits m P) (sampleBits m Q) = SkewRibbonTensor.switchGcd m P Q := by
  unfold switchGcd SkewRibbonTensor.switchGcd
  rw [sampleBits_switchSet]

private theorem sampleBits_rev {m : ℕ} {P : Finset ℕ} (hP : IsCutSet m P)
    (i : Fin m) (hi : 0 < i.val) :
    sampleBits m (revCuts m P) i = sampleBits m P ⟨m - i.val, by omega⟩ := by
  rw [sampleBits_pos _ _ _ hi, sampleBits_pos _ _ _ (by change 0 < m - i.val; omega),
    cutBit_revCuts hi i.isLt hP]

private theorem sampleBits_pair {m : ℕ} (hm : 0 < m) {P Q : Finset ℕ}
    (hP : IsCutSet m P) (hQ : IsCutSet m Q) (h3 : EqThroughThree m P Q) (i : Fin m) :
    sampleBits m Q i - sampleBits m P i =
      sampleBits m (revCuts m P) i - sampleBits m (revCuts m Q) i := by
  by_cases hi : i.val = 0
  · simp [sampleBits, hi]
  · have hi0 := Nat.pos_of_ne_zero hi
    have : NeZero m := ⟨hm.ne'⟩
    have he := eq_pair_of_eqThroughThree h3 hP hQ (i.val : ZMod m)
    rw [← cutBit_eq_cutInd i.isLt P, ← cutBit_eq_cutInd i.isLt Q,
      cutInd_neg_natCast hP i.isLt, cutInd_neg_natCast hQ i.isLt] at he
    simp only [sampleBits_pos _ _ _ hi0, cutBit_revCuts hi0 i.isLt hP,
      cutBit_revCuts hi0 i.isLt hQ]
    change cutBit P i.val + cutBit P (m - i.val) =
      cutBit Q i.val + cutBit Q (m - i.val) at he
    linear_combination -he

/-- The full rigidity hypotheses follow from the sample inventory, the original prefix equation,
and the support of discrepancies on the sample switch grid. -/
private theorem full_hyp_of_sample_prefix {m : ℕ} (hm : 0 < m) {P Q : Finset ℕ}
    (hP : IsCutSet m P) (hQ : IsCutSet m Q) (h3 : EqThroughThree m P Q)
    (hS : (SkewRibbonTensor.switchSet m P Q).Nonempty)
    (hsupport : ∀ a ∈ discSet (sampleBits m P) (sampleBits m (revCuts m Q)),
      SkewRibbonTensor.switchGcd m P Q ∣ a)
    {A B : Fin m → ℤ} (hA : IsBinaryMask A) (hB : IsBinaryMask B)
    (hpre : prefixDiff (gridSeries m) (sampleMask m P) (sampleMask m Q)
      (sampleMask m (revCuts m Q)) (sampleMask m (revCuts m P)) (intMask A) (intMask B) = 0) :
    RestrictedPrefixHyp m (sampleBits m P) (sampleBits m Q) (sampleBits m (revCuts m Q))
      (sampleBits m (revCuts m P)) A B := by
  have hcoeff (r : Fin m) (μ : ℕ →₀ ℕ) :
      (prefixDiff (gridSeries m) (intMask (sampleBits m P)) (intMask (sampleBits m Q))
        (intMask (sampleBits m (revCuts m Q))) (intMask (sampleBits m (revCuts m P)))
        (intMask A) (intMask B) r).coeff μ = 0 := by
    simp only [intMask_sampleBits, hpre, Pi.zero_apply, AddMonoidAlgebra.coeff_zero]
    rfl
  refine ⟨hm, sampleBits_binary m P, sampleBits_binary m Q, sampleBits_binary m _,
    sampleBits_binary m _, hA, hB, sampleBits_zero m P hm, sampleBits_zero m Q hm,
    sampleBits_zero m _ hm, sampleBits_zero m _ hm, sampleBits_pair hm hP hQ h3,
    (sampleBits_switchSet m P Q).symm ▸ hS, ?_, fun r μ _ => hcoeff r μ,
    fun r μ _ => hcoeff r μ⟩
  refine PrefixMode.full (sampleBits_rev hQ) (sampleBits_rev hP) ?_ ?_ (fun r μ _ => hcoeff r μ)
  · exact full_signed_of_eqThroughThree hm hP hQ h3 (sampleBits_pos m P) (sampleBits_pos m Q)
      (sampleBits_pos m _) (sampleBits_zero m P hm) (sampleBits_zero m Q hm)
      (sampleBits_zero m _ hm)
  · intro hD s hs hmin
    exact full_disc_spacing hm hP hQ h3 (sampleBits_pos m P) (sampleBits_pos m Q)
      (sampleBits_pos m _) (fun a ha => by rw [sampleBits_switchGcd]; exact hsupport a ha)
      hD hs hmin

private theorem sample_cutBit {d m : ℕ} (F : Finset ℕ) {i : ℕ} (hi : 0 < i) (him : i < m) :
    cutBit (sampleCuts d m F) i = cutBit F (d * i) := by
  unfold cutBit
  simp [mem_sampleCuts, hi, him]

private theorem sample_profile_agree {N d m p : ℕ} {F G' : Finset ℕ} {γ : ZMod d → ℤ}
    (hprof : ProfileData N d m p F G' γ) {i : ℕ} (hi : 0 < i) (him : i < m)
    (hg : ¬ (p / d) ∣ i) :
    let P := sampleCuts d m F
    let Q := sampleCuts d m G'
    cutBit P i = cutBit Q i ∧ cutBit Q i = cutBit P (m - i) := by
  have hd : 0 < d := by have := hprof.three_d; omega
  have hdi : d * i < N := by rw [hprof.N_eq]; exact Nat.mul_lt_mul_of_pos_left him hd
  have hpi : ¬ p ∣ d * i := by
    intro hn
    apply hg
    have hpd : d * (p / d) = p := Nat.mul_div_cancel' hprof.d_dvd_p
    rw [← hpd] at hn
    exact (Nat.mul_dvd_mul_iff_left hd).mp hn
  have he := hprof.off_p_eq (d * i) hdi hpi
  have hre := hprof.off_p_diff (d * i) hdi hpi
  rw [show ((d * i : ℕ) : ZMod d) = 0 by simp, hprof.γ_zero, sub_eq_zero,
    hprof.N_eq, ← Nat.mul_sub_left_distrib] at hre
  dsimp only
  rw [sample_cutBit F hi him, sample_cutBit G' hi him,
    sample_cutBit F (by omega : 0 < m - i) (by omega : m - i < m)]
  exact ⟨he, he.symm.trans hre⟩

private theorem sample_eqThroughThree {N d m p : ℕ} {F G' : Finset ℕ} {γ : ZMod d → ℤ}
    (hprof : ProfileData N d m p F G' γ) (hall : AllGridEq N d F G') :
    EqThroughThree m (sampleCuts d m F) (sampleCuts d m G') := by
  have hm : 0 < m := by have := hprof.three_m; omega
  have hd : 0 < d := by have := hprof.three_d; omega
  have hF := sampleCuts_isCutSet d m F
  have hG := sampleCuts_isCutSet d m G'
  have hG_eq := (allGridEq_iff_sample_G_eq hd hm hprof.N_eq hprof.hF hprof.hG').mp hall
  have hrib := (ribbon_eq_iff hm hF hG).mpr hG_eq
  exact fun lam _ => (ribbon_eq_iff_mult_eq hm hF hG).mp hrib lam

private theorem sampleBits_disc_support {N d m p : ℕ} {F G' : Finset ℕ} {γ : ZMod d → ℤ}
    (hprof : ProfileData N d m p F G' γ)
    (h3 : EqThroughThree m (sampleCuts d m F) (sampleCuts d m G')) :
    let P := sampleCuts d m F
    let Q := sampleCuts d m G'
    ∀ a ∈ discSet (sampleBits m P) (sampleBits m (revCuts m Q)), p / d ∣ a := by
  intro P Q a ha
  obtain ⟨ha0, ham, hne⟩ := mem_discSet_iff.mp ha
  have hm : 0 < m := ha0.trans ham
  by_contra hnd
  obtain ⟨heq, hrev⟩ := sample_profile_agree hprof ha0 ham hnd
  have hpair := sampleBits_pair hm (sampleCuts_isCutSet d m F) (sampleCuts_isCutSet d m G')
    h3 ⟨a, ham⟩
  have h1 : sampleBits m P ⟨a, ham⟩ = sampleBits m Q ⟨a, ham⟩ := by
    rw [sampleBits_pos m P _ ha0, sampleBits_pos m Q _ ha0]
    exact heq
  have h2 : sampleBits m (revCuts m P) ⟨a, ham⟩ = sampleBits m Q ⟨a, ham⟩ := by
    rw [sampleBits_rev (sampleCuts_isCutSet d m F) _ ha0, sampleBits_pos m Q _ ha0,
      sampleBits_pos m P _ (by change 0 < m - a; omega)]
    exact hrev.symm
  have hcut : sampleBits m (revCuts m Q) ⟨a, ham⟩ = sampleBits m P ⟨a, ham⟩ := by
    have hd : sampleBits m (revCuts m P) ⟨a, ham⟩ -
        sampleBits m (revCuts m Q) ⟨a, ham⟩ = 0 :=
      hpair.symm.trans (sub_eq_zero.mpr h1.symm)
    exact (sub_eq_zero.mp hd).symm.trans (h2.trans h1.symm)
  exact hne ((tau_of_lt ham).trans (sub_eq_zero.mpr hcut))

private theorem sample_reversed_h3 {m : ℕ} (hm : 0 < m) {P Q : Finset ℕ}
    (hP : IsCutSet m P) (hQ : IsCutSet m Q) (h3 : EqThroughThree m P Q) :
    EqThroughThree m (revCuts m Q) (revCuts m P) := by
  intro lam h
  rw [mult_eq_of_eq_or_rev hm hQ (Or.inr rfl), mult_eq_of_eq_or_rev hm hP (Or.inr rfl)]
  exact (h3 lam h).symm

private theorem sampleBits_reversed_sigma {m : ℕ} (hm : 0 < m) {P Q : Finset ℕ}
    (hP : IsCutSet m P) (hQ : IsCutSet m Q) (h3 : EqThroughThree m P Q) (i : ℕ) :
    sigma (sampleBits m (revCuts m Q)) (sampleBits m (revCuts m P)) i =
      sigma (sampleBits m P) (sampleBits m Q) i := by
  by_cases hi : i < m
  · rw [sigma_of_lt hi, sigma_of_lt hi]
    exact (sampleBits_pair hm hP hQ h3 ⟨i, hi⟩).symm
  · simp [sigma, hi]

private theorem sampleBits_reversed_switchSet {m : ℕ} (hm : 0 < m) {P Q : Finset ℕ}
    (hP : IsCutSet m P) (hQ : IsCutSet m Q) (h3 : EqThroughThree m P Q) :
    SkewRibbonTensor.switchSet m (revCuts m Q) (revCuts m P) =
      SkewRibbonTensor.switchSet m P Q := by
  rw [← sampleBits_switchSet, ← sampleBits_switchSet]
  ext i
  simp only [mem_switchSet_iff, sampleBits_reversed_sigma hm hP hQ h3]

private theorem sampleBits_reversed_discSet {m : ℕ} {P Q : Finset ℕ} :
    discSet (sampleBits m (revCuts m Q)) (sampleBits m P) =
      discSet (sampleBits m P) (sampleBits m (revCuts m Q)) := by
  ext i
  rw [mem_discSet_iff, mem_discSet_iff]
  constructor <;> rintro ⟨hi0, him, hne⟩ <;> refine ⟨hi0, him, ?_⟩ <;>
    rw [tau_of_lt him] at hne ⊢ <;> exact sub_ne_zero.mpr (sub_ne_zero.mp hne).symm

private theorem map_prefixDiff_step {m : ℕ} (P P₁ Q₁ P₂ Q₂ : Finset ℕ) (A B : Fin m → ℤ)
    (hpre : prefixDiff (gridSeries m) (sampleMask m P₁) (sampleMask m Q₁)
      (sampleMask m P₂) (sampleMask m Q₂) (intMask A) (intMask B) = 0) :
    prefixDiff (stepY m P) (sampleMask m P₁) (sampleMask m Q₁)
      (sampleMask m P₂) (sampleMask m Q₂) (intMask A) (intMask B) = 0 := by
  let φ := stepEval m P
  have he := map_prefixDiff φ (y := gridSeries m) (fun hm => by simp [gridSeries])
    (sampleMask_zero P₁) (sampleMask_zero Q₁) (sampleMask_zero P₂) (sampleMask_zero Q₂)
    (A := intMask A) (B := intMask B)
  rw [stepEval_gridSeries, map_sampleMask_fixed, map_sampleMask_fixed, map_sampleMask_fixed,
    map_sampleMask_fixed, map_intMask_fixed, map_intMask_fixed, hpre] at he
  exact he.symm.trans (by funext i; simp)

private theorem stepRatio_pair {m : ℕ} (P Q : Finset ℕ) :
    tMul (stepR m P Q) (prefixU (stepY m P) (sampleMask m P)) =
      prefixU (stepY m P) (sampleMask m Q) := by
  have he := sampleRatio_mul_mapped_prefixU (m := m) (stepEval m P) P Q
  dsimp only at he
  rwa [stepEval_gridSeries, stepEval_negGrid_sampleR] at he

private theorem stepRatio_reversed_pair {m : ℕ} {P Q : Finset ℕ}
    (heq : sampleR m P Q = sampleR m (revCuts m Q) (revCuts m P)) :
    tMul (stepR m P Q) (prefixU (stepY m P) (sampleMask m (revCuts m Q))) =
      prefixU (stepY m P) (sampleMask m (revCuts m P)) := by
  have he := sampleRatio_mul_mapped_prefixU (m := m) (stepEval m P) (revCuts m Q) (revCuts m P)
  dsimp only at he
  rwa [← heq, stepEval_gridSeries, stepEval_negGrid_sampleR] at he

end SampleMasks

section RestrictedRigidityData

private theorem coeff_zero_of_mem_support_zero {m : ℕ} (P Q : Finset ℕ) (A B : Fin m → ℤ)
    (r : Fin m) {μ : ℕ →₀ ℕ} (hμ : 0 ∈ μ.support) :
    (prefixDiff (gridSeries m) (sampleMask m P) (sampleMask m Q)
      (sampleMask m P) (sampleMask m Q) (intMask A) (intMask B) r).coeff μ = 0 := by
  let φ := zeroRetainedHom 0
  have hgrid : (fun i => φ (gridSeries m i)) = gridSeries m := by
    funext i
    by_cases hi : i.val = 0 <;> simp [gridSeries, hi, φ, zeroRetainedHom]
  have he := map_prefixDiff φ (y := gridSeries m) (fun hm => by simp [gridSeries])
    (sampleMask_zero P) (sampleMask_zero Q) (sampleMask_zero P) (sampleMask_zero Q)
    (A := intMask A) (B := intMask B)
  rw [hgrid, map_sampleMask_fixed, map_sampleMask_fixed, map_intMask_fixed, map_intMask_fixed] at he
  rw [← congrFun he r]
  change (zeroRetainedHom 0 _).coeff μ = 0
  rw [← extractRetained_zero, coeff_extractRetained]
  have hfree : freePart 0 μ ≠ μ := by
    intro hf
    have hz : μ 0 = 0 := by
      simpa [freePart] using
        (congrArg (fun n : ℕ →₀ ℕ => n 0) hf).symm
    exact (Finsupp.mem_support_iff.mp hμ) hz
  simp [hfree]

private theorem exponent_eq_single_of_degree_one {μ : ℕ →₀ ℕ} (hμ : μ.degree = 1) :
    ∃ i, μ = Finsupp.single i 1 := by
  have hc : μ.toMultiset.card = 1 := (Finsupp.card_toMultiset μ).trans hμ
  obtain ⟨i, hi⟩ := Multiset.card_eq_one.mp hc
  have he := congrArg (fun s : Multiset ℕ => s.toFinsupp) hi
  have hinv : μ.toMultiset.toFinsupp = μ := Multiset.toFinsupp.apply_symm_apply μ
  rw [hinv, Multiset.toFinsupp_singleton] at he
  exact ⟨i, he⟩

private theorem exponent_eq_pair_of_degree_two {μ : ℕ →₀ ℕ} (hμ : μ.degree = 2) :
    ∃ i j, μ = Finsupp.single i 1 + Finsupp.single j 1 := by
  have hc : μ.toMultiset.card = 2 := (Finsupp.card_toMultiset μ).trans hμ
  obtain ⟨i, j, hij⟩ := Multiset.card_eq_two.mp hc
  refine ⟨i, j, ?_⟩
  have he := congrArg (fun s : Multiset ℕ => s.toFinsupp) hij
  change μ.toMultiset.toFinsupp = (({i} : Multiset ℕ) + {j}).toFinsupp at he
  have hinv : μ.toMultiset.toFinsupp = μ := Multiset.toFinsupp.apply_symm_apply μ
  rw [hinv, Multiset.toFinsupp_add,
    Multiset.toFinsupp_singleton, Multiset.toFinsupp_singleton] at he
  exact he

private theorem restricted_linear_coeff {m h : ℕ} (P Q : Finset ℕ) (A B : Fin m → ℤ)
    (hgrid : ∀ i < m, h ∣ i → (i ∈ P ↔ i ∈ Q))
    (hpre : prefixDiff (fun i => zeroRetainedHom h (stepY m P i)) (sampleMask m P)
      (sampleMask m Q) (sampleMask m P) (sampleMask m Q) (intMask A) (intMask B) = 0)
    (r : Fin m) (μ : ℕ →₀ ℕ) (hμ : μ.degree = 1) :
    (prefixDiff (gridSeries m) (sampleMask m P) (sampleMask m Q) (sampleMask m P)
      (sampleMask m Q) (intMask A) (intMask B) r).coeff μ = 0 := by
  by_cases hμ0 : 0 ∈ μ.support
  · exact coeff_zero_of_mem_support_zero P Q A B r hμ0
  obtain ⟨i, rfl⟩ := exponent_eq_single_of_degree_one hμ
  have hi0 : 0 < i := by
    apply Nat.pos_of_ne_zero
    rintro rfl
    exact hμ0 (by simp)
  by_cases hi : h ∣ i
  · have hw : stepWeight (Finsupp.single i 1) = i := by
      unfold stepWeight
      rw [Finsupp.sum_single_index (Nat.mul_zero i), Nat.mul_one]
    by_cases hir : i = r.val
    · have hr0 : 0 < r.val := hir ▸ hi0
      have hm := hr0.trans r.isLt
      rw [← intMask_sampleBits m P, ← intMask_sampleBits m Q]
      rw [hir, linear_prefix_coeff hm (sampleBits_zero m P hm) (sampleBits_zero m Q hm)
        (sampleBits_zero m P hm) (sampleBits_zero m Q hm) r hr0 rfl, sigma_of_lt r.isLt]
      have heq := hgrid r.val r.isLt (hir ▸ hi)
      have hbit : sampleBits m P r = sampleBits m Q r := by
        rw [sampleBits_pos m P r hr0, sampleBits_pos m Q r hr0, cutBit, cutBit]
        by_cases hp : r.val ∈ P <;> simp_all
      simp only [Fin.eta, hbit, sub_self, Int.cast_zero, zero_mul]
    · rw [← intMask_sampleBits m P, ← intMask_sampleBits m Q]
      apply prefixDiff_coeff_ne_rowWeight
      change stepWeight (Finsupp.single i 1) ≠ r.val
      rwa [hw]
  · refine short_prefix_free_coeff P Q A B hpre r _ hμ ?_ ?_
    · intro j hj
      have hj' : j = i := by simpa using hj
      exact hj' ▸ hi
    · exact degreeAtLeast_one_of_constantCoeff (constantCoeff_prefixDiff_same P Q A B r)

private theorem restricted_switch_linear_factor {m : ℕ} {P Q : Finset ℕ} {A B : Fin m → ℤ}
    (hlinear : ∀ r : Fin m, ∀ μ : ℕ →₀ ℕ, μ.degree = 1 →
      (prefixDiff (gridSeries m) (sampleMask m P) (sampleMask m Q)
        (sampleMask m P) (sampleMask m Q) (intMask A) (intMask B) r).coeff μ = 0)
    (i : Fin m) (hi : 0 < i.val) (hm : 0 < m) :
    ((sampleBits m Q i : ℚ) - sampleBits m P i) *
      ((B i - B ⟨0, hm⟩) - (A i - A ⟨0, hm⟩)) = 0 := by
  have hcoeff := hlinear i (Finsupp.single i.val 1) (by simp)
  simp only [← intMask_sampleBits m P, ← intMask_sampleBits m Q] at hcoeff
  have hdiff : (phi A B i : ℚ) - (psi A B i : ℚ) =
      ((B i - B ⟨0, hm⟩) - (A i - A ⟨0, hm⟩)) := by
    exact_mod_cast phi_sub_psi A B i
  rw [linear_prefix_coeff hm (sampleBits_zero m P hm) (sampleBits_zero m Q hm)
    (sampleBits_zero m P hm) (sampleBits_zero m Q hm) i hi rfl, sigma_of_lt i.isLt, hdiff] at hcoeff
  simpa only [Int.cast_sub] using hcoeff

private theorem restricted_mixed_coeff {m h : ℕ} (P Q : Finset ℕ) (A B : Fin m → ℤ)
    (hm : 0 < m) (hA : IsBinaryMask A) (hB : IsBinaryMask B)
    (hAp : HasCyclicPeriod m A h) (hBp : HasCyclicPeriod m B h)
    (hgrid : ∀ a < m, h ∣ a → (a ∈ P ↔ a ∈ Q))
    (hlinear : ∀ r : Fin m, ∀ μ : ℕ →₀ ℕ, μ.degree = 1 →
      (prefixDiff (gridSeries m) (sampleMask m P) (sampleMask m Q)
        (sampleMask m P) (sampleMask m Q) (intMask A) (intMask B) r).coeff μ = 0)
    {i j k : Fin m} (hi0 : 0 < i.val) (hj0 : 0 < j.val)
    (hsum : k.val = i.val + j.val) (hij : i.val ≠ j.val) (hj : h ∣ j.val) :
    (prefixDiff (gridSeries m) (sampleMask m P) (sampleMask m Q) (sampleMask m P)
      (sampleMask m Q) (intMask A) (intMask B) k).coeff
        (Finsupp.single i.val 1 + Finsupp.single j.val 1) = 0 := by
  have hjmask : sampleBits m Q j = sampleBits m P j := by
    have hPQ := hgrid j.val j.isLt hj
    rw [sampleBits_pos _ _ _ hj0, sampleBits_pos _ _ _ hj0, cutBit, cutBit]
    by_cases hp : j.val ∈ P <;> simp_all
  have hA0 := period_at_multiple hAp j ⟨0, hm⟩ (by exact Nat.zero_le _) (by simpa using hj)
  have hB0 := period_at_multiple hBp j ⟨0, hm⟩ (by exact Nat.zero_le _) (by simpa using hj)
  have hAk := period_at_multiple hAp k i (by change i.val ≤ k.val; omega)
    (by rwa [hsum, Nat.add_sub_cancel_left])
  have hBk := period_at_multiple hBp k i (by change i.val ≤ k.val; omega)
    (by rwa [hsum, Nat.add_sub_cancel_left])
  rw [← intMask_sampleBits m P, ← intMask_sampleBits m Q, mixed_prefix_coeff_period_shift
    hm (sampleBits_zero m P hm) (sampleBits_zero m Q hm) hA hB hi0 hj0 hsum hij
    hjmask hA0 hB0 hAk hBk]
  have hi := restricted_switch_linear_factor hlinear i hi0 hm
  have hk := restricted_switch_linear_factor hlinear k (by omega) hm
  rw [hAk, hBk] at hk
  linear_combination (2 + (sampleBits m P k : ℚ) - sampleBits m P j) * hi +
    ((sampleBits m Q i : ℚ) + sampleBits m P j) * hk

private theorem restricted_quadratic_coeff {m h : ℕ} (P Q : Finset ℕ) (A B : Fin m → ℤ)
    (hm : 0 < m) (hA : IsBinaryMask A) (hB : IsBinaryMask B)
    (hAp : HasCyclicPeriod m A h) (hBp : HasCyclicPeriod m B h)
    (hgrid : ∀ a < m, h ∣ a → (a ∈ P ↔ a ∈ Q))
    (hpre : prefixDiff (fun i => zeroRetainedHom h (stepY m P i)) (sampleMask m P)
      (sampleMask m Q) (sampleMask m P) (sampleMask m Q) (intMask A) (intMask B) = 0)
    (r : Fin m) (μ : ℕ →₀ ℕ) (hμ : μ.degree = 2) :
    (prefixDiff (gridSeries m) (sampleMask m P) (sampleMask m Q) (sampleMask m P)
      (sampleMask m Q) (intMask A) (intMask B) r).coeff μ = 0 := by
  let p := prefixDiff (gridSeries m) (sampleMask m P) (sampleMask m Q)
    (sampleMask m P) (sampleMask m Q) (intMask A) (intMask B)
  have hlinear := restricted_linear_coeff P Q A B hgrid hpre
  have hsame (i : Fin m) (hi : 0 < i.val) (hd : h ∣ i.val) :
      sampleBits m Q i = sampleBits m P i := by
    have he := hgrid i.val i.isLt hd
    rw [sampleBits_pos m P i hi, sampleBits_pos m Q i hi, cutBit, cutBit]
    by_cases hp : i.val ∈ P <;> simp_all
  have hsquare (i k : Fin m) (hi : 0 < i.val) (hd : h ∣ i.val) (hk : k.val = i.val + i.val) :
      (p k).coeff (Finsupp.single i.val 1 + Finsupp.single i.val 1) = 0 := by
    have hkd : h ∣ k.val := hk ▸ Nat.dvd_add hd hd
    have hk0 : 0 < k.val := by omega
    change (prefixDiff (gridSeries m) (sampleMask m P) (sampleMask m Q)
      (sampleMask m P) (sampleMask m Q) (intMask A) (intMask B) k).coeff _ = 0
    rw [← intMask_sampleBits m P, ← intMask_sampleBits m Q, ← Finsupp.single_add]
    exact square_prefix_coeff_same_mask hm (sampleBits_zero m P hm) (sampleBits_zero m Q hm)
      hi hk (hsame i hi hd) (hsame k hk0 hkd)
  by_cases hμ0 : 0 ∈ μ.support
  · exact coeff_zero_of_mem_support_zero P Q A B r hμ0
  obtain ⟨i, j, rfl⟩ := exponent_eq_pair_of_degree_two hμ
  have hi0 : 0 < i := by
    apply Nat.pos_of_ne_zero
    rintro rfl
    exact hμ0 (by simp [Finsupp.mem_support_iff, Finsupp.add_apply])
  have hj0 : 0 < j := by
    apply Nat.pos_of_ne_zero
    rintro rfl
    exact hμ0 (by simp [Finsupp.mem_support_iff, Finsupp.add_apply])
  have hpair (a b : ℕ) (ha : 0 < a) (hb : 0 < b) (hd : h ∣ b) :
      (p r).coeff (Finsupp.single a 1 + Finsupp.single b 1) = 0 := by
    by_cases he : a + b = r.val
    · have hr := r.isLt
      let i' : Fin m := ⟨a, by omega⟩
      let j' : Fin m := ⟨b, by omega⟩
      by_cases hab : a = b
      · subst b
        exact hsquare i' r ha hd he.symm
      · exact restricted_mixed_coeff P Q A B hm hA hB hAp hBp hgrid hlinear
          (i := i') (j := j') (k := r) ha hb he.symm hab hd
    · have hw (a : ℕ) : stepWeight (Finsupp.single a 1) = a := by
        unfold stepWeight
        rw [Finsupp.sum_single_index (Nat.mul_zero a), Nat.mul_one]
      change (prefixDiff (gridSeries m) (sampleMask m P) (sampleMask m Q)
        (sampleMask m P) (sampleMask m Q) (intMask A) (intMask B) r).coeff _ = _
      rw [← intMask_sampleBits m P, ← intMask_sampleBits m Q]
      apply prefixDiff_coeff_ne_rowWeight
      change stepWeight (Finsupp.single a 1 + Finsupp.single b 1) ≠ r.val
      rw [stepWeight_add, hw, hw]
      exact he
  by_cases hj : h ∣ j
  · exact hpair i j hi0 hj0 hj
  · by_cases hi : h ∣ i
    · rw [add_comm (Finsupp.single i 1)]
      exact hpair j i hj0 hi0 hi
    · apply short_prefix_free_coeff P Q A B hpre r _ hμ
      · intro k hk
        rcases Finset.mem_union.mp (Finsupp.support_add hk) with hki | hkj
        · have he : k = i := by simpa using hki
          exact he ▸ hi
        · have he : k = j := by simpa using hkj
          exact he ▸ hj
      · intro ν hν
        rcases Nat.eq_zero_or_pos ν.degree with hz | hp
        · have hn := (Finsupp.degree_eq_zero_iff ν).mp hz
          subst ν
          exact constantCoeff_prefixDiff_same P Q A B r
        · exact hlinear r ν (by omega)

private theorem restricted_cubic_coeff {m h : ℕ} (P Q : Finset ℕ) (A B : Fin m → ℤ)
    (hpre : prefixDiff (fun i => zeroRetainedHom h (stepY m P i)) (sampleMask m P)
      (sampleMask m Q) (sampleMask m P) (sampleMask m Q) (intMask A) (intMask B) = 0)
    (h₁ : ∀ r : Fin m, ∀ μ : ℕ →₀ ℕ, μ.degree = 1 →
      (prefixDiff (gridSeries m) (sampleMask m P) (sampleMask m Q) (sampleMask m P)
        (sampleMask m Q) (intMask A) (intMask B) r).coeff μ = 0)
    (h₂ : ∀ r : Fin m, ∀ μ : ℕ →₀ ℕ, μ.degree = 2 →
      (prefixDiff (gridSeries m) (sampleMask m P) (sampleMask m Q) (sampleMask m P)
        (sampleMask m Q) (intMask A) (intMask B) r).coeff μ = 0)
    (r : Fin m) (μ : ℕ →₀ ℕ) (hμ : μ.degree = 3) (hfree : ∀ i ∈ μ.support, ¬ h ∣ i) :
    (prefixDiff (gridSeries m) (sampleMask m P) (sampleMask m Q) (sampleMask m P)
      (sampleMask m Q) (intMask A) (intMask B) r).coeff μ = 0 := by
  apply short_prefix_free_coeff P Q A B hpre r μ hμ hfree
  intro ν hd
  by_cases h : ν.degree = 0
  · have hn := (Finsupp.degree_eq_zero_iff ν).mp h
    subst ν
    exact constantCoeff_prefixDiff_same P Q A B r
  · by_cases h : ν.degree = 1
    · exact h₁ r ν h
    · exact h₂ r ν (by omega)

/-- The restricted prefix data at a specified retained period `h`. The two comparisons
use the same masks; only the cubic coefficients entirely off the retained grid are required. -/
structure RestrictedPrefixAt {m : ℕ} (h : ℕ) (P Q A B : Fin m → ℤ) : Prop where
  /-- The retained spacing is positive. -/
  period_pos : 0 < h
  /-- The shortened sample contains whole retained blocks. -/
  period_dvd : h ∣ m
  /-- The shortened masks agree on retained indices. -/
  grid_eq : ∀ i : Fin m, h ∣ i.val → P i = Q i
  /-- The masks are reflections of one another at free positive indices. -/
  off_grid_rev : ∀ i : Fin m, ∀ _hi0 : 0 < i.val, ¬ h ∣ i.val →
    Q i = P ⟨m - i.val, by omega⟩
  /-- The truncated pin mask still has period `h`. -/
  pin_period : HasCyclicPeriod m A h
  /-- The truncated target mask still has period `h`. -/
  target_period : HasCyclicPeriod m B h
  /-- Cubics vanish whenever all their indices are free. -/
  cubic_free : ∀ r : Fin m, ∀ μ : ℕ →₀ ℕ, μ.degree = 3 →
    (∀ i ∈ μ.support, ¬ h ∣ i) →
    (prefixDiff (gridSeries m) (intMask P) (intMask Q) (intMask P) (intMask Q)
      (intMask A) (intMask B) r).coeff μ = 0

private theorem restricted_hyp_of_projected_prefix {m h : ℕ} (hm : 0 < m) (hh : 0 < h)
    (hhd : h ∣ m) (P Q : Finset ℕ) (A B : Fin m → ℤ)
    (hA : IsBinaryMask A) (hB : IsBinaryMask B)
    (hAp : HasCyclicPeriod m A h) (hBp : HasCyclicPeriod m B h)
    (hS : (SkewRibbonTensor.switchSet m P Q).Nonempty)
    (hgrid : ∀ a < m, h ∣ a → (a ∈ P ↔ a ∈ Q))
    (hoff : ∀ a, 0 < a → a < m → ¬ h ∣ a → (a ∈ Q ↔ m - a ∈ P))
    (hpre : prefixDiff (fun i => zeroRetainedHom h (stepY m P i)) (sampleMask m P)
      (sampleMask m Q) (sampleMask m P) (sampleMask m Q) (intMask A) (intMask B) = 0) :
    RestrictedPrefixHyp m (sampleBits m P) (sampleBits m Q)
      (sampleBits m P) (sampleBits m Q) A B ∧
      RestrictedPrefixAt h (sampleBits m P) (sampleBits m Q) A B := by
  have h₁ := restricted_linear_coeff P Q A B hgrid hpre
  have h₂ := restricted_quadratic_coeff P Q A B hm hA hB hAp hBp hgrid hpre
  have h₃ := restricted_cubic_coeff P Q A B hpre h₁ h₂
  have hAt : RestrictedPrefixAt h (sampleBits m P) (sampleBits m Q) A B := by
    refine ⟨hh, hhd, ?_, ?_, hAp, hBp, ?_⟩
    · intro i hi
      have hpq := hgrid i.val i.isLt hi
      by_cases hi0 : i.val = 0
      · simp [sampleBits, hi0]
      · simp only [sampleBits, ite_eq_right hi0, cutBit]
        by_cases hP : i.val ∈ P <;> simp_all
    · intro i hi0 hifree
      have he := hoff i.val hi0 i.isLt hifree
      rw [sampleBits_pos _ _ _ hi0, sampleBits_pos _ _ _ (by change 0 < m - i.val; omega),
        cutBit, cutBit]
      by_cases hQ : i.val ∈ Q <;> simp_all
    · intro r μ hd hf
      simpa only [intMask_sampleBits] using h₃ r μ hd hf
  refine ⟨⟨hm, sampleBits_binary m P, sampleBits_binary m Q, sampleBits_binary m P,
    sampleBits_binary m Q, hA, hB, sampleBits_zero m P hm, sampleBits_zero m Q hm,
    sampleBits_zero m P hm, sampleBits_zero m Q hm, fun _ => rfl,
    (sampleBits_switchSet m P Q).symm ▸ hS, ?_, ?_, ?_⟩, hAt⟩
  · exact PrefixMode.restricted h hAt.period_pos hAt.period_dvd rfl rfl
      hAt.grid_eq hAt.off_grid_rev hAt.pin_period hAt.target_period hAt.cubic_free
  · intro r μ hd
    simpa only [intMask_sampleBits] using h₁ r μ hd
  · intro r μ hd
    simpa only [intMask_sampleBits] using h₂ r μ hd

end RestrictedRigidityData

section FirstColumnReduction

/-- The selected first-column inventory comparisons in `thm:first-column`. -/
def FirstColumnEq {d m : ℕ} {F : Finset ℕ} {γ : ZMod d → ℤ}
    (N : ℕ) (oc : OrbitChoice d m F γ) (G : Finset ℕ) : Prop :=
  ∀ t ∈ oc.triples, ∀ k, 1 ≤ k → k < m → EntryEq N d t.1 t.2.1 t.2.2 k 0 F G

/-- Necessity in `thm:first-column`: all these entries are inventory coefficients. -/
theorem firstColumnEq_of_ribbon_eq {N d m : ℕ} {F G : Finset ℕ} {γ : ZMod d → ℤ}
    (hN : 0 < N) (hF : IsCutSet N F) (hG : IsCutSet N G)
    (oc : OrbitChoice d m F γ) (heq : ribbon N F = ribbon N G) : FirstColumnEq N oc G := by
  have hmult := (ribbon_eq_iff_mult_eq hN hF hG).mp heq
  intro t ht k hk hkm ν hν hsum
  exact hmult _

/-- The first-column counts give the oriented prefix identity at every chosen triple. -/
theorem prefix_test_of_firstColumnEq {N d m p : ℕ} {F G' : Finset ℕ} {γ : ZMod d → ℤ}
    (hprof : ProfileData N d m p F G' γ) (oc : OrbitChoice d m F γ)
    (hall : AllGridEq N d F G') (h3 : EqThroughThree N F G')
    (hcol : FirstColumnEq N oc G') (t : ℕ × ℕ × ℕ) (ht : t ∈ oc.triples) :
    let P := sampleMask m (sampleCuts d m (orientFirst N d t.2.1 γ F G').1)
    let Q := sampleMask m (sampleCuts d m (orientFirst N d t.2.1 γ F G').2)
    let Pb := sampleMask m (sampleCuts d m (orientSecond N d t.2.1 γ F G').1)
    let Qb := sampleMask m (sampleCuts d m (orientSecond N d t.2.1 γ F G').2)
    let A := if γ (t.1 : ZMod d) = 0 then colMask d m F t.1 else 0
    let B := colMask d m F t.2.2
    prefixDiff (gridSeries m) P Q Pb Qb A B = 0 := by
  obtain ⟨_, _, hr, _, hchoice⟩ := oc.valid t ht
  exact lem_prefix_of_inventory hprof hall hchoice hr (hcol t ht) h3

/-- Once the least column period divides the switch gcd, all nonretained sample bits agree. -/
theorem sample_agree_off_column_period {d m : ℕ} {F G' : Finset ℕ}
    (hLg : leastColPeriod d m F ∣
      SkewRibbonTensor.switchGcd m (sampleCuts d m F) (sampleCuts d m G')) :
    ∀ k < m, ¬ leastColPeriod d m F ∣ k →
      (k ∈ sampleCuts d m G' ↔ k ∈ sampleCuts d m F) := by
  intro k hk hnd
  set P := sampleCuts d m F
  set Q := sampleCuts d m G'
  have hk0 : 0 < k := Nat.pos_of_ne_zero fun h => hnd (h ▸ dvd_zero _)
  by_cases heq : k ∈ Q ↔ k ∈ P
  · exact heq
  · have hs : k ∈ SkewRibbonTensor.switchSet m P Q :=
      SkewRibbonTensor.mem_switchSet.mpr ⟨hk0, hk, fun he => heq (Iff.of_eq he.symm)⟩
    exact (hnd (hLg.trans ((Nat.gcd_dvd_right _ _).trans (Finset.gcd_dvd hs)))).elim

/-- The factor-construction step of `thm:first-column`: if the shortening alternative has been
excluded, every supported shift preserves the off-grid columns, and the ribbons are equal. -/
theorem ribbon_eq_of_no_shortening {N d m p : ℕ} {F G G' : Finset ℕ} {γ : ZMod d → ℤ}
    (hG : IsCutSet N G) (horient : G' = G ∨ G' = revCuts N G)
    (hprof : ProfileData N d m p F G' γ) (hall : AllGridEq N d F G')
    (hLg : leastColPeriod d m F ∣
      SkewRibbonTensor.switchGcd m (sampleCuts d m F) (sampleCuts d m G'))
    (hno : ∀ k < m, ¬ ShorteningWitness m (leastColPeriod d m F)
      (sampleCuts d m F) (sampleCuts d m G') k) : ribbon N F = ribbon N G := by
  have hm : 0 < m := by have := hprof.three_m; omega
  have hd : 0 < d := by have := hprof.three_d; omega
  have hN : 0 < N := hprof.N_eq ▸ Nat.mul_pos hd hm
  have hp := leastColPeriod_isColPeriod (d := d) F hm
  have hpres : ∀ a, IsSupported m (sampleCuts d m F) (sampleCuts d m G') a →
      PreservesAllCols d m F a := by
    intro a ha c hc0 hcd j hj
    have hsupp := stepR_ne_zero_of_sampleR_ne_zero _ _ ⟨a, ha.1⟩ ha.2.2
    have haL := dvd_of_stepR_ne_zero_of_no_shortening (sample_agree_off_column_period hLg)
      hno ha.1 hsupp
    have hperiod : HasCyclicPeriod m (fun i => colBit d F c i.val) (leastColPeriod d m F) :=
      fun _ i => hp.2 c hc0 hcd i.val i.isLt
    have hh := period_at_multiple hperiod ⟨j + a, hj⟩ ⟨j, by omega⟩
      (by change j ≤ j + a; omega) (by simpa using haL)
    exact sub_eq_zero.mpr hh
  obtain ⟨_, _, _, _, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, _, heq⟩ :=
    common_inner_of_no_supported_change hprof hall hpres
  rcases horient with rfl | rfl
  · exact heq
  · exact heq.trans (ribbon_revCuts hN hG)

end FirstColumnReduction

section FullRigidityData

private theorem orbitPinMask_binary (d m : ℕ) (F : Finset ℕ) (γ : ZMod d → ℤ)
    (t : ℕ × ℕ × ℕ) : IsBinaryMask (orbitPinMask d m F γ t) := by
  intro i
  unfold orbitPinMask
  split_ifs
  · exact cutBit_eq_zero_or_one F _
  · exact Or.inl rfl

private theorem orbitTargetMask_binary (d m : ℕ) (F : Finset ℕ) (t : ℕ × ℕ × ℕ) :
    IsBinaryMask (orbitTargetMask d m F t) := fun _ => cutBit_eq_zero_or_one F _

private theorem firstColumn_oriented_prefix {N d m p : ℕ} {F G' : Finset ℕ} {γ : ZMod d → ℤ}
    (hprof : ProfileData N d m p F G' γ) (oc : OrbitChoice d m F γ)
    (hall : AllGridEq N d F G') (h3 : EqThroughThree N F G')
    (hcol : FirstColumnEq N oc G') (t : {t // t ∈ oc.triples}) :
    let S₁ := orientFirst N d t.val.2.1 γ F G'
    let S₂ := orientSecond N d t.val.2.1 γ F G'
    prefixDiff (gridSeries m) (sampleMask m (sampleCuts d m S₁.1))
      (sampleMask m (sampleCuts d m S₁.2)) (sampleMask m (sampleCuts d m S₂.1))
      (sampleMask m (sampleCuts d m S₂.2)) (intMask (orbitPinMask d m F γ t.val))
      (intMask (orbitTargetMask d m F t.val)) = 0 := by
  intro S₁ S₂
  rw [intMask_orbitPinMask, intMask_orbitTargetMask]
  exact prefix_test_of_firstColumnEq hprof oc hall h3 hcol t.val t.property

private theorem full_rigidity_of_firstColumnEq {N d m p : ℕ} {F G' : Finset ℕ} {γ : ZMod d → ℤ}
    (hprof : ProfileData N d m p F G' γ) (oc : OrbitChoice d m F γ)
    (hall : AllGridEq N d F G') (h3 : EqThroughThree N F G') (hcol : FirstColumnEq N oc G')
    (t : {t // t ∈ oc.triples}) :
    let S₁ := orientFirst N d t.val.2.1 γ F G'
    let S₂ := orientSecond N d t.val.2.1 γ F G'
    RestrictedPrefixHyp m (sampleBits m (sampleCuts d m S₁.1))
      (sampleBits m (sampleCuts d m S₁.2)) (sampleBits m (sampleCuts d m S₂.1))
      (sampleBits m (sampleCuts d m S₂.2)) (orbitPinMask d m F γ t.val)
      (orbitTargetMask d m F t.val) := by
  have hm : 0 < m := by have := hprof.three_m; omega
  let P := sampleCuts d m F
  let Q := sampleCuts d m G'
  have hP : IsCutSet m P := sampleCuts_isCutSet d m F
  have hQ : IsCutSet m Q := sampleCuts_isCutSet d m G'
  have h3s := sample_eqThroughThree hprof hall
  obtain ⟨hg, hS, _, _, _⟩ := switchGcd_eq_p_div_d hprof
  have hdisc := sampleBits_disc_support hprof h3s
  have hpre := firstColumn_oriented_prefix hprof oc hall h3 hcol t
  have hA := orbitPinMask_binary d m F γ t.val
  have hB := orbitTargetMask_binary d m F t.val
  by_cases hv : γ (t.val.2.1 : ZMod d) = 1
  · simp only [orientFirst, orientSecond, ite_eq_left hv,
      sampleCuts_revCuts hprof.N_eq hprof.hG', sampleCuts_revCuts hprof.N_eq hprof.hF] at hpre ⊢
    have hg' : SkewRibbonTensor.switchGcd m P Q = p / d := hg
    exact full_hyp_of_sample_prefix hm hP hQ h3s hS (fun a ha => hg'.symm ▸ hdisc a ha)
      hA hB hpre
  · simp only [orientFirst, orientSecond, ite_eq_right hv,
      sampleCuts_revCuts hprof.N_eq hprof.hG', sampleCuts_revCuts hprof.N_eq hprof.hF] at hpre ⊢
    have hSrev := sampleBits_reversed_switchSet hm hP hQ h3s
    have hgrev : SkewRibbonTensor.switchGcd m (revCuts m Q) (revCuts m P) = p / d := by
      unfold SkewRibbonTensor.switchGcd
      rw [hSrev]
      exact hg
    have hprev := full_hyp_of_sample_prefix hm (revCuts_isCutSet hQ) (revCuts_isCutSet hP)
      (sample_reversed_h3 hm hP hQ h3s) (hSrev.symm ▸ hS)
      (fun a ha => by
        rw [revCuts_revCuts hP, sampleBits_reversed_discSet] at ha
        rw [hgrev]
        exact hdisc a ha) hA hB
    rw [revCuts_revCuts hP, revCuts_revCuts hQ] at hprev
    exact hprev hpre

private theorem oriented_sample_switchGcd {N d m p : ℕ} {F G' : Finset ℕ} {γ : ZMod d → ℤ}
    (hprof : ProfileData N d m p F G' γ) (hall : AllGridEq N d F G') (t : ℕ × ℕ × ℕ) :
    let S := orientFirst N d t.2.1 γ F G'
    switchGcd m (sampleBits m (sampleCuts d m S.1)) (sampleBits m (sampleCuts d m S.2)) =
      p / d := by
  have hm : 0 < m := by have := hprof.three_m; omega
  let P := sampleCuts d m F
  let Q := sampleCuts d m G'
  have hP : IsCutSet m P := sampleCuts_isCutSet d m F
  have hQ : IsCutSet m Q := sampleCuts_isCutSet d m G'
  have hg := (switchGcd_eq_p_div_d hprof).1
  by_cases hv : γ (t.2.1 : ZMod d) = 1
  · simpa only [orientFirst, ite_eq_left hv, sampleBits_switchGcd] using hg
  · simp only [orientFirst, ite_eq_right hv, sampleCuts_revCuts hprof.N_eq hprof.hG',
      sampleCuts_revCuts hprof.N_eq hprof.hF, sampleBits_switchGcd]
    unfold SkewRibbonTensor.switchGcd
    rw [sampleBits_reversed_switchSet hm hP hQ (sample_eqThroughThree hprof hall)]
    exact hg

end FullRigidityData

section ShorteningData

private theorem orbitPinMask_period {d m h : ℕ} {F : Finset ℕ} {γ : ZMod d → ℤ}
    (oc : OrbitChoice d m F γ)
    (hp : IsColPeriod d m F h) (t : {t // t ∈ oc.triples}) :
    HasCyclicPeriod m (orbitPinMask d m F γ t.val) h := by
  intro hm i
  have hchoice := (oc.valid t.val t.property).2.2.2.2
  have hud : t.val.1 < d := by have := hchoice.2.2.1; have := hchoice.2.2.2.1; omega
  by_cases hu : γ (t.val.1 : ZMod d) = 0
  · simpa only [orbitPinMask, ite_eq_left hu] using hp.2 t.val.1 hchoice.1 hud i.val i.isLt
  · simp [orbitPinMask, hu]

private theorem orbitTargetMask_period {d m h : ℕ} {F : Finset ℕ} {γ : ZMod d → ℤ}
    (oc : OrbitChoice d m F γ) (hp : IsColPeriod d m F h) (t : {t // t ∈ oc.triples}) :
    HasCyclicPeriod m (orbitTargetMask d m F t.val) h := by
  intro hm i
  obtain ⟨hr0, hrd, _, _, _⟩ := oc.valid t.val t.property
  exact hp.2 t.val.2.2 hr0 hrd i.val i.isLt

private theorem source_rev_agree_off_period {N d m p : ℕ} {F G' : Finset ℕ} {γ : ZMod d → ℤ}
    (hprof : ProfileData N d m p F G' γ) (hall : AllGridEq N d F G')
    (hLg : leastColPeriod d m F ∣ p / d) :
    ∀ i < m, ¬ leastColPeriod d m F ∣ i →
      (i ∈ sampleCuts d m F ↔ i ∈ revCuts m (sampleCuts d m G')) := by
  intro i hi hfree
  have hi0 : 0 < i := Nat.pos_of_ne_zero fun hf => hfree (hf ▸ dvd_zero _)
  by_contra hn
  have hs : i ∈ discSet (sampleBits m (sampleCuts d m F))
      (sampleBits m (revCuts m (sampleCuts d m G'))) := by
    refine mem_discSet_iff.mpr ⟨hi0, hi, ?_⟩
    rw [tau_of_lt hi, sampleBits_pos _ _ _ hi0, sampleBits_pos _ _ _ hi0]
    by_cases hP : i ∈ sampleCuts d m F <;>
      by_cases hQ : i ∈ revCuts m (sampleCuts d m G') <;> simp_all [cutBit]
  exact hfree (hLg.trans (sampleBits_disc_support hprof (sample_eqThroughThree hprof hall) i hs))

private theorem projected_shortening_firstColumn {N d m p l : ℕ} {F G' : Finset ℕ} {γ : ZMod d → ℤ}
    (hprof : ProfileData N d m p F G' γ) (oc : OrbitChoice d m F γ)
    (hall : AllGridEq N d F G') (h3 : EqThroughThree N F G') (hcol : FirstColumnEq N oc G')
    (hLg : leastColPeriod d m F ∣ p / d)
    (hl : ShorteningWitness m (leastColPeriod d m F) (sampleCuts d m F) (sampleCuts d m G') l)
    (hmin : ∀ a < l, ¬ ShorteningWitness m (leastColPeriod d m F)
      (sampleCuts d m F) (sampleCuts d m G') a)
    (t : {t // t ∈ oc.triples}) :
    let h := leastColPeriod d m F
    let n := m - l
    let Ps := shortP m h l (sampleCuts d m F) (sampleCuts d m G')
    let Qs := shortQ m l (sampleCuts d m G')
    let As := intMask (fun i => orbitPinMask d m F γ t.val (i.castLE (Nat.sub_le m l)))
    let Bs := intMask (fun i => orbitTargetMask d m F t.val (i.castLE (Nat.sub_le m l)))
    prefixDiff (fun i => zeroRetainedHom h (stepY n Ps i))
      (sampleMask n Ps) (sampleMask n Qs) (sampleMask n Ps) (sampleMask n Qs) As Bs = 0 := by
  let h := leastColPeriod d m F
  let P := sampleCuts d m F
  let Q := sampleCuts d m G'
  let A := orbitPinMask d m F γ t.val
  let B := orbitTargetMask d m F t.val
  have hm : 0 < m := by have := hprof.three_m; omega
  have hd : 0 < d := by have := hprof.three_d; omega
  have hAgr : ∀ a < m, ¬ h ∣ a → (a ∈ Q ↔ a ∈ P) :=
    sample_agree_off_column_period (by rwa [show SkewRibbonTensor.switchGcd m P Q = p / d
      from (switchGcd_eq_p_div_d hprof).1])
  have hpre := firstColumn_oriented_prefix hprof oc hall h3 hcol t
  have hPer := leastColPeriod_isColPeriod (d := d) F hm
  have hA := orbitPinMask_period oc hPer t
  have hB := orbitTargetMask_period oc hPer t
  have hrev := sampleR_eq_rev hd hm hprof.N_eq hprof.hF hprof.hG' hall
  have hAgr' := source_rev_agree_off_period hprof hall hLg
  by_cases hv : γ (t.val.2.1 : ZMod d) = 1
  · simp only [orientFirst, orientSecond, ite_eq_left hv, sampleCuts_revCuts hprof.N_eq hprof.hG',
      sampleCuts_revCuts hprof.N_eq hprof.hF] at hpre
    exact projected_prefixDiff_shortening hl hmin hAgr hA hB P Q (revCuts m Q) (revCuts m P)
      (fun _ _ _ => Iff.rfl) hAgr' (stepRatio_pair P Q) (stepRatio_reversed_pair hrev)
      (map_prefixDiff_step P P Q (revCuts m Q) (revCuts m P) A B hpre)
  · simp only [orientFirst, orientSecond, ite_eq_right hv, sampleCuts_revCuts hprof.N_eq hprof.hG',
      sampleCuts_revCuts hprof.N_eq hprof.hF] at hpre
    exact projected_prefixDiff_shortening hl hmin hAgr hA hB (revCuts m Q) (revCuts m P) P Q
      hAgr' (fun _ _ _ => Iff.rfl) (stepRatio_reversed_pair hrev) (stepRatio_pair P Q)
      (map_prefixDiff_step P (revCuts m Q) (revCuts m P) P Q A B hpre)

private theorem short_sample_has_switch_set {m h l : ℕ} {P Q : Finset ℕ}
    (hl : ShorteningWitness m h P Q l) (hdl : h ∣ l)
    (hagree : ∀ a < m, ¬ h ∣ a → (a ∈ Q ↔ a ∈ P)) :
    (SkewRibbonTensor.switchSet (m - l) (shortP m h l P Q) (shortQ m l Q)).Nonempty := by
  obtain ⟨i, hi0, hi, _, hne⟩ := short_sample_has_switch hl hdl hagree
  refine ⟨i, SkewRibbonTensor.mem_switchSet.mpr ⟨hi0, hi, ?_⟩⟩
  exact fun heq => hne (Iff.of_eq heq)

private theorem shortened_switchGcd_not_dvd {m h l : ℕ} {P Q : Finset ℕ}
    (hl : ShorteningWitness m h P Q l) (hdl : h ∣ l)
    (hagree : ∀ a < m, ¬ h ∣ a → (a ∈ Q ↔ a ∈ P)) :
    ¬ h ∣ SkewRibbonTensor.switchGcd (m - l) (shortP m h l P Q) (shortQ m l Q) := by
  obtain ⟨i, hi0, hi, hfree, hne⟩ := short_sample_has_switch hl hdl hagree
  have hs : i ∈ SkewRibbonTensor.switchSet (m - l) (shortP m h l P Q) (shortQ m l Q) :=
    SkewRibbonTensor.mem_switchSet.mpr ⟨hi0, hi, fun he => hne (Iff.of_eq he)⟩
  exact fun hg => hfree (hg.trans ((Nat.gcd_dvd_right _ _).trans (Finset.gcd_dvd hs)))

private theorem sample_reflection_off_period {N d m p : ℕ} {F G' : Finset ℕ} {γ : ZMod d → ℤ}
    (hprof : ProfileData N d m p F G' γ) (hLg : leastColPeriod d m F ∣ p / d) :
    ∀ i, 0 < i → i < m → ¬ leastColPeriod d m F ∣ i →
      (i ∈ sampleCuts d m G' ↔ m - i ∈ sampleCuts d m F) := by
  intro i hi him hf
  have he := (sample_profile_agree hprof hi him (fun hg => hf (hLg.trans hg))).2
  by_cases hp : m - i ∈ sampleCuts d m F <;>
    by_cases hq : i ∈ sampleCuts d m G' <;> simp_all [cutBit]

/-- `lem:shortening`: at the least retained witness the shortened samples satisfy the
restricted rigidity hypotheses. The switch set is nonempty and no switch is retained. -/
theorem lem_shortening {N d m p l : ℕ} {F G' : Finset ℕ} {γ : ZMod d → ℤ}
    (hprof : ProfileData N d m p F G' γ) (oc : OrbitChoice d m F γ)
    (hall : AllGridEq N d F G') (h3 : EqThroughThree N F G') (hcol : FirstColumnEq N oc G')
    (hLg : leastColPeriod d m F ∣ p / d)
    (hl : ShorteningWitness m (leastColPeriod d m F) (sampleCuts d m F) (sampleCuts d m G') l)
    (hmin : ∀ a < l, ¬ ShorteningWitness m (leastColPeriod d m F)
      (sampleCuts d m F) (sampleCuts d m G') a)
    (t : {t // t ∈ oc.triples}) :
    let h := leastColPeriod d m F
    let n := m - l
    let Ps := shortP m h l (sampleCuts d m F) (sampleCuts d m G')
    let Qs := shortQ m l (sampleCuts d m G')
    let As := fun i => orbitPinMask d m F γ t.val (i.castLE (Nat.sub_le m l))
    let Bs := fun i => orbitTargetMask d m F t.val (i.castLE (Nat.sub_le m l))
    RestrictedPrefixHyp n (sampleBits n Ps) (sampleBits n Qs) (sampleBits n Ps) (sampleBits n Qs)
      As Bs ∧ RestrictedPrefixAt h (sampleBits n Ps) (sampleBits n Qs) As Bs ∧
        ∀ a ∈ SkewRibbonTensor.switchSet n Ps Qs, ¬ h ∣ a := by
  let h := leastColPeriod d m F
  let n := m - l
  let hnm := Nat.sub_le m l
  let P := sampleCuts d m F
  let Q := sampleCuts d m G'
  let Ps := shortP m h l P Q
  let Qs := shortQ m l Q
  let A := orbitPinMask d m F γ t.val
  let B := orbitTargetMask d m F t.val
  have hn : 0 < n := by obtain ⟨j, hj, hjm, _, _⟩ := hl.2.2; dsimp [n]; omega
  have hm : 0 < m := hn.trans_le hnm
  have hp := leastColPeriod_isColPeriod (d := d) F hm
  have hhm := leastColPeriod_dvd_m (d := d) F hm
  obtain ⟨lam, hret, hw, _, _⟩ := exists_retained_monomial_of_witness hl
  have hdl : h ∣ l := hw ▸ dvd_stepWeight_of_retPart_eq_self hret
  have hhn : h ∣ n := Nat.dvd_sub hhm hdl
  have hagree : ∀ k < m, ¬ h ∣ k → (k ∈ Q ↔ k ∈ P) :=
    sample_agree_off_column_period ((switchGcd_eq_p_div_d hprof).1.symm ▸ hLg)
  have hA := orbitPinMask_period oc hp t
  have hB := orbitTargetMask_period oc hp t
  have hAr := (hasCyclicPeriod_truncate_iff (p := h) hn hnm hp.1 hhm hhn hA).mpr hA
  have hBr := (hasCyclicPeriod_truncate_iff (p := h) hn hnm hp.1 hhm hhn hB).mpr hB
  have hpre := projected_shortening_firstColumn hprof oc hall h3 hcol hLg hl hmin t
  obtain ⟨hPrefix, hAt⟩ := restricted_hyp_of_projected_prefix hn hp.1 hhn Ps Qs
    (fun i => A (i.castLE hnm)) (fun i => B (i.castLE hnm))
    (fun i => orbitPinMask_binary d m F γ t.val (i.castLE hnm))
    (fun i => orbitTargetMask_binary d m F t.val (i.castLE hnm)) hAr hBr
    (short_sample_has_switch_set hl hdl hagree)
    (fun _ _ hi => short_sample_agree_on_grid _ _ hi)
    (fun _ hi him hf => short_sample_reflection hi him hf hhm hdl
      (sample_reflection_off_period hprof hLg)) hpre
  refine ⟨hPrefix, hAt, ?_⟩
  intro a ha hd
  exact (SkewRibbonTensor.mem_switchSet.mp ha).2.2
    (propext (short_sample_agree_on_grid P Q hd))

end ShorteningData

section FirstColumn

private theorem firstColumn_period_dvd_switchGcd {N d m p : ℕ}
    {F G' : Finset ℕ} {γ : ZMod d → ℤ}
    (hprof : ProfileData N d m p F G' γ) (oc : OrbitChoice d m F γ)
    (hall : AllGridEq N d F G') (h3 : EqThroughThree N F G') (hcol : FirstColumnEq N oc G') :
    leastColPeriod d m F ∣ p / d := by
  have hm : 0 < m := by have := hprof.three_m; omega
  have hg := (switchGcd_eq_p_div_d hprof).1
  have hg0 : 0 < p / d := hg ▸ Nat.gcd_pos_of_pos_left _ hm
  let I := {t // t ∈ oc.triples}
  let S₁ (t : I) := orientFirst N d t.val.2.1 γ F G'
  let S₂ (t : I) := orientSecond N d t.val.2.1 γ F G'
  have hB (t : I) : HasCyclicPeriod m (orbitTargetMask d m F t.val) (p / d) :=
    lem_rigidity
      (P := fun t : I => sampleBits m (sampleCuts d m (S₁ t).1))
      (Q := fun t : I => sampleBits m (sampleCuts d m (S₁ t).2))
      (Pb := fun t : I => sampleBits m (sampleCuts d m (S₂ t).1))
      (Qb := fun t : I => sampleBits m (sampleCuts d m (S₂ t).2))
      (fun t => full_rigidity_of_firstColumnEq hprof oc hall h3 hcol t)
      (fun t => oriented_sample_switchGcd hprof hall t.val) (orbitPinMask_relation hprof oc) t
  exact leastColPeriod_dvd_of_isColPeriod hm (isColPeriod_of_periodic_targets hprof oc hg0 hB)

private theorem no_shortening_of_firstColumnEq {N d m p : ℕ}
    {F G' : Finset ℕ} {γ : ZMod d → ℤ}
    (hprof : ProfileData N d m p F G' γ) (oc : OrbitChoice d m F γ)
    (hall : AllGridEq N d F G') (h3 : EqThroughThree N F G') (hcol : FirstColumnEq N oc G')
    (hLg : leastColPeriod d m F ∣ p / d) :
    ∀ k, ¬ ShorteningWitness m (leastColPeriod d m F) (sampleCuts d m F) (sampleCuts d m G') k := by
  let h := leastColPeriod d m F
  let P := sampleCuts d m F
  let Q := sampleCuts d m G'
  intro k hk
  classical
  let ex : ∃ l, ShorteningWitness m h P Q l := ⟨k, hk⟩
  let l := Nat.find ex
  have hl : ShorteningWitness m h P Q l := Nat.find_spec ex
  have hmin : ∀ a < l, ¬ ShorteningWitness m h P Q a := fun _ ha => Nat.find_min ex ha
  let n := m - l
  let hnm := Nat.sub_le m l
  let Ps := shortP m h l P Q
  let Qs := shortQ m l Q
  let g' := switchGcd n (sampleBits n Ps) (sampleBits n Qs)
  let I := {t // t ∈ oc.triples}
  have hn : 0 < n := by obtain ⟨j, hj, hjm, _, _⟩ := hl.2.2; dsimp [n]; omega
  have hm : 0 < m := hn.trans_le hnm
  have hg0 : 0 < g' := Nat.gcd_pos_of_pos_left _ hn
  have hhm : h ∣ m := leastColPeriod_dvd_m (d := d) F hm
  have hp := leastColPeriod_isColPeriod (d := d) F hm
  obtain ⟨lam, hret, hw, _, _⟩ := exists_retained_monomial_of_witness hl
  have hdl : h ∣ l := hw ▸ dvd_stepWeight_of_retPart_eq_self hret
  have hhn : h ∣ n := Nat.dvd_sub hhm hdl
  have hB t := orbitTargetMask_period oc hp t
  have hBs (t : I) :
      HasCyclicPeriod n (fun i => orbitTargetMask d m F t.val (i.castLE hnm)) g' :=
    lem_rigidity (P := fun _ : I => sampleBits n Ps) (Q := fun _ : I => sampleBits n Qs)
      (Pb := fun _ : I => sampleBits n Ps) (Qb := fun _ : I => sampleBits n Qs)
      (fun t => (lem_shortening hprof oc hall h3 hcol hLg hl hmin t).1) (fun _ => rfl)
      (orbitPinMask_truncate_relation hprof oc hnm hp.1 hhm hhn hB) t
  have hB' (t : I) : HasCyclicPeriod m (orbitTargetMask d m F t.val) g' :=
    (hasCyclicPeriod_truncate_iff hn hnm hp.1 hhm hhn (hB t)).mp (hBs t)
  have hcontr := leastColPeriod_dvd_of_isColPeriod hm
    (isColPeriod_of_periodic_targets hprof oc hg0 hB')
  have hagree : ∀ a < m, ¬ h ∣ a → (a ∈ Q ↔ a ∈ P) :=
    sample_agree_off_column_period ((switchGcd_eq_p_div_d hprof).1.symm ▸ hLg)
  apply shortened_switchGcd_not_dvd hl hdl hagree
  rw [← sampleBits_switchGcd n Ps Qs]
  exact hcontr

/-- `thm:first-column`: under the profile, the three-part agreement and the all-grid
agreement, testing the chosen first columns is equivalent to equality of ribbon Schur functions. -/
theorem thm_first_column {N d m p : ℕ} {F G G' : Finset ℕ} {γ : ZMod d → ℤ}
    (hG : IsCutSet N G) (horient : G' = G ∨ G' = revCuts N G)
    (hprof : ProfileData N d m p F G' γ) (oc : OrbitChoice d m F γ)
    (hall : AllGridEq N d F G) (h3 : EqThroughThree N F G) :
    ribbon N F = ribbon N G ↔ FirstColumnEq N oc G := by
  have hm : 0 < m := by have := hprof.three_m; omega
  have hd : 0 < d := by have := hprof.three_d; omega
  have hN : 0 < N := hprof.N_eq ▸ Nat.mul_pos hd hm
  refine ⟨firstColumnEq_of_ribbon_eq hN hprof.hF hG oc, ?_⟩
  intro hcol
  have hall' : AllGridEq N d F G' := fun lam hp hs => by
    rw [mult_eq_of_eq_or_rev hN hG horient]
    exact hall lam hp hs
  have h3' : EqThroughThree N F G' := fun lam h => by
    rw [mult_eq_of_eq_or_rev hN hG horient]
    exact h3 lam h
  have hcol' : FirstColumnEq N oc G' := fun t ht k hk hkm ν hν hsum => by
    rw [mult_eq_of_eq_or_rev hN hG horient]
    exact hcol t ht k hk hkm ν hν hsum
  have hLg := firstColumn_period_dvd_switchGcd hprof oc hall' h3' hcol'
  have hno := no_shortening_of_firstColumnEq hprof oc hall' h3' hcol' hLg
  exact ribbon_eq_of_no_shortening hG horient hprof hall'
    ((switchGcd_eq_p_div_d hprof).1.symm ▸ hLg) (fun k _ => hno k)

end FirstColumn

end SkewRibbonTensor.FirstColumn
