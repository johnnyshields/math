/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.MultipleFlatLinks

/-!
# Chain differentiation along the coarse images

Let `y_i` be the original coarse images at the pivot letters `pivot i`, a strictly increasing list
of letters above the selected span with `pivot i = coarse i · p + w`.  For an element `x` of the
residue, the coarse partial derivatives `∂_{y_i} x` are the unique coefficients `v_i` with
`∂_{pivot j} x = ∑_i v_i ∂_{pivot j} y_i` for every pivot `j`: the Jacobian of the coarse images
in the pivot letters is lower triangular with the nonzero leading coefficients on its diagonal.
If `x` is killed by every spectator fixing the coarse images, then for a raw `s` below all the
pivots the derivative `∂_s x` is `∑_i v_i ∂_s y_i`.
-/

open scoped BigOperators Matrix

namespace SkewRestorationBash

open SkewCornerDescent.Matrix SkewCornerDescent.Matrix.SelectedCoordinate
open MvPolynomial CornerGluing

variable {Y : Diagram} {hY : IsConnectedSkew Y} (c : SelectedCoordinate Y hY)

/-- The coarse partial derivatives of `x` along a pivot list: the coefficients `v` expressing the
derivative of `x` at each pivot letter through the derivatives of the coarse images. -/
def IsCoarseGradient (ω : MarkedInner) (hω : ω.IsLegal) {n : ℕ} (pivot coarse : Fin n → ℕ+)
    (hpiv : ∀ i, c.top < pivot i) (x : OtherField c.top) (v : Fin n → OtherField c.top) : Prop :=
  ∀ j, residueGeneratorDeriv c.top ⟨pivot j, ne_of_gt (hpiv j)⟩ x =
    ∑ i, v i * residueGeneratorDeriv c.top ⟨pivot j, ne_of_gt (hpiv j)⟩
      (c.residueMap (ω.modifiedGenerator hω (coarse i)))

/-- The Jacobian of the coarse images in the pivot letters is lower triangular with the leading
coefficients on its diagonal, so every `x` has coarse partial derivatives. -/
theorem exists_coarse_gradient {ω : MarkedInner} (hω : ω.IsLegal) (hp : ω.period ≤ (c.top : ℤ))
    {n : ℕ} (pivot coarse : Fin n → ℕ+) (hpiv : ∀ i, c.top < pivot i)
    (hpivot : StrictMono pivot)
    (hphase : ∀ i, (pivot i : ℤ) = (coarse i : ℤ) * ω.period + ω.width)
    (x : OtherField c.top) : ∃ v, IsCoarseGradient c ω hω pivot coarse hpiv x v := by
  classical
  let A : Matrix (Fin n) (Fin n) (OtherField c.top) := fun i j =>
    residueGeneratorDeriv c.top ⟨pivot j, ne_of_gt (hpiv j)⟩
      (c.residueMap (ω.modifiedGenerator hω (coarse i)))
  have hA (i j : Fin n) : A i j = c.residueMap (pderiv (pivot j) (ω.modifiedGenerator hω (coarse i))) :=
    residueGeneratorDeriv_residueMap c _ (hpiv j) _
  have htri : A.IsLowerTriangular := by
    intro i j hij
    rw [hA]
    have hz : pderiv (pivot j) (ω.modifiedGenerator hω (coarse i)) = 0 := by
      apply pderiv_eq_zero_of_notMem_vars
      intro hmem
      have he := hω.modifiedGenerator_var_le (coarse i) (pivot j) hmem
      rw [← hphase i] at he
      have hlt : (pivot i : ℤ) < (pivot j : ℤ) := by exact_mod_cast hpivot hij
      omega
    rw [hz, map_zero]
  have hdiag (i : Fin n) : A i i ≠ 0 := by
    rw [hA]
    exact rowProbeLead_ne_zero c hω hp (coarse i) (pivot i) (hphase i)
  have hdet : IsUnit A.transpose.det := by
    rw [Matrix.det_transpose, isUnit_iff_ne_zero, Matrix.det_of_isLowerTriangular A htri]
    exact Finset.prod_ne_zero_iff.mpr (fun i _ => hdiag i)
  let u : Fin n → OtherField c.top := fun j =>
    residueGeneratorDeriv c.top ⟨pivot j, ne_of_gt (hpiv j)⟩ x
  refine ⟨A.transpose⁻¹ *ᵥ u, fun j => ?_⟩
  have h := congrFun (Matrix.mul_nonsing_inv A.transpose hdet) j
  have hv : A.transpose *ᵥ (A.transpose⁻¹ *ᵥ u) = u := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A.transpose hdet, Matrix.one_mulVec]
  have := congrFun hv j
  change ∑ i, A i j * (A.transpose⁻¹ *ᵥ u) i = u j at this
  calc residueGeneratorDeriv c.top ⟨pivot j, ne_of_gt (hpiv j)⟩ x = u j := rfl
    _ = ∑ i, A i j * (A.transpose⁻¹ *ᵥ u) i := this.symm
    _ = _ := Finset.sum_congr rfl fun i _ => mul_comm _ _

/-- The compensated spectator with driver `s` and the pivot list, evaluated on a function. -/
theorem protected_spectator_expand {n : ℕ} (s : ℕ+) (hs : c.top < s) (pivot : Fin n → ℕ+)
    (hpiv : ∀ i, c.top < pivot i) (w : Fin n → OtherField c.top) (f : OtherField c.top) :
    protectedResidueSpectator c (fun i : Option (Fin n) => i.elim s pivot)
        (fun i => i.rec hs hpiv) (fun j => j.elim 1 w) f =
      residueGeneratorDeriv c.top ⟨s, ne_of_gt hs⟩ f +
        ∑ j, w j * residueGeneratorDeriv c.top ⟨pivot j, ne_of_gt (hpiv j)⟩ f := by
  rw [protectedResidueSpectator_apply, Fintype.sum_option]
  simp only [Option.elim_none, Option.elim_some, one_mul]

/-- **Chain differentiation of a spectator-flat element.**  If `x` is killed by every protected
spectator fixing the coarse images through `M₀`, and the pivot list covers every such image
at or above the driver, then for a raw `s` below every pivot, `∂_s x = ∑_i v_i ∂_s y_i` with `v`
the coarse partial derivatives of `x`. -/
theorem flat_chain_derivative {ω : MarkedInner} (hω : ω.IsLegal) (hp : ω.period ≤ (c.top : ℤ))
    {n : ℕ} (pivot coarse : Fin n → ℕ+) (hpivot : StrictMono pivot)
    (hphase : ∀ i, (pivot i : ℤ) = (coarse i : ℤ) * ω.period + ω.width)
    (s : ℕ+) (hs : c.top < s) (hlater : ∀ i, s < pivot i)
    {M₀ : ℕ} (hcover : ∀ m : ℕ+, (m : ℕ) ≤ M₀ →
      (∃ i, coarse i = m) ∨ (m : ℤ) * ω.period + ω.width < s)
    (x : OtherField c.top) (hflat : SpectatorFlat c ω hω M₀ x)
    (v : Fin n → OtherField c.top)
    (hv : IsCoarseGradient c ω hω pivot coarse (fun i => hs.trans (hlater i)) x v) :
    residueGeneratorDeriv c.top ⟨s, ne_of_gt hs⟩ x =
      ∑ i, v i * residueGeneratorDeriv c.top ⟨s, ne_of_gt hs⟩
        (c.residueMap (ω.modifiedGenerator hω (coarse i))) := by
  classical
  have hpiv : ∀ i, c.top < pivot i := fun i => hs.trans (hlater i)
  obtain ⟨w, hw⟩ := protected_residue_spectator_exists c hω hp s hs coarse pivot hpivot hlater
    hphase
  let index : Option (Fin n) → ℕ+ := fun i => i.elim s pivot
  have hindex : ∀ i, c.top < index i := fun i => i.rec hs hpiv
  let wt : Option (Fin n) → OtherField c.top := fun j => j.elim 1 w
  have hfix : ∀ m : ℕ+, (m : ℕ) ≤ M₀ →
      protectedResidueSpectator c index hindex wt (c.residueMap (ω.modifiedGenerator hω m)) = 0 := by
    intro m hm
    rcases hcover m hm with ⟨i, rfl⟩ | hbef
    · exact hw i
    · apply protected_residue_spectator_fixes_earlier_coarse c hω m index hindex wt
      intro i
      rcases i with _ | j
      · exact hbef
      · change (m : ℤ) * ω.period + ω.width < ((pivot j : ℕ+) : ℤ)
        have : (s : ℤ) < pivot j := by exact_mod_cast hlater j
        omega
  have hδx := hflat index hindex wt hfix
  have hδy : ∀ i, residueGeneratorDeriv c.top ⟨s, ne_of_gt hs⟩
        (c.residueMap (ω.modifiedGenerator hω (coarse i))) +
      ∑ j, w j * residueGeneratorDeriv c.top ⟨pivot j, ne_of_gt (hpiv j)⟩
        (c.residueMap (ω.modifiedGenerator hω (coarse i))) = 0 := by
    intro i
    rw [← protected_spectator_expand c s hs pivot hpiv w]
    exact hw i
  rw [show protectedResidueSpectator c index hindex wt x = _ from
    protected_spectator_expand c s hs pivot hpiv w x] at hδx
  have hsum : ∑ j, w j * residueGeneratorDeriv c.top ⟨pivot j, ne_of_gt (hpiv j)⟩ x =
      -∑ i, v i * residueGeneratorDeriv c.top ⟨s, ne_of_gt hs⟩
        (c.residueMap (ω.modifiedGenerator hω (coarse i))) := by
    have hv' : ∀ j, residueGeneratorDeriv c.top ⟨pivot j, ne_of_gt (hpiv j)⟩ x =
        ∑ i, v i * residueGeneratorDeriv c.top ⟨pivot j, ne_of_gt (hpiv j)⟩
          (c.residueMap (ω.modifiedGenerator hω (coarse i))) := hv
    simp_rw [hv', Finset.mul_sum]
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h := hδy i
    have h2 : ∑ j, w j * residueGeneratorDeriv c.top ⟨pivot j, ne_of_gt (hpiv j)⟩
        (c.residueMap (ω.modifiedGenerator hω (coarse i))) =
        -residueGeneratorDeriv c.top ⟨s, ne_of_gt hs⟩
          (c.residueMap (ω.modifiedGenerator hω (coarse i))) := by
      linear_combination h
    rw [neg_mul_eq_mul_neg, ← h2, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [hsum] at hδx
  linear_combination hδx

/-- The proper cofactor of a native row probe is regular at a selected prime of span at least
the period. -/
theorem native_probe_cofactor_regular {ω : MarkedInner} (hω : ω.IsLegal)
    (hp : ω.period ≤ (c.top : ℤ)) (m : ℕ+) {k : ℕ} (P : Profile k)
    (hP : P.schur = ω.rowSchur hω m) (hM : (P.topVar : ℤ) = (m : ℤ) * ω.period + ω.width) :
    c.residueMap (pderiv P.topVar P.schur) ≠ 0 := by
  rw [hP]
  exact residue_native_row_probe_cofactor_regular c hω hp m P.topVar hM

/-- **Triangular chain differentiation along the raws below the pivots.**  For a spectator-flat
numerator `Z` and a raw `s` above the selected span and below every pivot, the coefficient of
`z^{K - s}` in `R̄_Z L̄_Z` is the sum over the pivots of the coarse partial derivative of `χ̄_Z`
times the leading coefficient `c_i` times the coefficient of `z^{pivot_i - s}` in the product of
the two coframes of the `coarse i`-row probe. -/
theorem numerator_chain_product {ω : MarkedInner} (hω : ω.IsLegal)
    (hp : ω.period ≤ (c.top : ℤ)) {k : ℕ} (P : Profile k)
    (hreg : c.residueMap (pderiv P.topVar P.schur) ≠ 0)
    {n : ℕ} (pivot coarse : Fin n → ℕ+) (hpivot : StrictMono pivot)
    (hphase : ∀ i, (pivot i : ℤ) = (coarse i : ℤ) * ω.period + ω.width)
    (s : ℕ+) (hs : c.top < s) (hlater : ∀ i, s < pivot i)
    {M₀ : ℕ} (hcover : ∀ m : ℕ+, (m : ℕ) ≤ M₀ →
      (∃ i, coarse i = m) ∨ (m : ℤ) * ω.period + ω.width < s)
    (hflat : SpectatorFlat c ω hω M₀ (numeratorMonicResponse c P))
    (v : Fin n → OtherField c.top)
    (hv : IsCoarseGradient c ω hω pivot coarse (fun i => hs.trans (hlater i))
      (numeratorMonicResponse c P) v)
    {kk : Fin n → ℕ} (Q : ∀ i, Profile (kk i))
    (hQ : ∀ i, (Q i).schur = ω.rowSchur hω (coarse i))
    (hQM : ∀ i, ((Q i).topVar : ℤ) = (coarse i : ℤ) * ω.period + ω.width)
    (hQK : ∀ i, (Q i).topVar = pivot i) :
    (numeratorForwardCoframe c P hreg * numeratorReflectedCoframe c P hreg).coeff
        ((P.topVar : ℤ) - s) =
      ∑ i, v i * rowProbeLead c ω hω (coarse i) (pivot i) *
        (numeratorForwardCoframe c (Q i) (native_probe_cofactor_regular c hω hp (coarse i) (Q i)
            (hQ i) (hQM i)) *
          numeratorReflectedCoframe c (Q i) (native_probe_cofactor_regular c hω hp (coarse i)
            (Q i) (hQ i) (hQM i))).coeff ((pivot i : ℤ) - s) := by
  have hxP : P.xi 0 = (P.topVar : ℤ) := P.topVar_coe.symm
  have hg := numeratorMonicResponse_gradient c P hreg s hs
  rw [sub_zero, hxP] at hg
  rw [← hg]
  rw [flat_chain_derivative c hω hp pivot coarse hpivot hphase s hs hlater hcover _ hflat v hv]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hreg_i := native_probe_cofactor_regular c hω hp (coarse i) (Q i) (hQ i) (hQM i)
  have hd := native_probe_monic_derivative c hω hp (coarse i) (Q i) (hQ i) (hQM i) s hs
  have hg_i := numeratorMonicResponse_gradient c (Q i) hreg_i s hs
  have hxQ : (Q i).xi 0 = (pivot i : ℤ) := by rw [← hQK i]; exact (Q i).topVar_coe.symm
  rw [sub_zero, hxQ] at hg_i
  rw [hg_i] at hd
  rw [hQK i] at hd
  rw [← hd]
  ring

/-- The coarse image of a row probe has no dependence on a raw above its pivot letter. -/
theorem coarse_image_derivative_of_lt {ω : MarkedInner} (hω : ω.IsLegal) (m : ℕ+) (s : ℕ+)
    (hs : c.top < s) (hlt : (m : ℤ) * ω.period + ω.width < s) :
    residueGeneratorDeriv c.top ⟨s, ne_of_gt hs⟩ (c.residueMap (ω.modifiedGenerator hω m)) = 0 := by
  rw [residueGeneratorDeriv_residueMap c s hs, pderiv_eq_zero_of_notMem_vars, map_zero]
  intro hmem
  have := hω.modifiedGenerator_var_le m s hmem
  omega

/-- **Chain differentiation with pivots on both sides of the raw.**  The pivot list may contain
letters below `s`; they do not move.  The raw `s` is not itself a pivot. -/
theorem flat_chain_derivative_general {ω : MarkedInner} (hω : ω.IsLegal)
    (hp : ω.period ≤ (c.top : ℤ)) {n : ℕ} (pivot coarse : Fin n → ℕ+) (hpivot : StrictMono pivot)
    (hpiv : ∀ i, c.top < pivot i)
    (hphase : ∀ i, (pivot i : ℤ) = (coarse i : ℤ) * ω.period + ω.width)
    (s : ℕ+) (hs : c.top < s) (hne : ∀ i, pivot i ≠ s)
    {M₀ : ℕ} (hcover : ∀ m : ℕ+, (m : ℕ) ≤ M₀ →
      (∃ i, coarse i = m) ∨ (m : ℤ) * ω.period + ω.width < s)
    (x : OtherField c.top) (hflat : SpectatorFlat c ω hω M₀ x)
    (v : Fin n → OtherField c.top) (hv : IsCoarseGradient c ω hω pivot coarse hpiv x v) :
    residueGeneratorDeriv c.top ⟨s, ne_of_gt hs⟩ x =
      ∑ i, v i * residueGeneratorDeriv c.top ⟨s, ne_of_gt hs⟩
        (c.residueMap (ω.modifiedGenerator hω (coarse i))) := by
  classical
  let ι := {i : Fin n // s < pivot i}
  let K := OtherField c.top
  let f : Fin n → Lambda := fun i => ω.modifiedGenerator hω (coarse i)
  have hder (i : Fin n) (j : ℕ+) (hj : c.top < j) :
      residueGeneratorDeriv c.top ⟨j, ne_of_gt hj⟩
        (c.residueMap (ω.modifiedGenerator hω (coarse i))) =
        c.residueMap (pderiv j (ω.modifiedGenerator hω (coarse i))) :=
    residueGeneratorDeriv_residueMap c j hj _
  have hzero (i j : Fin n) (hij : pivot i < pivot j) : pderiv (pivot j) (f i) = 0 := by
    apply pderiv_eq_zero_of_notMem_vars
    intro hmem
    have he := hω.modifiedGenerator_var_le (coarse i) (pivot j) hmem
    rw [← hphase i] at he
    have hlt : (pivot i : ℤ) < (pivot j : ℤ) := by exact_mod_cast hij
    omega
  -- the Jacobian of the images above `s`
  let A : Matrix ι ι K := fun i j => c.residueMap (pderiv (pivot j.1) (f i.1))
  let b : ι → K := fun i => -c.residueMap (pderiv s (f i.1))
  have htri : A.IsLowerTriangular := by
    intro i j hij
    change c.residueMap (pderiv (pivot j.1) (f i.1)) = 0
    rw [hzero i.1 j.1 (hpivot (show i.1 < j.1 from hij)), map_zero]
  have hdg (i : ι) : A i i ≠ 0 := by
    change c.residueMap (pderiv (pivot i.1) (f i.1)) ≠ 0
    exact rowProbeLead_ne_zero c hω hp (coarse i.1) (pivot i.1) (hphase i.1)
  have hdet : IsUnit A.det := by
    apply isUnit_iff_ne_zero.mpr
    rw [Matrix.det_of_isLowerTriangular A htri]
    exact Finset.prod_ne_zero_iff.mpr (fun i _ => hdg i)
  let w : ι → K := A⁻¹ *ᵥ b
  have hw : A *ᵥ w = b := by
    change A *ᵥ (A⁻¹ *ᵥ b) = _
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A hdet, Matrix.one_mulVec]
  let index : Option ι → ℕ+ := fun o => o.elim s (fun j => pivot j.1)
  have hindex : ∀ o, c.top < index o := fun o => o.rec hs (fun j => hpiv j.1)
  let wt : Option ι → K := fun o => o.elim 1 w
  have hexp : ∀ g : K, protectedResidueSpectator c index hindex wt g =
      residueGeneratorDeriv c.top ⟨s, ne_of_gt hs⟩ g +
        ∑ j : ι, w j * residueGeneratorDeriv c.top ⟨pivot j.1, ne_of_gt (hpiv j.1)⟩ g := by
    intro g
    rw [protectedResidueSpectator_apply, Fintype.sum_option]
    simp only [wt, index, Option.elim_none, Option.elim_some, one_mul]
  have hδy : ∀ i : ι, protectedResidueSpectator c index hindex wt (c.residueMap (f i.1)) = 0 := by
    intro i
    rw [hexp, hder i.1 s hs]
    have e : ∑ j : ι, w j * residueGeneratorDeriv c.top ⟨pivot j.1, ne_of_gt (hpiv j.1)⟩
        (c.residueMap (ω.modifiedGenerator hω (coarse i.1))) =
        ∑ j : ι, w j * c.residueMap (pderiv (pivot j.1) (f i.1)) :=
      Finset.sum_congr rfl fun j _ => by rw [hder i.1 _ (hpiv j.1)]
    rw [e]
    have h := congrFun hw i
    change ∑ j, A i j * w j = b i at h
    have : ∑ j : ι, w j * c.residueMap (pderiv (pivot j.1) (f i.1)) = b i := by
      rw [← h]
      exact Finset.sum_congr rfl fun j _ => mul_comm _ _
    rw [this]
    change c.residueMap (pderiv s (f i.1)) + -c.residueMap (pderiv s (f i.1)) = 0
    ring
  have hfix : ∀ m : ℕ+, (m : ℕ) ≤ M₀ →
      protectedResidueSpectator c index hindex wt (c.residueMap (ω.modifiedGenerator hω m)) = 0 := by
    intro m hm
    have hbefore : (m : ℤ) * ω.period + ω.width < s →
        protectedResidueSpectator c index hindex wt
          (c.residueMap (ω.modifiedGenerator hω m)) = 0 := by
      intro hlt
      apply protected_residue_spectator_fixes_earlier_coarse c hω m index hindex wt
      intro o
      rcases o with _ | j
      · exact hlt
      · change (m : ℤ) * ω.period + ω.width < ((pivot j.1 : ℕ+) : ℤ)
        have : (s : ℤ) < pivot j.1 := by exact_mod_cast j.2
        omega
    rcases hcover m hm with ⟨i, rfl⟩ | hlt
    · by_cases hi : s < pivot i
      · exact hδy ⟨i, hi⟩
      · apply hbefore
        have : pivot i < s := lt_of_le_of_ne (not_lt.mp hi) (hne i)
        rw [← hphase i]
        exact_mod_cast this
    · exact hbefore hlt
  have hδx := hflat index hindex wt hfix
  rw [hexp] at hδx
  have hsub : ∀ g : Fin n → K, (∀ i, ¬ (s < pivot i) → g i = 0) →
      ∑ i, g i = ∑ i : ι, g i.1 := by
    intro g hg
    rw [← Finset.sum_filter_of_ne (p := fun i => s < pivot i)
      (fun i _ hi => by by_contra h; exact hi (hg i h))]
    exact Finset.sum_subtype (Finset.univ.filter fun i => s < pivot i) (by simp) g
  have hAfull : ∀ (j : ι) (i : Fin n), ¬ (s < pivot i) →
      c.residueMap (pderiv (pivot j.1) (f i)) = 0 := by
    intro j i hi
    have : pivot i < pivot j.1 := lt_of_le_of_lt (not_lt.mp hi) j.2
    rw [hzero i j.1 this, map_zero]
  have hxj : ∀ j : ι, residueGeneratorDeriv c.top ⟨pivot j.1, ne_of_gt (hpiv j.1)⟩ x =
      ∑ i : ι, v i.1 * c.residueMap (pderiv (pivot j.1) (f i.1)) := by
    intro j
    rw [hv j.1]
    simp_rw [hder _ _ (hpiv _)]
    exact hsub _ (fun i hi => by rw [hAfull j i hi, mul_zero])
  simp_rw [hxj] at hδx
  have hsum : ∑ j : ι, w j * ∑ i : ι, v i.1 * c.residueMap (pderiv (pivot j.1) (f i.1)) =
      -∑ i : ι, v i.1 * c.residueMap (pderiv s (f i.1)) := by
    rw [Finset.sum_congr rfl (fun j _ => Finset.mul_sum Finset.univ _ (w j))]
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h := congrFun hw i
    change ∑ j, A i j * w j = b i at h
    have h2 : ∑ j : ι, w j * c.residueMap (pderiv (pivot j.1) (f i.1)) =
        -c.residueMap (pderiv s (f i.1)) := by
      have h' : ∑ j, A i j * w j = -c.residueMap (pderiv s (f i.1)) := h
      rw [← h']
      exact Finset.sum_congr rfl fun j _ => mul_comm _ _
    calc ∑ j : ι, w j * (v i.1 * c.residueMap (pderiv (pivot j.1) (f i.1)))
        = v i.1 * ∑ j : ι, w j * c.residueMap (pderiv (pivot j.1) (f i.1)) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ => by ring
      _ = -(v i.1 * c.residueMap (pderiv s (f i.1))) := by rw [h2]; ring
  rw [hsum] at hδx
  have hgoal : ∑ i, v i * residueGeneratorDeriv c.top ⟨s, ne_of_gt hs⟩
      (c.residueMap (ω.modifiedGenerator hω (coarse i))) =
      ∑ i : ι, v i.1 * c.residueMap (pderiv s (f i.1)) := by
    have := hsub (fun i => v i * residueGeneratorDeriv c.top ⟨s, ne_of_gt hs⟩
      (c.residueMap (ω.modifiedGenerator hω (coarse i)))) (fun i hi => by
        have hlt : pivot i < s := lt_of_le_of_ne (not_lt.mp hi) (hne i)
        rw [coarse_image_derivative_of_lt c hω (coarse i) s hs (by
          rw [← hphase i]; exact_mod_cast hlt), mul_zero])
    rw [this]
    exact Finset.sum_congr rfl fun i _ => by rw [hder i.1 s hs]
  rw [hgoal]
  linear_combination hδx

/-- **Chain differentiation at any raw above the selected span.**  If the raw is itself a pivot
the formula is the definition of the coarse partial derivatives. -/
theorem flat_chain_derivative_all {ω : MarkedInner} (hω : ω.IsLegal)
    (hp : ω.period ≤ (c.top : ℤ)) {n : ℕ} (pivot coarse : Fin n → ℕ+) (hpivot : StrictMono pivot)
    (hpiv : ∀ i, c.top < pivot i)
    (hphase : ∀ i, (pivot i : ℤ) = (coarse i : ℤ) * ω.period + ω.width)
    (s : ℕ+) (hs : c.top < s)
    {M₀ : ℕ} (hcover : ∀ m : ℕ+, (m : ℕ) ≤ M₀ →
      (∃ i, coarse i = m) ∨ (m : ℤ) * ω.period + ω.width < s)
    (x : OtherField c.top) (hflat : SpectatorFlat c ω hω M₀ x)
    (v : Fin n → OtherField c.top) (hv : IsCoarseGradient c ω hω pivot coarse hpiv x v) :
    residueGeneratorDeriv c.top ⟨s, ne_of_gt hs⟩ x =
      ∑ i, v i * residueGeneratorDeriv c.top ⟨s, ne_of_gt hs⟩
        (c.residueMap (ω.modifiedGenerator hω (coarse i))) := by
  by_cases hex : ∃ j, pivot j = s
  · obtain ⟨j, rfl⟩ := hex
    exact hv j
  · push_neg at hex
    exact flat_chain_derivative_general c hω hp pivot coarse hpivot hpiv hphase s hs hex hcover x
      hflat v hv

end SkewRestorationBash
