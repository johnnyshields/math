/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.MultipleMonicResponse
import SkewRestorationBash.ResidueSpectatorSolve

/-!
# The last-band derivative of a spectator-flat numerator response

A numerator `Z` of top `K = ℓ p + w` above the selected span has a monic response `χ̄_Z` in the
residue.  A protected spectator with driver `s`, `K - p < s < K`, moves the raw `h_s` and
compensates at every pivot `j p + w ≥ K`, fixing the original coarse images.  If `χ̄_Z` is killed by
it, the compensation at the pivot `K` is read off the row-probe generator `y_ℓ` and gives
`c_ℓ ∂_{h_s} χ̄_Z = ∂_{h_s} y_ℓ`.
-/

open scoped BigOperators Matrix

namespace SkewRestorationBash

open SkewCornerDescent.Matrix SkewCornerDescent.Matrix.SelectedCoordinate
open MvPolynomial CornerGluing

variable {Y : Diagram} {hY : IsConnectedSkew Y} (c : SelectedCoordinate Y hY)

/-- A raw above the selected span differentiates the residue of a polynomial as the polynomial
derivative. -/
theorem residueGeneratorDeriv_residueMap (j : ℕ+) (hj : c.top < j) (f : Lambda) :
    residueGeneratorDeriv c.top ⟨j, ne_of_gt hj⟩ (c.residueMap f) =
      c.residueMap (pderiv j f) := by
  have h0 : pderiv j (cellSchur Y hY.1) = 0 := by
    apply pderiv_eq_zero_of_notMem_vars
    intro hmem
    have h : (j : ℕ) ≤ polynomialSpan (cellSchur Y hY.1) := Finset.le_sup hmem
    rw [polynomialSpan_cellSchur hY, ← c.span_eq] at h
    exact (not_le_of_gt hj) h
  rw [c.original_residue_polynomial_chain j (ne_of_gt hj), h0, map_zero, mul_zero, sub_zero]

/-- The leading coefficient `c_m = ∂_{h_{mp+w}} y_m` of the `m`-row probe generator in the
residue. -/
noncomputable def rowProbeLead (ω : MarkedInner) (hω : ω.IsLegal) (m M : ℕ+) : OtherField c.top :=
  c.residueMap (pderiv M (ω.modifiedGenerator hω m))

/-- The leading coefficient of a row-probe generator is nonzero at a selected prime of span at
least the period. -/
theorem rowProbeLead_ne_zero {ω : MarkedInner} (hω : ω.IsLegal) (hhigh : ω.period ≤ (c.top : ℤ))
    (m M : ℕ+) (hM : (M : ℤ) = (m : ℤ) * ω.period + ω.width) :
    rowProbeLead c ω hω m M ≠ 0 := by
  obtain ⟨hA, _, _, _⟩ := hω.normal_factors_ne_zero
  have hw : (ω.width : ℤ) < ω.period := hω.2.2.1.2
  have hw₀ : (0 : ℤ) ≤ ω.width := by positivity
  have hp₀ : 0 ≤ ω.period := (hw₀.trans_lt hw).le
  have hm : (1 : ℤ) ≤ m := by exact_mod_cast m.pos
  have htop : ω.period ≤ (M : ℤ) := by
    have h := mul_le_mul_of_nonneg_right hm hp₀
    rw [one_mul] at h
    omega
  have hAspan : (polynomialSpan (ω.normalA hω) : ℤ) < ω.period :=
    hω.normal_mark_spans.1.trans_lt hw
  have hAder : pderiv M (ω.normalA hω) = 0 := by
    apply pderiv_eq_zero_of_notMem_vars
    intro hmem
    have hh : (M : ℕ) ≤ polynomialSpan (ω.normalA hω) := Finset.le_sup hmem
    have hh' : (M : ℤ) ≤ polynomialSpan (ω.normalA hω) := by exact_mod_cast hh
    exact (not_lt_of_ge (htop.trans hh')) hAspan
  have hA' : c.residueMap (ω.normalA hω) ≠ 0 := by
    apply (c.residueMap_ne_zero_iff _).mpr
    apply c.not_dvd_lower hA
    apply mem_supported.mpr
    intro j hj
    have h : (j : ℕ) ≤ polynomialSpan (ω.normalA hω) := Finset.le_sup hj
    have hz : (j : ℤ) ≤ polynomialSpan (ω.normalA hω) := by exact_mod_cast h
    have hn : (j : ℤ) < (c.top : ℤ) := (hz.trans_lt hAspan).trans_le hhigh
    exact_mod_cast hn
  unfold rowProbeLead
  rw [MarkedInner.modifiedGenerator]
  simp only [pderiv_mul, pderiv_pow, hAder, mul_zero, zero_mul, zero_add, map_mul, map_pow]
  exact mul_ne_zero (pow_ne_zero _ hA')
    (residue_native_row_probe_cofactor_regular c hω hhigh m M hM)

/-- Spectator flatness through the coarse images `y_1, …, y_M`: the element is killed by every
protected spectator that fixes each of them.  A spectator here is a coordinate direction of the
triangular change of variables `(y, z)`. -/
def SpectatorFlat (ω : MarkedInner) (hω : ω.IsLegal) (M : ℕ) (x : OtherField c.top) : Prop :=
  ∀ {I : Type} [Fintype I] (index : I → ℕ+) (hindex : ∀ i, c.top < index i)
    (weight : I → OtherField c.top),
    (∀ m : ℕ+, (m : ℕ) ≤ M →
      protectedResidueSpectator c index hindex weight
        (c.residueMap (ω.modifiedGenerator hω m)) = 0) →
    protectedResidueSpectator c index hindex weight x = 0

/-- A raw above the span of the numerator does not differentiate its monic response. -/
theorem numeratorMonicResponse_derivative_of_gt {k : ℕ} (P : Profile k)
    (hreg : c.residueMap (pderiv P.topVar P.schur) ≠ 0) (j : ℕ+) (hj : c.top < j)
    (hjK : P.topVar < j) :
    residueGeneratorDeriv c.top ⟨j, ne_of_gt hj⟩ (numeratorMonicResponse c P) = 0 := by
  rw [numeratorMonicResponse_gradient c P hreg j hj]
  letI := (numerator_beta_isUnit c P hreg).invertible
  unfold numeratorForwardCoframe numeratorReflectedCoframe
  rw [endpointProfile_mul_coeff]
  have htop : ((P.topVar : ℕ+) : ℤ) = P.xi 0 := P.topVar_coe
  have hjK' : (P.topVar : ℤ) < j := by exact_mod_cast hjK
  have ha (i : Fin k) : 0 < P.xi 0 - numeratorRows P i := by
    have := P.xi_strictAnti (Fin.succ_pos i)
    simp only [numeratorRows, Function.comp_apply]
    omega
  have hb (i : Fin k) : 0 < numeratorCols P i - 0 := by
    have := P.zeta_strictAnti (Fin.castSucc_lt_last i)
    rw [P.zeta_last] at this
    simp only [numeratorCols, Function.comp_apply]
    omega
  have hz : ¬ (P.xi 0 - 0 - (j : ℤ) = 0) := by omega
  have h1 : ∀ i : Fin k, ¬ (P.xi 0 - numeratorRows P i = P.xi 0 - 0 - (j : ℤ)) :=
    fun i => by have := ha i; omega
  have h2 : ∀ i : Fin k, ¬ (numeratorCols P i - 0 = P.xi 0 - 0 - (j : ℤ)) :=
    fun i => by have := hb i; omega
  have h3 : ∀ i i' : Fin k, ¬ (P.xi 0 - numeratorRows P i + (numeratorCols P i' - 0) =
      P.xi 0 - 0 - (j : ℤ)) := fun i i' => by have := ha i; have := hb i'; omega
  rw [if_neg hz, Finset.sum_eq_zero (fun i _ => if_neg (h1 i)),
    Finset.sum_eq_zero (fun i _ => if_neg (h2 i)),
    Finset.sum_eq_zero (fun i _ => Finset.sum_eq_zero (fun i' _ => if_neg (h3 i i')))]
  simp

/-- **The last-band derivative of a spectator-flat numerator.**  For a numerator `Z` of top
`K = ℓ p + w` at least one period above the selected span, a raw `h_s` with `K - p < s < K` has
`c_ℓ ∂_{h_s} χ̄_Z = ∂_{h_s} y_ℓ`, where the coarse images `y_1, …, y_{M₀}` stay fixed.  The
hypothesis is that `χ̄_Z` is spectator-flat through `M₀ ≥ ℓ`. -/
theorem numerator_last_band_derivative {ω : MarkedInner} (hω : ω.IsLegal)
    (hp : ω.period ≤ (c.top : ℤ)) {k : ℕ} (P : Profile k)
    (hreg : c.residueMap (pderiv P.topVar P.schur) ≠ 0) (ℓ : ℕ+)
    (hK : (P.topVar : ℤ) = (ℓ : ℤ) * ω.period + ω.width)
    (hband : (c.top : ℤ) + ω.period ≤ P.topVar) {M₀ : ℕ} (hM₀ : (ℓ : ℕ) ≤ M₀)
    (hflat : SpectatorFlat c ω hω M₀ (numeratorMonicResponse c P))
    (s : ℕ+) (hs₁ : (P.topVar : ℤ) - ω.period < s) (hs₂ : s < P.topVar) :
    rowProbeLead c ω hω ℓ P.topVar *
        residueGeneratorDeriv c.top ⟨s, ne_of_gt (by
          have : (c.top : ℤ) < s := by omega
          exact_mod_cast this)⟩ (numeratorMonicResponse c P) =
      residueGeneratorDeriv c.top ⟨s, ne_of_gt (by
          have : (c.top : ℤ) < s := by omega
          exact_mod_cast this)⟩ (c.residueMap (ω.modifiedGenerator hω ℓ)) := by
  classical
  have hw : (ω.width : ℤ) < ω.period := hω.2.2.1.2
  have hpos : 0 < ω.period := by have : (0 : ℤ) ≤ ω.width := by positivity
                                 omega
  obtain ⟨p, hpZ⟩ : ∃ p : ℕ, (p : ℤ) = ω.period := ⟨ω.period.toNat, Int.toNat_of_nonneg hpos.le⟩
  have hp0 : 0 < p := by omega
  obtain ⟨n', hn'⟩ : ∃ n', M₀ = ℓ + n' := ⟨M₀ - ℓ, by omega⟩
  have hsT : c.top < s := by
    have : (c.top : ℤ) < s := by omega
    exact_mod_cast this
  let pivot : Fin (n' + 1) → ℕ+ := fun i =>
    ⟨(ℓ + i) * p + ω.width, Nat.add_pos_left (Nat.mul_pos (by have := ℓ.pos; omega) hp0) _⟩
  let coarse : Fin (n' + 1) → ℕ+ := fun i => ⟨ℓ + i, by have := ℓ.pos; omega⟩
  have hpv : ∀ i, ((pivot i : ℕ+) : ℕ) = (ℓ + i) * p + ω.width := fun i => rfl
  have hcv : ∀ i, ((coarse i : ℕ+) : ℕ) = ℓ + i := fun i => rfl
  have hpivZ : ∀ i, ((pivot i : ℕ+) : ℤ) = ((ℓ : ℤ) + i) * ω.period + ω.width := by
    intro i
    have := hpv i
    have h2 : ((pivot i : ℕ+) : ℤ) = (((ℓ + i) * p + ω.width : ℕ) : ℤ) := by exact_mod_cast this
    rw [h2]; push_cast; rw [hpZ]
  have hpiv0 : ((pivot 0 : ℕ+) : ℤ) = P.topVar := by
    rw [hK, hpivZ]; simp
  have hpivot : StrictMono pivot := by
    intro i j hij
    have : (i : ℕ) < j := hij
    change ((pivot i : ℕ+) : ℕ) < ((pivot j : ℕ+) : ℕ)
    rw [hpv, hpv]
    have := Nat.mul_lt_mul_of_pos_right (show ℓ + (i : ℕ) < ℓ + j by omega) hp0
    omega
  have hlater : ∀ i, s < pivot i := by
    intro i
    have h0 : ((pivot 0 : ℕ+) : ℕ) ≤ ((pivot i : ℕ+) : ℕ) := hpivot.monotone (Fin.zero_le i)
    have h1 : ((pivot 0 : ℕ+) : ℤ) ≤ ((pivot i : ℕ+) : ℤ) := by exact_mod_cast h0
    have : (s : ℤ) < ((pivot i : ℕ+) : ℤ) := by
      have : (s : ℤ) < P.topVar := by exact_mod_cast hs₂
      omega
    exact_mod_cast this
  have hphase : ∀ i, ((pivot i : ℕ+) : ℤ) = ((coarse i : ℕ+) : ℤ) * ω.period + ω.width := by
    intro i
    rw [hpivZ]
    have : (((coarse i : ℕ+) : ℕ) : ℤ) = (ℓ : ℤ) + i := by rw [hcv]; push_cast; rfl
    rw [this]
  obtain ⟨x, hx⟩ := protected_residue_spectator_exists c hω hp s hsT coarse pivot hpivot hlater
    hphase
  let index : Option (Fin (n' + 1)) → ℕ+ := fun i => i.elim s pivot
  have hindex : ∀ i, c.top < index i := fun i => i.rec hsT (fun j => hsT.trans (hlater j))
  let wt : Option (Fin (n' + 1)) → OtherField c.top := fun j => j.elim 1 x
  have e0 : pivot 0 = P.topVar := PNat.coe_injective (by exact_mod_cast hpiv0)
  have hKs : (P.topVar : ℤ) - ω.period < s := hs₁
  have hfix : ∀ m : ℕ+, (m : ℕ) ≤ M₀ →
      protectedResidueSpectator c index hindex wt (c.residueMap (ω.modifiedGenerator hω m)) = 0 := by
    intro m hm
    by_cases hml : (m : ℕ) < ℓ
    · apply protected_residue_spectator_fixes_earlier_coarse c hω m index hindex wt
      intro i
      have hm1 : (m : ℤ) + 1 ≤ ℓ := by exact_mod_cast hml
      have hmp : ((m : ℤ) + 1) * ω.period ≤ (ℓ : ℤ) * ω.period :=
        mul_le_mul_of_nonneg_right hm1 hpos.le
      rcases i with _ | j
      · change (m : ℤ) * ω.period + ω.width < (s : ℤ)
        nlinarith
      · change (m : ℤ) * ω.period + ω.width < ((pivot j : ℕ+) : ℤ)
        have h0 : ((pivot 0 : ℕ+) : ℕ) ≤ ((pivot j : ℕ+) : ℕ) := hpivot.monotone (Fin.zero_le j)
        have h1 : ((pivot 0 : ℕ+) : ℤ) ≤ ((pivot j : ℕ+) : ℤ) := by exact_mod_cast h0
        nlinarith
    · have hi : (m : ℕ) - ℓ < n' + 1 := by omega
      have h := hx ⟨(m : ℕ) - ℓ, hi⟩
      have hc : coarse ⟨(m : ℕ) - ℓ, hi⟩ = m := PNat.eq (by
        rw [hcv]; simp only; omega)
      rw [hc] at h
      exact h
  have hδχ := hflat index hindex wt hfix
  have hδy := hfix ℓ hM₀
  -- expansion of the spectator on a function
  have hexp : ∀ f : OtherField c.top,
      protectedResidueSpectator c index hindex wt f =
        residueGeneratorDeriv c.top ⟨s, ne_of_gt hsT⟩ f +
          ∑ j : Fin (n' + 1), x j *
            residueGeneratorDeriv c.top ⟨pivot j, ne_of_gt (hsT.trans (hlater j))⟩ f := by
    intro f
    rw [protectedResidueSpectator_apply, Fintype.sum_option]
    simp only [wt, index, Option.elim_none, Option.elim_some, one_mul]
  have hχ0 : residueGeneratorDeriv c.top ⟨pivot 0, ne_of_gt (hsT.trans (hlater 0))⟩
      (numeratorMonicResponse c P) = 1 := by
    have key : ∀ (j : ℕ+) (hj : c.top < j), j = P.topVar →
        residueGeneratorDeriv c.top ⟨j, ne_of_gt hj⟩ (numeratorMonicResponse c P) = 1 := by
      rintro j hj rfl
      exact numeratorMonicResponse_top_derivative c P hreg hj
    exact key _ (hsT.trans (hlater 0)) e0
  have hχj : ∀ j : Fin n', residueGeneratorDeriv c.top
      ⟨pivot j.succ, ne_of_gt (hsT.trans (hlater j.succ))⟩ (numeratorMonicResponse c P) = 0 := by
    intro j
    exact numeratorMonicResponse_derivative_of_gt c P hreg _ (hsT.trans (hlater j.succ))
      (by rw [← e0]; exact hpivot (Fin.succ_pos j))
  have hy0 : residueGeneratorDeriv c.top ⟨pivot 0, ne_of_gt (hsT.trans (hlater 0))⟩
      (c.residueMap (ω.modifiedGenerator hω ℓ)) = rowProbeLead c ω hω ℓ P.topVar := by
    have key : ∀ (j : ℕ+) (hj : c.top < j), j = P.topVar →
        residueGeneratorDeriv c.top ⟨j, ne_of_gt hj⟩
          (c.residueMap (ω.modifiedGenerator hω ℓ)) = rowProbeLead c ω hω ℓ P.topVar := by
      rintro j hj rfl
      exact residueGeneratorDeriv_residueMap c _ hj _
    exact key _ (hsT.trans (hlater 0)) e0
  have hyj : ∀ j : Fin n', residueGeneratorDeriv c.top
      ⟨pivot j.succ, ne_of_gt (hsT.trans (hlater j.succ))⟩
        (c.residueMap (ω.modifiedGenerator hω ℓ)) = 0 := by
    intro j
    rw [residueGeneratorDeriv_residueMap c _ (hsT.trans (hlater j.succ))]
    have hlt : P.topVar < pivot j.succ := by rw [← e0]; exact hpivot (Fin.succ_pos j)
    rw [pderiv_eq_zero_of_notMem_vars, map_zero]
    intro hmem
    have h1 := hω.modifiedGenerator_var_le ℓ _ hmem
    have h2 : (P.topVar : ℤ) < ((pivot j.succ : ℕ+) : ℤ) := by exact_mod_cast hlt
    omega
  rw [hexp, Fin.sum_univ_succ, hχ0] at hδχ
  rw [hexp, Fin.sum_univ_succ, hy0] at hδy
  simp only [hχj, hyj, mul_zero, Finset.sum_const_zero, add_zero, mul_one] at hδχ hδy
  linear_combination (rowProbeLead c ω hω ℓ P.topVar) * hδχ - hδy

/-- A raw above the selected span does not move the leading coefficient of a row-probe
generator: it is a product of low normalizing factors. -/
theorem rowProbeLead_derivative_zero {ω : MarkedInner} (hω : ω.IsLegal)
    (hp : ω.period ≤ (c.top : ℤ)) (m M : ℕ+) (hM : (M : ℤ) = (m : ℤ) * ω.period + ω.width)
    (j : ℕ+) (hj : c.top < j) :
    residueGeneratorDeriv c.top ⟨j, ne_of_gt hj⟩ (rowProbeLead c ω hω m M) = 0 := by
  let δ := residueGeneratorDeriv c.top ⟨j, ne_of_gt hj⟩
  have hlow (f : Lambda) (hf : (polynomialSpan f : ℤ) < ω.period) : δ (c.residueMap f) = 0 := by
    have hS : (polynomialSpan f : ℤ) ≤ (c.top : ℤ) := hf.le.trans hp
    have hS' : polynomialSpan f ≤ (c.top : ℕ) := by exact_mod_cast hS
    exact residueGeneratorDeriv_lower c.top ⟨j, ne_of_gt hj⟩
      (residueLowerField_mono hj.le (c.residue_span_mem_lower hS'))
  have hw : (ω.width : ℤ) < ω.period := hω.2.2.1.2
  have hw₀ : (0 : ℤ) ≤ ω.width := by positivity
  have hp₀ : 0 < ω.period := by omega
  have hA := hlow _ (hω.normal_mark_spans.1.trans_lt hw)
  have hB := hlow _ (hω.normal_mark_spans.2.trans_lt hw)
  have hT := hlow _ (hω.normalTheta_span_le.trans_lt (max_lt hp₀ (by omega)))
  have hC := hlow _ (hω.normalC_span_le.trans_lt (max_lt hp₀ (by omega)))
  unfold rowProbeLead
  rw [hω.pderiv_modifiedGenerator_top m M hM]
  simp only [map_mul, map_pow, map_neg, map_one]
  simp [δ, Derivation.leibniz, Derivation.leibniz_pow, hA, hB, hT, hC]

/-- The monic response of the native `m`-row probe is the original coarse image divided by its
leading coefficient. -/
theorem native_probe_monic_response {ω : MarkedInner} (hω : ω.IsLegal)
    (hp : ω.period ≤ (c.top : ℤ)) (m : ℕ+) {k : ℕ} (P : Profile k)
    (hP : P.schur = ω.rowSchur hω m) (hM : (P.topVar : ℤ) = (m : ℤ) * ω.period + ω.width) :
    numeratorMonicResponse c P =
      c.residueMap (ω.modifiedGenerator hω m) / rowProbeLead c ω hω m P.topVar := by
  have hreg : c.residueMap (pderiv P.topVar P.schur) ≠ 0 := by
    rw [hP]
    exact residue_native_row_probe_cofactor_regular c hω hp m P.topVar hM
  have h1 := residue_probe_creation_monic c P hreg
  have h2 := residue_native_row_probe_original_coarse c hω hp m P hP hM
  exact h1.symm.trans h2

/-- The derivative of the native row-probe monic response above the selected span: it is the
derivative of the coarse image divided by its leading coefficient. -/
theorem native_probe_monic_derivative {ω : MarkedInner} (hω : ω.IsLegal)
    (hp : ω.period ≤ (c.top : ℤ)) (m : ℕ+) {k : ℕ} (P : Profile k)
    (hP : P.schur = ω.rowSchur hω m) (hM : (P.topVar : ℤ) = (m : ℤ) * ω.period + ω.width)
    (j : ℕ+) (hj : c.top < j) :
    rowProbeLead c ω hω m P.topVar *
        residueGeneratorDeriv c.top ⟨j, ne_of_gt hj⟩ (numeratorMonicResponse c P) =
      residueGeneratorDeriv c.top ⟨j, ne_of_gt hj⟩ (c.residueMap (ω.modifiedGenerator hω m)) := by
  have hne := rowProbeLead_ne_zero c hω hp m P.topVar hM
  have hz := rowProbeLead_derivative_zero c hω hp m P.topVar hM j hj
  rw [native_probe_monic_response c hω hp m P hP hM,
    (residueGeneratorDeriv c.top ⟨j, ne_of_gt hj⟩).leibniz_div_const _ _ hz, smul_eq_mul,
    ← mul_assoc, mul_inv_cancel₀ hne, one_mul]

/-- **The link-window product.**  For a spectator-flat numerator `Z` of top `K = ℓ p + w`, at
least one period above the selected span, the product of its two complete coframes agrees through
degree `p - 1` with that of the native `ℓ`-row probe: `R̄_Z L̄_Z = R̄_Q L̄_Q (mod z^p)`. -/
theorem numerator_window_product_eq_probe {ω : MarkedInner} (hω : ω.IsLegal)
    (hp : ω.period ≤ (c.top : ℤ)) {k k' : ℕ} (P : Profile k) (Q : Profile k')
    (hreg : c.residueMap (pderiv P.topVar P.schur) ≠ 0) (ℓ : ℕ+)
    (hK : (P.topVar : ℤ) = (ℓ : ℤ) * ω.period + ω.width)
    (hband : (c.top : ℤ) + ω.period ≤ P.topVar) {M₀ : ℕ} (hM₀ : (ℓ : ℕ) ≤ M₀)
    (hflat : SpectatorFlat c ω hω M₀ (numeratorMonicResponse c P))
    (hQ : Q.schur = ω.rowSchur hω ℓ) (hQK : Q.topVar = P.topVar)
    (hregQ : c.residueMap (pderiv Q.topVar Q.schur) ≠ 0)
    (q : ℕ) (hq : (q : ℤ) < ω.period) :
    (numeratorForwardCoframe c P hreg * numeratorReflectedCoframe c P hreg).coeff (q : ℤ) =
      (numeratorForwardCoframe c Q hregQ * numeratorReflectedCoframe c Q hregQ).coeff (q : ℤ) := by
  have hxP : P.xi 0 = (P.topVar : ℤ) := P.topVar_coe.symm
  have hxQ : Q.xi 0 = (P.topVar : ℤ) := by rw [← hQK]; exact Q.topVar_coe.symm
  have hQM : (Q.topVar : ℤ) = (ℓ : ℤ) * ω.period + ω.width := by rw [hQK]; exact hK
  have hne := rowProbeLead_ne_zero c hω hp ℓ P.topVar hK
  have hpos : (0 : ℤ) < ω.period := by
    have := hω.2.2.1.2
    have : (0 : ℤ) ≤ ω.width := by positivity
    omega
  rcases Nat.eq_zero_or_pos q with rfl | hq0
  · -- degree zero: both are the derivative at the top letter
    have hKc : c.top < P.topVar := by
      have : (c.top : ℤ) < P.topVar := by omega
      exact_mod_cast this
    have h1 := numeratorMonicResponse_top_derivative c P hreg hKc
    have h2 := numeratorMonicResponse_top_derivative c Q hregQ (hQK ▸ hKc)
    rw [numeratorMonicResponse_gradient c P hreg _ hKc] at h1
    rw [numeratorMonicResponse_gradient c Q hregQ _ (hQK ▸ hKc)] at h2
    have e1 : P.xi 0 - 0 - ((P.topVar : ℕ+) : ℤ) = ((0 : ℕ) : ℤ) := by rw [hxP]; simp
    have e2 : Q.xi 0 - 0 - ((Q.topVar : ℕ+) : ℤ) = ((0 : ℕ) : ℤ) := by rw [hxQ, hQK]; simp
    rw [e1] at h1
    rw [e2] at h2
    rw [h1, h2]
  · -- the last band
    have hqK : (q : ℤ) < P.topVar := by omega
    let s : ℕ+ := ⟨(P.topVar : ℕ) - q, by omega⟩
    have hsZ : ((s : ℕ+) : ℤ) = (P.topVar : ℤ) - q := by
      change (((P.topVar : ℕ) - q : ℕ) : ℤ) = _
      push_cast [Nat.cast_sub (by omega : q ≤ (P.topVar : ℕ))]
      ring
    have hs1 : (P.topVar : ℤ) - ω.period < s := by omega
    have hs2 : s < P.topVar := by
      have : ((s : ℕ+) : ℤ) < P.topVar := by omega
      exact_mod_cast this
    have hsT : c.top < s := by
      have : (c.top : ℤ) < s := by omega
      exact_mod_cast this
    have hA := numerator_last_band_derivative c hω hp P hreg ℓ hK hband hM₀ hflat s hs1 hs2
    have hB := native_probe_monic_derivative c hω hp ℓ Q hQ hQM s hsT
    have hcoeq : residueGeneratorDeriv c.top ⟨s, ne_of_gt hsT⟩ (numeratorMonicResponse c P) =
        residueGeneratorDeriv c.top ⟨s, ne_of_gt hsT⟩ (numeratorMonicResponse c Q) := by
      apply mul_left_cancel₀ hne
      rw [hA]
      rw [hQK] at hB
      exact hB.symm
    rw [numeratorMonicResponse_gradient c P hreg s hsT,
      numeratorMonicResponse_gradient c Q hregQ s hsT] at hcoeq
    have e1 : P.xi 0 - 0 - ((s : ℕ+) : ℤ) = (q : ℤ) := by rw [hxP, hsZ]; ring
    have e2 : Q.xi 0 - 0 - ((s : ℕ+) : ℤ) = (q : ℤ) := by rw [hxQ, hsZ]; ring
    rw [e1, e2] at hcoeq
    exact hcoeq

end SkewRestorationBash
