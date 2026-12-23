-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Aligned/LiftSection/SectionRealization.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Aligned/LiftSection/SectionRealization.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Aligned/LiftSection/SectionRealization.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Aligned.LiftSection.SourceConclusion
import SkewRibbonPeriod.Aligned.LiftSection.EmptySection

/-!
# The empty-mark realization from a source section

Formalizes `shields-2026-skew-ribbon-period.tex`, "A returned section realizes the whole
polynomial" (`prop:noncell-realization`): "Cross multiplication, irreducibility and primitive
canonical normalization give `P = Q_J`."

`EmptySourceSection` is the content of the section argument that depends on the source lists: a
connected `J` of span `R` such that every specialization `φ` killing `Q_J = s_J` and not the
coefficient of `h_R` in `Q_J` is the image, under a scaling `h_j ↦ ξ^j φ(h_j)` with `ξ ≠ 0`, of a
specialization `ψ` killing `s_E`.  From it `empty_noncell_realization_of_section` derives
`EmptyNoncellRealization`: `ψ(Φ_η(P)) = ψ(L) ψ(s_E) = 0`, the weighted homogeneity of `P` removes
the scaling, and `eq_or_eq_neg_of_vanishing` gives `P = ± Q_J`.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing SkewMarkedFactor MvPolynomial

/-- The ring homomorphism `h_j ↦ ξ^j φ(h_j)`. -/
noncomputable def scaleHom {K : Type} [Field K] (ξ : K) (φ : Lambda →+* K) : Lambda →+* K :=
  (eval₂Hom (φ.comp C) fun j : ℕ+ => ξ ^ (j : ℕ) * φ (X j))

theorem scaleHom_X {K : Type} [Field K] (ξ : K) (φ : Lambda →+* K) (j : ℕ+) :
    scaleHom ξ φ (X j) = ξ ^ (j : ℕ) * φ (X j) := by
  simp [scaleHom]

/-- A weighted homogeneous polynomial scales by `ξ^d`. -/
theorem scaleHom_of_homogeneous {K : Type} [Field K] (ξ : K) (φ : Lambda →+* K) {P : Lambda}
    {d : ℕ} (hP : IsWeightedHomogeneous (fun j : ℕ+ => (j : ℕ)) P d) :
    scaleHom ξ φ P = ξ ^ d * φ P := by
  have hφ : φ = eval₂Hom (φ.comp C) fun j : ℕ+ => φ (X j) := by
    refine ringHom_ext (fun r => ?_) (fun j => ?_)
    · rw [eval₂Hom_C]; rfl
    · rw [eval₂Hom_X']
  have h1 : scaleHom ξ φ P = P.eval₂ (φ.comp C) fun j : ℕ+ => ξ ^ (j : ℕ) * φ (X j) := rfl
  have h2 : φ P = P.eval₂ (φ.comp C) fun j : ℕ+ => φ (X j) := by
    conv_lhs => rw [hφ]
    rfl
  rw [h1, h2, eval₂_eq, eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hw : Finsupp.weight (fun j : ℕ+ => (j : ℕ)) m = d := hP (mem_support_iff.1 hm)
  have hprod : ∏ i ∈ m.support, (ξ ^ (i : ℕ) * φ (X i)) ^ m i =
      ξ ^ d * ∏ i ∈ m.support, φ (X i) ^ m i := by
    simp only [mul_pow, Finset.prod_mul_distrib, ← pow_mul, Finset.prod_pow_eq_pow_sum]
    congr 2
    rw [← hw, Finsupp.weight_apply, Finsupp.sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [mul_comm]
  rw [hprod]; ring

/-- **The source section** (statement): at an empty fine mark there is a connected `J` of span `R`
such that every specialization `φ` of `Λ` killing `s_J` and not the coefficient `c` of `h_R` in
`s_J = c h_R + r` is the scaling `h_j ↦ ξ^j φ(h_j)`, `ξ ≠ 0`, of `ψ ∘ Φ_η` for a specialization
`ψ` killing `s_E`. -/
def EmptySourceSection : Prop :=
  ∀ (n : ℕ) (F H : Diagram) (χ χ' : Chart) (k b u : ℕ) (P L : Lambda) (R : ℕ+),
    AlignedSetting n F H χ' → FullImageHyp F H χ χ' k b u → (R : ℕ) = k + b →
    FullImageData χ χ' u P L R → ¬ DistinctPhases χ'.ω → NoncellInterior χ' → u = 0 →
    ∃ J : Diagram, IsConnectedSkew J ∧ span J = R ∧
      ∀ (c r : Lambda), c ∈ supported ℚ {k : ℕ+ | k ≠ R} → r ∈ supported ℚ {k : ℕ+ | k ≠ R} →
        cellSchur J = c * X R + r →
        ∀ (K : Type) (_ : Field K) (φ : Lambda →+* K), φ (cellSchur J) = 0 → φ c ≠ 0 →
          ∃ (ψ : Lambda →+* K) (ξ : K), ξ ≠ 0 ∧ ψ (cellSchur χ.ω.E) = 0 ∧
            ∀ j : ℕ+, ψ (compositionMap χ'.ω (X j)) = ξ ^ (j : ℕ) * φ (X j)

/-- **`prop:noncell-realization`, empty-mark branch**, from the source section. -/
theorem empty_noncell_realization_of_section (h : EmptySourceSection) :
    EmptyNoncellRealization := by
  intro n F H χ χ' k b u P L R hset hyp hR hdata hdist hnc hu
  obtain ⟨J, hJ, hspan, hkill⟩ := h n F H χ χ' k b u P L R hset hyp hR hdata hdist hnc hu
  obtain ⟨hPprim, hPirr, -, -, ⟨d, hhom⟩, hL0, -, -, hΦP⟩ := hdata
  obtain ⟨c, r, hc, hr, hc0, hs⟩ := cellSchur_top_decomp hJ R hspan.symm
  have hQprim : IsPrimitiveIntegral (cellSchur J) := isPrimitiveIntegral_cellSchur hJ.1
  have hQirr : Irreducible (cellSchur J) := irreducible_cellSchur_connected hJ
  have hQ0 : cellSchur J ≠ 0 := hQirr.ne_zero
  have hdeg : degreeOf R (cellSchur J) = 1 := degreeOf_cellSchur_span hJ R hspan.symm
  have hcR : degreeOf R c = 0 := by
    by_contra h0
    exact SkewGluing.notMem_vars_of_mem_supported hc (mem_vars_iff_degreeOf_ne_zero.mpr h0)
  have hndvd : ¬ cellSchur J ∣ c := by
    rintro ⟨m, hm⟩
    have hm0 : m ≠ 0 := by rintro rfl; exact hc0 (by simpa using hm)
    have := congrArg (degreeOf R) hm
    rw [degreeOf_mul_eq hQ0 hm0, hdeg, hcR] at this
    omega
  refine ⟨J, hJ, ?_⟩
  refine eq_or_eq_neg_of_vanishing hPprim hPirr hQprim hQirr hndvd ?_
  intro K _ φ hφ hφc
  obtain ⟨ψ, ξ, hξ, hψE, hψX⟩ := hkill c r hc hr hs K inferInstance φ hφ hφc
  have h0 : ψ (compositionMap χ'.ω P) = 0 := by rw [hΦP, map_mul, hψE, mul_zero]
  have hθ : ψ.comp (compositionMap χ'.ω).toRingHom = scaleHom ξ φ := by
    refine ringHom_ext (fun q => ?_) (fun j => ?_)
    · have := RingHom.ext_rat ((ψ.comp (compositionMap χ'.ω).toRingHom).comp C)
        ((scaleHom ξ φ).comp C)
      exact congrArg (fun f => f q) this
    · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
      rw [hψX, scaleHom_X]
  have h1 : scaleHom ξ φ P = 0 := by
    rw [← hθ]; exact h0
  rw [scaleHom_of_homogeneous ξ φ hhom] at h1
  exact (mul_eq_zero.1 h1).resolve_left (pow_ne_zero _ hξ)

end SkewRibbonPeriod
