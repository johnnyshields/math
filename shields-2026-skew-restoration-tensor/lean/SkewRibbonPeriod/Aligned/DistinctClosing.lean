-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Aligned/DistinctClosing.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Aligned/DistinctClosing.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Aligned/DistinctClosing.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Aligned.AlignedClosing
import SkewRibbonPeriod.Aligned.DerivativeStock
import SkewRibbonPeriod.Aligned.MarkedCore

/-!
# The last step of the distinct-phase realization

Supports `prop:distinct-realization` in `shields-2026-skew-ribbon-period.tex` (`app:aligned`):
"the images of `ι_γ P` and `s_{J_0}` differ by a low rational scalar.  In the independent fine pivot
coordinates this scalar is rational constant.  Primitivity and the actual top phase make it the
canonical sign.  Apply the physical identity or antitransposition to `J_0` prescribed by `γ`."

`eq_or_eq_neg_of_image`: if `a Φ_{η₀}(P) = b Φ_{η₀}(Q)` with `a`, `b` nonzero below the period and
`P`, `Q` primitive integral, then `P = ± Q`.  Triangular cancellation gives `P ∣ Q` and `Q ∣ P`,
and primitivity fixes the unit.  `canonical_of_core_image` applies it with `Q = s_{J_0}` and the
carried involution, giving `CanonicalRealization P`.

`JLower.toJointBelow` is the converse of `JointBelow.toJLower`.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing SkewMarkedFactor MvPolynomial

/-- **Equal images up to low factors give associated polynomials.** -/
theorem exists_C_mul_of_image {η : MarkedInner} (hη : η.IsLegal) {P Q a b : Lambda}
    (hP0 : P ≠ 0) (hQ0 : Q ≠ 0) (ha0 : a ≠ 0) (hb0 : b ≠ 0)
    (ha : a ∈ supported ℚ {k : ℕ+ | (k : ℕ) < η.period.toNat})
    (hb : b ∈ supported ℚ {k : ℕ+ | (k : ℕ) < η.period.toNat})
    (h : a * compositionMap η P = b * compositionMap η Q) :
    ∃ r : ℚ, r ≠ 0 ∧ P = C r * Q := by
  have hPQ : P ∣ Q := dvd_of_image_dvd hη hQ0 hb0 (degreeOf_pv_eq_zero_of_low hη hb)
    ⟨a, by rw [← h, mul_comm]⟩
  have hQP : Q ∣ P := dvd_of_image_dvd hη hP0 ha0 (degreeOf_pv_eq_zero_of_low hη ha)
    ⟨b, by rw [h, mul_comm]⟩
  obtain ⟨v, hv⟩ := associated_of_dvd_dvd hQP hPQ
  obtain ⟨r, hr⟩ := MvPolynomial.isUnit_iff_eq_C_of_isReduced.1 v.isUnit
  have hr0 : r ≠ 0 := by
    intro h0
    have := v.isUnit
    rw [hr.2, h0, C_0] at this
    exact not_isUnit_zero this
  exact ⟨r, hr0, by rw [← hv, hr.2, mul_comm]⟩

/-- **The distinct-phase realization from its core image.**  If
`a Φ_{η₀}(ι_γ P) = b Φ_{η₀}(s_{J₀})` with low nonzero `a`, `b`, then `P` is `± s_J` for `J = J₀`
or `AT(J₀)`. -/
theorem canonical_of_core_image {η₀ : MarkedInner} (hη₀ : η₀.IsLegal) (γ : Bool) {P a b : Lambda}
    {J₀ : Diagram} (hJ₀ : IsConnectedSkew J₀) (hP : IsPrimitiveIntegral P) (ha0 : a ≠ 0)
    (hb0 : b ≠ 0) (ha : a ∈ supported ℚ {k : ℕ+ | (k : ℕ) < η₀.period.toNat})
    (hb : b ∈ supported ℚ {k : ℕ+ | (k : ℕ) < η₀.period.toNat})
    (h : a * compositionMap η₀ (carriedInvolution γ P) = b * compositionMap η₀ (cellSchur J₀)) :
    CanonicalRealization P := by
  set J : Diagram := if γ then antitranspose J₀ else J₀ with hJdef
  have hJ : IsConnectedSkew J := by
    rw [hJdef]; split_ifs
    · exact isConnectedSkew_antitranspose hJ₀
    · exact hJ₀
  have hinv : carriedInvolution γ (carriedInvolution γ P) = P ∧
      carriedInvolution γ (cellSchur J₀) = cellSchur J := by
    cases γ
    · simp [carriedInvolution, hJdef]
    · simp only [carriedInvolution, ite_true, hJdef]
      exact ⟨schurInvolution_involutive P, (cellSchur_antitranspose J₀).symm⟩
  have hιP0 : carriedInvolution γ P ≠ 0 := by
    intro h0
    apply hP.2.1
    rw [← hinv.1, h0, map_zero]
  obtain ⟨r, hr0, hr⟩ := exists_C_mul_of_image hη₀ hιP0
    (irreducible_cellSchur_connected hJ₀).ne_zero ha0 hb0 ha hb h
  have hPJ : P = C r * cellSchur J := by
    rw [← hinv.1, hr, map_mul, hinv.2]
    cases γ <;> simp [carriedInvolution, algHom_C]
  have hsm : r • cellSchur J = P := by rw [hPJ, smul_eq_C_mul]
  refine ⟨J, hJ, ?_⟩
  rcases eq_one_or_neg_one_of_smul hP (isPrimitiveIntegral_cellSchur hJ.1) hsm with h1 | h1
  · left; rw [← hsm, h1, one_smul]
  · right; rw [← hsm, h1, neg_one_smul]

/-- The converse of `JointBelow.toJLower`. -/
theorem JLower.toJointBelow {n : ℕ} (h : JLower n) : JointBelow n := by
  intro P hall
  refine ⟨fun ⟨F, hF, hr⟩ G hG => (h P F hF (hall F hF)).1 hr G hG,
    fun ⟨F, G, hF, hG, hn⟩ => (h P F hF (hall F hF)).2.1 ⟨G, hG, hn⟩, ?_⟩
  intro F H hF hH hrF hrH χ χ' hχ hχ'
  exact (h P F hF (hall F hF)).2.2 F H hF hH hrF hrH χ χ' hχ hχ'

end SkewRibbonPeriod
