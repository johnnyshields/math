-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/MixedColumnLinkNeutral.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/MixedColumnLinkNeutral.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/MixedColumnLinkNeutral.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.NeutralInterfaces
import SkewRibbonRecognition.Cofaces.MixedRowResidual
import SkewRibbonRecognition.Cofaces.MixedValueRational
import SkewRibbonRecognition.Cofaces.ProfileMem
import SkewRibbonRecognition.Cofaces.ClockPoly
import SkewRibbonRecognition.Cofaces.LandingLeftRow5

/-!
# The unrestricted mixed column equation

Formalizes `shields-2026-skew-ribbon-recognition.tex`, section "Finite comparisons on actual
composition charts" (`sec:comparison`, `ph:zero-matrix`): the column equation
`η Q_{N+δ-g} = -b`, with a mark-only normalizer `η` and intercept `b`, at every available
denominator input `g` with target in `(v, N)`, for every phase `t ≥ 0`, from the two interface
propositions `CofaceDecomp` and `CohMixedPointMarkOnly`.

At the coherent mixed point the value of the first response is `-(η Q + R_1 Z)`, where `R_1` is
the returned coordinate and `Z` the correction coefficient; it is also a quotient of polynomials
in the non-outside coordinates, which are mark letters or `R_1`; and `R_1 = c₀ h_N + ρ` with `h_N`
transcendental over the letters below.  The coefficients `-ηQ` and `-Z` then lie in the mark field.

* `mixedColumnLink_of_interfaces`: `MixedColumnLink`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing Comparison SkewCoframeRigidity SkewCoframeRigidity.Coframe
open SkewCoframeRigidity.FixedCap

/-- **`ph:zero-matrix`, the column equations, at every phase.** -/
theorem mixedColumnLink_of_interfaces (hCD : CofaceDecomp) (hMO : CohMixedPointMarkOnly) :
    MixedColumnLink := by
  classical
  intro n F H χ ψ L hb hcd hw s t hph σ hσ g h1 h2 hoc
  have hl : L.μ.IsLegal := L.legal
  have hJ : IsConnectedSkew L.μ.E := hl.1.1
  have hWne : L.μ.W.Nonempty := by
    by_contra hne
    have hW : L.μ.W = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
    have h1 := MarkedInner.IsLegalEmpty.case_a ⟨L.legal, hW⟩
    rw [hcd] at h1; exact absurd h1 (by decide)
  have hph' : L.μ.HasPhases s t := Or.inr ⟨hWne, hph⟩
  obtain ⟨hr1, hspan⟩ := period_span hl
  obtain ⟨ht0, hts, hsv, hv1⟩ := mixed_phases hl hcd hph'
  have hnar := hl.2.2.1
  unfold MarkedInner.IsNarrow at hnar
  obtain ⟨c, hG0, hal, hmark⟩ := hMO hcd hph'
  have hd0 : 0 < (g.val : ℤ) - L.δ := by omega
  have hdr : (g.val : ℤ) - L.δ < L.μ.period := by omega
  have hsp : (span L.μ.E : ℤ) = (cellProfile L.μ.E).2.xi 0 := span_eq_xi_zero hJ
  obtain ⟨hρi, hκi, hρ, hκ⟩ := landing_listing_facts hcd hph'
  set h := pointAlphabet c s.toNat t.toNat with hhdef
  have hh : ∀ n : ℤ, n ≤ (span L.μ.E : ℤ) → h n = cohH n := fun n hn =>
    pointAlphabet_eq_cohH c hal n hn
  set ρ := listOf (landingRows L) (landingRows L).card with hρdef
  set κ := listOf (landingColsMix L s.toNat t.toNat) (landingRows L).card with hκdef
  set lam : ℤ → CohField := ellResp h L.μ.period.toNat ρ κ σ with hlam
  have htY : t ∈ betaY L.μ.E :=
    (mem_betaY_iff_Yw hJ t).2 ⟨ht0, by omega, (mixed_slots hl hcd hph').2.1⟩
  obtain ⟨β, hβ, -⟩ := native_top_row hl hcd hph' ρ κ hρi hκi hρ hκ
  obtain ⟨hetaeq, hηne⟩ := leftRow_top hcd hph' ρ κ hρi hκi hρ hκ h hh hσ hβ
  have hηmem : lam (span L.μ.E : ℤ) ∈ letterField (L.μ.width + 1) := by
    have : lam (span L.μ.E : ℤ) = (jtG cohH ρ κ)⁻¹ σ β := hetaeq
    rw [this]
    exact leftRow_top_mem hcd hph' ρ κ hρi hκi hρ hκ h hh hσ hβ
  -- the decomposition of the value
  have hdec := hCD L.μ.E hJ lam t
    (fun x hx => by
      by_contra hxn
      exact hx (leftRow_eq_zero_of_not_mem hcd hph' ρ κ hρi hκi hρ hκ h hh hσ hxn))
    hηne htY
    (fun y hy hyt => leftRow_kernel hcd hph' ρ κ hρi hκi hρ hκ h hh hσ hy hyt)
    ((g.val : ℤ) - L.δ) hd0 (by omega)
  rw [leftRow_residual hcd hph' c hG0 hal hσ] at hdec
  have hV := mixedPointValue_eq_row hcd hph' c hal hσ g hd0
  set R1 := c (.inr (.inr (.inr 1))) with hR1
  set Qc := cofaceQcoh (cellProfile L.μ.E).2 ((span L.μ.E : ℤ) - ((g.val : ℤ) - L.δ)) with hQc
  set Zc := cofaceZ (cellProfile L.μ.E).2 t ((g.val : ℤ) - L.δ) with hZc
  rw [hdec] at hV
  -- membership of the coefficients
  have hNN : (cellProfile L.μ.E).2.xi 0 = ((span L.μ.E : ℕ) : ℤ) := hsp.symm
  have hQmem : Qc ∈ letterField (span L.μ.E) :=
    cofaceQcoh_mem _ hNN _ (by omega)
  have hZmem : Zc ∈ letterField (span L.μ.E) := cofaceZ_mem _ hNN _ _ hd0.le
  have hvN : L.μ.width + 1 ≤ span L.μ.E := by omega
  have hηN : lam (span L.μ.E : ℤ) ∈ letterField (span L.μ.E) :=
    letterField_mono hvN hηmem
  -- the value as a rational function of the clock
  have hD : (Matrix.of fun i j => pointAlphabet c s.toNat t.toNat
      (listOf (landingRows L) (landingRows L).card i -
        listOf (landingColsMix L s.toNat t.toNat) (landingRows L).card j)).det ≠ 0 :=
    jtG_h_det_ne_zero hcd hph' ρ κ hρi hκi hρ hκ h hh hσ
  obtain ⟨p, q, hv, hq, hpq⟩ := mixedPointValue_rational hcd s.toNat t.toNat σ g hoc c hG0 hD
  have hF0 : ∀ r : MvPolynomial (LandingCoords L) ℚ,
      (∀ j ∈ outsideCoordSet L, j ∉ r.vars) →
      MvPolynomial.aeval c r ∈ clockSubalgebra (letterField (L.μ.width + 1)) R1 :=
    fun r hr => aeval_mem_clock _ R1 c (.inr (.inr (.inr 1))) rfl r (fun j hj =>
      by_cases (p := j = .inr (.inr (.inr 1))) (fun e => Or.inl e) (fun e =>
        Or.inr (hmark j (fun hjo => hr j hjo hj) e)))
  obtain ⟨P, hP, hPe⟩ := hF0 p (fun j hj => (hv j hj).1)
  obtain ⟨Q, hQ, hQe⟩ := hF0 q (fun j hj => (hv j hj).2)
  obtain ⟨c0, ρ', hc0, hρ'm, hc0ne, hR⟩ := returned_clock hcd hph' c hG0 hal
  have hrel : ((-(lam (span L.μ.E : ℤ) * Qc)) + (-Zc) * (c0 * cohLetters (span L.μ.E) + ρ')) *
      Q.eval (c0 * cohLetters (span L.μ.E) + ρ') =
        P.eval (c0 * cohLetters (span L.μ.E) + ρ') := by
    rw [← hR, hQe, hPe, ← hpq, hV]
    ring
  have hQR : Q.eval (c0 * cohLetters (span L.μ.E) + ρ') ≠ 0 := by
    rw [← hR, hQe]; exact hq
  obtain ⟨hx0, -⟩ := mem_of_clock_affine hvN hc0 hc0ne hρ'm
    (Subfield.neg_mem _ (Subfield.mul_mem _ hηN hQmem)) (Subfield.neg_mem _ hZmem) hP hQ hQR hrel
  refine ⟨lam (span L.μ.E : ℤ), -(lam (span L.μ.E : ℤ) * Qc), hηne, ?_, ?_, ?_⟩
  · simpa using hηmem
  · simpa using hx0
  · have : (cellProfile L.μ.E).2.xi 0 + L.δ - (g.val : ℤ) =
        (span L.μ.E : ℤ) - ((g.val : ℤ) - L.δ) := by omega
    rw [this]; ring

end SkewRibbonRecognition
