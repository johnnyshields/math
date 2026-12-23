/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonPeriod.Aligned.LiftSection.CoreLiteralTransport
import SkewRibbonPeriod.Aligned.LiftSection.PositiveWindowsTransport

/-!
# The literal composite at a positive coincident mark, from the beta lists

Formalizes `shields-2026-skew-ribbon-period.tex`, "A returned section realizes the whole
polynomial" (`prop:noncell-realization`, `eq:capped-core-quotient`), positive width.

For an ordinary-(a) coincident mark `ν` of phase `σ` and a connected `J`, the composite `ν ∘ J` has
the residue quotient `J` at phase `σ` (`residueQuotient_coinA`).  The residue quotient of a
connected `E` at the same phase and the same `J` therefore fixes the lists of `E` on the residue
class of `σ` modulo the period, and the beta lists determine a connected diagram up to translation
(`exists_translate_of_lists_eq`).  What the quotient does not fix is the content off that class.

`AgreesOffPhase E C q σ` is that content: the upper and lower lists of `E` and `C` agree at every
integer outside the residue class of `σ`.  The residue quotient plus matched end windows alone do
not imply it, and without it the claim is false for an arbitrary connected `E`: the phase of a
window-compatible mark need not even be that of the residue quotient (`abstract_counterexample` in
`scripts/check_phase_match_unique.py`).  Under it the literal composite is exactly the residue
quotient (`literal_iff_residueQuotient_agrees`, the positive-width analogue of
`literal_iff_listQuot_agrees`).

`PositiveAgreesOffPhase` is the statement of this agreement for the transported fine mark, and
`literalTransport_of_agreement` derives `LiteralTransport` from it, `PositivePhaseMatch`, and the
unconditional `positive_endWindowsT`.

Sorry-free.

**Differs from the paper's route.**  The empty-width statement states the agreement off the
multiples of the period through the word of the mark (`AgreesOffMark`); here it is stated against
the lists of the composite, since the tree has no off-residue formula for a positive-width
composite.
-/

namespace SkewRibbonPeriod

open SkewGluing SkewMarkedFactor SkewGluing.MarkedInner

/-- **`E` agrees with `C` off a residue class.**  At every integer outside the class of `σ`
modulo `q`, the upper lists of `E` and `C` agree and the lower lists agree. -/
def AgreesOffPhase (E C : Diagram) (q σ : ℤ) : Prop :=
  ∀ x : ℤ, ¬ q ∣ x - σ → ((x ∈ betaX E ↔ x ∈ betaX C) ∧ (x ∈ betaY E ↔ x ∈ betaY C))

/-- **The literal composite at a coincident mark, from the residue quotient and the off-residue
agreement.**  If a connected `E` has the residue quotient `J` at the phase `σ` of a coincident or
empty mark `ν`, and agrees with `ν ∘ J` off that class, then `E` is a translate of `ν ∘ J`. -/
theorem literal_of_residueQuotient_agrees {ν : MarkedInner} {σ : ℤ} (h : CoinA ν σ)
    {E J : Diagram} (hE : IsConnectedSkew E) (hJ : IsConnectedSkew J)
    (hQ : ResidueQuotient E ν.period σ J) (hA : AgreesOffPhase E (ν.compose J) ν.period σ) :
    ∃ v, E = translate v (ν.compose J) := by
  have hC : IsConnectedSkew (ν.compose J) := h.1.isConnectedSkew_compose hJ
  have hR := residueQuotient_coinA h hJ
  have hX : betaX (ν.compose J) = betaX E := by
    ext x
    by_cases hd : ν.period ∣ x - σ
    · exact ⟨fun hx => ((hQ.1 x).2 ((hR.1 x).1 ⟨hx, hd⟩)).1,
        fun hx => ((hR.1 x).2 ((hQ.1 x).1 ⟨hx, hd⟩)).1⟩
    · exact (hA x hd).1.symm
  have hY : betaY (ν.compose J) = betaY E := by
    ext y
    by_cases hd : ν.period ∣ y - σ
    · exact ⟨fun hy => ((hQ.2 y).2 ((hR.2 y).1 ⟨hy, hd⟩)).1,
        fun hy => ((hR.2 y).2 ((hQ.2 y).1 ⟨hy, hd⟩)).1⟩
    · exact (hA y hd).2.symm
  exact exists_translate_of_lists_eq hC hE hX hY

/-- **The literal composite at a coincident mark is exactly the residue quotient plus the
off-residue agreement** (positive-width analogue of `literal_iff_listQuot_agrees`; the mark has
phase `σ`, which is `0` for an empty mark). -/
theorem literal_iff_residueQuotient_agrees {ν : MarkedInner} {σ : ℤ} (h : CoinA ν σ)
    {E J : Diagram} (hE : IsConnectedSkew E) (hJ : IsConnectedSkew J) :
    (∃ v, E = translate v (ν.compose J)) ↔
      ResidueQuotient E ν.period σ J ∧ AgreesOffPhase E (ν.compose J) ν.period σ := by
  have hC : IsConnectedSkew (ν.compose J) := h.1.isConnectedSkew_compose hJ
  constructor
  · rintro ⟨v, rfl⟩
    exact ⟨residueQuotient_translate_coinA h hJ v, fun x _ =>
      ⟨by rw [mem_betaX_translate hC], by rw [mem_betaY_translate hC]⟩⟩
  · rintro ⟨hQ, hA⟩
    exact literal_of_residueQuotient_agrees h hE hJ hQ hA

/-- **The off-residue agreement of the source with `ν ∘ J`, for the transported fine mark**
(statement).  In the context of `LiteralTransport`, for the transport `ν` of the fine mark that
carries the two window inclusions and has the residue phase `τ` of `E` as its phase, the source
`E` agrees with `ν ∘ J` off the residue class of `τ`, `J` being the residue quotient of
`PositivePhaseData`.  This is the part of the strengthened induction that the residue quotient and
the matched windows do not carry. -/
def PositiveAgreesOffPhase : Prop :=
  ∀ (n : ℕ) (F H : Diagram) (χ χ' : Chart) (k b u : ℕ) (P L : Lambda) (R : ℕ+),
    AlignedSetting n F H χ' → FullImageHyp F H χ χ' k b u → (R : ℕ) = k + b →
    FullImageData χ χ' u P L R → ¬ DistinctPhases χ'.ω → NoncellInterior χ' → 0 < u →
    χ'.ω.case = .a → ∀ (τ : ℕ) (J : Diagram),
    PositivePhaseData χ.ω.E χ'.period.toNat u R τ J →
      ∀ ν : MarkedInner, (ν = χ'.ω ∨ ν = χ'.ω.rotate) → ν.IsLegal → ν.period = χ'.ω.period →
        (∀ x ∈ betaX χ.ω.E, 0 < x → x < (χ'.period.toNat : ℤ) → x ∈ betaX ν.E) →
        (∀ y ∈ betaY ν.E, y < (χ'.period.toNat : ℤ) → y ∈ betaY χ.ω.E) → ν.IsPhases τ τ →
        AgreesOffPhase χ.ω.E (ν.compose J) ν.period τ

/-- **`LiteralTransport` from the phase match and the off-residue agreement.**  The binders are
supplied as follows.  The transport `ν`, its legality, period and the two window inclusions come
from `positive_endWindowsT`; the phase `ν.IsPhases τ τ` from `PositivePhaseMatch` (`hM`); the
residue quotient `J`, its connectedness and span `R` from the `PositivePhaseData` hypothesis of
`LiteralTransport` itself; the connectedness of `E` from `FullImageHyp`; and the agreement of `E`
with `ν ∘ J` off the residue class of `τ` from `PositiveAgreesOffPhase` (`hAg`).  The literal
composite then follows from `literal_of_residueQuotient_agrees`, with `A = J`.

Unproved hypotheses: `hM` and `hAg`. -/
theorem literalTransport_of_agreement (hM : PositivePhaseMatch) (hAg : PositiveAgreesOffPhase) :
    LiteralTransport := by
  intro n F H χ χ' k b u P L R hset hyp hR hdata hdist hnc hu hca τ J hph
  obtain ⟨ν, hν, hνl, hνp, hX, hY⟩ :=
    positive_endWindowsT n F H χ χ' k b u P L R hset hyp hR hdata hdist hnc hu
  have hη := fine_isLegalNonempty hyp hu
  have hphν := hM n F H χ χ' k b u P L R hset hyp hR hdata hdist hnc hu hca τ J hph ν hν hνl hνp
    hX hY
  have hAgν := hAg n F H χ χ' k b u P L R hset hyp hR hdata hdist hnc hu hca τ J hph ν hν hνl hνp
    hX hY hphν
  obtain ⟨hχ, hχ', -⟩ := id hyp
  have hE : IsConnectedSkew χ.ω.E := hχ.2.2.2.1.1
  have hq : (χ'.period.toNat : ℤ) = χ'.ω.period := hχ'.period_toNat
  have hνn : ν.IsLegalNonempty := by
    rcases hν with rfl | rfl
    · exact hη
    · exact hη.rotate
  have hνa : ν.case = .a := by
    rcases hν with rfl | rfl
    · exact hca
    · rw [rotate_case, hca]; rfl
  have hcoin : CoinA ν (τ : ℤ) := ⟨hνl, Or.inr ⟨hνn.2, hνa, hphν⟩⟩
  have hQ : ResidueQuotient χ.ω.E ν.period (τ : ℤ) J := by
    have := hph.quot
    rwa [hq, ← hνp] at this
  obtain ⟨v, hv⟩ := literal_of_residueQuotient_agrees hcoin hE hph.connJ hQ hAgν
  exact ⟨ν, hν, hνl, hνp, hX, hY, J, v, hph.connJ, hph.spanJ, hv⟩

end SkewRibbonPeriod
