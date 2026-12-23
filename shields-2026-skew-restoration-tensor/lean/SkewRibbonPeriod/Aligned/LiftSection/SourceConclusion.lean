-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Aligned/LiftSection/SourceConclusion.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Aligned/LiftSection/SourceConclusion.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Aligned/LiftSection/SourceConclusion.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Aligned.LiftSection.Reduction
import SkewRibbonPeriod.Aligned.IntegralContent
import SkewMarkedFactor.ReducedNumerator

/-!
# Two primitive irreducibles with a common generic zero locus are equal up to sign

Formalizes `shields-2026-skew-ribbon-period.tex`, "A returned section realizes the whole
polynomial" (`prop:noncell-realization`): "Cross multiplication, irreducibility and primitive
canonical normalization give `P = Q_J`."

If `P` and `Q` are primitive integral irreducible polynomials, `κ` is not a multiple of `Q`, and
every specialization to a field that kills `Q` and not `κ` kills `P`, then `P = ± Q`.  The generic
point of `V(Q)` is the quotient `Λ → Frac(Λ/(Q))`.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing

/-- **`P = ± Q_J` from the vanishing of `P` on the section locus.** -/
theorem eq_or_eq_neg_of_vanishing {P Q κ : Lambda} (hP : IsPrimitiveIntegral P)
    (hPi : Irreducible P) (hQ : IsPrimitiveIntegral Q) (hQi : Irreducible Q) (hκ : ¬ Q ∣ κ)
    (h : ∀ (K : Type) (_ : Field K) (φ : Lambda →+* K), φ Q = 0 → φ κ ≠ 0 → φ P = 0) :
    P = Q ∨ P = -Q := by
  have hprime : Prime Q := hQi.prime
  have : (Ideal.span {Q}).IsPrime := (Ideal.span_singleton_prime hQi.ne_zero).2 hprime
  let π : Lambda →+* (Lambda ⧸ Ideal.span {Q}) := Ideal.Quotient.mk _
  let φ : Lambda →+* FractionRing (Lambda ⧸ Ideal.span {Q}) :=
    (algebraMap _ _).comp π
  have hinj : Function.Injective (algebraMap (Lambda ⧸ Ideal.span {Q})
      (FractionRing (Lambda ⧸ Ideal.span {Q}))) := IsFractionRing.injective _ _
  have hker : ∀ f : Lambda, φ f = 0 ↔ Q ∣ f := by
    intro f
    simp only [φ, RingHom.comp_apply]
    rw [map_eq_zero_iff _ hinj, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
  have hPz : φ P = 0 := h _ inferInstance φ ((hker Q).2 dvd_rfl) (fun h0 => hκ ((hker κ).1 h0))
  have hassoc : Associated Q P := hQi.associated_of_dvd hPi ((hker P).1 hPz)
  obtain ⟨q, -, hq⟩ := SkewMarkedFactor.scalar_of_associated hassoc
  rcases eq_one_or_neg_one_of_smul hQ hP hq.symm with h1 | h1
  · left; rw [hq, h1, one_smul]
  · right; rw [hq, h1, neg_one_smul]; ring

end SkewRibbonPeriod
