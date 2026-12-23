-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Comparison/LandingBaselineProducer.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Comparison/LandingBaselineProducer.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Comparison/LandingBaselineProducer.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Comparison.LandingEmptyHyp
import SkewRibbonRecognition.Comparison.LandingFirstRespBlock

/-!
# The baseline data `(Q, β, τ)` of an ordinary landing

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:ordinary-baseline` and
`ph:intercept-exclusion`: the concrete choice `τ = [s < δ]`, `β = s - δ + τ r`, `Q = M r + δ`.
The residue `β` lies in `[0, r)` and differs from `s` because `0 < |δ| < r` and `s ≤ v`; so the
producer of `EmptyBaselineHyp` needs no divisibility hypothesis.  `emptyBaselineHyp_of_current`
assembles the structure from the native lists, the original mark and the current equality.

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open SkewGluing

variable {L : LandingData} {s t : ℕ}

/-- The shift index `τ = [s < δ]`. -/
noncomputable def baseTau (L : LandingData) (s : ℕ) : ℕ := by
  classical
  exact if (s : ℤ) < L.δ then 1 else 0

/-- The residue `β = s - δ + τ r`. -/
noncomputable def baseBeta (L : LandingData) (s : ℕ) : ℕ :=
  ((s : ℤ) - L.δ + (baseTau L s : ℤ) * L.μ.period).toNat

theorem baseline_numeric (hph : L.μ.HasPhases s t) :
    (baseBeta L s : ℤ) < L.μ.period ∧
      landingQ L + baseBeta L s = (L.M + baseTau L s) * L.μ.period.toNat + s ∧
      s ≠ baseBeta L s := by
  obtain ⟨hr1, -⟩ := period_span L.legal
  have hnar := L.legal.2.2.1
  unfold MarkedInner.IsNarrow at hnar
  have hrz : ((L.μ.period.toNat : ℕ) : ℤ) = L.μ.period := Int.toNat_of_nonneg (by omega)
  have hw := L.w_lt
  have hwne : (L.w : ℤ) ≠ L.μ.width := by exact_mod_cast L.w_ne
  have hδ : L.δ = (L.μ.width : ℤ) - L.w := rfl
  have hQ := landingQ_cast (L := L)
  have hs : (s : ℤ) ≤ L.μ.width ∧ (L.μ.W = ∅ → s = 0 ∧ L.μ.width = 0) := by
    rcases hph with ⟨hW, h0, -⟩ | ⟨hne, h1, h2, -⟩
    · exact ⟨by omega, fun _ => ⟨by omega, MarkedInner.width_eq_zero_of_eq_empty hW⟩⟩
    · exact ⟨by have := h2; simpa [MarkedInner.widthZ] using this, fun h => by
        simp [h] at hne⟩
  have hτ : (baseTau L s : ℤ) = if (s : ℤ) < L.δ then 1 else 0 := by
    unfold baseTau; split_ifs <;> simp
  have hb : (baseBeta L s : ℤ) = (s : ℤ) - L.δ + (baseTau L s : ℤ) * L.μ.period := by
    unfold baseBeta
    apply Int.toNat_of_nonneg
    split_ifs at hτ with h <;> rw [hτ] <;> nlinarith
  refine ⟨?_, ?_, ?_⟩
  · split_ifs at hτ with h <;> rw [hb, hτ] <;> nlinarith
  · have : ((landingQ L + baseBeta L s : ℕ) : ℤ) =
        (((L.M + baseTau L s) * L.μ.period.toNat + s : ℕ) : ℤ) := by
      push_cast
      rw [hQ, hb, hrz]; ring
    exact_mod_cast this
  · intro h
    have h' : (s : ℤ) = baseBeta L s := by exact_mod_cast h
    have hδ0 : L.δ ≠ 0 := by omega
    split_ifs at hτ with h2 <;> rw [hb, hτ] at h' <;>
      first | exact hδ0 (by linarith) | nlinarith

/-- **The producer of the baseline hypotheses** from the original mark and the current equality,
at an ordinary landing. -/
def emptyBaselineHyp_of_current (o : OriginalMark L) (hcurE : CurrentEq L)
    (hc : L.μ.case = .a) (hph : L.μ.HasPhases s t) :
    EmptyBaselineHyp L s t L.μ.period.toNat L.μ.width (natRows L) (natCols L t)
      (landingQ L) (baseBeta L s) (baseTau L s) := by
  obtain ⟨hr1, -⟩ := period_span L.legal
  obtain ⟨h1, h2, h3⟩ := baseline_numeric hph
  have nl := natListFacts hc hph
  have hrz : ((L.μ.period.toNat : ℕ) : ℤ) = L.μ.period := Int.toNat_of_nonneg (by omega)
  refine ⟨o, hcurE, hc, hph, hrz, rfl, nl.hBinj, nl.hCinj, nl.hρ, nl.hκ, nl.hBset, nl.hCset,
    nl.hlo, ?_, ?_, h2, h3⟩
  · have hN' : (span L.E : ℤ) = (span L.V : ℤ) * L.μ.period + L.μ.width :=
      MarkedInner.span_compose L.connV L.legal
    have h1 : L.Q = (span L.E : ℤ) - L.w := rfl
    have hMM : (L.M : ℤ) = span L.V := rfl
    have hδ : L.δ = (L.μ.width : ℤ) - L.w := rfl
    rw [landingQ_cast, h1, hN', ← hMM, hδ, hrz]; ring
  · rw [← hrz] at h1; exact_mod_cast h1

end SkewRibbonRecognition.Comparison
