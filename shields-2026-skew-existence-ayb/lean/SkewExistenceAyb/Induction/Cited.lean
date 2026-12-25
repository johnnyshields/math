/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Induction.Maximal
import SkewExistenceAyb.Induction.Literal

/-!
# `lem:maximal` and `lem:losses` from the cited statements
-/

namespace SkewExistenceAyb.Induction

/-- **`lem:losses`** at every span, from the four statements of the companion papers. -/
theorem lossesStatement_of_cited (hP : PitchStatement) (hfix : FixedInnerMarkStatement)
    (hfaith : FaithfulCompositionStatement)
    (hFib : SkewExistenceAyb.Classification.PrescribedFiberStatement) (N : ℕ) :
    LossesStatement N :=
  lossesStatement_of_maximal hfix hfaith (maximalPitch_of_cited hP hfix hfaith hFib N)

open SkewGluing SkewRestorationClock.Words SkewExistenceAyb.Classification

/-- **`lem:maximal`, all clauses**, with the chart supplied on the first member: a template of
largest pitch `f` over both readings of the mate; the lag of the turned reading is below `f` and
the direct first difference is at a multiple of `f`; the two words are composites on one mark, and
the two ordered outers of any such pair of charts have no direct common template of proper
pitch. -/
theorem maximal_of_cited (hP : PitchStatement) (hfix : FixedInnerMarkStatement)
    (hfaith : FaithfulCompositionStatement) (hFib : PrescribedFiberStatement) {N : ℕ}
    {A B : Diagram} (h : IsNonrotationPair A B) (hN : span A ≤ N) (hF : FirstMarkBelow N)
    (hχ : ∃ χ : Chart, χ.IsProperLegal ∧ χ.IsChartOf A) :
    ∃ (T : Diagram) (hT : IsConnectedSkew T) (f : ℕ), (T = B ∨ T = rotate B) ∧ 2 ≤ f ∧
      f ≤ span A / 2 ∧ CommonTemplate f A T ∧
      (∀ (T' : Diagram) (f' : ℕ), IsConnectedSkew T' → (T' = B ∨ T' = rotate B) → 2 ≤ f' →
        f' ≤ span A / 2 → CommonTemplate f' A T' → f' ≤ f) ∧
      LagLt h.left (isConnectedSkew_rotate hT) f ∧
      (∀ i, uA hT i ≠ uA h.left i → (∀ j < i, uA hT j = uA h.left j) → f ∣ i) ∧
      (∃ χ χ' : Chart, χ.IsProperLegal ∧ χ'.IsProperLegal ∧ χ'.ω = χ.ω ∧ χ.IsChartOf A ∧
        χ'.IsChartOf T ∧ χ.period = f) ∧
      ∀ χ χ' : Chart, χ.IsProperLegal → χ'.IsProperLegal → χ'.ω = χ.ω → χ.IsChartOf A →
        χ'.IsChartOf T → χ.period = f → ∀ k, 2 ≤ k → k ≤ span χ.D / 2 →
          ¬ CommonTemplate k χ.D χ'.D := by
  classical
  -- the largest pitch over both readings
  let Q : ℕ → Prop := fun f => ∃ (T : Diagram) (_ : IsConnectedSkew T),
    (T = B ∨ T = rotate B) ∧ 2 ≤ f ∧ f ≤ span A / 2 ∧ CommonTemplate f A T
  obtain ⟨T₀, hT₀, f₀, hTB₀, h2, hle, ht₀⟩ :=
    exists_commonTemplate hP hFib h.left h.right h.coequal hχ
  have hQ₀ : Q f₀ := ⟨T₀, hT₀, hTB₀, h2, hle, ht₀⟩
  obtain ⟨T, hT, hTB, hf2, hfle, ht⟩ : Q (Nat.findGreatest Q (span A / 2)) :=
    Nat.findGreatest_spec hle hQ₀
  set f := Nat.findGreatest Q (span A / 2) with hf
  have max : ∀ (T' : Diagram) (f' : ℕ), IsConnectedSkew T' → (T' = B ∨ T' = rotate B) → 2 ≤ f' →
      f' ≤ span A / 2 → CommonTemplate f' A T' → f' ≤ f := fun T' f' hT' e a b c =>
    Nat.le_findGreatest b ⟨T', hT', e, a, b, c⟩
  obtain ⟨lag, dvd⟩ := maximalTemplate_of hP hfix hfaith hFib N A B h hN hF hχ T hT f hTB hf2
    hfle ht max
  have co : cellSchur A = cellSchur T := by
    rcases hTB with rfl | rfl
    exacts [h.coequal, h.coequal.trans (cellSchur_rotate B).symm]
  obtain ⟨χ, hχp, hch, hper⟩ := ht.exists_chart h.left hf2 hfle
  obtain ⟨E, -, -, -, hψ, chT⟩ := exists_outer hP hfix hfaith h.left hT co hχp hch hper ht
  refine ⟨T, hT, f, hTB, hf2, hfle, ht, max, lag, dvd,
    ⟨χ, ⟨E, χ.ω⟩, hχp, hψ, rfl, hch, chT, hper⟩, ?_⟩
  intro χ₁ χ₂ h₁ h₂ hω c₁ c₂ hp k hk hkM
  exact not_commonTemplate_outers_of_max hP h₁ h₂ hω c₁ c₂ hp h.left hT co.symm
    (fun f' a b c => max T f' hT hTB a b c) hk hkM

end SkewExistenceAyb.Induction
