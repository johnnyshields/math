/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Grid.FreeActionNativeClosed
import SkewRestorationClock.Grid.FreeActionGriddedS
import SkewRestorationClock.Grid.FreeActionMirrorEnd
import SkewRestorationClock.Grid.FreeActionNativeEnd
import SkewRestorationClock.Grid.FreeActionComponentFlags

/-!
# The free clause of `lem:extension` from the native head

Formalizes `shields-2026-skew-restoration-clock.tex`, «Calibration on the pitch grid»
(`lem:extension`, second sentence): "The same holds across a free cut head already known to be one of the
neutral choices through `K`", and «Compensated inputs and the last column» (`lem:free-action`).

`hfree_of_freeNative`: `FreeNative P ω p M a` is the premise `hfree` of `lem_extension_free_chart_source`
for the single free head `a`: there is an outer `A` of span `M` such that the head `a` is cut at
`a p + w + 1`, has the words of the head of `ω ∘ A`, and `A` has equal bits at `a`.

`extends_free_of_freeNative_or`: two free heads, each with its own outer, extend through the ratio of any
trial outer (the conclusion of `lem_extension_free_chart_source` at each).

`lem_extension_free_native_closed`: for `a ∈ {1, t}`, the free clause of `lem:extension` on a chart
source and any Schur mate, for the mark `ωK` of the chart or of its half-turn that has the windows of the
mate; the one input beyond the setting is `Cell.headDev (properPaddedInverse P₂) p w a = 0`
(native positive output rows).

Sorry-free.
-/

namespace SkewRestorationClock.Grid

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Windows
  SkewRestorationClock.Ribbon SkewRestorationClock.Words SkewRestorationClock.Strip

/-- **`FreeNative` is the `hfree` premise of `lem_extension_free_chart_source` at one head.** -/
theorem hfree_of_freeNative {n : ℕ} {P : Profile n} {ω : MarkedInner} {p M a : ℕ}
    (h : FreeNative P ω p M a) :
    ∃ A : Diagram, IsConnectedSkew A ∧ span A = M ∧
      ∀ a' l, (a' = a ∧ l = 0) → l = 0 ∧ 0 < a' ∧ a' < M ∧ a' * p + ω.width < Prof.span P ∧
        IsCut (Prof.properPaddedInverse P) (a' * p + ω.width + 1) ∧
        (wordY A a' = 1 ↔ wordX A a' = 1) ∧
        ∀ j ≤ ω.width, wordX P.cells (a' * p + j) = wordX (ω.compose A) (a' * p + j) ∧
          wordY P.cells (a' * p + j) = wordY (ω.compose A) (a' * p + j) := by
  obtain ⟨A, hA, hspA, ht0, htM, hsp, hcut, hbits, hwords⟩ := h
  exact ⟨A, hA, hspA, by rintro a' l ⟨rfl, rfl⟩; exact ⟨rfl, ht0, htM, hsp, hcut, hbits, hwords⟩⟩

/-- **Two free heads extend through the ratio of any trial outer.** -/
theorem extends_free_of_freeNative_two {n : ℕ} {P : Profile n} {ω : MarkedInner} {p M a b : ℕ}
    (hω : ω.IsLegal) (hper : ω.period = p) (hf2 : 2 ≤ p) {T : Diagram} (hT : IsConnectedSkew T)
    (hspT : span T = M) (ha : FreeNative P ω p M a) (hb : FreeNative P ω p M b) :
    ExtendsThrough p ω.width (fun a' l => (a' = a ∨ a' = b) ∧ l = 0) (ratioP P (ω.compose T)) := by
  have h1 := extends_of_freeNative hω hper hf2 hT hspT ha
  have h2 := extends_of_freeNative hω hper hf2 hT hspT hb
  intro a' l hl h0 hg
  rcases hl with ⟨rfl | rfl, rfl⟩
  · exact h1 _ 0 ⟨rfl, rfl⟩ h0 hg
  · exact h2 _ 0 ⟨rfl, rfl⟩ h0 hg

/-- **The free clause of `lem:extension` at `a ∈ {1, t}` on a chart source and any Schur mate.** -/
theorem lem_extension_free_native_closed {r p w M a : ℕ} {P₁ P₂ : Profile (r + 1)}
    (hS : P₁.schur = P₂.schur) {χ : Chart} (hχ : χ.IsProperLegal) (hch : χ.IsChartOf P₁.cells)
    (hper : χ.period = p) (hwid : χ.ω.width = w) (hspD : span χ.D = M)
    {A B : ℕ} (h0 : IsPosComp (profRows P₂, profCols P₂) A B) (hl : p ≤ B - A)
    (ha : a = 1 ∨ a * p + w = B - A)
    (hIH : ∀ (A B : ℕ) (h0 : IsPosComp (profRows P₂, profCols P₂) A B), p ≤ B - A →
      ∀ (S : Setting p w (B - A) (compProfile h0).schur P₁ P₂) (k : ℕ), 1 ≤ k →
      k ≤ S.O₂.r → p + w < span (S.cellOf k) →
      ∃ χ' : Chart, χ'.IsProperLegal ∧ χ'.period = p ∧ χ'.ω.width = w ∧
        χ'.IsChartOf (S.cellOf k))
    (hwin : WindowsAgree p χ.ω.E P₂.cells ∨
      (WindowsAgree p χ.ω.rotate.E P₂.cells ∧ WindowsAgree p χ.ω.E P₂.rotate.cells))
    (hfree : ∀ a₀ l, LargeComp P₂ p w a₀ l → ¬ (a₀ ≤ a ∧ a ≤ a₀ + l))
    (hdev : Cell.headDev (Prof.properPaddedInverse P₂) p w a = 0)
    {T : Diagram} (hT : IsConnectedSkew T) (hspT : span T = M) :
    ∃ ωK : MarkedInner, ωK.IsLegal ∧ ωK.period = p ∧ span ωK.E = p + w ∧
      WindowsAgree p ωK.E P₂.cells ∧
      ExtendsThrough p w (fun a' l => a' = a ∧ l = 0) (ratioP P₂ (ωK.compose T)) := by
  obtain ⟨-, -, hM2, hp2, hwp⟩ := IsProperLegalOfPitch.span_data ⟨hχ, hper⟩ hch
  have hω : χ.ω.IsLegal := hχ.2.2.2
  have hωp : χ.ω.period = (p : ℤ) := by rw [← hper]; rfl
  have hKspan : span χ.ω.E = p + w := by
    have hspE : (span χ.ω.E : ℤ) = χ.ω.period + χ.ω.width := hω.1.span_eq
    rw [hωp, hwid] at hspE
    exact_mod_cast hspE
  have hlegR : χ.ω.rotate.IsLegal := MarkedInner.isLegal_rotate hω
  have hperR : χ.ω.rotate.period = (p : ℤ) := (MarkedInner.period_rotate _).trans hωp
  have hKspanR : span χ.ω.rotate.E = p + w := by
    have hspE : (span χ.ω.rotate.E : ℤ) = χ.ω.rotate.period + χ.ω.rotate.width :=
      hlegR.1.span_eq
    rw [hperR, MarkedInner.width_rotate, hwid] at hspE
    exact_mod_cast hspE
  rw [hspD] at hM2
  rcases lem_free_action_native_closed hS hχ hch hper hwid hspD h0 hl ha hIH hwin hfree hdev with
    ⟨hw, hn⟩ | ⟨hw, hn⟩
  · refine ⟨χ.ω, hω, hωp, hKspan, hw, ?_⟩
    have := extends_of_freeNative hω hωp hp2 hT hspT hn
    rwa [hwid] at this
  · refine ⟨χ.ω.rotate, hlegR, hperR, hKspanR, hw, ?_⟩
    have := extends_of_freeNative hlegR hperR hp2 hT hspT hn
    rwa [MarkedInner.width_rotate, hwid] at this

end SkewRestorationClock.Grid
