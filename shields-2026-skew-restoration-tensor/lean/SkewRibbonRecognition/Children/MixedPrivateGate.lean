-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Children/MixedPrivateGate.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Children/MixedPrivateGate.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Children/MixedPrivateGate.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.ActiveInterface
import SkewRibbonRecognition.Completion.MixedActive
import SkewRibbonRecognition.Completion.RecognitionCur

/-!
# The private gate of an active mixed entry at negative `δ`

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:private-two`: on the weight line
`j + k = r + s + t + δ` with `δ < 0` and both inputs above `v`, the gate `PrivateMixed` is
equivalent to `j, k > s + t`, and it holds whenever `s + t ≤ v`.

* `MixedActiveOnLine`: a nonzero mixed `GG` entry lies on the weight line (to be discharged by
  the nonconstant clock-power exclusion `ph:matrix-powers`).
* `privateMixed_of_line_le`, `privateMixed_of_activeGG`.

The case `s + t > v` is not covered.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewRibbonRecognition.Comparison

/-- **A nonzero mixed `GG` entry lies on the weight line.** -/
def MixedActiveOnLine : Prop :=
  ∀ (n : ℕ) (F H : Diagram) (χ ψ : Chart) (L : LandingData), BranchCtx n F H χ ψ L →
    L.μ.case = .d → ∀ s t j k : ℤ, ActiveGGAt L s t j k → j + k = L.μ.period + s + t + L.δ

theorem privateMixed_of_line_le {μ : MarkedInner} {s t δ j k : ℤ} (hδ : δ < 0)
    (hj : (μ.width : ℤ) < j) (hk : (μ.width : ℤ) < k)
    (hline : j + k = μ.period + s + t + δ) (hst : s + t ≤ μ.width) :
    PrivateMixed μ δ j k := by
  unfold PrivateMixed
  refine ⟨hj, hk, by omega, by omega, by omega, by omega, by omega, by omega⟩

theorem privateMixed_of_activeGG {L : LandingData} {s t j k : ℤ} (hδ : L.δ < 0)
    (hact : ActiveGGAt L s t j k) (hline : j + k = L.μ.period + s + t + L.δ)
    (hst : s + t ≤ L.μ.width) : PrivateMixed L.μ L.δ j k := by
  obtain ⟨σ, -, a, b, ha, hb, -⟩ := hact
  have h1 := (Finset.mem_Ioo.mp (Finset.mem_filter.mp a.2).1).1
  have h2 := (Finset.mem_Ioo.mp (Finset.mem_filter.mp b.2).1).1
  exact privateMixed_of_line_le hδ (by rw [← ha]; exact h1) (by rw [← hb]; exact h2) hline hst

/-- The `GG` block of the first matrix at the mixed phases `(s, t)` is skew (the skew matrix
`A` of `mixedFiniteBlock_of_current`, read in the chart field). -/
def MixedSkewGG (L : LandingData) (s t : ℤ) : Prop :=
  ∀ σ : Fin (landingRows L).card, listOf (landingColsMix L s.toNat t.toNat) (landingRows L).card σ = s →
    ∀ g g' : OutsideG L.μ.E L.μ.width,
      firstMatrix (landingPC L) (landingGC L) (landingF₁ L s.toNat t.toNat σ) (.inr g) (.inr g') =
        -firstMatrix (landingPC L) (landingGC L) (landingF₁ L s.toNat t.toNat σ) (.inr g')
          (.inr g)

/-- **The private gate for `s + t > v`**: at a landing with the current equality and the mixed
finite-block shape (`MixedShape`, as `LandingShapesCur.mixedShape` supplies it), a nonzero mixed
`GG` entry at `δ < 0` with `s + t > v` is private. -/
def MixedGateBig : Prop :=
  ∀ (n : ℕ) (F H : Diagram) (χ ψ : Chart) (L : LandingData), BranchCtx n F H χ ψ L →
    CurrentEq L → L.μ.case = .d → 0 < L.w → L.δ < 0 → ∀ s t j k : ℤ, L.μ.IsPhases s t →
      (∀ σ, listOf (landingColsMix L s.toNat t.toNat) (landingRows L).card σ = s →
        MixedShape L s.toNat t.toNat σ) →
      MixedSkewGG L s t →
      ActiveGGAt L s t j k →
      j + k = L.μ.period + s + t + L.δ → (L.μ.width : ℤ) < s + t → PrivateMixed L.μ L.δ j k

/-- **The `δ < 0` half of `MixedFirstResponseA`** from the weight line and the gate. -/
theorem mixedFirstResponse_neg (hLine : MixedActiveOnLine) (hBig : MixedGateBig)
    (hSh : LandingShapesCur)
    (hSk : ∀ (n : ℕ) (F H : Diagram) (χ ψ : Chart) (L : LandingData), BranchCtx n F H χ ψ L →
      CurrentEq L → L.μ.case = .d → ∀ s t : ℤ, L.μ.IsPhases s t → MixedSkewGG L s t) :
    ∀ (n : ℕ) (F H : Diagram) (χ ψ : Chart) (L : LandingData), BranchCtx n F H χ ψ L →
      CurrentEq L → L.μ.case = .d → 0 < L.w → landingAct L → L.δ < 0 →
      ∃ s t j k : ℤ, L.μ.IsPhases s t ∧ j + k = L.μ.period + s + t + L.δ ∧
        ActiveGGAt L s t j k ∧ PrivateMixed L.μ L.δ j k := by
  intro n F H χ ψ L hb hcur hcd hw hact hδ
  obtain ⟨s, t, hph, hact⟩ := hact
  have hmix : L.μ.case.IsMixed := by rw [hcd]; exact Or.inr rfl
  rw [if_pos hmix] at hact
  obtain ⟨σ, hσ, a, b, hne⟩ := hact
  have hW : L.μ.W.Nonempty := (nonempty_of_mixed L.legal (Or.inr hcd))
  have hph' : L.μ.IsPhases s t := by
    rcases hph with ⟨h0, -, -⟩ | ⟨-, h⟩
    · exact absurd h0 (Finset.nonempty_iff_ne_empty.mp hW)
    · exact h
  have hAct : ActiveGGAt L s t a.val b.val := ⟨σ, hσ, a, b, rfl, rfl, hne⟩
  have hline := hLine n F H χ ψ L hb hcd s t a.val b.val hAct
  refine ⟨s, t, a.val, b.val, hph', hline, hAct, ?_⟩
  by_cases hst : s + t ≤ (L.μ.width : ℤ)
  · exact privateMixed_of_activeGG hδ hAct hline hst
  · exact hBig n F H χ ψ L hb hcur hcd hw hδ s t a.val b.val hph'
      (fun σ' hσ' => hSh.mixedShape n F H χ ψ L hb hcur hcd hw s t hph' σ' hσ')
      (hSk n F H χ ψ L hb hcur hcd s t hph') hAct hline
      (by omega)

end SkewRibbonRecognition
