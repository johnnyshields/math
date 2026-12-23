-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/CaseBKindInput.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/CaseBKindInput.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/CaseBKindInput.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.CaseBUnits
import SkewRibbonRecognition.Comparison.LandingCurrents

/-!
# The kinds of the outside inputs of a case-(b) landing

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:finite-block`.  Source: `outIn_kindInput`
of `Comparison/LandingCurrents.lean`, with `ordinary_flags_of_lists` replaced by
`ordinaryB_flags_of_lists` (erased column `s`).

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open SkewGluing

variable {L : LandingData}

theorem outIn_kindInputB (o : OriginalMark L) {s t : ℕ} (hph : L.μ.IsPhases (s : ℤ) (t : ℤ))
    (hW : L.μ.W.Nonempty) (hc : L.μ.case = .b) (M r v : ℕ) (hr : (r : ℤ) = L.μ.period)
    (hv : (v : ℤ) = L.μ.width)
    {k : ℕ} (B₀ C₀ : Fin k → ℕ) (hρ : ∀ y, y ∈ nativeRows L.μ ↔ ∃ i, (B₀ i : ℤ) = y)
    (hκ : ∀ y, y ∈ nativeCols L.μ (s : ℤ) ↔ ∃ j, (C₀ j : ℤ) = y) (i : OutIn L) :
    KindInput (inKind L i) M r v B₀ C₀ L.δ (inPos L i) := by
  have hl := L.legal
  obtain ⟨hr1, hsp⟩ := period_span hl
  have hnar := hl.2.2.1
  unfold MarkedInner.IsNarrow at hnar
  have hwr := L.w_lt
  have hδ : L.δ = (L.μ.width : ℤ) - L.w := rfl
  obtain ⟨hB, hC, -, -, hBX, -, hCY, hCY1, -⟩ :=
    ordinaryB_flags_of_lists hl hc hph hW hr hv B₀ C₀ hρ hκ
  obtain ⟨hs1, hsv, ht0, htw⟩ := ordinaryB_phases hl hc hph hW
  rcases i with p | g
  · have hp := p.2
    simp only [availableRows, Finset.mem_filter, Finset.mem_Ioo] at hp
    have hp0 : (0 : ℤ) ≤ p.val := by omega
    simp only [KindInput, inKind, inPos, Sum.elim_inl, ite_true, Int.toNat_of_nonneg hp0]
    refine ⟨by omega, by omega, fun b h => ?_⟩
    have := wrap_excluded L (mates_of_originalMark o) p.2 (hBX b) (by have := hB b; omega)
    exact this (by rw [h, hr])
  · have hg := g.2
    simp only [availableCols, Finset.mem_filter, Finset.mem_Ioo] at hg
    have hg0 : (0 : ℤ) ≤ g.val := by omega
    simp only [KindInput, inKind, inPos, Sum.elim_inr, Bool.false_eq_true, ite_false,
      Int.toNat_of_nonneg hg0]
    refine ⟨by omega, by omega, ?_⟩
    by_cases hgr : g.val < r
    · have hgY : ((g.val.toNat : ℕ) : ℤ) ∈ betaY L.μ.E := by
        rw [Int.toNat_of_nonneg hg0]; exact hg.2
      obtain ⟨c, hc'⟩ := hCY g.val.toNat (by omega) (by omega) hgY
      exact ⟨c, Or.inl hc'.symm⟩
    · obtain ⟨c, hc', hcv⟩ := hCY1 (g.val.toNat - r) (by omega) (by
        rw [show ((r + (g.val.toNat - r) : ℕ) : ℤ) = g.val by omega]; exact hg.2)
      exact ⟨c, Or.inr ⟨by omega, hcv⟩⟩

end SkewRibbonRecognition.Comparison
