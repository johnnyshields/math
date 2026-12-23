-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/ActivationProofs3Flags.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/ActivationProofs3Flags.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/ActivationProofs3Flags.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.TwoCopyActual
import SkewRibbonRecognition.Completion.ActivationProofsTransfer

/-!
# The flags of an ordinary source relative to its mark

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:ordinary-activation` (`app:physical`):
"`X_E = (Q + X_W) ∪ B₋ ∪ (X_W \ {s})`".  For an ordinary case-(a) mark `μ` of period `r`, width
`w` and phases `(s, t)`, with `B₊ = X_E ∩ (0, w]`, `B₋ = X_E ∩ (w, r)`, `C₊ = (Y_E ∩ [0, w]) \ {t}`
and `C₋ = Y_E ∩ (w, r)` the lists of `TwoCopyOrdinary`, the complete flags of `E = μ.E` are

`X_E = B₊ ⊔ B₋ ⊔ (r + B₊) ⊔ {r + s}`, `Y_E = (r + C₊) ⊔ C₋ ⊔ C₊ ⊔ {t}`

(`mem_betaX_ordSource`, `mem_betaY_ordSource`).  The top group `{r + s} ⊔ (r + B₊) = r + X_W` is the
raised copy of the mark window, so the full Jacobi–Trudi matrix of `E` is the block matrix of
`ordinary_source_blocks` (file `ActivationProofs3Blocks`).

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewRibbonRecognition.Comparison

variable {μ : MarkedInner} {s t : ℤ}

section Flags

variable (hμ : μ.IsLegal) (hW : μ.W.Nonempty) (hca : μ.case = .a) (hph : μ.IsPhases s t)
include hμ hW hca hph

/-- **The row flags of an ordinary source.** -/
theorem mem_betaX_ordSource (k : ℤ) :
    k ∈ betaX μ.E ↔ k ∈ ordBp μ ∨ k ∈ ordBm μ ∨ k - μ.period ∈ ordBp μ ∨ k = μ.period + s := by
  obtain ⟨hs1, hsv, ht0, htv, hv1, hvr, hsp, hXr, hcopy, hXs, hXN, -⟩ := ordWords hμ hW hca hph
  have hXv := ordXw_width hμ hW hca hph
  have hJ : IsConnectedSkew μ.E := hμ.1.1
  rw [mem_betaX_iff_Xw hJ, hsp]
  simp only [mem_ordBp, mem_ordBm]
  constructor
  · rintro ⟨h1, h2, hx⟩
    by_cases hkv : k ≤ μ.width
    · exact Or.inl ⟨⟨h1, hkv⟩, hx⟩
    by_cases hkr : k < μ.period
    · exact Or.inr (Or.inl ⟨⟨by omega, hkr⟩, hx⟩)
    by_cases hk : k = μ.period
    · subst hk; rw [hXr] at hx; omega
    by_cases hkN : k = μ.period + μ.width
    · by_cases hs : s = μ.width
      · right; right; right; omega
      · right; right; left
        refine ⟨⟨by omega, by omega⟩, ?_⟩
        rw [show k - μ.period = μ.width by omega, hXv, ite_eq_left (by omega)]
    · have e : k = μ.period + (k - μ.period) := by ring
      have hc := hcopy (k - μ.period) (by omega) (by omega)
      rw [← e] at hc
      by_cases hb : k - μ.period = s
      · right; right; right; omega
      · rw [ite_eq_right hb, add_zero] at hc
        right; right; left
        exact ⟨⟨by omega, by omega⟩, by rw [← hc]; exact hx⟩
  · rintro (⟨⟨h1, h2⟩, hx⟩ | ⟨⟨h1, h2⟩, hx⟩ | ⟨⟨h1, h2⟩, hx⟩ | hk)
    · exact ⟨h1, by omega, hx⟩
    · exact ⟨by omega, by omega, hx⟩
    · refine ⟨by omega, by omega, ?_⟩
      rcases eq_or_lt_of_le h2 with hb | hb
      · have : k = μ.period + μ.width := by omega
        rw [this]; exact hXN
      · have hc := hcopy (k - μ.period) h1 hb
        rw [show μ.period + (k - μ.period) = k by ring] at hc
        have hb' : k - μ.period ≠ s := fun he => by rw [he, hXs] at hx; omega
        rw [hc, ite_eq_right hb', add_zero]; exact hx
    · subst hk
      refine ⟨by omega, by omega, ?_⟩
      by_cases hsw : s = μ.width
      · rw [hsw]; exact hXN
      · rw [hcopy s hs1 (by omega), hXs, ite_eq_left rfl]; rfl

/-- **The column flags of an ordinary source.** -/
theorem mem_betaY_ordSource (k : ℤ) :
    k ∈ betaY μ.E ↔ k - μ.period ∈ ordCp μ t ∨ k ∈ ordCm μ ∨ k ∈ ordCp μ t ∨ k = t := by
  obtain ⟨hs1, hsv, ht0, htv, hv1, hvr, hsp, -, -, -, -, hYr, hcopy, hYt, hYv, -⟩ :=
    ordWords hμ hW hca hph
  have hJ : IsConnectedSkew μ.E := hμ.1.1
  rw [mem_betaY_iff_Yw hJ, hsp]
  simp only [mem_ordCp, mem_ordCm]
  constructor
  · rintro ⟨h1, h2, hx⟩
    by_cases hkv : k ≤ μ.width
    · by_cases hkt : k = t
      · right; right; right; exact hkt
      · right; right; left; exact ⟨⟨h1, hkv⟩, hx, hkt⟩
    by_cases hkr : k < μ.period
    · right; left; exact ⟨⟨by omega, hkr⟩, hx⟩
    by_cases hk : k = μ.period
    · subst hk
      rw [hYr] at hx
      have ht : 0 < t := by by_contra h; rw [ite_eq_right h] at hx; omega
      left
      refine ⟨⟨by omega, by omega⟩, ?_, by omega⟩
      rw [sub_self, Yw_zero]
    · left
      have hc := hcopy (k - μ.period) (by omega) (by omega)
      rw [show μ.period + (k - μ.period) = k by ring] at hc
      have hbt : k - μ.period ≠ t := fun he => by rw [he, ite_eq_left rfl, hYt] at hc; omega
      rw [ite_eq_right hbt, sub_zero] at hc
      exact ⟨⟨by omega, by omega⟩, by rw [← hc]; exact hx, hbt⟩
  · rintro (⟨⟨h1, h2⟩, hx, hkt⟩ | ⟨⟨h1, h2⟩, hx⟩ | ⟨⟨h1, h2⟩, hx, hkt⟩ | hk)
    · have hbv : k - μ.period < μ.width := by
        rcases eq_or_lt_of_le h2 with h | h
        · rw [h, hYv] at hx; omega
        · exact h
      refine ⟨by omega, by omega, ?_⟩
      rcases eq_or_lt_of_le h1 with h0 | h0
      · have hk : k = μ.period := by omega
        rw [hk, hYr, ite_eq_left (by omega)]
      · have hc := hcopy (k - μ.period) (by omega) hbv
        rw [show μ.period + (k - μ.period) = k by ring] at hc
        rw [hc, hx, ite_eq_right hkt, sub_zero]
    · exact ⟨by omega, by omega, hx⟩
    · exact ⟨h1, by omega, hx⟩
    · subst hk
      exact ⟨ht0, by omega, hYt⟩

end Flags

end SkewRibbonRecognition
