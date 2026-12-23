-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/CaseBMates.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/CaseBMates.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/CaseBMates.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.CaseBFiniteBlock
import SkewRibbonRecognition.Comparison.LandingStageC2Avan

/-!
# The ends and the high mates of a case-(b) ordinary finer

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:ordinary-flags`.  Source: `ordinary_ends`
and `fineMates_of_ordinary`, transported through `μ.anti` (`Xw_antitranspose`, `Yw_antitranspose`).
The ends of a case-(b) finer are `Y_J(r) = 1`, `X_J(v) = 1`, `0 < t → X_J(r) = 0`,
`s < v → Y_J(v) = 0`; `fineMates_of_ordinaryB` is the mate statement for the phase pair read
as `(t, s)`, the pair under which the case-(a) lemmas are used for case `(b)`.

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open SkewGluing

section MatesB

variable {L : LandingData} {s t : ℕ}

theorem ordinaryB_ends {μ : MarkedInner} (hl : μ.IsLegal) (hc : μ.case = .b) {s t : ℤ}
    (hph : μ.IsPhases s t) (hW : μ.W.Nonempty) :
    Yw μ.E μ.period = 1 ∧ (0 < t → Xw μ.E μ.period = 0) ∧ Xw μ.E μ.width = 1 ∧
      (s < μ.width → Yw μ.E μ.width = 0) := by
  obtain ⟨hl', hc', hph', hW', hE, hp, hw⟩ := caseB_anti_data hl hc hph hW
  obtain ⟨e1, e2, e3, e4⟩ := ordinary_ends hl' hc' hph' hW'
  have hJ : IsConnectedSkew μ.E := hl.1.1
  obtain ⟨hr, hsp⟩ := period_span hl
  have hnar := hl.2.2.1
  unfold MarkedInner.IsNarrow at hnar
  simp only [hE, hp, hw] at e1 e2 e3 e4
  rw [Xw_antitranspose hJ (by omega) (by omega)] at e1
  rw [Yw_antitranspose hJ (by omega) (by omega)] at e2
  rw [Xw_antitranspose hJ (by omega) (by omega)] at e3
  rw [Yw_antitranspose hJ (by omega) (by omega)] at e4
  refine ⟨by omega, fun h => ?_, by omega, fun h => ?_⟩
  · have := e2 h; omega
  · have := e3 h; omega

/-- **The actual high mates of a case-(b) finer**, for the phase pair `(t, s)`. -/
theorem fineMates_of_ordinaryB (hc : L.μ.case = .b) (hW : L.μ.W.Nonempty)
    (hphi : L.μ.IsPhases (s : ℤ) (t : ℤ)) : FineMates L t s := by
  have hE : SkewGluing.IsConnectedSkew L.μ.E := L.legal.1.1
  obtain ⟨hr1, hsp⟩ := period_span L.legal
  obtain ⟨hs1, hsv, ht0, htv⟩ := ordinaryB_phases L.legal hc hphi hW
  obtain ⟨hYs, hXt, hYrs, hXrt⟩ := ordinaryB_slots L.legal hc hphi hW
  obtain ⟨hYr, hXr, hXv, hYv⟩ := ordinaryB_ends L.legal hc hphi hW
  have hvr : (L.μ.width : ℤ) < L.μ.period := by
    have := L.legal.2.2.1
    unfold SkewGluing.MarkedInner.IsNarrow at this
    omega
  refine ⟨fun k hk hks => ?_, fun k hk => ?_⟩
  · simp only [lowPPositions, Finset.mem_filter, Finset.mem_range] at hk
    obtain ⟨hkv, hkX⟩ := hk
    have hkt' : (k : ℤ) ≠ t := fun h => hks (by exact_mod_cast h)
    have hkv' : (k : ℤ) < L.μ.width := by
      rcases Nat.lt_or_ge k L.μ.width with h | h
      · exact_mod_cast h
      · exfalso
        have hk' : (k : ℤ) = L.μ.width := by omega
        apply hkX
        rw [hk']
        exact (mem_betaX_iff_Xw hE _).2 ⟨by omega, by omega, hXv⟩
    have hmem : ((L.μ.period + k : ℤ)) ∈ availableRows L.μ.E (L.μ.width : ℤ) := by
      unfold availableRows
      rw [Finset.mem_filter, Finset.mem_Ioo]
      refine ⟨⟨by omega, by omega⟩, ?_⟩
      rcases Nat.eq_zero_or_pos k with h0 | h0
      · subst h0
        simp only [Nat.cast_zero, add_zero]
        intro h
        have := ((mem_betaX_iff_Xw hE _).1 h).2.2
        have ht : 0 < t := by
          rcases Nat.eq_zero_or_pos t with h' | h'
          · exact absurd (by simp [h']) hkt'
          · exact_mod_cast h'
        rw [hXr (by exact_mod_cast ht)] at this; exact absurd this (by norm_num)
      · intro h
        apply hkX
        have hper := (ordinaryB_period L.legal hc hphi hW (x := (k : ℤ)) (by exact_mod_cast h0)
          (by omega)).2 hkt'
        rw [mem_betaX_iff_Xw hE]
        have h2 := ((mem_betaX_iff_Xw hE _).1 h).2.2
        refine ⟨by omega, by omega, ?_⟩
        omega
    exact ⟨⟨_, hmem⟩, by simp only; omega⟩
  · simp only [lowGPositions, Finset.mem_filter, Finset.mem_range] at hk
    obtain ⟨hkv, hkt, hkY⟩ := hk
    have hks' : (k : ℤ) ≠ s := fun h => hkt (by exact_mod_cast h)
    have hkv' : (k : ℤ) < L.μ.width := by
      rcases Nat.lt_or_ge k L.μ.width with h | h
      · exact_mod_cast h
      · exfalso
        have hk' : (k : ℤ) = L.μ.width := by omega
        rw [hk'] at hkY
        have := ((mem_betaY_iff_Yw hE _).1 hkY).2.2
        have hsv' : s < (L.μ.width : ℤ) := by omega
        rw [hYv hsv'] at this; exact absurd this (by norm_num)
    have hmem : ((L.μ.period + k : ℤ)) ∈ availableCols L.μ.E (L.μ.width : ℤ) := by
      unfold availableCols
      rw [Finset.mem_filter, Finset.mem_Ioo]
      refine ⟨⟨by omega, by omega⟩, ?_⟩
      rcases Nat.eq_zero_or_pos k with h0 | h0
      · subst h0
        simp only [Nat.cast_zero, add_zero]
        exact (mem_betaY_iff_Yw hE _).2 ⟨by omega, by omega, hYr⟩
      · have hper := (ordinaryB_period L.legal hc hphi hW (x := (k : ℤ)) (by exact_mod_cast h0)
          (by omega)).1 hks'
        have h2 := ((mem_betaY_iff_Yw hE _).1 hkY).2.2
        rw [mem_betaY_iff_Yw hE]
        refine ⟨by omega, by omega, ?_⟩
        omega
    exact ⟨⟨_, hmem⟩, by simp only; omega⟩

end MatesB

end SkewRibbonRecognition.Comparison
