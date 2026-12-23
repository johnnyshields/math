-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Comparison/LandingMixed6Mates.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Comparison/LandingMixed6Mates.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Comparison/LandingMixed6Mates.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Comparison.LandingMixed5Block
import SkewRibbonRecognition.Comparison.LandingStageC2Avan

/-!
# The actual high mates of the low numerator coordinates of a mixed finer

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:finite-block` ("Every nonreturned
positive low coordinate has its actual high mate and `∂_low F_n = ∂_high F_{n+1}`"), for the
numerator coordinates of a mixed finer.  By `ph:mixed-flags` the row word of `J` repeats at
distance `r` on `[0, v]`, so a missing row `k ≤ v` of `J` has the missing row `r + k` in `(v, N_J)`;
the row `v` itself is a row of `J` (`X_J(r + v) = 1`), so no low coordinate sits at `v`.

* `mixed_lowP_mate`: every low numerator coordinate has an outside numerator coordinate at the
  position shifted by the period.

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open SkewGluing Endpoints

variable {L : LandingData} {s t : ℕ}

/-- **The actual high mates of the low numerator coordinates of a mixed finer.** -/
theorem mixed_lowP_mate (hc : L.μ.case = .d) (hph : L.μ.HasPhases (s : ℤ) (t : ℤ)) :
    ∀ k ∈ lowPPositions L, ∃ p : OutsideP L.μ.E L.μ.width,
      p.val.toNat = L.μ.period.toNat + k := by
  intro k hk
  have hE : IsConnectedSkew L.μ.E := L.legal.1.1
  obtain ⟨hr1, hsp⟩ := period_span L.legal
  have hvr : (L.μ.width : ℤ) < L.μ.period := by
    have := L.legal.2.2.1
    unfold MarkedInner.IsNarrow at this
    omega
  obtain ⟨ht0, hts, hsv, hv1⟩ := mixed_phases L.legal hc hph
  simp only [lowPPositions, Finset.mem_filter, Finset.mem_range] at hk
  obtain ⟨hkv, hkX⟩ := hk
  have hXk : Xw L.μ.E (k : ℤ) ≠ 1 := fun h => by
    rcases Nat.eq_zero_or_pos k with h0 | h0
    · subst h0; rw [Nat.cast_zero, Xw_zero] at h; exact absurd h (by norm_num)
    · exact hkX ((mem_betaX_iff_Xw hE _).2 ⟨by exact_mod_cast h0, by omega, h⟩)
  have hhigh := mixed_Xw_high L.legal hc hph (x := (k : ℤ)) (by positivity) (by omega)
  have hkv' : (k : ℤ) < L.μ.width := by
    rcases Nat.lt_or_ge k L.μ.width with h | h
    · exact_mod_cast h
    · exfalso
      have hk' : (k : ℤ) = L.μ.width := by omega
      rw [hk', show (L.μ.period + L.μ.width : ℤ) = (span L.μ.E : ℤ) by omega,
        Xw_span (span_pos hE)] at hhigh
      exact hXk (by rw [hk']; exact hhigh.symm)
  have hmem : ((L.μ.period + k : ℤ)) ∈ availableRows L.μ.E (L.μ.width : ℤ) := by
    unfold availableRows
    rw [Finset.mem_filter, Finset.mem_Ioo]
    refine ⟨⟨by omega, by omega⟩, fun h => ?_⟩
    have := ((mem_betaX_iff_Xw hE _).1 h).2.2
    rw [hhigh] at this
    exact hXk this
  exact ⟨⟨_, hmem⟩, by simp only; omega⟩

end SkewRibbonRecognition.Comparison
